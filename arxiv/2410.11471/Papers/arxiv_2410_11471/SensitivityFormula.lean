module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.StoppedSecondDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Second-Order BPA Sensitivity Formula (Theorem 3.1)

Integral representation, symmetry, finite-difference limit, mass-action reduction, and
unconditional non-vacuity for second-order parameter sensitivities of stochastic reaction networks
(`arXiv:2410.11471`, `main.tex`, Section 2.2 & Section 3) under
standard Lean axioms (`integrable_secondOrderPathFunctional`,
`secondOrderSensitivity_eq_integral_secondOrderPathFunctional`,
`continuousOn_secondOrderSensitivity`, `secondOrderSensitivity_comm`,
`tendsto_secondOrderFiniteDiff`, `secondOrderPathFunctional_massAction`, and
`main_theorem_nonvacuity`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Main Theorem 3.1: Second-Order BPA Integral Formula & Finite Differences -/

namespace ReactionNetwork

variable {N M d : ℕ}

private lemma stateDiff_term_fubini (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {η : Fin d → ℝ} (hη : η ∈ U) {Ka Kval cval : ℝ}
    (hKa : 0 ≤ Ka) (hKval : 0 ≤ Kval) (hcval : 0 ≤ cval) {ma mval : ℕ}
    {a : Fin M → (Fin N → ℕ) → ℝ} {ψ : (Fin N → ℕ) → ℝ≥0 → ℝ}
    (ha : ∀ k y, |a k y| ≤ Ka * popLyapunov ma y)
    (hψ : ∀ r z, |ψ z r| ≤ Kval * Real.exp (cval * (r : ℝ)) * popLyapunov mval z)
    {x₀ : Fin N → ℕ} {t : ℝ≥0} (k : Fin M) (hcont : ∀ y, Continuous (fun u : ℝ ↦
      stateDiff (net.stoich k) (fun z ↦ ψ z ((t : ℝ) - u).toNNReal) y)) :
    let G (u : ℝ) (y : Fin N → ℕ) :=
      a k y * stateDiff (net.stoich k) (fun z ↦ ψ z ((t : ℝ) - u).toNNReal) y
    (IntervalIntegrable (fun u ↦ ∫ ω, G u (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀)
        volume 0 (t : ℝ) ∧
      Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G u (jumpProcess ω u.toNNReal))
        (net.srnLaw η x₀) ∧
      (∫ u in (0 : ℝ)..(t : ℝ), ∫ ω, G u (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀) =
        ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), G u (jumpProcess ω u.toNNReal)) ∂net.srnLaw η x₀) ∧
    (∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) (t : ℝ) →
      Integrable (fun ω ↦ G u (jumpProcess ω u.toNNReal)) (net.srnLaw η x₀)) := by
  intro G
  have hbd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (t : ℝ)) (y : Fin N → ℕ) :
      |G u y| ≤ (Ka * (Kval * Real.exp (cval * (t : ℝ)) *
        ((1 + (net.maxStoichNorm : ℝ)) ^ mval + 1))) * popLyapunov (ma + mval) y := by
    have hψ' (z : Fin N → ℕ) : |ψ z ((t : ℝ) - u).toNNReal| ≤
        (Kval * Real.exp (cval * (t : ℝ))) * popLyapunov mval z :=
      (hψ _ z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]; linarith [hu.1]) hcval)) hKval)
        (popLyapunov_nonneg _ _))
    dsimp only [G]; rw [abs_mul, ← popLyapunov_mul]
    exact (mul_le_mul (ha k y) (net.abs_stateDiff_le_of_popLyapunov
      (mul_nonneg hKval (Real.exp_pos _).le) hψ' k y) (abs_nonneg _)
      (mul_nonneg hKa (popLyapunov_nonneg _ _))).trans_eq (by ring)
  obtain ⟨c, hc, hm⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn (ma + mval)
  refine ⟨trajectory_integral_fubini_of_lyapunov
      (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hη (ma + mval) · x₀)
      (hm η hη · x₀) hc (fun y ↦ (continuous_const.mul (hcont y)).measurable)
      (mul_nonneg hKa (mul_nonneg (mul_nonneg hKval (Real.exp_pos _).le) (by positivity))) hbd,
    fun {u} hu ↦ Integrable.mono' ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hη
      (ma + mval) u.toNNReal x₀).const_mul _) ((measurable_of_countable (G u)).comp
      (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbd u hu _))⟩

private lemma secondOrderPathFunctional_fubini (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {η : Fin d → ℝ} (hη : η ∈ U)
    (x₀ : Fin N → ℕ) (t : ℝ≥0) :
    Integrable (net.secondOrderPathFunctional i j η f t) (net.srnLaw η x₀) ∧
    (∫ ω, net.secondOrderPathFunctional i j η f t ω ∂net.srnLaw η x₀) =
      ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
        (∑ k : Fin M,
          (partialDeriv2 i j (net.propensity k (jumpProcess ω u.toNNReal)) η *
              stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f
                ((t : ℝ) - u).toNNReal) (jumpProcess ω u.toNNReal) +
            partialDeriv i (net.propensity k (jumpProcess ω u.toNNReal)) η *
              stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity j η z f
                ((t : ℝ) - u).toNNReal) (jumpProcess ω u.toNNReal) +
            partialDeriv j (net.propensity k (jumpProcess ω u.toNNReal)) η *
              stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity i η z f
                ((t : ℝ) - u).toNNReal) (jumpProcess ω u.toNNReal))) ∂net.srnLaw η x₀ := by
  obtain ⟨hc3, hpi, hpj, hpij⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hreg1 k x := (hc3 k x).of_le (m := 1) (by norm_num)
  obtain ⟨Kij, hKij, _, hbd_ij⟩ := exists_uniform_nat_pow_bound hpij
  obtain ⟨Ki, hKi, _, hbd_i⟩ := exists_uniform_nat_pow_bound hpi
  obtain ⟨Kj, hKj, _, hbd_j⟩ := exists_uniform_nat_pow_bound hpj
  obtain ⟨Kψ, hKψ, _, hcψ, _, hbd_ψ⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨Ksj, hKsj, _, hcsj, _, hbd_sj⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hreg1 hpj hf
  obtain ⟨Ksi, hKsi, _, hcsi, _, hbd_si⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hreg1 hpi hf
  have hT1 (k : Fin M) := net.stateDiff_term_fubini hdyn hη hKij hKψ hcψ
    (fun m z ↦ hbd_ij m z η hη) (hbd_ψ η hη) (x₀ := x₀) (t := t) k
    (net.continuous_stateDiff_expectedOutput_time hdyn hreg1 hf hη k t)
  have hT2 (k : Fin M) := net.stateDiff_term_fubini hdyn hη hKi hKsj hcsj
    (fun m z ↦ hbd_i m z η hη) (hbd_sj η hη) (x₀ := x₀) (t := t) k
    (net.continuous_stateDiff_firstOrder_time hU hdyn hreg1 hpj hf hη k t)
  have hT3 (k : Fin M) := net.stateDiff_term_fubini hdyn hη hKj hKsi hcsi
    (fun m z ↦ hbd_j m z η hη) (hbd_si η hη) (x₀ := x₀) (t := t) k
    (net.continuous_stateDiff_firstOrder_time hU hdyn hreg1 hpi hf hη k t)
  let G₁ k u y := partialDeriv2 i j (net.propensity k y) η *
    stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal) y
  let G₂ k u y := partialDeriv i (net.propensity k y) η *
    stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity j η z f ((t : ℝ) - u).toNNReal) y
  let G₃ k u y := partialDeriv j (net.propensity k y) η *
    stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity i η z f ((t : ℝ) - u).toNNReal) y
  have hint_k (k : Fin M) := ((hT1 k).1.2.1.fun_add (hT2 k).1.2.1).fun_add (hT3 k).1.2.1
  have hfun_eq : net.secondOrderPathFunctional i j η f t = fun ω ↦ ∑ k : Fin M,
      ((∫ u in (0 : ℝ)..(t : ℝ), G₁ k u (jumpProcess ω u.toNNReal)) +
       (∫ u in (0 : ℝ)..(t : ℝ), G₂ k u (jumpProcess ω u.toNNReal)) +
       (∫ u in (0 : ℝ)..(t : ℝ), G₃ k u (jumpProcess ω u.toNNReal))) := by
    ext ω; rw [secondOrderPathFunctional_def]
  refine ⟨hfun_eq ▸ MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_k k, ?_⟩
  rw [hfun_eq, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_k k]
  have hsum_eq : ∑ k : Fin M, ∫ ω, ((∫ u in (0 : ℝ)..(t : ℝ), G₁ k u (jumpProcess ω u.toNNReal))
      + (∫ u in (0 : ℝ)..(t : ℝ), G₂ k u (jumpProcess ω u.toNNReal)) +
      (∫ u in (0 : ℝ)..(t : ℝ), G₃ k u (jumpProcess ω u.toNNReal))) ∂net.srnLaw η x₀ =
    ∑ k : Fin M, ∫ u in (0 : ℝ)..(t : ℝ), ((∫ ω, G₁ k u (jumpProcess ω u.toNNReal)
      ∂net.srnLaw η x₀) + (∫ ω, G₂ k u (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀) +
      (∫ ω, G₃ k u (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_add ((hT1 k).1.2.1.fun_add (hT2 k).1.2.1) (hT3 k).1.2.1,
        integral_add (hT1 k).1.2.1 (hT2 k).1.2.1, ← (hT1 k).1.2.2, ← (hT2 k).1.2.2,
        ← (hT3 k).1.2.2, ← intervalIntegral.integral_add (hT1 k).1.1 (hT2 k).1.1,
        ← intervalIntegral.integral_add ((hT1 k).1.1.add (hT2 k).1.1) (hT3 k).1.1]
  refine hsum_eq.trans ?_
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦
    ((hT1 k).1.1.add (hT2 k).1.1).add (hT3 k).1.1]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le t.coe_nonneg] at hu
  have hsum_u : ∑ k : Fin M, ((∫ ω, G₁ k u (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀) +
        (∫ ω, G₂ k u (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀) +
        (∫ ω, G₃ k u (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀)) = ∑ k : Fin M, ∫ ω,
      (G₁ k u (jumpProcess ω u.toNNReal) + G₂ k u (jumpProcess ω u.toNNReal) +
        G₃ k u (jumpProcess ω u.toNNReal)) ∂net.srnLaw η x₀ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← integral_add ((hT1 k).2 hu) ((hT2 k).2 hu),
        ← integral_add (((hT1 k).2 hu).fun_add ((hT2 k).2 hu)) ((hT3 k).2 hu)]
  exact hsum_u.trans (MeasureTheory.integral_finsetSum _ fun k _ ↦
    (((hT1 k).2 hu).fun_add ((hT2 k).2 hu)).fun_add ((hT3 k).2 hu)).symm

/-- Integrability of `secondOrderPathFunctional` under `SatisfiesPropensityDynkinOn`,
`SatisfiesPropensityRegularityOn`, and `HasPolyGrowth`. -/
theorem integrable_secondOrderPathFunctional (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    Integrable (net.secondOrderPathFunctional i j θ f T) (net.srnLaw θ x₀) :=
  (net.secondOrderPathFunctional_fubini hU hdyn hreg hf hθ x₀ T).1

/-- Coordinate partial differentiability of `firstOrderSensitivity` via uniform convergence of
`stoppedSecondDeriv` (`hasDerivAt_of_tendstoUniformlyOn`). -/
theorem hasDerivAt_firstOrderSensitivity_coord (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    HasDerivAt (fun s : ℝ ↦ net.firstOrderSensitivity j (θ + s • Pi.single i (1 : ℝ)) x₀ f T)
      (∫ ω, net.secondOrderPathFunctional i j θ f T ω ∂net.srnLaw θ x₀) 0 := by
  have hcont_line : Continuous (fun s : ℝ ↦ θ + s • Pi.single i (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hcont_line) 0 (by simpa using hθ)
  obtain ⟨C, _, hbd⟩ := net.abs_stoppedSecondDeriv_sub_integral_le hU hdyn hreg hf T x₀
  obtain ⟨hc3, _, hpj, _⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  obtain ⟨C₁, _, hbd₁⟩ := net.abs_stoppedFirstDeriv_sub_firstOrderSensitivity_le hU hdyn
    (fun k x ↦ (hc3 k x).of_le (m := 1) (by norm_num)) hpj hf T x₀
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  have hunif : TendstoUniformlyOn
      (fun B (s : ℝ) ↦ net.stoppedSecondDeriv B i j (θ + s • Pi.single i (1 : ℝ)) x₀ f T)
      (fun s : ℝ ↦ ∫ ω, net.secondOrderPathFunctional i j (θ + s • Pi.single i (1 : ℝ)) f T ω
        ∂net.srnLaw (θ + s • Pi.single i (1 : ℝ)) x₀) atTop (Metric.ball 0 δ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have htend : Tendsto (fun B : ℝ ↦ C / Real.sqrt B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine ((htend.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (popLyapunov 1 x₀))).mono
      fun B ⟨hBlt, hBx₀⟩ s hs ↦ ?_
    rw [Real.dist_eq, abs_sub_comm,
      (net.secondOrderPathFunctional_fubini hU hdyn hreg hf (hball hs) x₀ T).2]
    exact (hbd _ (hball hs) hBx₀ T le_rfl).trans_lt hBlt
  have hderiv : ∀ᶠ B in atTop, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun r : ℝ ↦ net.stoppedFirstDeriv B j (θ + r • Pi.single i (1 : ℝ)) x₀ f T)
        (net.stoppedSecondDeriv B i j (θ + s • Pi.single i (1 : ℝ)) x₀ f T) s :=
    (eventually_ge_atTop (popLyapunov 1 x₀)).mono fun B hBx₀ s hs ↦ by
      simpa [Function.comp_def, sub_smul, add_assoc] using
        (net.hasDerivAt_stoppedFirstDeriv_coord hU hnn
          (fun k x ↦ (hc3 k x).of_le (m := 2) (by norm_num)) B i j (hball hs)
          (net.stoppedDomain_subset_stoppedDomainPlus B ((mem_stoppedDomain_iff).mpr hBx₀)) f
          T).comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  simpa using hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif hderiv
    (fun s hs ↦ tendsto_atTop_of_inv_sqrt fun B hB ↦ hbd₁ _ (hball hs) hB T le_rfl)
    (Metric.mem_ball_self hδ)

/-- **Main Theorem 3.1**: under
`SatisfiesPropensityDynkinOn`, `SatisfiesPropensityRegularityOn`, and `HasPolyGrowth`, the
second-order sensitivity exists and equals the expectation of `secondOrderPathFunctional`. -/
theorem secondOrderSensitivity_eq_integral_secondOrderPathFunctional
    (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    net.secondOrderSensitivity i j θ x₀ f T =
      ∫ ω, net.secondOrderPathFunctional i j θ f T ω ∂net.srnLaw θ x₀ := by
  rw [secondOrderSensitivity_eq_partialDeriv_first, partialDeriv_apply]
  exact (net.hasDerivAt_firstOrderSensitivity_coord hU hdyn hreg hf hθ x₀ T).deriv

/-- Continuity in `θ ∈ U` of `secondOrderSensitivity i j θ x₀ f T`. -/
theorem continuousOn_secondOrderSensitivity (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    ContinuousOn (fun η : Fin d → ℝ ↦ net.secondOrderSensitivity i j η x₀ f T) U := by
  obtain ⟨C, _, herr⟩ := net.abs_stoppedSecondDeriv_sub_integral_le hU hdyn hreg hf T x₀
  obtain ⟨hc3, _, _, _⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hunif : TendstoUniformlyOn
      (fun B (η : Fin d → ℝ) ↦ net.stoppedSecondDeriv B i j η x₀ f T)
      (fun η ↦ net.secondOrderSensitivity i j η x₀ f T) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have ht0 : Tendsto (fun B : ℝ ↦ C / Real.sqrt B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine ((ht0.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (popLyapunov 1 x₀))).mono
      fun B ⟨hBlt, hBx₀⟩ η hη ↦ ?_
    rw [Real.dist_eq, abs_sub_comm,
      net.secondOrderSensitivity_eq_integral_secondOrderPathFunctional hU hdyn hreg hf hη x₀ T,
      (net.secondOrderPathFunctional_fubini hU hdyn hreg hf hη x₀ T).2]
    exact (herr η hη hBx₀ T le_rfl).trans_lt hBlt
  exact hunif.continuousOn ((eventually_ge_atTop (popLyapunov 1 x₀)).frequently.mono fun B hB ↦
    net.continuousOn_stoppedSecondDeriv hU (fun k x ↦ (hc3 k x).of_le (m := 2) (by norm_num)) i j
      (net.stoppedDomain_subset_stoppedDomainPlus B ((mem_stoppedDomain_iff).mpr hB)) f T)

private lemma satisfiesPropensityRegularityOn_swap (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) :
    net.SatisfiesPropensityRegularityOn U j i := by
  obtain ⟨hc3, hpi, hpj, hpij⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  rw [satisfiesPropensityRegularityOn_def]; refine ⟨hc3, hpj, hpi, fun k ↦ ?_⟩
  obtain ⟨C, hC, r, hr, hbd⟩ := hpij k
  exact ⟨C, hC, r, hr, fun x ξ hξ ↦ by
    rw [partialDeriv2_comm_of_contDiffOn hU ((hc3 k x).of_le (m := 2) (by norm_num)) hξ j i]
    exact hbd x ξ hξ⟩

/-- Symmetry of second-order parameter sensitivities:
$S_\theta^{(i,j)}(x_0, f, T) = S_\theta^{(j,i)}(x_0, f, T)$. -/
theorem secondOrderSensitivity_comm (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    net.secondOrderSensitivity i j θ x₀ f T = net.secondOrderSensitivity j i θ x₀ f T := by
  rw [net.secondOrderSensitivity_eq_integral_secondOrderPathFunctional hU hdyn hreg hf hθ x₀ T,
    net.secondOrderSensitivity_eq_integral_secondOrderPathFunctional hU hdyn
      (net.satisfiesPropensityRegularityOn_swap hU hreg) hf hθ x₀ T]
  congr 1; ext ω; rw [secondOrderPathFunctional_def, secondOrderPathFunctional_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc3 := ((satisfiesPropensityRegularityOn_def net U i j).mp hreg).1
  simp_rw [show ∀ s : ℝ, partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ =
    partialDeriv2 j i (net.propensity k (jumpProcess ω s.toNNReal)) θ from fun s ↦
      partialDeriv2_comm_of_contDiffOn hU ((hc3 k _).of_le (m := 2) (by norm_num)) hθ i j]; ring

private lemma exists_hasDerivAt_eq_slope_symm {g g' : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (hg : ∀ s ∈ Set.uIcc 0 ε, HasDerivAt g (g' s) s) :
    ∃ c, |c| < |ε| ∧ (g ε - g 0) / ε = g' c := by
  rcases lt_or_gt_of_ne hε with hlt | hgt
  · have hcc : Set.Icc ε 0 = Set.uIcc 0 ε := (Set.uIcc_of_ge hlt.le).symm
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun s hs ↦ (hg s (hcc ▸ hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg s (hcc ▸ Set.Ioo_subset_Icc_self hs))
    exact ⟨c, by rw [abs_of_neg hc.2, abs_of_neg hlt]; linarith [hc.1],
      by rw [hslope]; field_simp [hlt.ne]; ring⟩
  · have hcc : Set.Icc 0 ε = Set.uIcc 0 ε := (Set.uIcc_of_le hgt.le).symm
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun s hs ↦ (hg s (hcc ▸ hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg s (hcc ▸ Set.Ioo_subset_Icc_self hs))
    exact ⟨c, by rw [abs_of_pos hc.1, abs_of_pos hgt]; exact hc.2, by rw [hslope, sub_zero]⟩

/-- Convergence of the forward second-order finite-difference approximation
(`eq:second_order_finite_difference`, `finite_difference`) as $\varepsilon \to 0$. -/
theorem tendsto_secondOrderFiniteDiff (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    Tendsto (net.secondOrderFiniteDiff i j θ x₀ f T) (𝓝[≠] 0)
      (𝓝 (net.secondOrderSensitivity i j θ x₀ f T)) := by
  have hreg_ji := net.satisfiesPropensityRegularityOn_swap hU hreg
  obtain ⟨hc3, hpi, _, _⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hreg1 k x := (hc3 k x).of_le (m := 1) (by norm_num)
  let Φ (p : ℝ × ℝ) : Fin d → ℝ := θ + p.1 • Pi.single i (1 : ℝ) + p.2 • Pi.single j (1 : ℝ)
  have hΦ_cont : Continuous Φ := (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)
  have h0U : Φ (0, 0) ∈ U := by simpa [Φ] using hθ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hΦ_cont) (0, 0) h0U
  have hmemU {s r : ℝ} (hs : |s| < δ) (hr : |r| < δ) : Φ (s, r) ∈ U := hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, dist_zero_right,
      Real.norm_eq_abs]; exact max_lt hs hr
  have huIcc_lt {ε s : ℝ} (hε : |ε| < δ) (hs : s ∈ Set.uIcc 0 ε) : |s| < δ := by
    rcases le_or_gt 0 ε with h0 | h0
    · rw [Set.uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt (by rwa [abs_of_nonneg h0] at hε)
    · rw [Set.uIcc_of_ge h0.le] at hs; rw [abs_of_nonpos hs.2]
      linarith [hs.1, show -ε < δ by rwa [abs_of_neg h0] at hε]
  have hshift {φ : (Fin d → ℝ) → ℝ} {p v : Fin d → ℝ} {d₀ s₀ : ℝ}
      (hd : HasDerivAt (fun h : ℝ ↦ φ (p + h • v)) d₀ 0) :
      HasDerivAt (fun r : ℝ ↦ φ (p + (r - s₀) • v)) d₀ s₀ :=
    (hd.comp_of_eq s₀ ((hasDerivAt_id s₀).sub_const s₀) (sub_self s₀).symm).congr_deriv
      (mul_one _)
  have hev_mvt : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∃ c d : ℝ, |c| < |ε| ∧ |d| < |ε| ∧
      net.secondOrderFiniteDiff i j θ x₀ f T ε =
        net.secondOrderSensitivity j i (Φ (c, d)) x₀ f T := by
    refine Filter.mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℝ) hδ)) self_mem_nhdsWithin) fun ε ⟨hε_ball, hε_ne⟩ ↦ ?_
    have hε_abs : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball
    let G (s : ℝ) := net.expectedOutput (Φ (s, ε)) x₀ f T - net.expectedOutput (Φ (s, 0)) x₀ f T
    let G' (s : ℝ) := net.firstOrderSensitivity i (Φ (s, ε)) x₀ f T -
      net.firstOrderSensitivity i (Φ (s, 0)) x₀ f T
    have hG_deriv : ∀ s ∈ Set.uIcc 0 ε, HasDerivAt G (G' s) s := fun s hs ↦ by
      have hsδ := huIcc_lt hε_abs hs
      have hds (r₀ : ℝ) (hr₀ : |r₀| < δ) : HasDerivAt
          (fun r : ℝ ↦ net.expectedOutput (Φ (r, r₀)) x₀ f T)
          (net.firstOrderSensitivity i (Φ (s, r₀)) x₀ f T) s := by
        have hd := net.hasDerivAt_expectedOutput_coord hU hdyn hreg1 hpi hf (hmemU hsδ hr₀) x₀ T
        rw [net.firstOrderSensitivity_eq_integral_firstOrderPathFunctional hU hdyn hreg1 hpi hf
          (hmemU hsδ hr₀) x₀ T]
        exact (hshift (φ := fun ξ ↦ net.expectedOutput ξ x₀ f T) (p := Φ (s, r₀))
          hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
            dsimp only; congr 1; dsimp [Φ]; rw [sub_smul]; abel)
      exact (hds ε hε_abs).sub (hds 0 (by simpa using hδ))
    obtain ⟨c, hc_lt, hc_slope⟩ := exists_hasDerivAt_eq_slope_symm hε_ne hG_deriv
    have hcδ : |c| < δ := hc_lt.trans hε_abs
    let H (r : ℝ) := net.firstOrderSensitivity i (Φ (c, r)) x₀ f T
    let H' (r : ℝ) := net.secondOrderSensitivity j i (Φ (c, r)) x₀ f T
    have hH_deriv : ∀ r ∈ Set.uIcc 0 ε, HasDerivAt H (H' r) r := fun r hr ↦ by
      have hd := net.hasDerivAt_firstOrderSensitivity_coord hU hdyn hreg_ji hf
        (hmemU hcδ (huIcc_lt hε_abs hr)) x₀ T
      rw [← net.secondOrderSensitivity_eq_integral_secondOrderPathFunctional hU hdyn hreg_ji hf
        (hmemU hcδ (huIcc_lt hε_abs hr)) x₀ T] at hd
      exact (hshift (φ := fun ξ ↦ net.firstOrderSensitivity i ξ x₀ f T) (p := Φ (c, r))
        hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [H]; congr 1; dsimp [Φ]; rw [sub_smul]; abel)
    obtain ⟨d', hd_lt, hd_slope⟩ := exists_hasDerivAt_eq_slope_symm hε_ne hH_deriv
    have hfd_eq : net.secondOrderFiniteDiff i j θ x₀ f T ε = ((G ε - G 0) / ε) / ε := by
      rw [secondOrderFiniteDiff_def, fdParamStencil_zero, fdParamStencil_one, fdParamStencil_two,
        fdParamStencil_three]; dsimp only [G, Φ]
      simp only [zero_smul, add_zero, smul_add, add_assoc]; field_simp [hε_ne]; ring
    exact ⟨c, d', hc_lt, hd_lt, by rw [hfd_eq, hc_slope]; exact hd_slope⟩
  have hS_cont : ContinuousAt (fun p : ℝ × ℝ ↦ net.secondOrderSensitivity j i (Φ p) x₀ f T)
      (0, 0) := ((net.continuousOn_secondOrderSensitivity hU hdyn hreg_ji hf x₀ T).continuousAt
    (hU.mem_nhds h0U)).comp hΦ_cont.continuousAt
  rw [net.secondOrderSensitivity_comm hU hdyn hreg hf hθ x₀ T, Metric.tendsto_nhds]; intro η hη
  have hball_pt : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      dist (net.secondOrderSensitivity j i (Φ p) x₀ f T)
        (net.secondOrderSensitivity j i θ x₀ f T) < η := by
    have heq0 : Φ (0, 0) = θ := by simp [Φ]
    simpa [heq0] using hS_cont.tendsto.eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp hball_pt
  filter_upwards [hev_mvt, inter_mem (mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℝ) hr)) self_mem_nhdsWithin] with ε ⟨c, d', hc, hd', hfd⟩ ⟨hε_r, _⟩
  rw [hfd]; have hε_abs : |ε| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hε_r
  exact hrball (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs,
    dist_zero_right, Real.norm_eq_abs]; exact max_lt (hc.trans hε_abs) (hd'.trans hε_abs))

private lemma partialDeriv_massAction {N d : ℕ} (k m : Fin d) (α : Fin d → (Fin N → ℕ) → ℝ)
    (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    partialDeriv m (fun ξ : Fin d → ℝ ↦ ξ k * α k x) θ = if m = k then α k x else 0 := by
  have hfun : (fun s : ℝ ↦ (θ + s • (Pi.single m (1 : ℝ) : Fin d → ℝ)) k * α k x) =
      fun s : ℝ ↦ θ k * α k x + (if m = k then α k x else 0) * s := by
    ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : m = k
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  rw [partialDeriv_apply, hfun]
  exact ((((hasDerivAt_id' (0 : ℝ)).const_mul (if m = k then α k x else 0)).const_add
    (θ k * α k x)).congr_deriv (by ring)).deriv

private lemma partialDeriv2_massAction {N d : ℕ} (k i j : Fin d)
    (α : Fin d → (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    partialDeriv2 i j (fun ξ : Fin d → ℝ ↦ ξ k * α k x) θ = 0 := by
  rw [partialDeriv2_apply, partialDeriv_apply,
    show (fun s : ℝ ↦ partialDeriv j (fun ξ : Fin d → ℝ ↦ ξ k * α k x)
      (θ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ))) =
      fun _ ↦ partialDeriv j (fun ξ : Fin d → ℝ ↦ ξ k * α k x) θ from
      funext fun _ ↦ by rw [partialDeriv_massAction, partialDeriv_massAction], deriv_const]

/-- Mass-action kinetics reduction (`main.tex:261-262`): when
$\lambda_k(x,\xi) = \xi_k \alpha_k(x)$ with $M = d$, the $\partial_{i,j}^2 \lambda_k$ term
vanishes and only $k = i, j$ survive. -/
theorem secondOrderPathFunctional_massAction {N d : ℕ} (net : ReactionNetwork N d d)
    (α : Fin d → (Fin N → ℕ) → ℝ)
    (hmass : ∀ (k : Fin d) (x : Fin N → ℕ) (ξ : Fin d → ℝ), net.propensity k x ξ = ξ k * α k x)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) :
    net.secondOrderPathFunctional i j θ f T ω =
      (∫ s in (0 : ℝ)..(T : ℝ), α i (jumpProcess ω s.toNNReal) * stateDiff (net.stoich i)
        (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal)
        (jumpProcess ω s.toNNReal)) +
      (∫ s in (0 : ℝ)..(T : ℝ), α j (jumpProcess ω s.toNNReal) * stateDiff (net.stoich j)
        (fun y ↦ net.firstOrderSensitivity i θ y f ((T : ℝ) - s).toNNReal)
        (jumpProcess ω s.toNNReal)) := by
  rw [secondOrderPathFunctional_def]
  have hp (k : Fin d) (x : Fin N → ℕ) :
      net.propensity k x = fun ξ : Fin d → ℝ ↦ ξ k * α k x := funext (hmass k x)
  have ht1 (k : Fin d) : (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ * stateDiff (net.stoich k)
        (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s).toNNReal)
        (jumpProcess ω s.toNNReal)) = 0 := by
    simp_rw [hp, partialDeriv2_massAction, zero_mul, intervalIntegral.integral_zero]
  have htz (m k : Fin d) (hmk : k ≠ m) (u : (Fin N → ℕ) → ℝ≥0 → ℝ) :
      (∫ s in (0 : ℝ)..(T : ℝ), partialDeriv m (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k) (fun y ↦ u y ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) = 0 := by
    simp_rw [hp, partialDeriv_massAction,
      ite_eq_right_iff.mpr (fun (h : m = k) ↦ absurd h.symm hmk),
      zero_mul, intervalIntegral.integral_zero]
  simp_rw [ht1, zero_add, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ htz i k hki _)
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j (fun k _ hkj ↦ htz j k hkj _)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [hp, partialDeriv_massAction, ↓reduceIte]

end ReactionNetwork

/-! ### 2. Unconditional Non-Vacuity Witness for Theorem 3.1 -/

section NonVacuity

private def bdWitnessNet : ReactionNetwork 1 2 2 where
  stoich := fun | 0 => ![1] | 1 => ![-1]
  propensity := fun | 0 => fun _ θ ↦ (1 + θ 0) * (1 + θ 1) | 1 => fun x _ ↦ 2 * (x 0 : ℝ)

private lemma bdWitness_hasPolyGrowth : HasPolyGrowth (fun x : Fin 1 → ℕ ↦ (x 0 : ℝ)) := by
  rw [hasPolyGrowth_iff]; refine ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_one, one_mul, stateNorm_apply,
    Fin.sum_univ_one]; linarith

private lemma bdWitness_partial (x : Fin 1 → ℕ) (ξ : Fin 2 → ℝ) :
    partialDeriv 0 (bdWitnessNet.propensity 0 x) ξ = 1 + ξ 1 ∧
    partialDeriv 1 (bdWitnessNet.propensity 0 x) ξ = 1 + ξ 0 ∧
    partialDeriv 0 (bdWitnessNet.propensity 1 x) ξ = 0 ∧
    partialDeriv 1 (bdWitnessNet.propensity 1 x) ξ = 0 ∧
    partialDeriv2 0 1 (bdWitnessNet.propensity 0 x) ξ = 1 ∧
    partialDeriv2 0 1 (bdWitnessNet.propensity 1 x) ξ = 0 := by
  have hd (a b : ℝ) (g : ℝ → ℝ) (hg : g = fun s ↦ a + b * s) : deriv g 0 = b := by
    rw [hg]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).congr_deriv (by ring)).deriv
  have pz1 (m : Fin 2) : partialDeriv m (bdWitnessNet.propensity 1 x) ξ = 0 := by
    rw [partialDeriv_apply]; exact deriv_const _ _
  have p20 : partialDeriv2 0 1 (bdWitnessNet.propensity 0 x) ξ = 1 := by
    rw [partialDeriv2_apply, partialDeriv_apply]; refine hd (1 + ξ 0) 1 _ (funext fun s ↦ ?_)
    rw [partialDeriv_apply]; exact (hd ((1 + (ξ 0 + s)) * (1 + ξ 1)) (1 + (ξ 0 + s)) _
      (funext fun r ↦ by simp [bdWitnessNet]; ring)).trans (by ring)
  refine ⟨?_, ?_, pz1 0, pz1 1, p20,
    by simp only [partialDeriv2_apply, partialDeriv_apply, bdWitnessNet]; simp⟩
  · rw [partialDeriv_apply]
    exact hd ((1 + ξ 0) * (1 + ξ 1)) (1 + ξ 1) _ (funext fun s ↦ by simp [bdWitnessNet]; ring)
  · rw [partialDeriv_apply]
    exact hd ((1 + ξ 0) * (1 + ξ 1)) (1 + ξ 0) _ (funext fun s ↦ by simp [bdWitnessNet]; ring)

private lemma bdWitness_expectedOutput_eq {ξ : Fin 2 → ℝ}
    (hξ : ξ ∈ paramBox (0 : Fin 2 → ℝ) (1 / 2))
    (hdyn : bdWitnessNet.SatisfiesPropensityDynkinOn (paramBox (0 : Fin 2 → ℝ) (1 / 2)))
    (t : ℝ≥0) :
    let f : (Fin 1 → ℕ) → ℝ := fun x ↦ (x 0 : ℝ)
    bdWitnessNet.expectedOutput ξ 0 f t =
      ((1 + ξ 0) * (1 + ξ 1) / 2) * (1 - Real.exp (-2 * (t : ℝ))) := by
  intro f; have hf_poly : HasPolyGrowth f := bdWitness_hasPolyGrowth
  have hgen (x : Fin 1 → ℕ) :
      bdWitnessNet.srnGenerator ξ f x = (1 + ξ 0) * (1 + ξ 1) - 2 * (x 0 : ℝ) := by
    rw [ReactionNetwork.srnGenerator_apply, Fin.sum_univ_two]
    simp only [bdWitnessNet, stateDiff_apply, f]
    have h0 := displaceState_apply_of_admissible
      ((isAdmissibleStep_iff (![1] : Fin 1 → ℤ) x).mpr fun c ↦ by
        rw [Subsingleton.elim c 0]; change 0 ≤ (x 0 : ℤ) + 1; omega) 0
    simp only [Matrix.cons_val_zero] at h0
    have d0 : (displaceState (![1] : Fin 1 → ℤ) x 0 : ℝ) = (x 0 : ℝ) + 1 := by
      exact_mod_cast show _ = x 0 + 1 by omega
    have d1 : 2 * (x 0 : ℝ) * ((displaceState (![-1] : Fin 1 → ℤ) x 0 : ℝ) - (x 0 : ℝ)) =
        -(2 * (x 0 : ℝ)) := by
      by_cases hx : x 0 = 0
      · simp [hx]
      · have h1 := displaceState_apply_of_admissible
          ((isAdmissibleStep_iff (![-1] : Fin 1 → ℤ) x).mpr fun c ↦ by
            rw [Subsingleton.elim c 0]; change 0 ≤ (x 0 : ℤ) + (-1); omega) 0
        simp only [Matrix.cons_val_zero] at h1
        rw [show (displaceState (![-1] : Fin 1 → ℤ) x 0 : ℝ) = (x 0 : ℝ) - 1 by
          rw [show displaceState (![-1] : Fin 1 → ℤ) x 0 = x 0 - 1 by omega,
            Nat.cast_sub (Nat.pos_of_ne_zero hx), Nat.cast_one] ]; ring
    rw [d0, d1]; ring
  have hAf_poly : HasPolyGrowth (bdWitnessNet.srnGenerator ξ f) := by
    rw [hasPolyGrowth_iff]
    refine ⟨|(1 + ξ 0) * (1 + ξ 1)| + 2, by positivity, 1, zero_le_one, fun x ↦ ?_⟩
    rw [hgen, Real.rpow_one, stateNorm_apply, Fin.sum_univ_one]
    have htri := abs_sub ((1 + ξ 0) * (1 + ξ 1)) (2 * (x 0 : ℝ))
    have habs : |2 * (x 0 : ℝ)| = 2 * (x 0 : ℝ) := abs_of_nonneg (by positivity)
    rw [habs] at htri
    nlinarith [abs_nonneg ((1 + ξ 0) * (1 + ξ 1)), Nat.cast_nonneg (α := ℝ) (x 0)]
  let m (s : ℝ) := bdWitnessNet.expectedOutput ξ 0 f s.toNNReal
  have hm0 : m 0 = 0 := by
    have hd := bdWitnessNet.srn_dynkin_formula hdyn hξ hf_poly hAf_poly 0 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same] at hd
    dsimp [m]; rw [Real.toNNReal_zero]; simpa [f] using hd
  have hm_cont : Continuous m := (bdWitnessNet.continuousOn_expectedOutput hdyn
    (fun k x ↦ by fin_cases k <;> dsimp [bdWitnessNet] <;> fun_prop) hf_poly 0).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hξ, trivial⟩
  have hm_eq : ∀ s : ℝ, 0 ≤ s → m s = m 0 +
      ∫ u in (0 : ℝ)..s, ((1 + ξ 0) * (1 + ξ 1) - 2 * m u) := fun s hs ↦ by
    have hd := bdWitnessNet.srn_dynkin_formula hdyn hξ hf_poly hAf_poly 0 s.toNNReal
    rw [Real.coe_toNNReal s hs, show f 0 = 0 by simp [f], sub_zero] at hd
    simp_rw [show ∀ u : ℝ, bdWitnessNet.expectedOutput ξ 0 (bdWitnessNet.srnGenerator ξ f)
        u.toNNReal = (1 + ξ 0) * (1 + ξ 1) - 2 * m u from fun u ↦ by
      dsimp only [m]; simp only [ReactionNetwork.expectedOutput_def, hgen]
      rw [integral_sub (integrable_const _) ((bdWitnessNet.integrable_jumpProcess_of_polyGrowth
        hdyn hξ hf_poly u.toNNReal 0).const_mul 2), integral_const, probReal_univ, smul_eq_mul,
        one_mul, integral_const_mul] ] at hd
    rw [hm0, zero_add]; exact hd
  have hm_deriv (s : ℝ) (hs : 0 < s) : HasDerivAt m ((1 + ξ 0) * (1 + ξ 1) - 2 * m s) s := by
    have hgc : Continuous (fun u : ℝ ↦ (1 + ξ 0) * (1 + ξ 1) - 2 * m u) :=
      continuous_const.sub (continuous_const.mul hm_cont)
    exact (((hasDerivAt_const s (m 0)).fun_add (intervalIntegral.integral_hasDerivAt_right
      (hgc.intervalIntegrable 0 s) (hgc.stronglyMeasurableAtFilter volume (𝓝 s))
      hgc.continuousAt)).congr_deriv (zero_add _)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hs) fun u hu ↦ hm_eq u hu.le)
  have hexp_d (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * s)) s :=
    (((hasDerivAt_id' s).const_mul 2).exp).congr_deriv (by ring)
  have hg₀_int : IntervalIntegrable (fun s ↦ Real.exp (2 * s) * ((1 + ξ 0) * (1 + ξ 1)))
      volume 0 (t : ℝ) := (by fun_prop : Continuous _).intervalIntegrable 0 (t : ℝ)
  have heq_int := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    (by fun_prop : Continuous fun s ↦ Real.exp (2 * s) * m s).continuousOn
    (fun s hs ↦ ((hexp_d s).fun_mul (hm_deriv s hs.1)).congr_deriv (by ring)) hg₀_int).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
      (by fun_prop : Continuous fun s ↦ Real.exp (2 * s) / 2 *
        ((1 + ξ 0) * (1 + ξ 1))).continuousOn
      (fun s _ ↦ (((hexp_d s).div_const 2).mul_const _).congr_deriv (by ring)) hg₀_int)
  rw [show m (t : ℝ) = bdWitnessNet.expectedOutput ξ 0 f t by simp [m], hm0] at heq_int
  simp only [mul_zero, Real.exp_zero, sub_zero] at heq_int
  have heq_mt : Real.exp (2 * (t : ℝ)) * bdWitnessNet.expectedOutput ξ 0 f t =
      (Real.exp (2 * (t : ℝ)) - 1) * ((1 + ξ 0) * (1 + ξ 1)) / 2 := by linarith
  have hexp_mul : Real.exp (-2 * (t : ℝ)) * Real.exp (2 * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show -2 * (t : ℝ) + 2 * (t : ℝ) = 0 by ring, Real.exp_zero]
  calc bdWitnessNet.expectedOutput ξ 0 f t
      = Real.exp (-2 * (t : ℝ)) * (Real.exp (2 * (t : ℝ)) *
          bdWitnessNet.expectedOutput ξ 0 f t) := by rw [← mul_assoc, hexp_mul, one_mul]
    _ = ((1 + ξ 0) * (1 + ξ 1) / 2) * (1 - Real.exp (-2 * (t : ℝ))) := by
        rw [heq_mt]; linear_combination ((1 + ξ 0) * (1 + ξ 1) / 2) * hexp_mul

/-- Unconditional non-vacuity witness inhabiting all hypotheses and conclusions of Main
Theorem 3.1 (`secondOrderSensitivity_eq_integral_secondOrderPathFunctional`),
`tendsto_secondOrderFiniteDiff`, and non-vanishing $\partial_{0,1}^2 \lambda_0$ and
$S_\theta^{(0,1)}(x_0, f, T)$. -/
theorem main_theorem_nonvacuity :
    ∃ (net : ReactionNetwork 1 2 2) (U : Set (Fin 2 → ℝ)) (f : (Fin 1 → ℕ) → ℝ)
      (θ : Fin 2 → ℝ) (x₀ : Fin 1 → ℕ) (T : ℝ≥0),
      IsOpen U ∧ θ ∈ U ∧ net.SatisfiesPropensityDynkinOn U ∧
        net.SatisfiesPropensityRegularityOn U 0 1 ∧ HasPolyGrowth f ∧
        Integrable (net.secondOrderPathFunctional 0 1 θ f T) (net.srnLaw θ x₀) ∧
        net.secondOrderSensitivity 0 1 θ x₀ f T =
          ∫ ω, net.secondOrderPathFunctional 0 1 θ f T ω ∂net.srnLaw θ x₀ ∧
        Tendsto (net.secondOrderFiniteDiff 0 1 θ x₀ f T) (𝓝[≠] 0)
          (𝓝 (net.secondOrderSensitivity 0 1 θ x₀ f T)) ∧
        partialDeriv2 0 1 (net.propensity 0 x₀) θ ≠ 0 ∧
        net.secondOrderSensitivity 0 1 θ x₀ f T ≠ 0 := by
  let U : Set (Fin 2 → ℝ) := paramBox (0 : Fin 2 → ℝ) (1 / 2)
  let f : (Fin 1 → ℕ) → ℝ := fun x ↦ (x 0 : ℝ)
  have hU : IsOpen U := isOpen_paramBox _ _
  have h0U : (0 : Fin 2 → ℝ) ∈ U := self_mem_paramBox 0 (by norm_num)
  have hbox {ξ : Fin 2 → ℝ} (hξ : ξ ∈ U) (m : Fin 2) : |ξ m| < 1 / 2 := by
    simpa only [Pi.zero_apply, sub_zero] using mem_paramBox_iff.mp hξ m
  have hdyn : bdWitnessNet.SatisfiesPropensityDynkinOn U := by
    rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
    refine ⟨fun k x ξ hξ ↦ ?_, fun k x ξ hξ hpos ↦ ?_, 9 / 4, by norm_num, fun x ξ hξ ↦ ?_⟩
    · have h0 := abs_lt.mp (hbox hξ 0); have h1 := abs_lt.mp (hbox hξ 1)
      fin_cases k <;> simp only [bdWitnessNet] <;> [nlinarith; positivity]
    · rw [isAdmissibleStep_iff]; intro c; rw [Subsingleton.elim c 0]; fin_cases k
      · change 0 ≤ (x 0 : ℤ) + 1; omega
      · dsimp only [bdWitnessNet] at hpos
        have : 0 < x 0 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos
        change 0 ≤ (x 0 : ℤ) + (-1); omega
    · have hp : positiveDriftSet bdWitnessNet.stoich = {0} := by
        ext k; rw [mem_positiveDriftSet_iff]; fin_cases k <;> simp [bdWitnessNet]
      have h0 := abs_lt.mp (hbox hξ 0); have h1 := abs_lt.mp (hbox hξ 1)
      rw [hp, Finset.sum_singleton]; simp only [bdWitnessNet]
      nlinarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]
  have hreg : bdWitnessNet.SatisfiesPropensityRegularityOn U 0 1 := by
    rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
    have hbd01 (m k : Fin 2) (x : Fin 1 → ℕ) {ξ : Fin 2 → ℝ} {c : ℝ} (hc : |c| < 1 / 2)
        (hb0 : partialDeriv m (bdWitnessNet.propensity 0 x) ξ = 1 + c)
        (hb1 : partialDeriv m (bdWitnessNet.propensity 1 x) ξ = 0) :
        |partialDeriv m (bdWitnessNet.propensity k x) ξ| ≤
          2 * (1 + (stateNorm x : ℝ) ^ (0 : ℝ)) := by
      rw [Real.rpow_zero]; fin_cases k
      · change |partialDeriv m (bdWitnessNet.propensity 0 x) ξ| ≤ _
        rw [hb0]; have := abs_lt.mp hc; norm_num; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |partialDeriv m (bdWitnessNet.propensity 1 x) ξ| ≤ _; rw [hb1, abs_zero]; norm_num
    refine ⟨fun k x ↦ by fin_cases k <;> dsimp [bdWitnessNet] <;> fun_prop,
      fun k ↦ ⟨2, by norm_num, 0, le_rfl, fun x ξ hξ ↦ hbd01 0 k x (hbox hξ 1)
        (bdWitness_partial x ξ).1 (bdWitness_partial x ξ).2.2.1⟩,
      fun k ↦ ⟨2, by norm_num, 0, le_rfl, fun x ξ hξ ↦ hbd01 1 k x (hbox hξ 0)
        (bdWitness_partial x ξ).2.1 (bdWitness_partial x ξ).2.2.2.1⟩,
      fun k ↦ ⟨1, zero_le_one, 0, le_rfl, fun x ξ _ ↦ ?_⟩⟩
    have hbp := bdWitness_partial x ξ; rw [Real.rpow_zero]; fin_cases k
    · change |partialDeriv2 0 1 (bdWitnessNet.propensity 0 x) ξ| ≤ _; rw [hbp.2.2.2.2.1]; norm_num
    · change |partialDeriv2 0 1 (bdWitnessNet.propensity 1 x) ξ| ≤ _; rw [hbp.2.2.2.2.2]; norm_num
  have hf : HasPolyGrowth f := bdWitness_hasPolyGrowth
  have hp1_eq {ξ : Fin 2 → ℝ} (hξ : ξ ∈ U) : bdWitnessNet.firstOrderSensitivity 1 ξ 0 f 1 =
      ((1 + ξ 0) / 2) * (1 - Real.exp (-2)) := by
    have hev :
        (fun s : ℝ ↦ bdWitnessNet.expectedOutput (ξ + s • Pi.single 1 (1 : ℝ)) 0 f 1) =ᶠ[𝓝 0]
        fun s : ℝ ↦ ((1 + ξ 0) * (1 + (ξ 1 + s)) / 2) * (1 - Real.exp (-2)) := by
      filter_upwards [eventually_add_smul_single_mem hU hξ 1] with s hs
      rw [bdWitness_expectedOutput_eq hs hdyn 1]; simp
    have hd : HasDerivAt (fun s : ℝ ↦ ((1 + ξ 0) * (1 + (ξ 1 + s)) / 2) * (1 - Real.exp (-2)))
        (((1 + ξ 0) / 2) * (1 - Real.exp (-2))) 0 :=
      ((((((hasDerivAt_id' (0 : ℝ)).const_add (ξ 1)).const_add 1).const_mul
        (1 + ξ 0)).div_const 2).mul_const _).congr_deriv (by ring)
    rw [ReactionNetwork.firstOrderSensitivity_def, partialDeriv_apply, hev.deriv_eq]
    exact hd.deriv
  have hs01 : bdWitnessNet.secondOrderSensitivity 0 1 0 0 f 1 ≠ 0 := by
    have hev : (fun s : ℝ ↦ bdWitnessNet.firstOrderSensitivity 1
          (0 + s • Pi.single 0 (1 : ℝ)) 0 f 1) =ᶠ[𝓝 0]
        fun s : ℝ ↦ ((1 + s) / 2) * (1 - Real.exp (-2)) := by
      filter_upwards [eventually_add_smul_single_mem hU h0U 0] with s hs
      rw [hp1_eq hs]; simp
    have hd : HasDerivAt (fun s : ℝ ↦ ((1 + s) / 2) * (1 - Real.exp (-2)))
        ((1 - Real.exp (-2)) / 2) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add 1).div_const 2).mul_const _).congr_deriv (by ring)
    rw [ReactionNetwork.secondOrderSensitivity_eq_partialDeriv_first, partialDeriv_apply,
      hev.deriv_eq, hd.deriv]
    linarith [Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]
  refine ⟨bdWitnessNet, U, f, 0, 0, 1, hU, h0U, hdyn, hreg, hf,
    bdWitnessNet.integrable_secondOrderPathFunctional hU hdyn hreg hf h0U 0 1,
    bdWitnessNet.secondOrderSensitivity_eq_integral_secondOrderPathFunctional hU hdyn hreg hf
      h0U 0 1, bdWitnessNet.tendsto_secondOrderFiniteDiff hU hdyn hreg hf h0U 0 1, ?_, hs01⟩
  rw [(bdWitness_partial 0 0).2.2.2.2.1]; exact one_ne_zero

end NonVacuity

end Papers.arxiv_2410_11471

end
