module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v4),
   https://arxiv.org/abs/2402.03100v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03100.Defs
public import Papers.arxiv_2402_03100.BranchingProjection
public import Papers.arxiv_2402_03100.SpectralAnalysis
public import PaperLib.Statistics.LinearModel.SimpleOLS

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Measure.PowerBias
import TauCeti.Probability.Distributions.Poisson.Basic
import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor

/-!
# Analytical Bridges and Multi-Type Branching Expectations

This module formalizes the remaining analytical bridges and the multi-type branching expectation
identity (`\eqref{Muk}`) for `arXiv:2402.03100v4` under standard Lean axioms:

1. **Analytical bridges**: exact asymptotic-kernel decomposition and limit of `kernelEdgeProb`
   (§3.2.2), linear burden relations `I_P = p_\vee Q_P` and `I_U = L_\vee \int \pi_U d\beta`
   (§5.4), and Heyde--Seneta log-linear OLS slope recovery of `log R_0` (§5.6).
2. **Multi-type branching expectation (`\eqref{Muk}`) and `V^\infty` reproduction limit**:
   generation-wise extinction probability on `TypedPop`, the expectation identity connecting
   `typedGenLaw` directly to iterates of `transferOpENNReal` and `transferOp`, and
   `E_x[X_k]^{1/k} \to \lambda_0(W)`.

## Main declarations

* `Papers.arxiv_2402_03100.kernelEdgeProb_eq_one_sub_exp_asymptoticKernel_div`,
  `Papers.arxiv_2402_03100.tendsto_natCast_mul_kernelEdgeProb`,
  `Papers.arxiv_2402_03100.expectedInfectedP_eq_mul_expectedIsolated`,
  `Papers.arxiv_2402_03100.expectedInfectedU_eq_mul_integral`,
  `Papers.arxiv_2402_03100.olsSlope_log_exponential_trajectory`,
  `Papers.arxiv_2402_03100.olsSlope_log_exponential_growth`
* `Papers.arxiv_2402_03100.typedPopSumENNReal`, `Papers.arxiv_2402_03100.typedPopCount`,
  `Papers.arxiv_2402_03100.typedGenLaw_singleCity_extinction_prob_on`,
  `Papers.arxiv_2402_03100.typedGenLaw_singleCity_extinction_prob_of_pos`,
  `Papers.arxiv_2402_03100.tendsto_typedGenLaw_singleCity_survival_prob_of_pos`,
  `Papers.arxiv_2402_03100.lintegral_typedPopSumENNReal_typedBranchingStep`,
  `Papers.arxiv_2402_03100.lintegral_typedPopSumENNReal_typedGenLaw`,
  `Papers.arxiv_2402_03100.integral_typedPopCount_typedGenLaw_eq_iterate_transferOp`,
  `Papers.arxiv_2402_03100.tendsto_expectedPopCount_root_eq_dominantEigenvalue`

## Source correspondence

* `arXiv:2402.03100v4`, `JTB_ELS_Main_content.tex`:
  `\label{sec_inf_cities}`, `\label{sec_val_R0}`.
* `arXiv:2402.03100v4`, `JTB_Supplementary_material.tex`:
  `\label{sec_r0_spec}`, `\label{Muk}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_03100

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

private lemma ae_pos_of_Iic_zero' {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) : ∀ᵐ y ∂β, 0 < y := by
  rw [ae_iff]; convert hβ using 2; ext y; exact not_lt

/-! ### Section 1: Analytical bridges (§3.2.2, §5.4, §5.6) -/

/-- Exact representation of `kernelEdgeProb` in terms of `asymptoticKernel / N`. -/
theorem kernelEdgeProb_eq_one_sub_exp_asymptoticKernel_div (kB : ℝ) (N : ℕ)
    (L : ℝ → ℝ) (a b : ℝ) {ι : Type*} (x : ι → ℝ) (i j : ι) :
    kernelEdgeProb kB N L a b x i j =
      1 - Real.exp (-(asymptoticKernel kB L a b (x i) (x j) / (N : ℝ))) := by
  simp only [kernelEdgeProb_apply, outsideKernel_apply, insideKernel_apply,
    asymptoticKernel_apply]
  congr 2
  ring

/-- Large-graph asymptotic equivalence `N * p^\kappa_{ij} \to \kappa(x_i, x_j)` as `N \to \infty`.
-/
theorem tendsto_natCast_mul_kernelEdgeProb (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) {ι : Type*}
    (x : ι → ℝ) (i j : ι) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * kernelEdgeProb kB N L a b x i j)
      atTop (𝓝 (asymptoticKernel kB L a b (x i) (x j))) := by
  let c : ℝ := asymptoticKernel kB L a b (x i) (x j)
  have hderiv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-c * t)) c 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c) 0 := by
      simpa using hmul.exp
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hexp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (1 - Real.exp (-c * t))) (𝓝[>] 0) (𝓝 c) := by
    simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact inv_pos.mpr (Nat.cast_pos.mpr hN)
  refine (hslope.comp htend).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [Function.comp_apply, inv_inv, kernelEdgeProb_eq_one_sub_exp_asymptoticKernel_div]
  change (N : ℝ) * (1 - Real.exp (-c * (N : ℝ)⁻¹)) = (N : ℝ) * (1 - Real.exp (-(c / (N : ℝ))))
  rw [div_eq_mul_inv, neg_mul]

/-- Linear relation `I_P = p_\vee Q_P` between infected and isolated individuals under `(P)`. -/
theorem expectedInfectedP_eq_mul_expectedIsolated (pVee : ℝ) (πP : ℝ → ℝ) (β : Measure ℝ) :
    expectedInfectedP pVee πP β = pVee * expectedIsolated πP β := by
  rw [expectedInfectedP_def, expectedIsolated_def, ← integral_const_mul]
  congr 1; ext x; ring

/-- Linear relation `I_U = L_\vee \int \pi_U(x) \beta(dx)` under `(U)`. -/
theorem expectedInfectedU_eq_mul_integral (lVee : ℝ) (πU : ℝ → ℝ) (β : Measure ℝ) :
    expectedInfectedU lVee πU β = lVee * ∫ x, πU x ∂β := by
  rw [expectedInfectedU_def, integral_const_mul]

/-- Log-scale OLS slope along an exact exponential trajectory `W * R_0^{t_0 + t_i}` recovers
`log R_0` whenever `0 < W`, `0 < R_0`, and `0 < sampleVariance t`. -/
theorem olsSlope_log_exponential_trajectory {ι : Type*} [Fintype ι] {t : ι → ℝ} {W R₀ t₀ : ℝ}
    (hW : 0 < W) (hR₀ : 0 < R₀) (hvar : 0 < ProbabilityTheory.sampleVariance t) :
    ProbabilityTheory.olsSlope t (fun i ↦ Real.log (W * R₀ ^ (t₀ + t i))) = Real.log R₀ := by
  have hlog : (fun i ↦ Real.log (W * R₀ ^ (t₀ + t i))) =
      fun i ↦ Real.log R₀ * t i + (Real.log W + t₀ * Real.log R₀) := by
    ext i
    rw [Real.log_mul hW.ne' (Real.rpow_pos_of_pos hR₀ _).ne', Real.log_rpow hR₀]
    ring
  rw [hlog, ProbabilityTheory.olsSlope_def, ProbabilityTheory.sampleCovariance_add_const_right,
    ProbabilityTheory.sampleCovariance_const_mul_right, ProbabilityTheory.sampleCovariance_self,
    mul_div_cancel_right₀ (Real.log R₀) hvar.ne']

/-- Heyde--Seneta log-scale regression slope on generations `g = 0, ..., G` (`1 ≤ G`) for
`Z(T + g) = W * R_0^{T + g}` recovers `log R_0`. -/
theorem olsSlope_log_exponential_growth {G : ℕ} (hG : 1 ≤ G) {W R₀ T : ℝ}
    (hW : 0 < W) (hR₀ : 0 < R₀) :
    ProbabilityTheory.olsSlope (fun g : Fin (G + 1) ↦ (g : ℝ))
      (fun g : Fin (G + 1) ↦ Real.log (W * R₀ ^ (T + (g : ℝ)))) = Real.log R₀ := by
  let t : Fin (G + 1) → ℝ := fun g ↦ (g : ℝ)
  have htss : 0 < Statistics.totalSumSquares t := by
    refine Statistics.totalSumSquares_pos_of_ne (s := ⟨0, Nat.zero_lt_succ G⟩)
      (t := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_ne_zero (Nat.one_le_iff_ne_zero.mp hG))⟩) ?_
    simp [t]
  have hvar : 0 < ProbabilityTheory.sampleVariance t :=
    (ProbabilityTheory.olsTSS_pos_iff_sampleVariance_pos t).mp
      (by rwa [ProbabilityTheory.olsTSS_eq_totalSumSquares])
  exact olsSlope_log_exponential_trajectory hW hR₀ hvar

/-! ### Section 2: Branching expectation (`\eqref{Muk}`) and `V^\infty` / `\Lambda^\infty` -/

/-- Weighted population functional `\langle M, f \rangle` on `TypedPop` for `ℝ≥0∞`-valued
observables `f : ℝ → ℝ≥0∞`. -/
def typedPopSumENNReal (f : ℝ → ℝ≥0∞) (pop : TypedPop) : ℝ≥0∞ :=
  (∑ i : Fin pop.1.1, f (pop.2.1 i)) + (∑ j : Fin pop.1.2, f (pop.2.2 j))

lemma typedPopSumENNReal_def (f : ℝ → ℝ≥0∞) (pop : TypedPop) :
    typedPopSumENNReal f pop =
      (∑ i : Fin pop.1.1, f (pop.2.1 i)) + (∑ j : Fin pop.1.2, f (pop.2.2 j)) := by rfl

@[simp]
lemma typedPopSumENNReal_singleCityPop (f : ℝ → ℝ≥0∞) (x : ℝ) :
    typedPopSumENNReal f (singleCityPop x) = f x := by
  simp [typedPopSumENNReal_def, singleCityPop_def]

lemma measurable_typedPopSumENNReal {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (typedPopSumENNReal f) := by
  refine measurable_of_typedPop fun p ↦ ?_
  have h1 : Measurable (fun xs : (Fin p.1 → ℝ) × (Fin p.2 → ℝ) ↦
      ∑ i : Fin p.1, f (xs.1 i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      hf.comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun xs : (Fin p.1 → ℝ) × (Fin p.2 → ℝ) ↦
      ∑ j : Fin p.2, f (xs.2 j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      hf.comp ((measurable_pi_apply j).comp measurable_snd)
  exact h1.add h2

/-- Total number of infected cities `n_O + n_I` in a `TypedPop` configuration. -/
def typedPopCount (pop : TypedPop) : ℝ :=
  ((pop.1.1 + pop.1.2 : ℕ) : ℝ)

lemma typedPopCount_def (pop : TypedPop) :
    typedPopCount pop = ((pop.1.1 + pop.1.2 : ℕ) : ℝ) := by rfl

@[simp]
lemma ofReal_typedPopCount (pop : TypedPop) :
    ENNReal.ofReal (typedPopCount pop) = typedPopSumENNReal (fun _ ↦ 1) pop := by
  rw [typedPopCount_def, typedPopSumENNReal_def, ENNReal.ofReal_natCast]
  simp [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma measurable_typedPopCount : Measurable typedPopCount :=
  measurable_of_typedPop fun _ ↦ by simp only [typedPopCount_def]; exact measurable_const

/-- Exact `g`-th generation extinction probability of `typedGenLaw` started from a single city
of size `x ∈ S`. -/
theorem typedGenLaw_singleCity_extinction_prob_on {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)] {S : Set ℝ}
    (hK : ∀ m, Measurable (K m)) (hνS : ∀ m, ∀ᵐ y ∂ν m, y ∈ S)
    (hKS : ∀ m, ∀ y ∈ S, 0 ≤ K m y) {x : ℝ} (hx : x ∈ S) : ∀ g : ℕ,
    (typedGenLaw K ν (Measure.dirac (singleCityPop x)) g).real (popCounts ⁻¹' {(0, 0)}) =
      1 - survivalIter K ν g x
  | 0 => by
    have hm : MeasurableSet (popCounts ⁻¹' ({(0, 0)} : Set (ℕ × ℕ))) :=
      (measurableSet_singleton (0, 0)).preimage measurable_popCounts
    rw [typedGenLaw_zero, survivalIter_zero, sub_self, measureReal_def,
      Measure.dirac_apply' (singleCityPop x) hm]
    simp [popCounts_singleCityPop]
  | k + 1 => by
    have hmap := singleCity_genSucc_projection hK ν x k
    have hmeas : MeasurableSet ({(0, 0)} : Set (ℕ × ℕ)) := measurableSet_singleton (0, 0)
    have hlhs : (typedGenLaw K ν (Measure.dirac (singleCityPop x)) (k + 1)).real
        (popCounts ⁻¹' {(0, 0)}) =
        ((typedGenLaw K ν (Measure.dirac (singleCityPop x)) (k + 1)).map popCounts).real
          {(0, 0)} := by
      simp only [measureReal_def, Measure.map_apply measurable_popCounts hmeas]
    rw [hlhs, hmap, ← one_sub_survivalIter_succ_eq_extinction_prob_on hK hνS hKS k hx]

/-- Exact `g`-th generation extinction probability of `typedGenLaw` started from a single city
of size `x > 0` on `(0, ∞)`. -/
theorem typedGenLaw_singleCity_extinction_prob_of_pos {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    (hK : ∀ m, Measurable (K m)) (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hK_nonneg : ∀ m, ∀ y > 0, 0 ≤ K m y) {x : ℝ} (hx : 0 < x) (g : ℕ) :
    (typedGenLaw K ν (Measure.dirac (singleCityPop x)) g).real (popCounts ⁻¹' {(0, 0)}) =
      1 - survivalIter K ν g x :=
  typedGenLaw_singleCity_extinction_prob_on (S := Set.Ioi 0) hK
    (fun m ↦ ae_pos_of_Iic_zero' (hν0 m))
    (fun m y hy ↦ hK_nonneg m y (Set.mem_Ioi.mp hy)) (Set.mem_Ioi.mpr hx) g

/-- Convergence of the `g`-generation single-city survival probability of `typedGenLaw` to
`asympSurvivalProb K ν x` for `x > 0`. -/
theorem tendsto_typedGenLaw_singleCity_survival_prob_of_pos {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    (hK : ∀ m, Measurable (K m)) (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hK_nonneg : ∀ m, ∀ y > 0, 0 ≤ K m y) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun g : ℕ ↦ 1 - (typedGenLaw K ν (Measure.dirac (singleCityPop x)) g).real
        (popCounts ⁻¹' {(0, 0)}))
      atTop (𝓝 (asympSurvivalProb K ν x)) := by
  have heq : (fun g : ℕ ↦ 1 - (typedGenLaw K ν (Measure.dirac (singleCityPop x)) g).real
      (popCounts ⁻¹' {(0, 0)})) = fun g : ℕ ↦ survivalIter K ν g x := by
    ext g
    rw [typedGenLaw_singleCity_extinction_prob_of_pos hK hν0 hK_nonneg hx g]
    ring
  rw [heq]
  exact tendsto_survivalIter_of_pos hK hν0 hK_nonneg hx

private lemma lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) := by
  have hi : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using integrable_natCast_rpow_poissonMeasure r zero_le_one
  have h1 : ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) =
      ∫⁻ n : ℕ, ENNReal.ofReal (n : ℝ) ∂poissonMeasure r :=
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun n ↦ Nat.cast_nonneg n)
  simp_rw [ENNReal.ofReal_natCast] at h1
  rw [integral_natCast_poissonMeasure, ENNReal.ofReal_coe_nnreal] at h1
  exact h1.symm

/-- One-generation conditional expectation of `typedPopSumENNReal f` under `typedBranchingStep`
coincides with `typedPopSumENNReal (transferOpENNReal K ν f)`. -/
theorem lintegral_typedPopSumENNReal_typedBranchingStep {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (pop : TypedPop) :
    ∫⁻ pop', typedPopSumENNReal f pop' ∂typedBranchingStep K ν pop =
      typedPopSumENNReal (transferOpENNReal K ν f) pop := by
  rw [typedBranchingStep_def, Measure.lintegral_bind
    (measurable_resampleTypedPopLaw ν).aemeasurable (measurable_typedPopSumENNReal hf).aemeasurable]
  have hres (q : ℕ × ℕ) :
      ∫⁻ pop', typedPopSumENNReal f pop' ∂resampleTypedPopLaw ν q =
        (q.1 : ℝ≥0∞) * (∫⁻ y, f y ∂ν .outside) + (q.2 : ℝ≥0∞) * (∫⁻ y, f y ∂ν .inside) := by
    rw [resampleTypedPopLaw_def, lintegral_map (measurable_typedPopSumENNReal hf)
      (measurable_sigmaMk_typedPop q), resampleSizesLaw_def]
    have hsum_meas : ∀ (n : ℕ), Measurable fun u : Fin n → ℝ ↦ ∑ i, f (u i) := fun n ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ hf.comp (measurable_pi_apply i)
    have hadd : ∫⁻ xs : (Fin q.1 → ℝ) × (Fin q.2 → ℝ),
        ((∑ i : Fin q.1, f (xs.1 i)) + (∑ j : Fin q.2, f (xs.2 j)))
        ∂((Measure.pi fun _ : Fin q.1 ↦ ν .outside).prod
          (Measure.pi fun _ : Fin q.2 ↦ ν .inside)) =
        (∫⁻ u : Fin q.1 → ℝ, ∑ i, f (u i) ∂Measure.pi fun _ ↦ ν .outside) +
        (∫⁻ v : Fin q.2 → ℝ, ∑ j, f (v j) ∂Measure.pi fun _ ↦ ν .inside) := by
      rw [lintegral_add_left
        (show Measurable fun xs : (Fin q.1 → ℝ) × (Fin q.2 → ℝ) ↦ ∑ i : Fin q.1, f (xs.1 i) from
          (hsum_meas q.1).comp measurable_fst)
        (fun xs : (Fin q.1 → ℝ) × (Fin q.2 → ℝ) ↦ ∑ j : Fin q.2, f (xs.2 j))]
      congr 1
      · rw [lintegral_prod (fun xs : (Fin q.1 → ℝ) × (Fin q.2 → ℝ) ↦ ∑ i : Fin q.1, f (xs.1 i))
          ((hsum_meas q.1).comp measurable_fst).aemeasurable]
        simp_rw [lintegral_const, measure_univ, mul_one]
      · rw [lintegral_prod_symm
          (fun xs : (Fin q.1 → ℝ) × (Fin q.2 → ℝ) ↦ ∑ j : Fin q.2, f (xs.2 j))
          ((hsum_meas q.2).comp measurable_snd).aemeasurable]
        simp_rw [lintegral_const, measure_univ, mul_one]
    have hpi (n : ℕ) (m : InfectionMode) :
        ∫⁻ u : Fin n → ℝ, ∑ i : Fin n, f (u i) ∂(Measure.pi fun _ : Fin n ↦ ν m) =
          (n : ℝ≥0∞) * ∫⁻ y, f y ∂ν m := by
      rw [lintegral_finsetSum Finset.univ (f := fun (i : Fin n) (u : Fin n → ℝ) ↦ f (u i))
        fun i _ ↦ hf.comp (measurable_pi_apply i)]
      have hev (i : Fin n) : ∫⁻ u : Fin n → ℝ, f (u i) ∂(Measure.pi fun _ : Fin n ↦ ν m) =
          ∫⁻ y, f y ∂ν m := by
        rw [← lintegral_map hf (measurable_pi_apply i),
          (measurePreserving_eval (fun _ : Fin n ↦ ν m) i).map_eq]
      simp_rw [hev, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [typedPopSumENNReal_def]
    exact hadd.trans (by rw [hpi q.1 .outside, hpi q.2 .inside])
  simp_rw [hres]
  let rO := (∑ i, Real.toNNReal (K .outside (pop.2.1 i))) +
    (∑ j, Real.toNNReal (K .outside (pop.2.2 j)))
  let rI := (∑ i, Real.toNNReal (K .inside (pop.2.1 i))) +
    (∑ j, Real.toNNReal (K .inside (pop.2.2 j)))
  rw [givenSizesCountLaw_def, lintegral_add_left (Measurable.of_discrete.mul_const _),
    lintegral_mul_const _ Measurable.of_discrete, lintegral_mul_const _ Measurable.of_discrete]
  have hFst : ∫⁻ a : ℕ × ℕ, (a.1 : ℝ≥0∞) ∂(poissonMeasure rO).prod (poissonMeasure rI) =
      (rO : ℝ≥0∞) := by
    rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one, lintegral_natCast_poissonMeasure]
  have hSnd : ∫⁻ a : ℕ × ℕ, (a.2 : ℝ≥0∞) ∂(poissonMeasure rO).prod (poissonMeasure rI) =
      (rI : ℝ≥0∞) := by
    rw [lintegral_prod_symm _ Measurable.of_discrete.aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one, lintegral_natCast_poissonMeasure]
  change (∫⁻ a : ℕ × ℕ, (a.1 : ℝ≥0∞) ∂(poissonMeasure rO).prod (poissonMeasure rI)) *
      (∫⁻ y, f y ∂ν .outside) +
    (∫⁻ a : ℕ × ℕ, (a.2 : ℝ≥0∞) ∂(poissonMeasure rO).prod (poissonMeasure rI)) *
      (∫⁻ y, f y ∂ν .inside) = _
  rw [hFst, hSnd]
  have hO_eq : (rO : ℝ≥0∞) =
      (∑ i, ENNReal.ofReal (K .outside (pop.2.1 i))) +
      (∑ j, ENNReal.ofReal (K .outside (pop.2.2 j))) := by
    dsimp [rO]
    push_cast
    simp_rw [ENNReal.ofNNReal_toNNReal]
  have hI_eq : (rI : ℝ≥0∞) =
      (∑ i, ENNReal.ofReal (K .inside (pop.2.1 i))) +
      (∑ j, ENNReal.ofReal (K .inside (pop.2.2 j))) := by
    dsimp [rI]
    push_cast
    simp_rw [ENNReal.ofNNReal_toNNReal]
  rw [hO_eq, hI_eq, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul, typedPopSumENNReal_def]
  simp only [transferOpENNReal_apply]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Multi-type branching expectation identity (`\eqref{Muk}`): for every non-negative measurable
`f : ℝ → ℝ≥0∞`, `g : ℕ`, and `x : ℝ`,
`E_x[\langle M^{(u; g)}, f \rangle] = (T^g f)(x)`. -/
theorem lintegral_typedPopSumENNReal_typedGenLaw {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    (hK : ∀ m, Measurable (K m)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (x : ℝ) : ∀ g : ℕ,
    ∫⁻ pop, typedPopSumENNReal f pop ∂typedGenLaw K ν (Measure.dirac (singleCityPop x)) g =
      (transferOpENNReal K ν)^[g] f x
  | 0 => by
    rw [typedGenLaw_zero, Function.iterate_zero, id_eq]
    exact (lintegral_dirac' (singleCityPop x) (measurable_typedPopSumENNReal hf)).trans
      (typedPopSumENNReal_singleCityPop f x)
  | g + 1 => by
    have hfT : Measurable (transferOpENNReal K ν f) := by
      rw [transferOpENNReal_def]
      exact Finset.measurable_sum Finset.univ fun m _ ↦ ((hK m).ennreal_ofReal).mul measurable_const
    rw [typedGenLaw_succ, Measure.lintegral_bind
        (measurable_typedBranchingStep ν hK).aemeasurable
        (measurable_typedPopSumENNReal hf).aemeasurable]
    simp_rw [lintegral_typedPopSumENNReal_typedBranchingStep hf]
    rw [lintegral_typedPopSumENNReal_typedGenLaw hK hfT x g, ← Function.iterate_succ_apply]

private lemma iterate_transferOpENNReal_one_eq_ofReal {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    (hK : ∀ m, Measurable (K m)) (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hK_nonneg : ∀ m, ∀ y > 0, 0 ≤ K m y) (hK_int : ∀ m₁ m₂, Integrable (K m₂) (ν m₁))
    {x : ℝ} (hx : 0 < x) : ∀ g : ℕ,
    (transferOpENNReal K ν)^[g] (fun _ ↦ 1) x =
      ENNReal.ofReal ((transferOp K ν)^[g] (fun _ ↦ 1) x)
  | 0 => by simp
  | k + 1 => by
    have hae : ∀ m, 0 ≤ᵐ[ν m] K .inside ∧ 0 ≤ᵐ[ν m] K .outside := fun m ↦
      ⟨(ae_pos_of_Iic_zero' (hν0 m)).mono fun y hy ↦ hK_nonneg .inside y hy,
        (ae_pos_of_Iic_zero' (hν0 m)).mono fun y hy ↦ hK_nonneg .outside y hy⟩
    have hW : ∀ m₁ m₂, transmissionMatrixENNReal K ν m₁ m₂ =
        ENNReal.ofReal (transmissionMatrix K ν m₁ m₂) := fun m₁ m₂ ↦ by
      rw [transmissionMatrixENNReal_apply, transmissionMatrix_apply,
        ofReal_integral_eq_lintegral_ofReal (hK_int m₁ m₂)]
      cases m₂
      · exact (hae m₁).1
      · exact (hae m₁).2
    have hW_nn : ∀ m₁ m₂, 0 ≤ transmissionMatrix K ν m₁ m₂ := fun m₁ m₂ ↦ by
      rw [transmissionMatrix_apply]
      exact integral_nonneg_of_ae (by cases m₂ <;> [exact (hae m₁).1; exact (hae m₁).2])
    have hpow : ∀ n m₁ m₂, (transmissionMatrixENNReal K ν ^ n) m₁ m₂ =
        ENNReal.ofReal ((transmissionMatrix K ν ^ n) m₁ m₂) ∧
        0 ≤ (transmissionMatrix K ν ^ n) m₁ m₂ := fun n ↦ by
      induction n with
      | zero =>
        intro m₁ m₂
        by_cases h : m₁ = m₂
        · subst h; simp
        · simp [h]
      | succ n ih =>
        intro m₁ m₂
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, sum_infectionMode,
          sum_infectionMode]
        have h1 := ih m₁ .inside
        have h2 := ih m₁ .outside
        rw [h1.1, h2.1, hW .inside m₂, hW .outside m₂,
          ← ENNReal.ofReal_mul h1.2, ← ENNReal.ofReal_mul h2.2,
          ← ENNReal.ofReal_add (mul_nonneg h1.2 (hW_nn .inside m₂))
            (mul_nonneg h2.2 (hW_nn .outside m₂))]
        exact ⟨rfl, add_nonneg (mul_nonneg h1.2 (hW_nn .inside m₂))
          (mul_nonneg h2.2 (hW_nn .outside m₂))⟩
    rw [iterate_transferOpENNReal_eq_dotProduct hK ν (Nat.succ_pos k),
      (iterate_transferOp_eq_dotProduct hK_int (Nat.succ_pos k) (fun _ ↦ 1)
        (fun _ ↦ integrable_const (1 : ℝ)) x).2]
    simp only [Nat.succ_sub_one, dotProduct, Matrix.mulVec, sum_infectionMode,
      lintegral_const, measure_univ, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [(hpow k .inside .inside).1, (hpow k .inside .outside).1,
      (hpow k .outside .inside).1, (hpow k .outside .outside).1]
    have hI_nn : 0 ≤ (transmissionMatrix K ν ^ k) .inside .inside +
        (transmissionMatrix K ν ^ k) .inside .outside :=
      add_nonneg (hpow k .inside .inside).2 (hpow k .inside .outside).2
    have hO_nn : 0 ≤ (transmissionMatrix K ν ^ k) .outside .inside +
        (transmissionMatrix K ν ^ k) .outside .outside :=
      add_nonneg (hpow k .outside .inside).2 (hpow k .outside .outside).2
    rw [← ENNReal.ofReal_add (hpow k .inside .inside).2 (hpow k .inside .outside).2,
      ← ENNReal.ofReal_add (hpow k .outside .inside).2 (hpow k .outside .outside).2,
      ← ENNReal.ofReal_mul (hK_nonneg .inside x hx),
      ← ENNReal.ofReal_mul (hK_nonneg .outside x hx),
      ← ENNReal.ofReal_add (mul_nonneg (hK_nonneg .inside x hx) hI_nn)
        (mul_nonneg (hK_nonneg .outside x hx) hO_nn)]

/-- Expected generation-`g` city count `E_x[X_g]` of `typedGenLaw` equals `(T^g 1)(x)`. -/
theorem integral_typedPopCount_typedGenLaw_eq_iterate_transferOp {K : InfectionMode → ℝ → ℝ}
    {ν : InfectionMode → Measure ℝ} [∀ m, IsProbabilityMeasure (ν m)]
    (hK : ∀ m, Measurable (K m)) (hν0 : ∀ m, ν m (Set.Iic 0) = 0)
    (hK_nonneg : ∀ m, ∀ y > 0, 0 ≤ K m y) (hK_int : ∀ m₁ m₂, Integrable (K m₂) (ν m₁))
    {x : ℝ} (hx : 0 < x) (g : ℕ) :
    Integrable typedPopCount (typedGenLaw K ν (Measure.dirac (singleCityPop x)) g) ∧
      ∫ pop, typedPopCount pop ∂typedGenLaw K ν (Measure.dirac (singleCityPop x)) g =
        (transferOp K ν)^[g] (fun _ ↦ 1) x := by
  have hlin : ∫⁻ pop, ENNReal.ofReal (typedPopCount pop)
      ∂typedGenLaw K ν (Measure.dirac (singleCityPop x)) g =
      ENNReal.ofReal ((transferOp K ν)^[g] (fun _ ↦ 1) x) := by
    simp_rw [ofReal_typedPopCount]
    rw [lintegral_typedPopSumENNReal_typedGenLaw hK measurable_const x g,
      iterate_transferOpENNReal_one_eq_ofReal hK hν0 hK_nonneg hK_int hx g]
  have hint : Integrable typedPopCount (typedGenLaw K ν (Measure.dirac (singleCityPop x)) g) := by
    refine ⟨measurable_typedPopCount.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (fun pop ↦ ENNReal.ofReal ‖typedPopCount pop‖) =
        fun pop ↦ ENNReal.ofReal (typedPopCount pop) := by
      ext pop
      rw [Real.norm_of_nonneg (by rw [typedPopCount_def]; positivity)]
    rw [hnorm, hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ᵐ[typedGenLaw K ν (Measure.dirac (singleCityPop x)) g] typedPopCount :=
    Eventually.of_forall fun pop ↦ by rw [typedPopCount_def]; positivity
  have hTnn : 0 ≤ (transferOp K ν)^[g] (fun _ ↦ 1) x := by
    induction g with
    | zero => simp
    | succ k _ =>
      rw [(iterate_transferOp_eq_dotProduct hK_int (Nat.succ_pos k) (fun _ ↦ 1)
        (fun _ ↦ integrable_const (1 : ℝ)) x).2]
      simp only [dotProduct, Matrix.mulVec, sum_infectionMode, integral_const, probReal_univ,
        smul_eq_mul, mul_one]
      have hae : ∀ m, 0 ≤ᵐ[ν m] K .inside ∧ 0 ≤ᵐ[ν m] K .outside := fun m ↦
        ⟨(ae_pos_of_Iic_zero' (hν0 m)).mono fun y hy ↦ hK_nonneg .inside y hy,
          (ae_pos_of_Iic_zero' (hν0 m)).mono fun y hy ↦ hK_nonneg .outside y hy⟩
      have hW_nn : ∀ m₁ m₂, 0 ≤ transmissionMatrix K ν m₁ m₂ := fun m₁ m₂ ↦ by
        rw [transmissionMatrix_apply]
        exact integral_nonneg_of_ae (by cases m₂ <;> [exact (hae m₁).1; exact (hae m₁).2])
      have hpow_nn : ∀ n m₁ m₂, 0 ≤ (transmissionMatrix K ν ^ n) m₁ m₂ := fun n ↦ by
        induction n with
        | zero => intro m₁ m₂; by_cases h : m₁ = m₂ <;> simp [h]
        | succ n ih =>
          intro m₁ m₂
          rw [pow_succ, Matrix.mul_apply, sum_infectionMode]
          exact add_nonneg (mul_nonneg (ih m₁ .inside) (hW_nn .inside m₂))
            (mul_nonneg (ih m₁ .outside) (hW_nn .outside m₂))
      exact add_nonneg
        (mul_nonneg (hK_nonneg .inside x hx)
          (add_nonneg (hpow_nn _ .inside .inside) (hpow_nn _ .inside .outside)))
        (mul_nonneg (hK_nonneg .outside x hx)
          (add_nonneg (hpow_nn _ .outside .inside) (hpow_nn _ .outside .outside)))
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_typedPopCount.aestronglyMeasurable,
    hlin, ENNReal.toReal_ofReal hTnn]

/-- Direct Proposition `Red_spec` (`\eqref{RoDef}`) on `V^\infty`:
`lim_{k \to \infty} E_x[X_k]^{1/k} = \lambda_0(W)` from `typedGenLaw`. -/
theorem tendsto_expectedPopCount_root_eq_dominantEigenvalue {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ : β (Set.Iic 0) = 0) {kB : ℝ} (hkB : 0 < kB)
    {L : ℝ → ℝ} (hL_meas : Measurable L) (hL : ∀ y > 0, 0 < L y) {a b : ℝ}
    (ha : Integrable (fun y ↦ y ^ a) β) (hb : Integrable (fun y ↦ y ^ (1 + b)) β)
    (hab : Integrable (fun y ↦ L y * y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ L y * y ^ (2 * a - 1)) β) {x : ℝ} (hx : 0 < x) :
    let K := fwdRate kB L a b β
    let ν := fwdMeasure β a b
    let W := transmissionMatrix K ν
    Tendsto (fun k : ℕ ↦ (∫ pop, typedPopCount pop ∂typedGenLaw K ν
        (Measure.dirac (singleCityPop x)) k) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 (dominantEigenvalue W)) := by
  have hprob : ∀ m, IsProbabilityMeasure (fwdMeasure β a b m) := fun m ↦ by
    have hp : ∀ {γ : ℝ}, Integrable (fun y ↦ y ^ γ) β → IsProbabilityMeasure (β.powerBias γ) :=
      fun {γ} hγ ↦ by
        have hpos := ae_pos_of_Iic_zero' hβ
        have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable
          (hpos.mono fun _ hy ↦ hy.le) hγ
        have hne : ∫⁻ y, (Real.toNNReal (y ^ γ) : ℝ≥0∞) ∂β ≠ 0 := fun h0 ↦
          IsProbabilityMeasure.ne_zero β (Measure.eq_zero_of_lintegral_powerBiasWeight_eq_zero
            hpos h0)
        exact Measure.isProbabilityMeasure_powerBias (pos_iff_ne_zero.mpr hne)
          (by rw [hZ]; exact ENNReal.ofReal_ne_top)
    cases m
    · rw [fwdMeasure_inside, fwdInsideMeasure_def]; exact hp hb
    · rw [fwdMeasure_outside, fwdOutsideMeasure_def]; exact hp ha
  have hν0 : ∀ m, fwdMeasure β a b m (Set.Iic 0) = 0 := fun m ↦ by
    cases m <;> simp [fwdMeasure_inside, fwdMeasure_outside, fwdInsideMeasure_def,
      fwdOutsideMeasure_def, Measure.powerBias_def, Measure.weighted_absolutelyContinuous hβ]
  have hK_nonneg : ∀ m, ∀ y > 0, 0 ≤ fwdRate kB L a b β m y := fun m y hy ↦ by
    have hpos := ae_pos_of_Iic_zero' hβ
    have ha_nn : 0 ≤ cityMoment β a := by
      rw [cityMoment_def]
      exact integral_nonneg_of_ae (hpos.mono fun z hz ↦ (Real.rpow_pos_of_pos hz a).le)
    have hb_nn : 0 ≤ cityMoment β (1 + b) := by
      rw [cityMoment_def]
      exact integral_nonneg_of_ae (hpos.mono fun z hz ↦ (Real.rpow_pos_of_pos hz (1 + b)).le)
    cases m
    · rw [fwdRate_inside, fwdInsideRate_apply]
      exact mul_nonneg (mul_nonneg (mul_nonneg hkB.le (div_nonneg (hL y hy).le hy.le))
        (Real.rpow_pos_of_pos hy a).le) hb_nn
    · rw [fwdRate_outside, fwdOutsideRate_apply]
      exact mul_nonneg (mul_nonneg (mul_nonneg hkB.le (hL y hy).le)
        (Real.rpow_pos_of_pos hy b).le) ha_nn
  have hK_int := integrable_fwdRate_fwdMeasure hβ kB ha hb hab h2b h2a
  have hlim := (reproductionLimit_fwd_eq_dominantEigenvalue hβ hkB hL_meas hL ha hb hab h2b h2a
    hx).2.1
  refine hlim.congr fun k ↦ ?_
  rw [(integral_typedPopCount_typedGenLaw_eq_iterate_transferOp
    (measurable_fwdRate kB hL_meas a b β) hν0 hK_nonneg hK_int hx k).2]

end

end Papers.arxiv_2402_03100
