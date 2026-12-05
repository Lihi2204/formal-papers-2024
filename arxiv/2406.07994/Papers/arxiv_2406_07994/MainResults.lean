module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Rodenkirchen, A. Hoyer, "An Extension of
   Greenwood's Formula to Variances", arXiv:2406.07994, https://arxiv.org/abs/2406.07994.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07994.HazardAndGreenwood

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Repaired Asymptotic Variance of Greenwood's Estimator and Valid Wald Confidence Intervals

Formalizes the main theorems of Section 3 (`\label{thm:main}`, and
`\label{eq:ci}`), repairing the omitted cross-covariance and random-at-risk-count terms in the
source paper's variance formula and the one-sided quantile in its confidence interval:

1. **Multivariate delta gradient and asymptotic variance (`trueGreenwoodAsympVar`)**: computes the
   exact Fréchet derivative of `greenwoodScaleOfVec` with respect to the joint empirical at-risk and
   event counts vector `(yHat, piHat)`, proving asymptotic normality of
   `(N * √N) * (greenwoodVar - trueGreenwoodScale y π / N)` toward
   `gaussianReal 0 (trueGreenwoodAsympVar y π)`.
2. **Exact empirical covariance identity and plug-in consistency**: proves the finite-sample
   identity `(N : ℝ)^3 * trueGreenwoodVarEst = trueGreenwoodAsympVar yHat piHat` everywhere on the
   grid support (without smoothness assumptions or positivity guards), deduces `AEMeasurable`, and
   proves consistency `(N : ℝ)^3 * trueGreenwoodVarEst → trueGreenwoodAsympVar y π` in probability.
3. **Studentized CLT and `(1 - α)` Wald confidence interval coverage**: proves Studentized
   convergence `(greenwoodVar - σSq / N) / √trueGreenwoodVarEst → gaussianReal 0 1` and exact
   asymptotic `(1 - α)` coverage of `repairedGreenwoodWaldCI` whenever `0 < trueGreenwoodAsympVar`,
   alongside an active non-vacuity witness on i.i.d. draws from `tsiatisIndepLaw`.
   (The complete-observation specialization to `S * (1 - S) * (1 - 2 * S)^2` is proved in
   `UncensoredAsymptotics.lean`.)

## Main declarations

- `Papers.arxiv_2406_07994.greenwoodScaleOfVec`,
  `Papers.arxiv_2406_07994.greenwoodScaleGrad`,
  `Papers.arxiv_2406_07994.trueGreenwoodAsympVar`: exact population asymptotic variance
  functional of Greenwood's variance estimator.
- `Papers.arxiv_2406_07994.hasFDerivAt_greenwoodScaleOfVec`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_mul_greenwoodVar`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_greenwoodVar`: repaired Theorem 2.
- `Papers.arxiv_2406_07994.trueGreenwoodVarEst_mul_cube_eq_grid`,
  `Papers.arxiv_2406_07994.aemeasurable_trueGreenwoodVarEst_grid`,
  `Papers.arxiv_2406_07994.tendsto_prob_mul_cube_trueGreenwoodVarEst`: finite-sample plug-in
  identity and consistency in probability of `N^3 * trueGreenwoodVarEst`.
- `Papers.arxiv_2406_07994.tendstoInDistribution_studentized_greenwoodVar`,
  `Papers.arxiv_2406_07994.tendsto_prob_mem_repairedGreenwoodWaldCI`,
  `Papers.arxiv_2406_07994.tendsto_measure_mem_repairedGreenwoodWaldCI`: repaired Corollary 1.
- `Papers.arxiv_2406_07994.exists_main_theorems_witness`: active intended-domain non-vacuity
  witness on `tsiatisIndepLaw`.

## Source correspondence

- `KM_Var.tex` (`arXiv:2406.07994`):
  - Section 3, `\label{eq:hatR}` (repaired via
    `trueGreenwoodAsympVar`, `tendstoInDistribution_greenwoodVar`, `trueGreenwoodVarEst`, and
    `tendsto_prob_mul_cube_trueGreenwoodVarEst`).
  - Section 3, `\label{eq:ci}` (repaired via `repairedGreenwoodWaldCI`,
    `tendsto_prob_mem_repairedGreenwoodWaldCI`, and `tendsto_measure_mem_repairedGreenwoodWaldCI`).

## Formalization Notes

- Both `\label{eq:hatR}` (Section 3) and `\label{eq:ci}` (Section 3) fail in general as written;
  this module establishes the repaired asymptotic theory and valid Wald coverage, while
  `ErrataCounterexamples.lean` formalizes explicit counterexamples to the un-repaired source
  formulas.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07994

section GreenwoodScaleGradientAndCLT

/-- Vectorized Greenwood scale functional `v ↦ trueGreenwoodScale (v ∘ inl) (v ∘ inr)` on
`EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
noncomputable def greenwoodScaleOfVec {k : ℕ} (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : ℝ :=
  trueGreenwoodScale (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))

/-- Definitional expansion of `greenwoodScaleOfVec`. -/
theorem greenwoodScaleOfVec_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    greenwoodScaleOfVec v =
      trueGreenwoodScale (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) := by
  rfl

/-- Exact gradient vector of `greenwoodScaleOfVec` at `(y, π)` in
`EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
noncomputable def greenwoodScaleGrad {k : ℕ} (y π : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 <| Sum.elim
    (fun u ↦ 2 * trueGreenwoodScale y π * π u / (y u * (y u - π u)) +
      trueSurvival y π ^ 2 * (1 / y u ^ 2 - 1 / (y u - π u) ^ 2))
    (fun u ↦ -2 * trueGreenwoodScale y π / (y u - π u) +
      trueSurvival y π ^ 2 / (y u - π u) ^ 2)

/-- Definitional expansion of `greenwoodScaleGrad`. -/
theorem greenwoodScaleGrad_def {k : ℕ} (y π : Fin k → ℝ) :
    greenwoodScaleGrad y π = WithLp.toLp 2 (Sum.elim
      (fun u ↦ 2 * trueGreenwoodScale y π * π u / (y u * (y u - π u)) +
        trueSurvival y π ^ 2 * (1 / y u ^ 2 - 1 / (y u - π u) ^ 2))
      (fun u ↦ -2 * trueGreenwoodScale y π / (y u - π u) +
        trueSurvival y π ^ 2 / (y u - π u) ^ 2)) := by
  rfl

/-- Left-block evaluation of `greenwoodScaleGrad` (at-risk proportion partial derivative). -/
theorem greenwoodScaleGrad_inl {k : ℕ} (y π : Fin k → ℝ) (u : Fin k) :
    greenwoodScaleGrad y π (Sum.inl u) =
      2 * trueGreenwoodScale y π * π u / (y u * (y u - π u)) +
        trueSurvival y π ^ 2 * (1 / y u ^ 2 - 1 / (y u - π u) ^ 2) := by
  rfl

/-- Right-block evaluation of `greenwoodScaleGrad` (event proportion partial derivative). -/
theorem greenwoodScaleGrad_inr {k : ℕ} (y π : Fin k → ℝ) (u : Fin k) :
    greenwoodScaleGrad y π (Sum.inr u) =
      -2 * trueGreenwoodScale y π / (y u - π u) + trueSurvival y π ^ 2 / (y u - π u) ^ 2 := by
  rfl

/-- True asymptotic variance `(∇ σ_S^2)ᵀ Σ (∇ σ_S^2)` of `(N * √N) * (greenwoodVar - σ_S^2 / N)`.
-/
noncomputable def trueGreenwoodAsympVar {k : ℕ} (y π : Fin k → ℝ) : ℝ :=
  (greenwoodScaleGrad y π).ofLp ⬝ᵥ (survCovMatrix y π).mulVec (greenwoodScaleGrad y π).ofLp

/-- Definitional expansion of `trueGreenwoodAsympVar`. -/
theorem trueGreenwoodAsympVar_def {k : ℕ} (y π : Fin k → ℝ) :
    trueGreenwoodAsympVar y π =
      (greenwoodScaleGrad y π).ofLp ⬝ᵥ (survCovMatrix y π).mulVec (greenwoodScaleGrad y π).ofLp :=
  by rfl

/-- Borel measurability of `greenwoodScaleOfVec`. -/
@[fun_prop]
theorem measurable_greenwoodScaleOfVec {k : ℕ} : Measurable (greenwoodScaleOfVec (k := k)) := by
  have hcomp : (greenwoodScaleOfVec (k := k)) = fun v ↦
      (∏ j : Fin k, (1 - v (Sum.inr j) / v (Sum.inl j))) ^ 2 *
        ∑ j : Fin k, v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j))) := by
    ext v
    rw [greenwoodScaleOfVec_def, trueGreenwoodScale_def, trueSurvival_def, trueGreenwoodSum_def]
  rw [hcomp]
  have hproj : ∀ s : Fin k ⊕ Fin k, Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.measurable
  refine ((Finset.measurable_prod Finset.univ fun j _ ↦ ?_).pow_const 2).mul
    (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  · exact measurable_const.sub ((hproj (Sum.inr j)).div (hproj (Sum.inl j)))
  · exact (hproj (Sum.inr j)).div ((hproj (Sum.inl j)).mul
      ((hproj (Sum.inl j)).sub (hproj (Sum.inr j))))

/-- Nonnegativity of `trueGreenwoodAsympVar` for any measurable discrete survival law. -/
theorem trueGreenwoodAsympVar_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : Ω → ℝ} {Δ : Ω → Bool} (hZ : Measurable Z) (hΔ : Measurable Δ) :
    0 ≤ trueGreenwoodAsympVar (atRiskProb t Z P) (eventProb t Z Δ P) := by
  rw [trueGreenwoodAsympVar_def]
  exact (posSemidef_survCovMatrix hmono hZ hΔ).dotProduct_mulVec_nonneg _

/-- Exact Fréchet derivative of `greenwoodScaleOfVec` at `populationCountsVec y π` whenever
`y j ≠ 0` and `y j - π j ≠ 0` for every grid point `j`. -/
theorem hasFDerivAt_greenwoodScaleOfVec {k : ℕ} (y π : Fin k → ℝ)
    (hy : ∀ j, y j ≠ 0) (hysub : ∀ j, y j - π j ≠ 0) :
    HasFDerivAt greenwoodScaleOfVec (innerSL ℝ (greenwoodScaleGrad y π))
      (populationCountsVec y π) := by
  let p : EuclideanSpace ℝ (Fin k ⊕ Fin k) := populationCountsVec y π
  let projL (u : Fin k) : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl u)
  let projR (u : Fin k) : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr u)
  let s (j : Fin k) (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : ℝ := 1 - v (Sum.inr j) / v (Sum.inl j)
  let s' (j : Fin k) : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] ℝ :=
    (π j / y j ^ 2) • projL j + (-(y j)⁻¹) • projR j
  have hs_val (j : Fin k) : s j p = 1 - π j / y j := by
    simp only [s, p, populationCountsVec_inl, populationCountsVec_inr]
  have hs_deriv (j : Fin k) : HasFDerivAt (s j) (s' j) p := by
    have hnum : HasFDerivAt (fun v ↦ v (Sum.inr j)) (projR j) p := (projR j).hasFDerivAt
    have hden : HasFDerivAt (fun v ↦ v (Sum.inl j)) (projL j) p := (projL j).hasFDerivAt
    have hinv := (hasFDerivAt_inv (by simp [p, populationCountsVec_inl, hy j])).comp p hden
    have hmul := (hnum.mul hinv).const_sub (1 : ℝ)
    have hs_eq : s j = fun v ↦ 1 - v (Sum.inr j) * (v (Sum.inl j))⁻¹ := by
      ext v; simp [s, div_eq_mul_inv]
    rw [hs_eq]
    refine hmul.congr_fderiv ?_
    ext h
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, projL, projR, s', p, populationCountsVec_inl,
      populationCountsVec_inr]
    ring
  have hS_fderiv : HasFDerivAt (fun v ↦ ∏ j : Fin k, s j v)
      (∑ j : Fin k, (∏ u ∈ Finset.univ.erase j, s u p) • s' j) p :=
    HasFDerivAt.finsetProd fun j _ ↦ hs_deriv j
  have hS2_fderiv : HasFDerivAt (fun v ↦ (∏ j : Fin k, s j v) ^ 2)
      (((2 : ℕ) • (∏ j : Fin k, s j p) ^ (2 - 1)) •
        ∑ j : Fin k, (∏ u ∈ Finset.univ.erase j, s u p) • s' j) p :=
    hS_fderiv.pow 2
  let w (j : Fin k) (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : ℝ :=
    v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)))
  let w' (j : Fin k) : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] ℝ :=
    (1 / y j ^ 2 - 1 / (y j - π j) ^ 2) • projL j + (1 / (y j - π j) ^ 2) • projR j
  have hw_deriv (j : Fin k) : HasFDerivAt (w j) (w' j) p := by
    have hnum : HasFDerivAt (fun v ↦ v (Sum.inr j)) (projR j) p := (projR j).hasFDerivAt
    have hden1 : HasFDerivAt (fun v ↦ v (Sum.inl j)) (projL j) p := (projL j).hasFDerivAt
    have hden2 : HasFDerivAt (fun v ↦ v (Sum.inl j) - v (Sum.inr j)) (projL j - projR j) p :=
      (projL j).hasFDerivAt.sub (projR j).hasFDerivAt
    have hden_ne : p (Sum.inl j) * (p (Sum.inl j) - p (Sum.inr j)) ≠ 0 := by
      simp only [p, populationCountsVec_inl, populationCountsVec_inr]
      exact mul_ne_zero (hy j) (hysub j)
    have hmul := hnum.mul ((hasFDerivAt_inv hden_ne).comp p (hden1.mul hden2))
    have hw_eq : w j = fun v ↦
        v (Sum.inr j) * (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)))⁻¹ := by
      ext v; simp [w, div_eq_mul_inv]
    rw [hw_eq]
    refine hmul.congr_fderiv ?_
    ext h
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, projL, projR, w', p, populationCountsVec_inl,
      populationCountsVec_inr]
    have hyj := hy j
    have hys := hysub j
    field_simp [hyj, hys]
    ring
  have hW_fderiv : HasFDerivAt (fun v ↦ ∑ j : Fin k, w j v) (∑ j : Fin k, w' j) p :=
    HasFDerivAt.fun_sum fun j _ ↦ hw_deriv j
  have hprod_eq : greenwoodScaleOfVec =
      fun v ↦ (∏ j : Fin k, s j v) ^ 2 * ∑ j : Fin k, w j v := by
    ext v
    rw [greenwoodScaleOfVec_def, trueGreenwoodScale_def, trueSurvival_def, trueGreenwoodSum_def]
  rw [hprod_eq]
  refine (hS2_fderiv.mul hW_fderiv).congr_fderiv ?_
  have hS_val : (∏ j : Fin k, s j p) = trueSurvival y π := by
    rw [trueSurvival_def]
    exact Finset.prod_congr rfl fun j _ ↦ hs_val j
  have hW_val : (∑ j : Fin k, w j p) = trueGreenwoodSum y π := by
    rw [trueGreenwoodSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [w, p, populationCountsVec_inl, populationCountsVec_inr]
  have hprod_erase (u : Fin k) :
      (∏ j ∈ Finset.univ.erase u, s j p) * (y u - π u) = trueSurvival y π * y u := by
    have hmul_prod : (∏ j ∈ Finset.univ.erase u, s j p) * s u p = trueSurvival y π := by
      rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ u), hS_val]
    have hsu : s u p = (y u - π u) / y u := by
      rw [hs_val u]
      have hyu := hy u
      field_simp [hyu]
    rw [hsu] at hmul_prod
    have hyu := hy u
    calc (∏ j ∈ Finset.univ.erase u, s j p) * (y u - π u)
        = ((∏ j ∈ Finset.univ.erase u, s j p) * ((y u - π u) / y u)) * y u := by
          field_simp [hyu]
      _ = trueSurvival y π * y u := by rw [hmul_prod]
  ext h
  simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, greenwoodScaleGrad_inl,
    greenwoodScaleGrad_inr, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    smul_eq_mul, EuclideanSpace.coe_proj, projL, projR, s', w', hS_val, hW_val]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hyu := hy u
  have hys := hysub u
  have herase : (∏ j ∈ Finset.univ.erase u, s j p) = trueSurvival y π * y u / (y u - π u) := by
    have := hprod_erase u
    field_simp [hys]
    linarith
  rw [herase, trueGreenwoodScale_def]
  field_simp [hyu, hys]
  ring

/-- Scaled Greenwood asymptotic normality (`N * greenwoodVar`):
`√N * (N * greenwoodVar - trueGreenwoodScale y π)` converges in distribution to
`gaussianReal 0 (NNReal.mk (trueGreenwoodAsympVar y π) ...)`. -/
theorem tendstoInDistribution_mul_greenwoodVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let σSq : ℝ := trueGreenwoodScale y π
    let v : ℝ := trueGreenwoodAsympVar y π
    have hv : 0 ≤ v := trueGreenwoodAsympVar_nonneg hmono hZ hΔ
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) * ((N : ℝ) *
        greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv)) := by
  intro y π σSq v hv
  have hy_pos : ∀ j, 0 < y j := fun j ↦
    (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
  have hS_cov : (survCovMatrix y π).PosSemidef := posSemidef_survCovMatrix hmono hZ hΔ
  have hemp_clt := tendstoInDistribution_empiricalCounts hmono hZ hΔ hindep hident
  have hvec_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦
      greenwoodScaleOfVec (empiricalCountsVec t Z Δ N ω)) P := fun N ↦
    measurable_greenwoodScaleOfVec.comp_aemeasurable (aemeasurable_empiricalCountsVec t hident N)
  have hW_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (NNReal.mk
        ((greenwoodScaleGrad y π).ofLp ⬝ᵥ (survCovMatrix y π).mulVec (greenwoodScaleGrad y π).ofLp)
        (hS_cov.dotProduct_mulVec_nonneg (greenwoodScaleGrad y π).ofLp)))
      (gaussianReal 0 (NNReal.mk v hv)) := by
    have hv_eq : NNReal.mk
        ((greenwoodScaleGrad y π).ofLp ⬝ᵥ (survCovMatrix y π).mulVec (greenwoodScaleGrad y π).ofLp)
        (hS_cov.dotProduct_mulVec_nonneg (greenwoodScaleGrad y π).ofLp) = NNReal.mk v hv :=
      NNReal.coe_injective rfl
    exact hv_eq ▸ HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (W := id) hS_cov (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hemp_clt HasLaw.id hvec_meas
    (hasFDerivAt_greenwoodScaleOfVec y π (fun j ↦ (hy_pos j).ne') (fun j ↦ (hy_sub j).ne'))
    hW_law
  have hpop : greenwoodScaleOfVec (populationCountsVec y π) = σSq := by
    dsimp only [greenwoodScaleOfVec, σSq]
    simp only [populationCountsVec_inl, populationCountsVec_inr]
  have hcongr_ev : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ √(N : ℝ) * (greenwoodScaleOfVec (empiricalCountsVec t Z Δ N ω) -
        greenwoodScaleOfVec (populationCountsVec y π))) =ᵐ[P]
      fun ω ↦ √(N : ℝ) * ((N : ℝ) *
        greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
    have hkm : kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x =
        trueSurvival (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inl j))
          (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inr j)) := by
      rw [kaplanMeier_eq_grid_prod t hmono hx _ _ hω, trueSurvival_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [empiricalCountsVec_inl, empiricalCountsVec_inr, yHatAt_def, piHatAt_def,
        Fintype.card_fin, div_div_div_cancel_right₀ hNne]
    have hgw : (N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x =
        greenwoodScaleOfVec (empiricalCountsVec t Z Δ N ω) := by
      rw [greenwoodVar_eq_kaplanMeier_sq_mul, hkm, greenwoodScaleOfVec_def, trueGreenwoodScale_def,
        mul_left_comm, greenwoodInnerSum_eq_grid_sum t hmono hx _ _ hω, trueGreenwoodSum_def,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [empiricalCountsVec_inl, empiricalCountsVec_inr, yHatAt_def, piHatAt_def,
        Fintype.card_fin]
      set d : ℝ := (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ)
      set n : ℝ := (atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ)
      by_cases hn0 : n = 0
      · simp [hn0]
      · by_cases hnd0 : n - d = 0
        · have hdiv0 : n / (N : ℝ) - d / (N : ℝ) = 0 := by rw [← sub_div, hnd0, zero_div]
          simp [hnd0, hdiv0]
        · have hn' : n / (N : ℝ) ≠ 0 := div_ne_zero hn0 hNne
          have hnd' : n / (N : ℝ) - d / (N : ℝ) ≠ 0 := by
            rw [← sub_div]; exact div_ne_zero hnd0 hNne
          field_simp [hn0, hnd0, hn', hnd', hNne]
    rw [hgw, hpop]
  have hrhs_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦ √(N : ℝ) * ((N : ℝ) *
      greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq)) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]; exact aemeasurable_const
    · have hgv := aemeasurable_greenwoodVar_grid hmono hZ hΔ hident hx hcov
        (Nat.pos_of_ne_zero hN0)
      exact aemeasurable_const.mul ((aemeasurable_const.mul hgv).sub_const σSq)
  exact hdelta.congr' hrhs_meas hcongr_ev .rfl

/-- Repaired Theorem 2: `(N * √N) * (greenwoodVar - trueGreenwoodScale / N)`
converges in distribution to `gaussianReal 0 (NNReal.mk (trueGreenwoodAsympVar y π) ...)`. -/
theorem tendstoInDistribution_greenwoodVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let σSq : ℝ := trueGreenwoodScale y π
    let v : ℝ := trueGreenwoodAsympVar y π
    have hv : 0 ≤ v := trueGreenwoodAsympVar_nonneg hmono hZ hΔ
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ((N : ℝ) * √(N : ℝ)) *
        (greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq / (N : ℝ)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv)) := by
  intro y π σSq v hv
  have hmul := tendstoInDistribution_mul_greenwoodVar hmono hZ hΔ hindep hident hx hcov hy_sub
  have hcongr : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ √(N : ℝ) * ((N : ℝ) *
        greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq)) =ᵐ[P]
      fun ω ↦ ((N : ℝ) * √(N : ℝ)) *
        (greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq / (N : ℝ)) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ .of_forall fun ω ↦ ?_⟩
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    field_simp [hNne]
  have hmeas : ∀ N : ℕ, AEMeasurable (fun ω ↦ ((N : ℝ) * √(N : ℝ)) *
      (greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq / (N : ℝ))) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, zero_mul]; exact aemeasurable_const
    · have hgv := aemeasurable_greenwoodVar_grid hmono hZ hΔ hident hx hcov
        (Nat.pos_of_ne_zero hN0)
      exact aemeasurable_const.mul (hgv.sub_const _)
  exact hmul.congr' hmeas hcongr .rfl

end GreenwoodScaleGradientAndCLT

section EmpiricalCovarianceAndConsistency

private lemma empiricalCov_survIndicator_eq {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (hmono : StrictMono t) (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool)
    {N : ℕ} (hN : 1 ≤ N) (ω : Ω) (a b : Fin k ⊕ Fin k) :
    let yHat := fun j ↦ yHatAt (fun i : Fin N ↦ Z i ω) (t j)
    let piHat := fun j ↦ piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j)
    (∑ i : Fin N,
      (survIndicatorMap t (Z i ω, Δ i ω) a - empiricalCountsVec t Z Δ N ω a) *
      (survIndicatorMap t (Z i ω, Δ i ω) b - empiricalCountsVec t Z Δ N ω b)) / (N : ℝ) =
      survCovMatrix yHat piHat a b := by
  intro yHat piHat
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hmean : ∀ s : Fin k ⊕ Fin k,
      ∑ i : Fin N, survIndicatorMap t (Z i ω, Δ i ω) s =
        (N : ℝ) * empiricalCountsVec t Z Δ N ω s := fun s ↦ by
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s)
      (empiricalCountsVec_eq_avg t Z Δ N ω)
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      ← Fin.sum_univ_eq_sum_range] at heq
    rw [heq, inv_mul_eq_div, mul_div_cancel₀ _ hNne]
  have hcenter : (∑ i : Fin N,
      (survIndicatorMap t (Z i ω, Δ i ω) a - empiricalCountsVec t Z Δ N ω a) *
      (survIndicatorMap t (Z i ω, Δ i ω) b - empiricalCountsVec t Z Δ N ω b)) / (N : ℝ) =
      (∑ i : Fin N,
        survIndicatorMap t (Z i ω, Δ i ω) a * survIndicatorMap t (Z i ω, Δ i ω) b) / (N : ℝ) -
        empiricalCountsVec t Z Δ N ω a * empiricalCountsVec t Z Δ N ω b := by
    have hsum : ∑ i : Fin N,
        (survIndicatorMap t (Z i ω, Δ i ω) a - empiricalCountsVec t Z Δ N ω a) *
        (survIndicatorMap t (Z i ω, Δ i ω) b - empiricalCountsVec t Z Δ N ω b) =
        (∑ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) a * survIndicatorMap t (Z i ω, Δ i ω) b) -
          (N : ℝ) * empiricalCountsVec t Z Δ N ω a * empiricalCountsVec t Z Δ N ω b := by
      have hexp : ∀ i : Fin N,
          (survIndicatorMap t (Z i ω, Δ i ω) a - empiricalCountsVec t Z Δ N ω a) *
          (survIndicatorMap t (Z i ω, Δ i ω) b - empiricalCountsVec t Z Δ N ω b) =
          survIndicatorMap t (Z i ω, Δ i ω) a * survIndicatorMap t (Z i ω, Δ i ω) b -
            empiricalCountsVec t Z Δ N ω a * survIndicatorMap t (Z i ω, Δ i ω) b -
            empiricalCountsVec t Z Δ N ω b * survIndicatorMap t (Z i ω, Δ i ω) a +
            empiricalCountsVec t Z Δ N ω a * empiricalCountsVec t Z Δ N ω b := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hmean a, hmean b, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, sub_div, mul_assoc, mul_div_cancel_left₀ _ hNne]
  rw [hcenter]
  rcases a with p | p <;> rcases b with q | q
  · simp only [survCovMatrix_inl_inl, empiricalCountsVec_inl]
    have hprod : (∑ i : Fin N,
        survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl p) *
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl q)) / (N : ℝ) =
        yHat (max p q) := by
      have hterm : ∀ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl p) *
            survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl q) =
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl (max p q)) := fun i ↦ by
        simp only [survIndicatorMap_inl]
        have hmax : t (max p q) = max (t p) (t q) := hmono.monotone.map_max
        by_cases h1 : t p ≤ Z i ω <;> by_cases h2 : t q ≤ Z i ω <;>
          simp [h1, h2, hmax, max_le_iff]
      simp_rw [hterm, hmean (Sum.inl (max p q)), mul_div_cancel_left₀ _ hNne,
        empiricalCountsVec_inl]
      rfl
    rw [hprod]
  · simp only [survCovMatrix_inl_inr, empiricalCountsVec_inl, empiricalCountsVec_inr]
    by_cases hpq : p ≤ q
    · simp only [hpq, ↓reduceIte]
      have hterm : ∀ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl p) *
            survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr q) =
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr q) := fun i ↦ by
        simp only [survIndicatorMap_inl, survIndicatorMap_inr]
        by_cases h2 : Z i ω = t q ∧ Δ i ω = true
        · simp [h2, hmono.monotone hpq]
        · simp [h2]
      simp_rw [hterm, hmean (Sum.inr q), mul_div_cancel_left₀ _ hNne, empiricalCountsVec_inr]
      rfl
    · simp only [hpq, ↓reduceIte]
      have hlt : t q < t p := hmono (lt_of_not_ge hpq)
      have hterm : ∀ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl p) *
            survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr q) = 0 := fun i ↦ by
        simp only [survIndicatorMap_inl, survIndicatorMap_inr]
        by_cases h2 : Z i ω = t q ∧ Δ i ω = true
        · simp [h2, hlt.not_ge]
        · simp [h2]
      simp [hterm]
      rfl
  · simp only [survCovMatrix_inr_inl, empiricalCountsVec_inr, empiricalCountsVec_inl]
    by_cases hqp : q ≤ p
    · simp only [hqp, ↓reduceIte]
      have hterm : ∀ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr p) *
            survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl q) =
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr p) := fun i ↦ by
        simp only [survIndicatorMap_inr, survIndicatorMap_inl]
        by_cases h1 : Z i ω = t p ∧ Δ i ω = true
        · simp [h1, hmono.monotone hqp]
        · simp [h1]
      simp_rw [hterm, hmean (Sum.inr p), mul_div_cancel_left₀ _ hNne, empiricalCountsVec_inr]
      rfl
    · simp only [hqp, ↓reduceIte]
      have hlt : t p < t q := hmono (lt_of_not_ge hqp)
      have hterm : ∀ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr p) *
            survIndicatorMap t (Z i ω, Δ i ω) (Sum.inl q) = 0 := fun i ↦ by
        simp only [survIndicatorMap_inr, survIndicatorMap_inl]
        by_cases h1 : Z i ω = t p ∧ Δ i ω = true
        · simp [h1, hlt.not_ge]
        · simp [h1]
      simp [hterm]
      rfl
  · simp only [survCovMatrix_inr_inr, empiricalCountsVec_inr]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte]
      have hterm : ∀ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr p) *
            survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr p) =
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr p) := fun i ↦ by
        simp only [survIndicatorMap_inr]; split_ifs <;> norm_num
      simp_rw [hterm, hmean (Sum.inr p), mul_div_cancel_left₀ _ hNne, empiricalCountsVec_inr]
      rfl
    · simp only [hpq, ↓reduceIte]
      have hne : t p ≠ t q := hmono.injective.ne hpq
      have hterm : ∀ i : Fin N,
          survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr p) *
            survIndicatorMap t (Z i ω, Δ i ω) (Sum.inr q) = 0 := fun i ↦ by
        simp only [survIndicatorMap_inr]
        by_cases h1 : Z i ω = t p ∧ Δ i ω = true
        · simp [h1, hne]
        · simp [h1]
      simp [hterm]
      rfl

/-- Exact finite-sample plug-in identity: on any sample of size `N ≥ 1` whose uncensored events up
to `x` lie on `Set.range t`, `(N : ℝ) ^ 3 * trueGreenwoodVarEst` coincides identically with
`trueGreenwoodAsympVar yHat piHat` without requiring positivity or denominator guards. -/
theorem trueGreenwoodVarEst_mul_cube_eq_grid {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (hmono : StrictMono t) (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) {x : ℝ} (hx : ∀ j, t j ≤ x)
    {N : ℕ} (hN : 1 ≤ N) {ω : Ω}
    (hcov : ∀ i : Fin N, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t) :
    (N : ℝ) ^ 3 *
        trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x =
      trueGreenwoodAsympVar
        (fun j ↦ yHatAt (fun i : Fin N ↦ Z i ω) (t j))
        (fun j ↦ piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  let t' : Fin N → ℝ := fun i ↦ Z i ω
  let δ' : Fin N → Bool := fun i ↦ Δ i ω
  let yHat : Fin k → ℝ := fun j ↦ yHatAt t' (t j)
  let piHat : Fin k → ℝ := fun j ↦ piHatAt t' δ' (t j)
  have hkm : kaplanMeier t' δ' x = trueSurvival yHat piHat := by
    rw [kaplanMeier_eq_grid_prod t hmono hx _ _ hcov, trueSurvival_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [yHat, piHat]
    rw [yHatAt_def, piHatAt_def, Fintype.card_fin, div_div_div_cancel_right₀ hNne]
  have hgw : (N : ℝ) * greenwoodVar t' δ' x = trueGreenwoodScale yHat piHat := by
    rw [greenwoodVar_eq_kaplanMeier_sq_mul, hkm, trueGreenwoodScale_def, mul_left_comm,
      greenwoodInnerSum_eq_grid_sum t hmono hx _ _ hcov, trueGreenwoodSum_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [yHat, piHat, yHatAt_def, piHatAt_def, Fintype.card_fin]
    set d : ℝ := (eventCountAt t' δ' (t j) : ℝ)
    set n : ℝ := (atRiskCount t' (t j) : ℝ)
    by_cases hn0 : n = 0
    · simp [hn0]
    · by_cases hnd0 : n - d = 0
      · have hdiv0 : n / (N : ℝ) - d / (N : ℝ) = 0 := by rw [← sub_div, hnd0, zero_div]
        simp [hnd0, hdiv0]
      · have hn' : n / (N : ℝ) ≠ 0 := div_ne_zero hn0 hNne
        have hnd' : n / (N : ℝ) - d / (N : ℝ) ≠ 0 := by
          rw [← sub_div]; exact div_ne_zero hnd0 hNne
        field_simp [hn0, hnd0, hn', hnd', hNne]
  have hgradY : ∀ j : Fin k,
      greenwoodGradY t' δ' x (t j) = greenwoodScaleGrad yHat piHat (Sum.inl j) := fun j ↦ by
    rw [greenwoodGradY_def, greenwoodScaleGrad_inl, Fintype.card_fin, hkm, hgw]
  have hgradPi : ∀ j : Fin k,
      greenwoodGradPi t' δ' x (t j) = greenwoodScaleGrad yHat piHat (Sum.inr j) := fun j ↦ by
    rw [greenwoodGradPi_def, greenwoodScaleGrad_inr, Fintype.card_fin, hkm, hgw]
  have hpsi : ∀ i : Fin N, trueGreenwoodVarInfluence t' δ' x i =
      ∑ a : Fin k ⊕ Fin k, greenwoodScaleGrad yHat piHat a *
        (survIndicatorMap t (Z i ω, Δ i ω) a - empiricalCountsVec t Z Δ N ω a) := fun i ↦ by
    rw [trueGreenwoodVarInfluence_eq_grid t hmono hx t' δ' hcov i, Fintype.sum_sum_type,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgradY j, survIndicatorMap_inl, empiricalCountsVec_inl]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgradPi j, survIndicatorMap_inr, empiricalCountsVec_inr]
  have hest : (N : ℝ) ^ 3 * trueGreenwoodVarEst t' δ' x =
      (∑ i : Fin N, trueGreenwoodVarInfluence t' δ' x i ^ 2) / (N : ℝ) := by
    rw [trueGreenwoodVarEst_def, Fintype.card_fin]
    field_simp [hNne]
  rw [hest, trueGreenwoodAsympVar_def]
  have hsq : ∑ i : Fin N, trueGreenwoodVarInfluence t' δ' x i ^ 2 =
      ∑ a : Fin k ⊕ Fin k, ∑ b : Fin k ⊕ Fin k,
        greenwoodScaleGrad yHat piHat a * greenwoodScaleGrad yHat piHat b *
          ∑ i : Fin N,
            (survIndicatorMap t (Z i ω, Δ i ω) a - empiricalCountsVec t Z Δ N ω a) *
            (survIndicatorMap t (Z i ω, Δ i ω) b - empiricalCountsVec t Z Δ N ω b) := by
    calc ∑ i : Fin N, trueGreenwoodVarInfluence t' δ' x i ^ 2
        = ∑ i : Fin N, ∑ a : Fin k ⊕ Fin k, ∑ b : Fin k ⊕ Fin k,
            greenwoodScaleGrad yHat piHat a * greenwoodScaleGrad yHat piHat b *
              ((survIndicatorMap t (Z i ω, Δ i ω) a - empiricalCountsVec t Z Δ N ω a) *
              (survIndicatorMap t (Z i ω, Δ i ω) b - empiricalCountsVec t Z Δ N ω b)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpsi i, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : Fin k ⊕ Fin k, ∑ i : Fin N, ∑ b : Fin k ⊕ Fin k, _ := Finset.sum_comm
      _ = ∑ a : Fin k ⊕ Fin k, ∑ b : Fin k ⊕ Fin k, ∑ i : Fin N, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          (Finset.mul_sum _ _ _).symm
  rw [hsq, Finset.sum_div]
  simp_rw [Finset.sum_div, mul_div_assoc, empiricalCov_survIndicator_eq t hmono Z Δ hN ω]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def greenwoodAsympVarOfVec {k : ℕ}
    (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : ℝ :=
  trueGreenwoodAsympVar (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))

private lemma measurable_greenwoodAsympVarOfVec {k : ℕ} :
    Measurable (greenwoodAsympVarOfVec (k := k)) := by
  have hproj : ∀ s : Fin k ⊕ Fin k,
      Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.measurable
  have hS : Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) := by
    simp_rw [trueSurvival_def]
    exact Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_const.sub ((hproj (Sum.inr j)).div (hproj (Sum.inl j)))
  have hG : Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueGreenwoodScale (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) := by
    simp_rw [trueGreenwoodScale_def, trueGreenwoodSum_def]
    refine (hS.pow_const 2).mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    exact (hproj (Sum.inr j)).div
      ((hproj (Sum.inl j)).mul ((hproj (Sum.inl j)).sub (hproj (Sum.inr j))))
  have hgrad : ∀ a : Fin k ⊕ Fin k, Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      greenwoodScaleGrad (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a) := by
    rintro (u | u)
    · simp_rw [greenwoodScaleGrad_inl]
      exact (((measurable_const.mul hG).mul (hproj (Sum.inr u))).div
        ((hproj (Sum.inl u)).mul ((hproj (Sum.inl u)).sub (hproj (Sum.inr u))))).add
        ((hS.pow_const 2).mul
          ((measurable_const.div ((hproj (Sum.inl u)).pow_const 2)).sub
            (measurable_const.div (((hproj (Sum.inl u)).sub (hproj (Sum.inr u))).pow_const 2))))
    · simp_rw [greenwoodScaleGrad_inr]
      exact ((measurable_const.mul hG).div ((hproj (Sum.inl u)).sub (hproj (Sum.inr u)))).add
        ((hS.pow_const 2).div (((hproj (Sum.inl u)).sub (hproj (Sum.inr u))).pow_const 2))
  have hcov : ∀ a b : Fin k ⊕ Fin k, Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      survCovMatrix (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a b) := by
    rintro (i | i) (j | j)
    · simp_rw [survCovMatrix_inl_inl]
      exact (hproj (Sum.inl (max i j))).sub ((hproj (Sum.inl i)).mul (hproj (Sum.inl j)))
    · simp_rw [survCovMatrix_inl_inr]
      by_cases hij : i ≤ j
      · simp_rw [ite_eq_left hij]
        exact (hproj (Sum.inr j)).sub ((hproj (Sum.inl i)).mul (hproj (Sum.inr j)))
      · simp_rw [ite_eq_right hij]
        exact (measurable_const (a := (0 : ℝ))).sub ((hproj (Sum.inl i)).mul (hproj (Sum.inr j)))
    · simp_rw [survCovMatrix_inr_inl]
      by_cases hji : j ≤ i
      · simp_rw [ite_eq_left hji]
        exact (hproj (Sum.inr i)).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inl j)))
      · simp_rw [ite_eq_right hji]
        exact (measurable_const (a := (0 : ℝ))).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inl j)))
    · simp_rw [survCovMatrix_inr_inr]
      by_cases hij : i = j
      · simp_rw [ite_eq_left hij]
        subst hij
        exact (hproj (Sum.inr i)).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inr i)))
      · simp_rw [ite_eq_right hij]
        exact (measurable_const (a := (0 : ℝ))).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inr j)))
  have hformula : (greenwoodAsympVarOfVec (k := k)) = fun v ↦
      ∑ a : Fin k ⊕ Fin k,
        greenwoodScaleGrad (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a *
        ∑ b : Fin k ⊕ Fin k,
          survCovMatrix (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a b *
          greenwoodScaleGrad (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) b := by
    ext v; rfl
  rw [hformula]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    (hgrad a).mul (Finset.measurable_sum Finset.univ fun b _ ↦ (hcov a b).mul (hgrad b))

private lemma continuousAt_greenwoodAsympVarOfVec {k : ℕ} {y π : Fin k → ℝ}
    (hy : ∀ j, y j ≠ 0) (hysub : ∀ j, y j - π j ≠ 0) :
    ContinuousAt (greenwoodAsympVarOfVec (k := k)) (populationCountsVec y π) := by
  let p := populationCountsVec y π
  have hp_in : ∀ j, p (Sum.inl j) ≠ 0 := by
    intro j; simp only [p, populationCountsVec_inl]; exact hy j
  have hp_sub : ∀ j, p (Sum.inl j) - p (Sum.inr j) ≠ 0 := by
    intro j; simp only [p, populationCountsVec_inl, populationCountsVec_inr]; exact hysub j
  have hproj : ∀ s : Fin k ⊕ Fin k,
      ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) p :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.continuousAt
  have hS : ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) p := by
    simp_rw [trueSurvival_def]
    exact tendsto_finsetProd Finset.univ fun j _ ↦
      continuousAt_const.sub ((hproj (Sum.inr j)).div (hproj (Sum.inl j)) (hp_in j))
  have hG : ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueGreenwoodScale (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) p := by
    simp_rw [trueGreenwoodScale_def, trueGreenwoodSum_def]
    refine (hS.pow 2).mul (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
    exact (hproj (Sum.inr j)).div
      ((hproj (Sum.inl j)).mul ((hproj (Sum.inl j)).sub (hproj (Sum.inr j))))
      (mul_ne_zero (hp_in j) (hp_sub j))
  have hgrad : ∀ a : Fin k ⊕ Fin k, ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      greenwoodScaleGrad (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a) p := by
    rintro (u | u)
    · simp_rw [greenwoodScaleGrad_inl]
      refine (((continuousAt_const.mul hG).mul (hproj (Sum.inr u))).div
        ((hproj (Sum.inl u)).mul ((hproj (Sum.inl u)).sub (hproj (Sum.inr u))))
        (mul_ne_zero (hp_in u) (hp_sub u))).add ((hS.pow 2).mul ?_)
      exact (continuousAt_const.div ((hproj (Sum.inl u)).pow 2) (pow_ne_zero 2 (hp_in u))).sub
        (continuousAt_const.div (((hproj (Sum.inl u)).sub (hproj (Sum.inr u))).pow 2)
          (pow_ne_zero 2 (hp_sub u)))
    · simp_rw [greenwoodScaleGrad_inr]
      exact ((continuousAt_const.mul hG).div ((hproj (Sum.inl u)).sub (hproj (Sum.inr u)))
        (hp_sub u)).add ((hS.pow 2).div (((hproj (Sum.inl u)).sub (hproj (Sum.inr u))).pow 2)
          (pow_ne_zero 2 (hp_sub u)))
  have hcov : ∀ a b : Fin k ⊕ Fin k, ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      survCovMatrix (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a b) p := by
    rintro (i | i) (j | j)
    · simp_rw [survCovMatrix_inl_inl]
      exact (hproj (Sum.inl (max i j))).sub ((hproj (Sum.inl i)).mul (hproj (Sum.inl j)))
    · simp_rw [survCovMatrix_inl_inr]
      by_cases hij : i ≤ j
      · simp_rw [ite_eq_left hij]
        exact (hproj (Sum.inr j)).sub ((hproj (Sum.inl i)).mul (hproj (Sum.inr j)))
      · simp_rw [ite_eq_right hij]
        exact (continuousAt_const (y := (0 : ℝ))).sub ((hproj (Sum.inl i)).mul (hproj (Sum.inr j)))
    · simp_rw [survCovMatrix_inr_inl]
      by_cases hji : j ≤ i
      · simp_rw [ite_eq_left hji]
        exact (hproj (Sum.inr i)).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inl j)))
      · simp_rw [ite_eq_right hji]
        exact (continuousAt_const (y := (0 : ℝ))).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inl j)))
    · simp_rw [survCovMatrix_inr_inr]
      by_cases hij : i = j
      · simp_rw [ite_eq_left hij]
        subst hij
        exact (hproj (Sum.inr i)).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inr i)))
      · simp_rw [ite_eq_right hij]
        exact (continuousAt_const (y := (0 : ℝ))).sub ((hproj (Sum.inr i)).mul (hproj (Sum.inr j)))
  have hformula : (greenwoodAsympVarOfVec (k := k)) = fun v ↦
      ∑ a : Fin k ⊕ Fin k,
        greenwoodScaleGrad (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a *
        ∑ b : Fin k ⊕ Fin k,
          survCovMatrix (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) a b *
          greenwoodScaleGrad (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j)) b := by
    ext v; rfl
  rw [hformula]
  exact tendsto_finsetSum Finset.univ fun a _ ↦
    (hgrad a).mul (tendsto_finsetSum Finset.univ fun b _ ↦ (hcov a b).mul (hgrad b))

/-- Almost-everywhere measurability of `trueGreenwoodVarEst` in the discrete survival model. -/
theorem aemeasurable_trueGreenwoodVarEst_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t) {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t) (N : ℕ) :
    AEMeasurable (fun ω ↦ trueGreenwoodVarEst
      (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) P := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp_rw [trueGreenwoodVarEst_of_isEmpty]; exact aemeasurable_const
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    refine (((measurable_const (a := ((N : ℝ) ^ 3)⁻¹)).mul
      measurable_greenwoodAsympVarOfVec).comp_aemeasurable
      (aemeasurable_empiricalCountsVec t hident N)).congr ?_
    filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
    have heq := trueGreenwoodVarEst_mul_cube_eq_grid t hmono Z Δ hx hN1 hω
    change ((N : ℝ) ^ 3)⁻¹ * trueGreenwoodAsympVar
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inl j))
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inr j)) =
      trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x
    simp_rw [empiricalCountsVec_inl, empiricalCountsVec_inr]
    rw [← heq, inv_mul_cancel_left₀ (pow_ne_zero 3 hNne)]

/-- Consistency in probability of `(N : ℝ)^3 * trueGreenwoodVarEst` toward
`trueGreenwoodAsympVar y π` in the discrete survival model. -/
theorem tendsto_prob_mul_cube_trueGreenwoodVarEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |(N : ℝ) ^ 3 * trueGreenwoodVarEst
        (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - trueGreenwoodAsympVar y π|})
        atTop (𝓝 0) := by
  intro y π ε hε
  have hy_pos : ∀ j, 0 < y j := fun j ↦
    (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
  have hvec : ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦
      P {ω | δ < dist (empiricalCountsVec t Z Δ N ω) (populationCountsVec y π)}) atTop (𝓝 0) :=
    fun δ hδ ↦ by
      simpa only [dist_eq_norm] using tendsto_prob_empiricalCounts hmono hZ hΔ hindep hident δ hδ
  have hprob := tendsto_prob_continuousAt hvec
    (continuousAt_greenwoodAsympVarOfVec (fun j ↦ (hy_pos j).ne') (fun j ↦ (hy_sub j).ne')) ε hε
  refine hprob.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  refine measure_congr ?_
  filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
  have hval : greenwoodAsympVarOfVec (empiricalCountsVec t Z Δ N ω) =
      (N : ℝ) ^ 3 * trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x := by
    have heq := trueGreenwoodVarEst_mul_cube_eq_grid t hmono Z Δ hx hN hω
    change trueGreenwoodAsympVar
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inl j))
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inr j)) = _
    simp_rw [empiricalCountsVec_inl, empiricalCountsVec_inr]
    rw [← heq]
  have hpop : greenwoodAsympVarOfVec (populationCountsVec y π) = trueGreenwoodAsympVar y π := by
    dsimp only [greenwoodAsympVarOfVec]
    simp only [populationCountsVec_inl, populationCountsVec_inr]
  simp only [Real.dist_eq, hval, hpop]

end EmpiricalCovarianceAndConsistency

section StudentizedAndRepairedCI

/-- Repaired Studentized CLT for Greenwood's variance estimator: whenever
`0 < trueGreenwoodAsympVar y π`,
`(greenwoodVar - trueGreenwoodScale y π / N) / √(trueGreenwoodVarEst) → gaussianReal 0 1` in
distribution. -/
theorem tendstoInDistribution_studentized_greenwoodVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j)
    (hvar_pos : 0 < trueGreenwoodAsympVar (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P)) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let σSq : ℝ := trueGreenwoodScale y π
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x -
          σSq / (N : ℝ)) /
        √(trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  intro y π σSq
  have hgw := tendstoInDistribution_mul_greenwoodVar hmono hZ hΔ hindep hident hx hcov hy_sub
  have hest_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦ (N : ℝ) ^ 3 *
      trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) P := fun N ↦
    aemeasurable_const.mul (aemeasurable_trueGreenwoodVarEst_grid hmono hZ hΔ hident hx hcov N)
  have hest_prob :=
    tendsto_prob_mul_cube_trueGreenwoodVarEst hmono hZ hΔ hindep hident hx hcov hy_sub
  have hZ_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨trueGreenwoodAsympVar y π, hvar_pos.le⟩)
      (gaussianReal 0 (NNReal.mk (trueGreenwoodAsympVar y π)
        (trueGreenwoodAsympVar_nonneg hmono hZ hΔ))) := HasLaw.id
  have hite := tendstoInDistribution_ite_pos_div_sqrt_gaussianReal hvar_pos hgw hZ_law
    hest_meas hest_prob (HasLaw.id (μ := gaussianReal 0 1))
  have hcongr_ev : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ if 0 < (N : ℝ) ^ 3 * trueGreenwoodVarEst
          (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x then
        (√(N : ℝ) * ((N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω)
          (fun i : Fin N ↦ Δ i ω) x - σSq)) /
        √((N : ℝ) ^ 3 * trueGreenwoodVarEst
          (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x)
        else 0) =ᵐ[P]
      fun ω ↦ (greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq / (N : ℝ)) /
        √(trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ .of_forall fun ω ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hnn := trueGreenwoodVarEst_nonneg
      (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · simp [← h0]
    · have hmpos : 0 < (N : ℝ) ^ 3 * trueGreenwoodVarEst
          (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x := mul_pos (pow_pos hNpos 3) hpos
      have hsqrt_eq : √((N : ℝ) ^ 3 * trueGreenwoodVarEst
          (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) =
          (N : ℝ) * √(N : ℝ) *
            √(trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) := by
        rw [Real.sqrt_mul (pow_nonneg hNpos.le 3),
          show (N : ℝ) ^ 3 = (N : ℝ) ^ 2 * (N : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le]
      dsimp only
      rw [ite_eq_left hmpos, hsqrt_eq]
      have hsr := Real.sqrt_pos.mpr hpos
      field_simp [hNpos.ne', hsqrt_pos.ne', hsr.ne']
  have hrhs_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ (greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x -
          σSq / (N : ℝ)) /
        √(trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x)) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp_rw [greenwoodVar_of_isEmpty, trueGreenwoodVarEst_of_isEmpty, Real.sqrt_zero, div_zero]
      exact aemeasurable_const
    · exact ((aemeasurable_greenwoodVar_grid hmono hZ hΔ hident hx hcov
          (Nat.pos_of_ne_zero hN0)).sub_const _).div
        (Real.continuous_sqrt.measurable.comp_aemeasurable
          (aemeasurable_trueGreenwoodVarEst_grid hmono hZ hΔ hident hx hcov N))
  exact hite.congr' hrhs_meas hcongr_ev .rfl

/-- Repaired Corollary 1 (`\label{eq:ci}`, `Measure.real` form): whenever
`0 < trueGreenwoodAsympVar y π` and `α ∈ (0, 1)`, the repaired two-sided Wald confidence interval
`repairedGreenwoodWaldCI` achieves exact asymptotic coverage `1 - α` for the asymptotic variance
`trueGreenwoodScale y π / N`. -/
theorem tendsto_prob_mem_repairedGreenwoodWaldCI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x α : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j)
    (hvar_pos : 0 < trueGreenwoodAsympVar (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let σSq : ℝ := trueGreenwoodScale y π
    Tendsto (fun N : ℕ ↦ P.real {ω | σSq / (N : ℝ) ∈
      repairedGreenwoodWaldCI (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x α})
      atTop (𝓝 (1 - α)) := by
  intro y π σSq
  have hgw := tendstoInDistribution_mul_greenwoodVar hmono hZ hΔ hindep hident hx hcov hy_sub
  have hr : ∀ᶠ N : ℕ in atTop, 0 < √(N : ℝ) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)⟩
  have hZ_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (NNReal.mk (trueGreenwoodAsympVar y π) hvar_pos.le))
      (gaussianReal 0 (NNReal.mk (trueGreenwoodAsympVar y π)
        (trueGreenwoodAsympVar_nonneg hmono hZ hΔ))) := HasLaw.id
  have hse_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦ (N : ℝ) ^ 2 *
      trueGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) P := fun N ↦
    aemeasurable_const.mul (aemeasurable_trueGreenwoodVarEst_grid hmono hZ hΔ hident hx hcov N)
  have hse_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ ↦
      P {ω | ε < |(√(N : ℝ)) ^ 2 * ((N : ℝ) ^ 2 * trueGreenwoodVarEst
        (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) - trueGreenwoodAsympVar y π|})
      atTop (𝓝 0) := by
    intro ε hε
    refine (tendsto_prob_mul_cube_trueGreenwoodVarEst hmono hZ hΔ hindep hident hx hcov hy_sub
      ε hε).congr fun N ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    rw [Real.sq_sqrt (Nat.cast_nonneg N), ← mul_assoc, ← pow_succ']
  have hcov_wald := tendsto_prob_mem_waldConfidenceInterval hvar_pos hr hgw hZ_law hse_meas
    hse_prob hα
  refine hcov_wald.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  congr 2; ext ω
  rw [mem_repairedGreenwoodWaldCI_iff, mem_waldConfidenceInterval_iff,
    Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq hNpos.le]
  have hest :
      |(N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq| =
        (N : ℝ) *
          |greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - σSq / (N : ℝ)| := by
    conv_lhs => rw [← mul_div_cancel₀ σSq hNpos.ne']
    rw [← mul_sub, abs_mul, abs_of_pos hNpos]
  rw [hest, mul_left_comm ((gaussianReal 0 1).quantile (1 - α / 2)) (N : ℝ) _,
    mul_le_mul_iff_right₀ hNpos]

/-- Repaired Corollary 1 (`\label{eq:ci}`, `ℝ≥0∞` measure form). -/
theorem tendsto_measure_mem_repairedGreenwoodWaldCI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x α : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j)
    (hvar_pos : 0 < trueGreenwoodAsympVar (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let σSq : ℝ := trueGreenwoodScale y π
    Tendsto (fun N : ℕ ↦ P {ω | σSq / (N : ℝ) ∈
      repairedGreenwoodWaldCI (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x α})
      atTop (𝓝 (ENNReal.ofReal (1 - α))) :=
  (ENNReal.tendsto_ofReal
    (tendsto_prob_mem_repairedGreenwoodWaldCI hmono hZ hΔ hindep hident hx hcov hy_sub
      hvar_pos hα)).congr fun _ ↦ MeasureTheory.ofReal_measureReal

end StudentizedAndRepairedCI

section IntendedDomainNonVacuityWitness

private lemma tsiatisIndepLaw_zero_sub_one (x : ℝ) (hx : x = 1 ∨ x = 2) :
    (tsiatisIndepLaw : Measure (ℝ × ℝ)).real
      {p : ℝ × ℝ | min p.1 p.2 = x ∧ decide (p.1 ≤ p.2) = true} =
      if x = 1 then 1 / 3 else 2 / 9 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | min p.1 p.2 = x ∧ decide (p.1 ≤ p.2) = true}
  have hm : MeasurableSet S := by
    have heq : S = {p : ℝ × ℝ | min p.1 p.2 = x} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p; simp [S, decide_eq_true_eq]
    rw [heq]
    exact (measurableSet_eq.preimage (measurable_fst.min measurable_snd)).inter
      (measurableSet_le measurable_fst measurable_snd)
  change (tsiatisIndepLaw : Measure (ℝ × ℝ)).real S = if x = 1 then 1 / 3 else 2 / 9
  rw [measureReal_def, tsiatisIndepLaw_eq_sum]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  rcases hx with rfl | rfl
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∉ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∉ S := by simp [S]; norm_num
    have h31 : ((3 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∉ S := by simp [S]; norm_num
    have h33 : ((3 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    simp only [Set.indicator_of_mem h11, Set.indicator_of_mem h12, Set.indicator_of_mem h13,
      Set.indicator_of_notMem h21, Set.indicator_of_notMem h22, Set.indicator_of_notMem h23,
      Set.indicator_of_notMem h31, Set.indicator_of_notMem h32, Set.indicator_of_notMem h33,
      Pi.one_apply, mul_one, mul_zero, add_zero]
    norm_num [ENNReal.toReal_add]
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∉ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∈ S := by simp [S]; norm_num
    have h31 : ((3 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∉ S := by simp [S]; norm_num
    have h33 : ((3 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    simp only [Set.indicator_of_notMem h11, Set.indicator_of_notMem h12,
      Set.indicator_of_notMem h13, Set.indicator_of_notMem h21, Set.indicator_of_mem h22,
      Set.indicator_of_mem h23, Set.indicator_of_notMem h31, Set.indicator_of_notMem h32,
      Set.indicator_of_notMem h33, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    norm_num [ENNReal.toReal_add]

private lemma tsiatisIndepLaw_atRisk (u : ℝ) (hu : u = 1 ∨ u = 2) :
    (tsiatisIndepLaw : Measure (ℝ × ℝ)).real {p : ℝ × ℝ | u ≤ min p.1 p.2} =
      if u = 1 then 1 else 4 / 9 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | u ≤ min p.1 p.2}
  have hm : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_fst.min measurable_snd)
  change (tsiatisIndepLaw : Measure (ℝ × ℝ)).real S = if u = 1 then 1 else 4 / 9
  rw [measureReal_def, tsiatisIndepLaw_eq_sum]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  rcases hu with rfl | rfl
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    have h31 : ((3 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h33 : ((3 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    simp only [Set.indicator_of_mem h11, Set.indicator_of_mem h12, Set.indicator_of_mem h13,
      Set.indicator_of_mem h21, Set.indicator_of_mem h22, Set.indicator_of_mem h23,
      Set.indicator_of_mem h31, Set.indicator_of_mem h32, Set.indicator_of_mem h33,
      Pi.one_apply, mul_one]
    norm_num [ENNReal.toReal_add]
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∉ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∈ S := by simp [S]; norm_num
    have h31 : ((3 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∈ S := by simp [S]; norm_num
    have h33 : ((3 : ℝ), (3 : ℝ)) ∈ S := by simp [S]; norm_num
    simp only [Set.indicator_of_notMem h11, Set.indicator_of_notMem h12,
      Set.indicator_of_notMem h13, Set.indicator_of_notMem h21, Set.indicator_of_mem h22,
      Set.indicator_of_mem h23, Set.indicator_of_notMem h31, Set.indicator_of_mem h32,
      Set.indicator_of_mem h33, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    norm_num [ENNReal.toReal_add]

/-- Concrete intended-domain non-vacuity witness on i.i.d. censored draws from `tsiatisIndepLaw`
over the grid `t = ![1, 2]` with horizon `x = 2`: all joint hypotheses of Theorem 2 and
Corollary 1 hold simultaneously (including `0 < trueGreenwoodAsympVar y π` and nontrivial
censoring `y 0 - π 0 = 2/3`, `y 1 - π 1 = 2/9`, `S = 1/3`, `trueGreenwoodScale = 11/36`), yielding
nondegenerate asymptotic normality and `95%` confidence interval coverage. -/
theorem exists_main_theorems_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool),
      let t : Fin 2 → ℝ := ![1, 2]
      StrictMono t ∧
      Measurable (Z 0) ∧ Measurable (Δ 0) ∧
      iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P) ∧
      (∀ j, t j ≤ 2) ∧
      (∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ 2 → Z 0 ω ∈ Set.range t) ∧
      (∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) ∧
      0 < trueGreenwoodAsympVar (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) ∧
      Tendsto (fun N : ℕ ↦ P.real {ω |
        trueGreenwoodScale (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) / (N : ℝ) ∈
          repairedGreenwoodWaldCI (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) 2 (1 / 20)})
        atTop (𝓝 (1 - (1 / 20 : ℝ))) := by
  let Ω := ℕ → ℝ × ℝ
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ tsiatisIndepLaw
  let Z : ℕ → Ω → ℝ := fun i ω ↦ censoredTime Prod.fst Prod.snd (ω i)
  let Δ : ℕ → Ω → Bool := fun i ω ↦ eventIndicator Prod.fst Prod.snd (ω i)
  let t : Fin 2 → ℝ := ![1, 2]
  have hmono : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hZ0 : Measurable (Z 0) :=
    (measurable_censoredTime measurable_fst measurable_snd).comp (measurable_pi_apply 0)
  have hΔ0 : Measurable (Δ 0) :=
    (measurable_eventIndicator measurable_fst measurable_snd).comp (measurable_pi_apply 0)
  have hmap : ∀ i : ℕ, P.map (fun ω : Ω ↦ ω i) = tsiatisIndepLaw :=
    fun i ↦ Measure.infinitePi_map_eval (fun _ ↦ tsiatisIndepLaw) i
  have hobs_eq : (fun i ω ↦ (Z i ω, Δ i ω)) =
      fun i ω ↦ censoredObs Prod.fst Prod.snd (ω i) := by
    ext i ω <;> simp [Z, Δ, censoredObs_apply]
  have hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P := by
    rw [hobs_eq]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ tsiatisIndepLaw)
      (X := fun _ p ↦ censoredObs Prod.fst Prod.snd p)
      (fun _ ↦ measurable_censoredObs measurable_fst measurable_snd)
  have hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P :=
    fun i ↦ by
      have h0 : (fun ω ↦ (Z 0 ω, Δ 0 ω)) = fun ω ↦ censoredObs Prod.fst Prod.snd (ω 0) :=
        funext fun ω ↦ (censoredObs_apply Prod.fst Prod.snd (ω 0)).symm
      have hi : (fun ω ↦ (Z i ω, Δ i ω)) = fun ω ↦ censoredObs Prod.fst Prod.snd (ω i) :=
        funext fun ω ↦ (censoredObs_apply Prod.fst Prod.snd (ω i)).symm
      rw [h0, hi]
      refine ⟨(measurable_censoredObs measurable_fst measurable_snd).comp
          (measurable_pi_apply i) |>.aemeasurable,
        (measurable_censoredObs measurable_fst measurable_snd).comp
          (measurable_pi_apply 0) |>.aemeasurable, ?_⟩
      change P.map ((censoredObs Prod.fst Prod.snd) ∘ fun ω : Ω ↦ ω i) =
        P.map ((censoredObs Prod.fst Prod.snd) ∘ fun ω : Ω ↦ ω 0)
      rw [← AEMeasurable.map_map_of_aemeasurable
          (measurable_censoredObs measurable_fst measurable_snd).aemeasurable
          (measurable_pi_apply i).aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable
          (measurable_censoredObs measurable_fst measurable_snd).aemeasurable
          (measurable_pi_apply 0).aemeasurable,
        hmap i, hmap 0]
  have hx : ∀ j, t j ≤ 2 := fun j ↦ by fin_cases j <;> norm_num [t]
  have hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ 2 → Z 0 ω ∈ Set.range t := by
    have hnull0 := tsiatisLaws_compl_grid_eq_zero.1
    have hpre : P {ω : Ω | ¬ (Δ 0 ω = true → Z 0 ω ≤ 2 → Z 0 ω ∈ Set.range t)} = 0 := by
      refine measure_mono_null (t := (fun ω : Ω ↦ ω 0) ⁻¹' ({1, 2, 3} ×ˢ {1, 2, 3})ᶜ)
        (fun ω hω ↦ ?_) ?_
      · simp only [Set.mem_ofPred_eq, not_imp] at hω
        obtain ⟨hδ, hZle, hnot⟩ := hω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rintro ⟨(h1 | h1 | h1), (h2 | h2 | h2)⟩
        · exact hnot ⟨0, by simp [Z, censoredTime_apply, h1, h2, t]⟩
        · exact hnot ⟨0, by simp [Z, censoredTime_apply, h1, h2, t]⟩
        · exact hnot ⟨0, by simp [Z, censoredTime_apply, h1, h2, t]⟩
        · simp [Δ, eventIndicator_apply, h1, h2] at hδ
        · exact hnot ⟨1, by simp [Z, censoredTime_apply, h1, h2, t]⟩
        · exact hnot ⟨1, by simp [Z, censoredTime_apply, h1, h2, t]; norm_num⟩
        · norm_num [Δ, eventIndicator_apply, h1, h2] at hδ
        · norm_num [Δ, eventIndicator_apply, h1, h2] at hδ
        · norm_num [Z, censoredTime_apply, h1, h2] at hZle
      · rw [← Measure.map_apply (measurable_pi_apply 0)
            (((Set.toFinite ({1, 2, 3} : Set ℝ)).measurableSet.prod
              (Set.toFinite ({1, 2, 3} : Set ℝ)).measurableSet).compl),
          hmap 0]
        exact hnull0
    exact ae_iff.mpr hpre
  have hy_vals : atRiskProb t (Z 0) P = ![1, 4 / 9] := by
    ext j
    rw [atRiskProb_def]
    have hpre : {ω : Ω | t j ≤ Z 0 ω} = (fun ω : Ω ↦ ω 0) ⁻¹' {p : ℝ × ℝ | t j ≤ min p.1 p.2} := by
      ext ω; simp [Z, censoredTime_apply]
    have hm_set : MeasurableSet {p : ℝ × ℝ | t j ≤ min p.1 p.2} :=
      measurableSet_le measurable_const (measurable_fst.min measurable_snd)
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hm_set, hmap 0]
    fin_cases j
    · simpa [t] using tsiatisIndepLaw_atRisk 1 (Or.inl rfl)
    · simpa [t] using tsiatisIndepLaw_atRisk 2 (Or.inr rfl)
  have hπ_vals : eventProb t (Z 0) (Δ 0) P = ![1 / 3, 2 / 9] := by
    ext j
    rw [eventProb_def]
    have hpre : {ω : Ω | Z 0 ω = t j ∧ Δ 0 ω = true} =
        (fun ω : Ω ↦ ω 0) ⁻¹' {p : ℝ × ℝ | min p.1 p.2 = t j ∧ decide (p.1 ≤ p.2) = true} := by
      ext ω; simp [Z, Δ, censoredTime_apply, eventIndicator_apply]
    have hm_set :
        MeasurableSet {p : ℝ × ℝ | min p.1 p.2 = t j ∧ decide (p.1 ≤ p.2) = true} := by
      have heq : {p : ℝ × ℝ | min p.1 p.2 = t j ∧ decide (p.1 ≤ p.2) = true} =
          {p : ℝ × ℝ | min p.1 p.2 = t j} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
        ext p; simp [decide_eq_true_eq]
      rw [heq]
      exact (measurableSet_eq.preimage (measurable_fst.min measurable_snd)).inter
        (measurableSet_le measurable_fst measurable_snd)
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hm_set, hmap 0]
    fin_cases j
    · simpa [t] using tsiatisIndepLaw_zero_sub_one 1 (Or.inl rfl)
    · simpa [t] using tsiatisIndepLaw_zero_sub_one 2 (Or.inr rfl)
  have hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j := by
    intro j; rw [hy_vals, hπ_vals]; fin_cases j <;> norm_num
  have hvar_pos :
      0 < trueGreenwoodAsympVar (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) := by
    rw [hy_vals, hπ_vals, trueGreenwoodAsympVar_def]
    have hS : trueSurvival (![1, 4 / 9] : Fin 2 → ℝ) ![1 / 3, 2 / 9] = 1 / 3 := by
      rw [trueSurvival_def, Fin.prod_univ_two]
      change (1 - (1 / 3 : ℝ) / 1) * (1 - (2 / 9 : ℝ) / (4 / 9)) = 1 / 3
      norm_num
    have hW : trueGreenwoodSum (![1, 4 / 9] : Fin 2 → ℝ) ![1 / 3, 2 / 9] = 11 / 4 := by
      rw [trueGreenwoodSum_def, Fin.sum_univ_two]
      change (1 / 3 : ℝ) / (1 * (1 - 1 / 3)) + (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) = 11 / 4
      norm_num
    have hG : trueGreenwoodScale (![1, 4 / 9] : Fin 2 → ℝ) ![1 / 3, 2 / 9] = 11 / 36 := by
      rw [trueGreenwoodScale_def, hS, hW]; norm_num
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      greenwoodScaleGrad_inl, greenwoodScaleGrad_inr, survCovMatrix_inl_inl,
      survCovMatrix_inl_inr, survCovMatrix_inr_inl, survCovMatrix_inr_inr, hS, hG]
    change (2 * (11 / 36 : ℝ) * (1 / 3) / (1 * (1 - 1 / 3)) +
          (1 / 3) ^ 2 * (1 / 1 ^ 2 - 1 / (1 - 1 / 3) ^ 2)) *
        ((1 - 1 * 1) * (2 * (11 / 36) * (1 / 3) / (1 * (1 - 1 / 3)) +
            (1 / 3) ^ 2 * (1 / 1 ^ 2 - 1 / (1 - 1 / 3) ^ 2)) +
          (4 / 9 - 1 * (4 / 9)) * (2 * (11 / 36) * (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) +
            (1 / 3) ^ 2 * (1 / (4 / 9) ^ 2 - 1 / (4 / 9 - 2 / 9) ^ 2)) +
          ((1 / 3 - 1 * (1 / 3)) * (-2 * (11 / 36) / (1 - 1 / 3) + (1 / 3) ^ 2 / (1 - 1 / 3) ^ 2) +
            (2 / 9 - 1 * (2 / 9)) *
              (-2 * (11 / 36) / (4 / 9 - 2 / 9) + (1 / 3) ^ 2 / (4 / 9 - 2 / 9) ^ 2))) +
      (2 * (11 / 36) * (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) +
          (1 / 3) ^ 2 * (1 / (4 / 9) ^ 2 - 1 / (4 / 9 - 2 / 9) ^ 2)) *
        ((4 / 9 - 4 / 9 * 1) * (2 * (11 / 36) * (1 / 3) / (1 * (1 - 1 / 3)) +
            (1 / 3) ^ 2 * (1 / 1 ^ 2 - 1 / (1 - 1 / 3) ^ 2)) +
          (4 / 9 - 4 / 9 * (4 / 9)) * (2 * (11 / 36) * (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) +
            (1 / 3) ^ 2 * (1 / (4 / 9) ^ 2 - 1 / (4 / 9 - 2 / 9) ^ 2)) +
          ((0 - 4 / 9 * (1 / 3)) * (-2 * (11 / 36) / (1 - 1 / 3) + (1 / 3) ^ 2 / (1 - 1 / 3) ^ 2) +
            (2 / 9 - 4 / 9 * (2 / 9)) *
              (-2 * (11 / 36) / (4 / 9 - 2 / 9) + (1 / 3) ^ 2 / (4 / 9 - 2 / 9) ^ 2))) +
      ((-2 * (11 / 36) / (1 - 1 / 3) + (1 / 3) ^ 2 / (1 - 1 / 3) ^ 2) *
        ((1 / 3 - 1 / 3 * 1) * (2 * (11 / 36) * (1 / 3) / (1 * (1 - 1 / 3)) +
            (1 / 3) ^ 2 * (1 / 1 ^ 2 - 1 / (1 - 1 / 3) ^ 2)) +
          (0 - 1 / 3 * (4 / 9)) * (2 * (11 / 36) * (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) +
            (1 / 3) ^ 2 * (1 / (4 / 9) ^ 2 - 1 / (4 / 9 - 2 / 9) ^ 2)) +
          ((1 / 3 - 1 / 3 * (1 / 3)) *
              (-2 * (11 / 36) / (1 - 1 / 3) + (1 / 3) ^ 2 / (1 - 1 / 3) ^ 2) +
            (0 - 1 / 3 * (2 / 9)) *
              (-2 * (11 / 36) / (4 / 9 - 2 / 9) + (1 / 3) ^ 2 / (4 / 9 - 2 / 9) ^ 2))) +
      (-2 * (11 / 36) / (4 / 9 - 2 / 9) + (1 / 3) ^ 2 / (4 / 9 - 2 / 9) ^ 2) *
        ((2 / 9 - 2 / 9 * 1) * (2 * (11 / 36) * (1 / 3) / (1 * (1 - 1 / 3)) +
            (1 / 3) ^ 2 * (1 / 1 ^ 2 - 1 / (1 - 1 / 3) ^ 2)) +
          (2 / 9 - 2 / 9 * (4 / 9)) * (2 * (11 / 36) * (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) +
            (1 / 3) ^ 2 * (1 / (4 / 9) ^ 2 - 1 / (4 / 9 - 2 / 9) ^ 2)) +
          ((0 - 2 / 9 * (1 / 3)) * (-2 * (11 / 36) / (1 - 1 / 3) + (1 / 3) ^ 2 / (1 - 1 / 3) ^ 2) +
            (2 / 9 - 2 / 9 * (2 / 9)) *
              (-2 * (11 / 36) / (4 / 9 - 2 / 9) + (1 / 3) ^ 2 / (4 / 9 - 2 / 9) ^ 2)))) > 0
    norm_num
  have hci := tendsto_prob_mem_repairedGreenwoodWaldCI hmono hZ0 hΔ0 hindep hident hx hcov
    hy_sub hvar_pos (by norm_num : (1 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  exact ⟨Ω, inferInstance, P, inferInstance, Z, Δ, hmono, hZ0, hΔ0, hindep, hident, hx, hcov,
    hy_sub, hvar_pos, hci⟩

end IntendedDomainNonVacuityWitness

end Papers.arxiv_2406_07994
