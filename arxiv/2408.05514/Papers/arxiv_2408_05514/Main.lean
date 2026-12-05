module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.NullWitnesses
public import Papers.arxiv_2408_05514.SigmaConsistency
public import Papers.arxiv_2408_05514.T1Normal
public import Papers.arxiv_2408_05514.T2Normal

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Main Asymptotic Normality and Level Calibration Theorem

Combines the sample-split asymptotic normality of `T_{n,1} / σ_{n,1}` (`prop:T1`), the
small- and large-stable-rank asymptotics of `T_{n,2}` (`prop:T2smallr`, `prop:T2larger`), and
the ratio consistency of `σ̂_n / σ_n` (`prop:rho`) to prove Proposition B.1 (`prop:T`, `eq:T`)
and Theorem 1 (`thm:main`) under the elliptical null array model and standard Lean axioms.

## Main declarations

* `testStatT_eq_sub`: exact sample-split decomposition `T_n = T_{n,1} - T_{n,2}`.
* `tendstoInDistribution_testStatT_div_sigmaParam`: Proposition B.1 (`prop:T`, `eq:T`),
  `T_n / σ_n ⇒ N(0, 1)`.
* `tendstoInDistribution_testStatT_div_hatSigma`: Theorem 1 (`thm:main`), studentized CLT
  `T_n / σ̂_n ⇒ N(0, 1)`.
* `tendsto_prob_rejectionEvent`: Theorem 1 (`thm:main`), asymptotic level calibration
  `P_k(R_n(α)) → α` for every `α ∈ (0, 1)`.
* `main_asymptotic_normality_and_level`: combined statement of Theorem 1 (`thm:main`).
* `exists_main_theorem_correlated_smallRank_witness`,
  `exists_main_theorem_identity_largeRank_witness`: joint-hypothesis non-vacuity realizations of
  Theorem 1 in both the small and diverging stable-rank regimes.

## Source correspondence

Formalizes Section 3 Theorem 1 (`thm:main`) and Appendix B Proposition B.1 (`prop:T`, `eq:T`) of
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None for the results formalized in this file.
-/

public section
noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_05514

section SampleSplitAndWeights

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- Exact algebraic sample-split decomposition `T_n = T_{n,1} - T_{n,2}` (Appendix B, `app:T`). -/
theorem testStatT_eq_sub {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') {m q : ℕ}
    (M : Matrix (Fin q) (Fin q) ℝ) (X₀ : Ω' → EuclideanSpace ℝ (Fin q))
    (x : Fin m → EuclideanSpace ℝ (Fin q)) :
    testStatT x = testStatT1 Q M X₀ x - testStatT2 Q M X₀ x := by
  rw [testStatT_def, testStatT1_def, testStatT2_def]
  ring

private lemma sigmaParam_pos (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    0 < sigmaParam (S k) := by
  rw [sigmaParam_def, sigmaSq_def]
  have h1 := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
  have h2 := sigmaSq2_nonneg (h.sigma_posSemidef k)
  exact Real.sqrt_pos.mpr (by linarith)

private lemma sigmaSq1_pos (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    0 < sigmaSq1 (S k) :=
  lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))

private lemma sigmaSq2_pos (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    0 < sigmaSq2 (S k) := by
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
  have hnu1 := hnu.1
  have hnu2 := hnu.2.1
  have hnu4 := hnu.2.2
  have hden : 0 < (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 := by positivity
  rw [sigmaSq2_def, divOne_of_ne_zero hden.ne']
  positivity

/-- The standardized first-half statistic `T_{n,1} / σ_{n,1}` and second-half statistic
`T_{n,2} / σ_{n,2}` are independent under `P k`. -/
private lemma indepFun_testStatT1_testStatT2 (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    IndepFun
      (fun ω ↦ testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) / √(sigmaSq1 (S k)))
      (fun ω ↦ testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) / √(sigmaSq2 (S k))) (P k) := by
  let ext1 : (firstHalf (n k) → EuclideanSpace ℝ (Fin (p k))) →
      (Fin (n k) → EuclideanSpace ℝ (Fin (p k))) :=
    fun y i ↦ if hi : i ∈ firstHalf (n k) then y ⟨i, hi⟩ else 0
  let ext2 : (secondHalf (n k) → EuclideanSpace ℝ (Fin (p k))) →
      (Fin (n k) → EuclideanSpace ℝ (Fin (p k))) :=
    fun y i ↦ if hi : i ∈ secondHalf (n k) then y ⟨i, hi⟩ else 0
  have hext1_meas : Measurable ext1 := by
    refine Measurable.of_eval (fun i ↦ ?_)
    by_cases hi : i ∈ firstHalf (n k)
    · simpa only [ext1, hi, ↓reduceDIte] using measurable_pi_apply (⟨i, hi⟩ : firstHalf (n k))
    · simpa only [ext1, hi, ↓reduceDIte] using measurable_const
  have hext2_meas : Measurable ext2 := by
    refine Measurable.of_eval (fun i ↦ ?_)
    by_cases hi : i ∈ secondHalf (n k)
    · simpa only [ext2, hi, ↓reduceDIte] using measurable_pi_apply (⟨i, hi⟩ : secondHalf (n k))
    · simpa only [ext2, hi, ↓reduceDIte] using measurable_const
  let g1 : (firstHalf (n k) → EuclideanSpace ℝ (Fin (p k))) → ℝ := fun y ↦
    testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (ext1 y) / √(sigmaSq1 (S k))
  let g2 : (secondHalf (n k) → EuclideanSpace ℝ (Fin (p k))) → ℝ := fun y ↦
    testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (ext2 y) / √(sigmaSq2 (S k))
  have hg1_meas : Measurable g1 :=
    ((measurable_testStatT1 (P k) (S k) _).comp hext1_meas).div_const _
  have hg2_meas : Measurable g2 :=
    ((measurable_testStatT2 (P k) (S k) _).comp hext2_meas).div_const _
  have hcomp := (h.indepFun_firstHalf_secondHalf_obsVec k).comp hg1_meas hg2_meas
  have heq1 : g1 ∘ (fun ω (i : firstHalf (n k)) ↦ obsVec S u ξ k i.1 ω) =
      fun ω ↦ testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) / √(sigmaSq1 (S k)) := by
    ext ω
    dsimp only [Function.comp_apply, g1]
    congr 1
    rw [testStatT1_def, testStatT1_def]
    congr 2
    rw [tildeKappa_def, tildeKappa_def]
    congr 3
    apply Finset.sum_congr rfl
    intro j _
    rw [tildeKappaJ_def, tildeKappaJ_def]
    have hsum4 : (∑ i ∈ firstHalf (n k),
        ext1 (fun i : firstHalf (n k) ↦ obsVec S u ξ k i.1 ω) i j ^ 4) =
        ∑ i ∈ firstHalf (n k), sampleArr S u ξ k ω i j ^ 4 :=
      Finset.sum_congr rfl fun i hi ↦ by simp only [ext1, hi, ↓reduceDIte, sampleArr_apply]
    have hcov : sampleCovFirst (ext1 (fun i : firstHalf (n k) ↦ obsVec S u ξ k i.1 ω)) j j =
        sampleCovFirst (sampleArr S u ξ k ω) j j := by
      rw [sampleCovFirst_apply, sampleCovFirst_apply]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [ext1, hi, ↓reduceDIte, sampleArr_apply]
    rw [hsum4, hcov]
  have heq2 : g2 ∘ (fun ω (i : secondHalf (n k)) ↦ obsVec S u ξ k i.1 ω) =
      fun ω ↦ testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) / √(sigmaSq2 (S k)) := by
    ext ω
    dsimp only [Function.comp_apply, g2]
    congr 1
    rw [testStatT2_def, testStatT2_def]
    congr 2
    rw [checkKappa_def, checkKappa_def]
    have hcov : sampleCovSecond (ext2 (fun i : secondHalf (n k) ↦ obsVec S u ξ k i.1 ω)) =
        sampleCovSecond (sampleArr S u ξ k ω) := by
      ext j l
      rw [sampleCovSecond_apply, sampleCovSecond_apply]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [ext2, hi, ↓reduceDIte, sampleArr_apply]
    have hvar : checkVarSqNorm (ext2 (fun i : secondHalf (n k) ↦ obsVec S u ξ k i.1 ω)) =
        checkVarSqNorm (sampleArr S u ξ k ω) := by
      rw [checkVarSqNorm_def, checkVarSqNorm_def, pairSampleVar_def, pairSampleVar_def]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun i' hi' ↦ ?_
      have hi'_mem : i' ∈ secondHalf (n k) := (Finset.mem_filter.mp hi').1
      simp only [ext2, hi, hi'_mem, ↓reduceDIte, sampleArr_apply]
    rw [hcov, hvar]
  rwa [heq1, heq2] at hcomp

/-- When `r(S_k) / √p_k → ∞`, the second variance component satisfies `σ_{n,2}² → 0` and hence
`σ_{n,1} / σ_n → 1`. -/
private lemma tendsto_sigmaSq1_div_sigmaParam_largeRank
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ √(sigmaSq1 (S k)) / sigmaParam (S k)) atTop (𝓝 1) := by
  have hsig2_zero : Tendsto (fun k ↦ sigmaSq2 (S k)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ 24 / (stableRank (S k) / √(p k : ℝ)) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k ↦ (stableRank (S k) / √(p k : ℝ)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp hlarge
      have hmul : Tendsto (fun k ↦ 24 * ((stableRank (S k) / √(p k : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_inv_atTop_zero.comp hsq).const_mul (24 : ℝ)
      exact hmul.congr fun k ↦ (div_eq_mul_inv _ _).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun k ↦ sigmaSq2_nonneg (h.sigma_posSemidef k)) ?_
    filter_upwards [hlarge.eventually_gt_atTop 0] with k hpos
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
    have hnu1 := hnu.1
    have hnu2 := hnu.2.1
    have hnu4_le : nu (S k) 4 ≤ nu (S k) 2 ^ 2 := nu_four_le_nu_two_sq (h.sigma_posSemidef k)
    have hden_pos : 0 < (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 := by positivity
    rw [sigmaSq2_def, divOne_of_ne_zero hden_pos.ne', stableRank_def, divOne_of_ne_zero hnu2.ne']
    have hsr_sq : ((nu (S k) 1 ^ 2 / nu (S k) 2) / √(p k : ℝ)) ^ 2 =
        nu (S k) 1 ^ 4 / (nu (S k) 2 ^ 2 * (p k : ℝ)) := by
      rw [div_pow, div_pow, Real.sq_sqrt hp_pos.le, div_div]; ring
    rw [hsr_sq]
    have hnum_le : 8 * (p k : ℝ) * (2 * nu (S k) 4 + nu (S k) 2 ^ 2) ≤
        24 * (p k : ℝ) * nu (S k) 2 ^ 2 := by nlinarith
    have hden_ge : nu (S k) 1 ^ 4 ≤ (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 := by
      have : nu (S k) 1 ^ 2 ≤ nu (S k) 1 ^ 2 + 2 * nu (S k) 2 := by linarith
      nlinarith [sq_nonneg (nu (S k) 1)]
    calc 8 * (p k : ℝ) * (2 * nu (S k) 4 + nu (S k) 2 ^ 2) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2
        ≤ 24 * (p k : ℝ) * nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 24 / (nu (S k) 1 ^ 4 / (nu (S k) 2 ^ 2 * (p k : ℝ))) := by
          field_simp [hnu1.ne', hnu2.ne', hp_pos.ne']
  have hrat_zero : Tendsto (fun k ↦ sigmaSq2 (S k) / sigmaSq1 (S k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ div_nonneg (sigmaSq2_nonneg (h.sigma_posSemidef k))
      (sigmaSq1_nonneg (S k))) (fun k ↦ ?_)
      (by simpa only [zero_div] using hsig2_zero.div_const (8 / 3 : ℝ))
    exact div_le_div_of_nonneg_left (sigmaSq2_nonneg (h.sigma_posSemidef k))
      (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
  have hinv_sq : Tendsto (fun k ↦ 1 + sigmaSq2 (S k) / sigmaSq1 (S k)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrat_zero
  have hratio : Tendsto (fun k ↦ sigmaSq1 (S k) / sigmaSq (S k)) atTop (𝓝 1) := by
    have h1 := hinv_sq.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr fun k ↦ ?_
    have hs1 : sigmaSq1 (S k) ≠ 0 := (sigmaSq1_pos h k).ne'
    have hs_pos : 0 < sigmaSq (S k) := by
      rw [sigmaSq_def]; linarith [sigmaSq1_pos h k, sigmaSq2_nonneg (h.sigma_posSemidef k)]
    have hs : sigmaSq (S k) ≠ 0 := hs_pos.ne'
    rw [sigmaSq_def]; field_simp [hs1, hs]
  have hsqrt := hratio.sqrt
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  rw [Real.sqrt_div (sigmaSq1_nonneg (S k)), sigmaParam_def]

end SampleSplitAndWeights

/-! ### 2. Independent Gaussian Linear Combination via Characteristic Functions -/

section IndependentGaussianCombination

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ min 2 |θ| := by
  refine le_min ?_ ?_
  · calc ‖Complex.exp ((θ : ℂ) * I) - 1‖
        ≤ ‖Complex.exp ((θ : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  · have hbound : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
      have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * I))
          (I * Complex.exp ((s : ℂ) * I)) s := fun s ↦ by
        have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * I) (1 * I) s :=
          (HasDerivAt.ofReal_comp (hasDerivAt_id s)).mul_const I
        simpa [mul_comm] using hid.cexp
      have hlip : ∀ s : ℝ, ‖I * Complex.exp ((s : ℂ) * I)‖ ≤ 1 := fun s ↦ by
        rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r : ℝ ↦ Complex.exp ((r : ℂ) * I))
        (f' := fun r : ℝ ↦ I * Complex.exp ((r : ℂ) * I))
        (s := Set.univ) (fun s _ ↦ (hderiv s).hasDerivWithinAt) (fun s _ ↦ hlip s)
        convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
      simpa [Real.norm_eq_abs] using hmv
    exact hbound

private lemma tendsto_charFun_of_tendstoInDistribution_mul_weight
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {A : ∀ k, Ω k → ℝ} {w : ℕ → ℝ} {a t : ℝ}
    (hA : TendstoInDistribution A atTop id P (gaussianReal 0 1))
    (hw : Tendsto w atTop (𝓝 a)) :
    Tendsto (fun k ↦ charFun ((P k).map (A k)) (w k * t)) atTop
      (𝓝 (charFun (gaussianReal 0 1) (a * t))) := by
  have hA_char : Tendsto (fun k ↦ charFun ((P k).map (A k)) (a * t)) atTop
      (𝓝 (charFun (gaussianReal 0 1) (a * t))) := by
    have hcf := hA.tendsto_charFun (a * t)
    simpa [Measure.map_id] using hcf
  have hdiff : Tendsto (fun k ↦
      charFun ((P k).map (A k)) (w k * t) - charFun ((P k).map (A k)) (a * t))
      atTop (𝓝 0) := by
    have htight : BoundedInProb P A := BoundedInProb.of_tendstoInDistribution hA
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM, hevM⟩ := htight (ε / 4) (by positivity)
    have hwt : Tendsto (fun k ↦ |w k * t - a * t| * M) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ (w k * t - a * t)) atTop (𝓝 0) := by
        simpa only [sub_self] using (hw.mul_const t).sub_const (a * t)
      simpa only [abs_zero, zero_mul] using (h0.abs).mul_const M
    have hevW := hwt.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hevM.and hevW)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    have hmeasA := hA.forall_aemeasurable k
    have hint (s : ℝ) : Integrable (fun ω ↦ Complex.exp (((s * A k ω : ℝ) : ℂ) * I)) (P k) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    have hcf_eq (s : ℝ) : charFun ((P k).map (A k)) s =
        ∫ ω, Complex.exp (((s * A k ω : ℝ) : ℂ) * I) ∂P k := by
      have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((s : ℂ) * (x : ℂ) * I)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      rw [charFun_apply_real, integral_map hmeasA hcont.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by push_cast; ring)
    rw [hcf_eq (w k * t), hcf_eq (a * t), ← integral_sub (hint (w k * t)) (hint (a * t))]
    let B : Set (Ω k) := {ω | M < |A k ω|}
    have hB_meas : NullMeasurableSet B (P k) :=
      nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable hmeasA)
    have hdom : ∀ ω : Ω k,
        ‖Complex.exp ((((w k * t) * A k ω : ℝ) : ℂ) * I) -
          Complex.exp ((((a * t) * A k ω : ℝ) : ℂ) * I)‖ ≤
          |w k * t - a * t| * M + B.indicator (fun _ ↦ (2 : ℝ)) ω := fun ω ↦ by
      have hfac : Complex.exp ((((w k * t) * A k ω : ℝ) : ℂ) * I) -
          Complex.exp ((((a * t) * A k ω : ℝ) : ℂ) * I) =
          Complex.exp ((((a * t) * A k ω : ℝ) : ℂ) * I) *
            (Complex.exp ((((w k * t - a * t) * A k ω : ℝ) : ℂ) * I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hmin := norm_cexp_I_mul_sub_one_le ((w k * t - a * t) * A k ω)
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]
        exact (hmin.trans (min_le_left _ _)).trans (le_add_of_nonneg_left (by positivity))
      · simp only [Set.indicator_of_notMem hω, add_zero]
        have hleM : |A k ω| ≤ M := not_lt.mp hω
        refine (hmin.trans (min_le_right _ _)).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hleM (abs_nonneg _)
    have hint_ind : Integrable (B.indicator (fun _ ↦ (2 : ℝ))) (P k) :=
      (integrable_const (2 : ℝ)).indicator₀ hB_meas
    have hint_dom : Integrable (fun ω ↦ |w k * t - a * t| * M +
        B.indicator (fun _ ↦ (2 : ℝ)) ω) (P k) :=
      (integrable_const _).add hint_ind
    have hnorm_le := (norm_integral_le_integral_norm _).trans
      (integral_mono ((hint (w k * t)).sub (hint (a * t))).norm hint_dom hdom)
    have hint_ind_eq : ∫ ω, B.indicator (fun _ ↦ (2 : ℝ)) ω ∂P k = 2 * (P k).real B := by
      rw [integral_indicator₀ hB_meas, setIntegral_const, smul_eq_mul, mul_comm]
    rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
      hint_ind_eq] at hnorm_le
    dsimp only [Pi.sub_apply] at hnorm_le
    linarith [(hK k hk).1, (hK k hk).2]
  simpa only [sub_add_cancel, zero_add] using hdiff.add hA_char

/-- Combining two independent asymptotically `N(0, 1)` triangular arrays with deterministic
weights `(w₁ k, w₂ k) → (a, b)` satisfying `a² + b² = 1` yields a `N(0, 1)` limit. -/
private lemma tendstoInDistribution_indep_gaussian_comb
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {A B : ∀ k, Ω k → ℝ} {w₁ w₂ : ℕ → ℝ} {a b : ℝ}
    (hA : TendstoInDistribution A atTop id P (gaussianReal 0 1))
    (hB : TendstoInDistribution B atTop id P (gaussianReal 0 1))
    (hind : ∀ k, IndepFun (A k) (B k) (P k))
    (hw₁ : Tendsto w₁ atTop (𝓝 a)) (hw₂ : Tendsto w₂ atTop (𝓝 b))
    (hab : a ^ 2 + b ^ 2 = 1) :
    TendstoInDistribution (fun k ω ↦ w₁ k * A k ω - w₂ k * B k ω) atTop id P
      (gaussianReal 0 1) := by
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ w₁ k * A k ω - w₂ k * B k ω) (P k) := fun k ↦
    ((hA.forall_aemeasurable k).const_mul (w₁ k)).sub ((hB.forall_aemeasurable k).const_mul (w₂ k))
  refine TendstoInDistribution.of_tendsto_charFun hmeas aemeasurable_id fun t ↦ ?_
  have hfac : ∀ k, charFun ((P k).map (fun ω ↦ w₁ k * A k ω - w₂ k * B k ω)) t =
      charFun ((P k).map (A k)) (w₁ k * t) * charFun ((P k).map (B k)) ((-w₂ k) * t) := fun k ↦ by
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hcfL : charFun ((P k).map (fun ω ↦ w₁ k * A k ω - w₂ k * B k ω)) t =
        ∫ ω, Complex.exp ((((w₁ k * t) * A k ω : ℝ) : ℂ) * I) *
          Complex.exp (((((-w₂ k) * t) * B k ω : ℝ) : ℂ) * I) ∂P k := by
      rw [charFun_apply_real, integral_map (hmeas k) hcont.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hcfA : charFun ((P k).map (A k)) (w₁ k * t) =
        ∫ ω, Complex.exp ((((w₁ k * t) * A k ω : ℝ) : ℂ) * I) ∂P k := by
      have hcontA : Continuous (fun x : ℝ ↦ Complex.exp (((w₁ k * t : ℝ) : ℂ) * (x : ℂ) * I)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      rw [charFun_apply_real, integral_map (hA.forall_aemeasurable k) hcontA.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by push_cast; ring)
    have hcfB : charFun ((P k).map (B k)) ((-w₂ k) * t) =
        ∫ ω, Complex.exp (((((-w₂ k) * t) * B k ω : ℝ) : ℂ) * I) ∂P k := by
      have hcontB : Continuous (fun x : ℝ ↦ Complex.exp (((-w₂ k * t : ℝ) : ℂ) * (x : ℂ) * I)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      rw [charFun_apply_real, integral_map (hB.forall_aemeasurable k) hcontB.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by push_cast; ring)
    have hind_exp : IndepFun
        (fun ω ↦ Complex.exp ((((w₁ k * t) * A k ω : ℝ) : ℂ) * I))
        (fun ω ↦ Complex.exp (((((-w₂ k) * t) * B k ω : ℝ) : ℂ) * I)) (P k) :=
      (hind k).comp
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).measurable
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).measurable
    rw [hcfL, hcfA, hcfB]
    exact hind_exp.integral_fun_mul_eq_mul_integral
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable.comp_aemeasurable
        (hA.forall_aemeasurable k)).aestronglyMeasurable
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable.comp_aemeasurable
        (hB.forall_aemeasurable k)).aestronglyMeasurable
  simp_rw [hfac]
  have h1 := tendsto_charFun_of_tendstoInDistribution_mul_weight (t := t) hA hw₁
  have h2 := tendsto_charFun_of_tendstoInDistribution_mul_weight (t := t) hB hw₂.neg
  have hprod := h1.mul h2
  have hchar_prod : charFun (gaussianReal 0 1) (a * t) * charFun (gaussianReal 0 1) (-b * t) =
      charFun (gaussianReal 0 1) t := by
    rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination -((t : ℂ) ^ 2 / 2) * habC
  have hmap_id : charFun (Measure.map id (gaussianReal 0 1)) t = charFun (gaussianReal 0 1) t := by
    rw [Measure.map_id]
  rw [hmap_id]
  exact hchar_prod ▸ hprod

end IndependentGaussianCombination

/-! ### 3. Proposition B.1 (`prop:T`) and Theorem 1 (`thm:main`) -/

section MainTheorems

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- Proposition B.1 (`prop:T`, `eq:T`) in the small stable-rank regime with converging variance
weights. -/
private lemma tendstoInDistribution_testStatT_div_sigmaParam_smallRank
    [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ))
    {a : ℝ} (ha : Tendsto (fun k ↦ √(sigmaSq1 (S k)) / sigmaParam (S k)) atTop (𝓝 a)) :
    TendstoInDistribution (fun k ω ↦ testStatT (sampleArr S u ξ k ω) / sigmaParam (S k))
      atTop id P (gaussianReal 0 1) := by
  have ha_le1 : a ^ 2 ≤ 1 := by
    have hsq : Tendsto (fun k ↦ (√(sigmaSq1 (S k)) / sigmaParam (S k)) ^ 2) atTop (𝓝 (a ^ 2)) :=
      ha.pow 2
    refine le_of_tendsto hsq (Eventually.of_forall fun k ↦ ?_)
    have hs1_nn := sigmaSq1_nonneg (S k)
    have hs_pos := sigmaParam_pos h k
    rw [div_pow, Real.sq_sqrt hs1_nn, sigmaParam_sq (h.sigma_posSemidef k),
      div_le_one (lt_of_lt_of_le (sigmaSq1_pos h k)
        (by rw [sigmaSq_def]; linarith [sigmaSq2_nonneg (h.sigma_posSemidef k)])),
      sigmaSq_def]
    linarith [sigmaSq2_nonneg (h.sigma_posSemidef k)]
  have hb : Tendsto (fun k ↦ √(sigmaSq2 (S k)) / sigmaParam (S k)) atTop (𝓝 √(1 - a ^ 2)) := by
    have h1 : Tendsto (fun k ↦ 1 - (√(sigmaSq1 (S k)) / sigmaParam (S k)) ^ 2)
        atTop (𝓝 (1 - a ^ 2)) := tendsto_const_nhds.sub (ha.pow 2)
    refine h1.sqrt.congr fun k ↦ ?_
    have hs1_nn := sigmaSq1_nonneg (S k)
    have hs2_nn := sigmaSq2_nonneg (h.sigma_posSemidef k)
    have hs_pos := sigmaParam_pos h k
    have hsq_pos : 0 < sigmaSq (S k) := by
      rw [← sigmaParam_sq (h.sigma_posSemidef k)]; positivity
    have hsub : 1 - (√(sigmaSq1 (S k)) / sigmaParam (S k)) ^ 2 =
        sigmaSq2 (S k) / sigmaSq (S k) := by
      rw [div_pow, Real.sq_sqrt hs1_nn, sigmaParam_sq (h.sigma_posSemidef k)]
      field_simp [hsq_pos.ne']
      rw [sigmaSq_def]; ring
    rw [hsub, Real.sqrt_div hs2_nn, sigmaParam_def]
  have hab : a ^ 2 + (√(1 - a ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]; ring
  have hcomb := tendstoInDistribution_indep_gaussian_comb
    (tendstoInDistribution_testStatT1 h) (tendstoInDistribution_testStatT2_smallRank h hsmall)
    (fun k ↦ indepFun_testStatT1_testStatT2 h k) ha hb hab
  have heq : (fun k ω ↦ (√(sigmaSq1 (S k)) / sigmaParam (S k)) *
        (testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
          √(sigmaSq1 (S k))) -
        (√(sigmaSq2 (S k)) / sigmaParam (S k)) *
        (testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
          √(sigmaSq2 (S k)))) =
      fun k ω ↦ testStatT (sampleArr S u ξ k ω) / sigmaParam (S k) := by
    ext k ω
    have hs1 : √(sigmaSq1 (S k)) ≠ 0 := (Real.sqrt_pos.mpr (sigmaSq1_pos h k)).ne'
    have hs2 : √(sigmaSq2 (S k)) ≠ 0 := (Real.sqrt_pos.mpr (sigmaSq2_pos h k)).ne'
    have hs : sigmaParam (S k) ≠ 0 := (sigmaParam_pos h k).ne'
    rw [testStatT_eq_sub (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)]
    field_simp [hs1, hs2, hs]
  rwa [heq] at hcomb

/-- Proposition B.1 (`prop:T`, `eq:T`) in the diverging stable-rank regime. -/
private lemma tendstoInDistribution_testStatT_div_sigmaParam_largeRank
    [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    TendstoInDistribution (fun k ω ↦ testStatT (sampleArr S u ξ k ω) / sigmaParam (S k))
      atTop id P (gaussianReal 0 1) := by
  have hT1 := tendstoInDistribution_testStatT1 h
  have hT2 := tendstoInProbZero_testStatT2_largeRank h hlarge
  have hrat := tendsto_sigmaSq1_div_sigmaParam_largeRank h hlarge
  have hT1_bdd : BoundedInProb P (fun k ω ↦
      testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(sigmaSq1 (S k))) :=
    BoundedInProb.of_tendstoInDistribution hT1
  have hrem1 : TendstoInProbZero P (fun k ω ↦
      (√(sigmaSq1 (S k)) / sigmaParam (S k) - 1) *
        (testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
          √(sigmaSq1 (S k)))) :=
    (tendstoInProbZero_of_tendsto_zero
      (by simpa only [sub_self] using hrat.sub_const 1)).mul_boundedInProb hT1_bdd
  have hrem : TendstoInProbZero P (fun k ω ↦
      (√(sigmaSq1 (S k)) / sigmaParam (S k) - 1) *
        (testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
          √(sigmaSq1 (S k))) -
      testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        sigmaParam (S k)) :=
    hrem1.sub hT2
  have hrem_meas : ∀ k, AEMeasurable (fun ω ↦
      (√(sigmaSq1 (S k)) / sigmaParam (S k) - 1) *
        (testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
          √(sigmaSq1 (S k))) -
      testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        sigmaParam (S k)) (P k) := fun k ↦
    ((((measurable_testStatT1 (P k) (S k) _).comp_aemeasurable
      (h.aemeasurable_sampleArr k)).div_const _).const_mul _).sub
      (((measurable_testStatT2 (P k) (S k) _).comp_aemeasurable
        (h.aemeasurable_sampleArr k)).div_const _)
  have hadd := tendstoInDistribution_add_of_tendstoInProbZero hT1 hrem_meas hrem
  have heq : (fun k ω ↦
      testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(sigmaSq1 (S k)) +
      ((√(sigmaSq1 (S k)) / sigmaParam (S k) - 1) *
        (testStatT1 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
          √(sigmaSq1 (S k))) -
      testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        sigmaParam (S k))) =
      fun k ω ↦ testStatT (sampleArr S u ξ k ω) / sigmaParam (S k) := by
    ext k ω
    have hs1 : √(sigmaSq1 (S k)) ≠ 0 := (Real.sqrt_pos.mpr (sigmaSq1_pos h k)).ne'
    have hs : sigmaParam (S k) ≠ 0 := (sigmaParam_pos h k).ne'
    rw [testStatT_eq_sub (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)]
    field_simp [hs1, hs]; ring
  rwa [heq] at hadd

/-- Extract a strictly increasing subsequence diverging to `+∞` from any real sequence that is not
bounded above. -/
private lemma exists_strictMono_tendsto_atTop_of_not_bddAbove {a : ℕ → ℝ}
    (hnb : ¬ ∃ C : ℝ, ∀ k, a k ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (a ∘ ψ) atTop atTop := by
  have hstep (N : ℕ) (M : ℝ) : ∃ m : ℕ, N < m ∧ M < a m := by
    by_contra hno
    push Not at hno
    let C : ℝ := max M ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ a)
    refine hnb ⟨C, fun k ↦ ?_⟩
    by_cases hk : N < k
    · exact (hno k hk).trans (le_max_left _ _)
    · have hk' : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' a hk').trans (le_max_right _ _)
  let f : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 0))
    (fun r prev ↦ Classical.choose (hstep prev (r + 1 : ℕ)))
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun r ↦
    (Classical.choose_spec (hstep (f r) (r + 1 : ℕ))).1
  have hf_gt : ∀ r : ℕ, (r : ℝ) < a (f r) := fun r ↦ by
    cases r with
    | zero =>
      change ((0 : ℕ) : ℝ) < a (Classical.choose (hstep 0 0))
      rw [Nat.cast_zero]
      exact (Classical.choose_spec (hstep 0 0)).2
    | succ r => exact (Classical.choose_spec (hstep (f r) (r + 1 : ℕ))).2
  refine ⟨f, hf_strict, tendsto_atTop_mono (fun r ↦ (hf_gt r).le) tendsto_natCast_atTop_atTop⟩

/-- **Proposition B.1 (`prop:T`, `eq:T`)**: under `IsEllipticalNullArray`,
`T_n / σ_n ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_testStatT_div_sigmaParam [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInDistribution (fun k ω ↦ testStatT (sampleArr S u ξ k ω) / sigmaParam (S k))
      atTop id P (gaussianReal 0 1) := by
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ testStatT (sampleArr S u ξ k ω) / sigmaParam (S k))
      (P k) := fun k ↦
    (measurable_testStatT.comp_aemeasurable (h.aemeasurable_sampleArr k)).div_const _
  rw [MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeas
    aemeasurable_id]
  intro f
  refine tendsto_of_subseq_tendsto fun φ hφ_top ↦ ?_
  obtain ⟨α, hα_mono, hα_strict⟩ := Filter.strictMono_subseq_of_tendsto_atTop hφ_top
  let φ' : ℕ → ℕ := φ ∘ α
  have hφ'_mono : StrictMono φ' := hα_strict
  have hsub : IsEllipticalNullArray (n ∘ φ') (p ∘ φ') (fun k ↦ P (φ' k)) (fun k ↦ S (φ' k))
      (fun k ↦ u (φ' k)) (fun k ↦ ξ (φ' k)) τ := h.subseq hφ'_mono
  have : ∀ k, IsProbabilityMeasure (P (φ' k)) := fun k ↦ inferInstance
  have hsampleEq (ψ : ℕ → ℕ) (i : ℕ) :
      sampleArr (fun k ↦ S (φ' (ψ k))) (fun k ↦ u (φ' (ψ k))) (fun k ↦ ξ (φ' (ψ k))) i =
        sampleArr S u ξ (φ' (ψ i)) := by
    ext j l
    rw [sampleArr_apply, sampleArr_apply, obsVec_def, obsVec_def]
  by_cases hbdd : ∃ C : ℝ, ∀ k, stableRank (S (φ' k)) / √(p (φ' k) : ℝ) ≤ C
  · obtain ⟨C, hC⟩ := hbdd
    have hCpos : ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ k in atTop,
        stableRank (S (φ' k)) ≤ C' * √(p (φ' k) : ℝ) := by
      refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), Eventually.of_forall fun k ↦ ?_⟩
      have hsqrt_pos : 0 < √(p (φ' k) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (h.p_pos (φ' k)))
      exact (div_le_iff₀ hsqrt_pos).mp ((hC k).trans (le_max_left _ _))
    have hmem : ∀ k, √(sigmaSq1 (S (φ' k))) / sigmaParam (S (φ' k)) ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      have hs1_nn := sigmaSq1_nonneg (S (φ' k))
      have hs_pos := sigmaParam_pos h (φ' k)
      refine ⟨div_nonneg (Real.sqrt_nonneg _) hs_pos.le, (div_le_one hs_pos).mpr ?_⟩
      rw [sigmaParam_def]
      refine Real.sqrt_le_sqrt ?_
      rw [sigmaSq_def]; linarith [sigmaSq2_nonneg (h.sigma_posSemidef (φ' k))]
    obtain ⟨a, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hsub2 := hsub.subseq hψ_mono
    have hsmall2 : ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ k in atTop,
        stableRank (S (φ' (ψ k))) ≤ C' * √(p (φ' (ψ k)) : ℝ) := by
      obtain ⟨C', hC'pos, hev⟩ := hCpos
      exact ⟨C', hC'pos, hψ_mono.tendsto_atTop.eventually hev⟩
    have hclt := tendstoInDistribution_testStatT_div_sigmaParam_smallRank hsub2 hsmall2 hψ_lim
    have hf := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt f
    simp_rw [hsampleEq ψ] at hf
    exact ⟨α ∘ ψ, hf⟩
  · obtain ⟨ψ, hψ_mono, hψ_top⟩ := exists_strictMono_tendsto_atTop_of_not_bddAbove hbdd
    have hsub2 := hsub.subseq hψ_mono
    have hclt := tendstoInDistribution_testStatT_div_sigmaParam_largeRank hsub2 hψ_top
    have hf := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt f
    simp_rw [hsampleEq ψ] at hf
    exact ⟨α ∘ ψ, hf⟩

/-- **Theorem 1 (`thm:main`), Part 1**: under `IsEllipticalNullArray`, the studentized test
statistic is asymptotically standard normal: `T_n / σ̂_n ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_testStatT_div_hatSigma [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInDistribution
      (fun k ω ↦ testStatT (sampleArr S u ξ k ω) / hatSigma (sampleArr S u ξ k ω))
      atTop id P (gaussianReal 0 1) := by
  have hT := tendstoInDistribution_testStatT_div_sigmaParam h
  have hsig := tendstoInProb_hatSigma_div_sigmaParam h
  rw [tendstoInProb_def] at hsig
  exact tendstoInDistribution_div_of_ratio_tendsto_one
    (Eventually.of_forall fun k ↦ (sigmaParam_pos h k).ne')
    (fun k ↦ measurable_testStatT.comp_aemeasurable (h.aemeasurable_sampleArr k))
    hT (fun k ↦ measurable_hatSigma.comp_aemeasurable (h.aemeasurable_sampleArr k)) hsig

/-- **Theorem 1 (`thm:main`), Part 2**: for any fixed nominal level `α ∈ (0, 1)`, the rejection
probability `P_k(R_n(α))` converges to `α`. -/
theorem tendsto_prob_rejectionEvent [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun k ↦ (P k).real {ω | rejectionEvent α (sampleArr S u ξ k ω)})
      atTop (𝓝 α) := by
  let Z : ∀ k, Ω k → ℝ := fun k ω ↦ testStatT (sampleArr S u ξ k ω) / hatSigma (sampleArr S u ξ k ω)
  let q : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  have hZ := tendstoInDistribution_testStatT_div_hatSigma h
  have hZ_meas : ∀ k, AEMeasurable (Z k) (P k) := fun k ↦
    (measurable_testStatT.comp_aemeasurable (h.aemeasurable_sampleArr k)).div
      (measurable_hatSigma.comp_aemeasurable (h.aemeasurable_sampleArr k))
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnoatom : NullSingletonClass ((gaussianReal 0 1).map id) := by
    rw [Measure.map_id]; infer_instance
  have hsup := (MeasureTheory.tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    hZ_meas aemeasurable_id).mp hZ
  have hle_tend (x : ℝ) : Tendsto (fun k ↦ (P k).real {ω | Z k ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
    have hcdf_eq : (gaussianReal 0 1).real {z : ℝ | id z ≤ x} = cdf (gaussianReal 0 1) x := by
      rw [cdf_eq_real]
      rfl
    rw [← hcdf_eq]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsup
    rw [Real.norm_eq_abs]
    exact le_csSup (MeasureTheory.bddAbove_range_abs_measureReal_le_sub (P k) (gaussianReal 0 1)
      (Z k) id) ⟨x, rfl⟩
  have hq_cdf : cdf (gaussianReal 0 1) q = 1 - α / 2 :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (by linarith) (by linarith)
  have hnegq_cdf : cdf (gaussianReal 0 1) (-q) = α / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hq_cdf]; ring
  have hlt_negq : Tendsto (fun k ↦ (P k).real {ω | Z k ω < -q}) atTop (𝓝 (α / 2)) := by
    have hupper := hle_tend (-q)
    rw [hnegq_cdf] at hupper
    have hlower (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ k in atTop, cdf (gaussianReal 0 1) (-q - δ) - δ < (P k).real {ω | Z k ω < -q} := by
      filter_upwards [(hle_tend (-q - δ)).eventually
        (Ioi_mem_nhds (sub_lt_self _ hδ))] with k hk
      have hsub : {ω | Z k ω ≤ -q - δ} ⊆ {ω | Z k ω < -q} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      exact hk.trans_le (measureReal_mono hsub)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (cdf (gaussianReal 0 1)) (-q) :=
      (ProbabilityTheory.lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.continuousAt
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    let δ : ℝ := min (δ₁ / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hε)
    have hc_close : |cdf (gaussianReal 0 1) (-q - δ) - α / 2| < ε / 2 := by
      rw [← hnegq_cdf, ← Real.dist_eq]
      refine hδ₁_spec ?_
      rw [Real.dist_eq, show -q - δ - -q = -δ by ring, abs_neg, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hev_hi := hupper.eventually (Iio_mem_nhds (lt_add_of_pos_right (α / 2) hε))
    have hev_lo := hlower δ hδ
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_hi.and hev_lo)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hle_lt : (P k).real {ω | Z k ω < -q} ≤ (P k).real {ω | Z k ω ≤ -q} :=
      measureReal_mono (μ := P k) fun ω (hω : Z k ω < -q) ↦ hω.le
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, by linarith [(hK k hk).1]⟩
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    linarith [(abs_lt.mp hc_close).1, (hK k hk).2]
  have hZ_tail : Tendsto (fun k ↦ (P k).real {ω | q < |Z k ω|}) atTop (𝓝 α) := by
    have hcomb : Tendsto (fun k ↦ 1 - (P k).real {ω | Z k ω ≤ q} +
        (P k).real {ω | Z k ω < -q}) atTop (𝓝 α) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hle_tend q)).add hlt_negq
      rw [hq_cdf] at h1
      simpa only [show 1 - (1 - α / 2) + α / 2 = α by ring] using h1
    have hq_pos : 0 < q := by
      have hhalf : (1 / 2 : ℝ) < 1 - α / 2 := by linarith
      have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
      by_contra hle
      push Not at hle
      have : cdf (gaussianReal 0 1) q ≤ cdf (gaussianReal 0 1) 0 := hstrict.monotone hle
      linarith
    refine hcomb.congr fun k ↦ ?_
    have hdisj : Disjoint {ω | q < Z k ω} {ω | Z k ω < -q} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2; linarith
    have hunion : {ω | q < |Z k ω|} = {ω | q < Z k ω} ∪ {ω | Z k ω < -q} := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_union, lt_abs, lt_neg]
    have hm2 : NullMeasurableSet {ω | Z k ω < -q} (P k) :=
      nullMeasurableSet_lt (hZ_meas k) aemeasurable_const
    have hcompl : {ω | q < Z k ω} = {ω | Z k ω ≤ q}ᶜ := by ext ω; simp [not_le]
    have hmle : NullMeasurableSet {ω | Z k ω ≤ q} (P k) :=
      nullMeasurableSet_le (hZ_meas k) aemeasurable_const
    rw [hunion, measureReal_union₀ hm2 hdisj.aedisjoint (measure_ne_top _ _) (measure_ne_top _ _),
      hcompl, probReal_compl_eq_one_sub₀ hmle]
  have hsig_zero : Tendsto (fun k ↦ (P k).real {ω | hatSigma (sampleArr S u ξ k ω) ≤ 0})
      atTop (𝓝 0) := by
    have hrat := tendstoInProb_hatSigma_div_sigmaParam h
    rw [tendstoInProb_def] at hrat
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (hrat 1 one_pos)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h0 : hatSigma (sampleArr S u ξ k ω) = 0 := le_antisymm hω (hatSigma_nonneg _)
    rw [h0, zero_div, zero_sub, abs_neg, abs_one]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hev1 := (Metric.tendsto_atTop.mp hZ_tail) (ε / 2) (half_pos hε)
  have hev2 := (Metric.tendsto_atTop.mp hsig_zero) (ε / 2) (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := hev1
  obtain ⟨K₂, hK₂⟩ := hev2
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 := hK₁ k (le_of_max_le_left hk)
  have h2 := hK₂ k (le_of_max_le_right hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2
  have hdiff_le : |(P k).real {ω | rejectionEvent α (sampleArr S u ξ k ω)} -
      (P k).real {ω | q < |Z k ω|}| ≤
      (P k).real {ω | hatSigma (sampleArr S u ξ k ω) ≤ 0} := by
    have hsub1 : {ω | rejectionEvent α (sampleArr S u ξ k ω)} ⊆
        {ω | q < |Z k ω|} ∪ {ω | hatSigma (sampleArr S u ξ k ω) ≤ 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, mem_union, rejectionEvent_iff] at hω ⊢
      by_cases hs : hatSigma (sampleArr S u ξ k ω) ≤ 0
      · exact Or.inr hs
      · left
        push Not at hs
        dsimp only [Z]
        rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs, mul_comm]
        exact hω
    have hsub2 : {ω | q < |Z k ω|} ⊆
        {ω | rejectionEvent α (sampleArr S u ξ k ω)} ∪
          {ω | hatSigma (sampleArr S u ξ k ω) ≤ 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, mem_union, rejectionEvent_iff] at hω ⊢
      by_cases hs : hatSigma (sampleArr S u ξ k ω) ≤ 0
      · exact Or.inr hs
      · left
        push Not at hs
        dsimp only [Z] at hω
        rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs, mul_comm] at hω
        exact hω
    have hle1 := (measureReal_mono (μ := P k) hsub1).trans (measureReal_union_le _ _)
    have hle2 := (measureReal_mono (μ := P k) hsub2).trans (measureReal_union_le _ _)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [Real.dist_eq] at h1 ⊢
  calc |(P k).real {ω | rejectionEvent α (sampleArr S u ξ k ω)} - α|
      ≤ |(P k).real {ω | rejectionEvent α (sampleArr S u ξ k ω)} -
          (P k).real {ω | q < |Z k ω|}| +
        |(P k).real {ω | q < |Z k ω|} - α| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdiff_le.trans_lt h2) h1
    _ = ε := add_halves ε

/-- **Theorem 1 (`thm:main`)**: under Assumption 1 (`IsEllipticalNullArray`), the studentized test
statistic `T_n / σ̂_n` converges in distribution to `N(0, 1)`, and for every nominal level
`α ∈ (0, 1)`, the rejection probability `P_k(R_n(α))` converges to `α`. -/
theorem main_asymptotic_normality_and_level [∀ k, IsProbabilityMeasure (P k)]
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInDistribution
        (fun k ω ↦ testStatT (sampleArr S u ξ k ω) / hatSigma (sampleArr S u ξ k ω))
        atTop id P (gaussianReal 0 1) ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        Tendsto (fun k ↦ (P k).real {ω | rejectionEvent α (sampleArr S u ξ k ω)})
          atTop (𝓝 α) :=
  ⟨tendstoInDistribution_testStatT_div_hatSigma h, fun _ h0 h1 ↦
    tendsto_prob_rejectionEvent h h0 h1⟩

/-! ### 4. Joint-Hypothesis Non-Vacuity Realizations -/

/-- Non-vacuity realization of Theorem 1 (`thm:main`) on a genuine non-diagonal correlated
elliptical null array in the small stable-rank regime (`τ = 2`). -/
theorem exists_main_theorem_correlated_smallRank_witness :
    ∃ (n p : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k))
      (P : ∀ k, Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (P k))
      (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
      (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
      (ξ : ∀ k, Fin (n k) → Ω k → ℝ),
      IsEllipticalNullArray n p P S u ξ 2 ∧
        (∀ k, stableRank (S k) ≤ 4 * √(p k : ℝ)) ∧
        TendstoInDistribution
          (fun k ω ↦ testStatT (sampleArr S u ξ k ω) / hatSigma (sampleArr S u ξ k ω))
          atTop id P (gaussianReal 0 1) ∧
        (∀ α : ℝ, 0 < α → α < 1 →
          Tendsto (fun k ↦ (P k).real {ω | rejectionEvent α (sampleArr S u ξ k ω)})
            atTop (𝓝 α)) := by
  obtain ⟨n, p, Ω, hM, P, S, u, ξ, _, hnull, _, _, hsr⟩ :=
    exists_isEllipticalNullArray_correlated_smallRank
  have : ∀ k, IsProbabilityMeasure (P k) := hnull.isProbabilityMeasure
  exact ⟨n, p, Ω, hM, P, inferInstance, S, u, ξ, hnull, hsr,
    tendstoInDistribution_testStatT_div_hatSigma hnull,
    fun _ h0 h1 ↦ tendsto_prob_rejectionEvent hnull h0 h1⟩

/-- Non-vacuity realization of Theorem 1 (`thm:main`) on a genuine elliptical null array in the
diverging stable-rank regime (`τ = 2`, `r(Σ_k) / √p_k → ∞`). -/
theorem exists_main_theorem_identity_largeRank_witness :
    ∃ (n p : ℕ → ℕ) (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k))
      (P : ∀ k, Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (P k))
      (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
      (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
      (ξ : ∀ k, Fin (n k) → Ω k → ℝ),
      IsEllipticalNullArray n p P S u ξ 2 ∧
        Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop ∧
        TendstoInDistribution
          (fun k ω ↦ testStatT (sampleArr S u ξ k ω) / hatSigma (sampleArr S u ξ k ω))
          atTop id P (gaussianReal 0 1) ∧
        (∀ α : ℝ, 0 < α → α < 1 →
          Tendsto (fun k ↦ (P k).real {ω | rejectionEvent α (sampleArr S u ξ k ω)})
            atTop (𝓝 α)) := by
  obtain ⟨n, p, Ω, hM, P, S, u, ξ, hnull, _, hsr⟩ :=
    exists_isEllipticalNullArray_identity_largeRank
  have : ∀ k, IsProbabilityMeasure (P k) := hnull.isProbabilityMeasure
  exact ⟨n, p, Ω, hM, P, inferInstance, S, u, ξ, hnull, hsr,
    tendstoInDistribution_testStatT_div_hatSigma hnull,
    fun _ h0 h1 ↦ tendsto_prob_rejectionEvent hnull h0 h1⟩

end MainTheorems

end Papers.arxiv_2408_05514
