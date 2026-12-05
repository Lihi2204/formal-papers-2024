module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julyan Arbel, Stéphane Girard, Hadrien
   Lorenzo, "Shrinkage for Extreme Partial Least-Squares", arXiv:2403.09503 (v1),
   https://arxiv.org/abs/2403.09503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2403_09503.ExtremeValueMoments
public import Papers.arxiv_2403_09503.RenormalizedAsymptotics

/-!
# Extreme-Value Consistency of EPLS and End-to-End SEPaLS MAP Estimators

This module formalizes Subsection 2.4 Proposition 2 (`\label{prop-recall}`, EPLS consistency),
its end-to-end consequences for the conjugate and sparse SEPaLS MAP estimators (Propositions 5
and 7 directly from Assumptions $(A_0)$–$(A_3)$), and joint intended-domain non-vacuity on the
Section 4.1 Pareto-power model from `arXiv:2403.09503v1`:
1. **Proposition 2 via Appendix A Lemma 2 (`prop_recall_of_clt`)** (lines 222–229, 817–828).
2. **Unconditional proof of Proposition 2 from $(A_0)$–$(A_3)$ (`prop_recall`)**: $L^2$ weak law
   (`tendstoInMeasure_sampleAvg_of_pairwise_indep`), Karamata tail sample averages
   (`tendstoInMeasure_empSurvival_div`, `tendstoInMeasure_empTailMoment_div`,
   `tendstoInMeasure_signalTailCov_div`), and Young / Hölder noise tail bound
   (`tendstoInMeasure_noiseTailCov_div`).
3. **End-to-end SEPaLS consistency**: `prop_asymp_conj_of_assumptions`,
   `prop_asymp_sparse_of_assumptions`.
4. **Section 4.1 Pareto-power joint non-vacuity (`exists_sepals_pareto_design_nonvacuity`)**.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory Asymptotics

namespace Papers.arxiv_2403_09503

/-! ### 1. Proposition 2 via Appendix A Lemma 2 -/

/-- Under Assumption $(A_1)$, the survival function $\bar F(y)$ is strictly positive for all $y$. -/
theorem AssumptionA1.survivalFun_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {f : ℝ → ℝ} {γ_Y : ℝ}
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (y : ℝ) : 0 < survivalFun (P.map Y₀) y := by
  have : IsProbabilityMeasure (P.map Y₀) := hA1.isProbabilityMeasure_map
  obtain ⟨z, hyz, hz_pos⟩ :=
    ((eventually_ge_atTop y).and hA1.isRegularlyVarying_survivalFun.eventually_pos).exists
  exact hz_pos.trans_le (antitone_survivalFun (P.map Y₀) hyz)

/-- **Proposition 2 via Appendix A Lemma 2 (`\label{prop-recall}`, lines 222–229 & 817–828)**:
if $s_n = \sqrt{(n + 1)\bar F(y_n)} > 0$ with $(n + 1)\bar F(y_n) \to +\infty$,
$c_n = \|v(y_n)\|_2 > 0$, $\|\beta\|_2 = 1$, and
$s_n (c_n^{-1} \hat v(y_n) - \beta) \stackrel{d}{\to} \xi \beta$, then
$s_n (\hat\beta_{\mathrm{ml}}(y_n) - \beta) \stackrel{\mathbb{P}}{\to} 0$. -/
theorem prop_recall_of_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)} {Y₀ : Ω → ℝ}
    {X : (n : ℕ) → Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin p)}
    {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ} {y : ℕ → ℝ} {β : EuclideanSpace ℝ (Fin p)} (hβ : ‖β‖ = 1)
    {ξ : Ω' → ℝ} (hF_pos : ∀ n, 0 < survivalFun (P.map Y₀) (y n))
    (hc_pos : ∀ n, 0 < ‖popEplsVec P X₀ Y₀ (y n)‖)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop)
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) •
      (‖popEplsVec P X₀ Y₀ (y n)‖⁻¹ • eplsVec (X n ω) (Y n ω) (y n) - β))
      atTop (fun ω' ↦ ξ ω' • β) (fun _ ↦ P) P') :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) •
      (eplsEstimator (X n ω) (Y n ω) (y n) - β)) atTop (fun _ ↦ 0) := by
  let s : ℕ → ℝ := fun n ↦ √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n))
  have hs_pos (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (mul_pos (by positivity) (hF_pos n))
  have hσ_pos (n : ℕ) : 0 < (s n)⁻¹ := inv_pos.mpr (hs_pos n)
  have hσ_zero : Tendsto (fun n ↦ (s n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hnF)
  simpa only [s, inv_inv, eplsEstimator_def] using
    lem_renormalised_sequence_scalar_smul hσ_pos hc_pos hσ_zero hβ (by simpa [s] using hCLT)

/-! ### 2. $L^2$ / Chebyshev Weak Law and Empirical Signal Tail Cross-Covariance Consistency -/

section TendstoInMeasureHelpers

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma tendsto_measure_zero_of_subset_union {s s₁ s₂ : ℕ → Set Ω}
    (hsub : ∀ n, s n ⊆ s₁ n ∪ s₂ n) (h₁ : Tendsto (fun n ↦ P (s₁ n)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n ↦ P (s₂ n)) atTop (𝓝 0)) : Tendsto (fun n ↦ P (s n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h₁.add h₂)
    (fun _ ↦ bot_le) (fun n ↦ (measure_mono (hsub n)).trans (measure_union_le _ _))

private lemma tendstoInMeasure_const [PseudoMetricSpace E] (c : E) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) ↦ c) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; simp [not_le.mpr hε]

private lemma tendstoInMeasure_of_tendsto_const [PseudoMetricSpace E] {u : ℕ → E} {c : E}
    (hu : Tendsto u atTop (𝓝 c)) : TendstoInMeasure P (fun n _ ↦ u n) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  refine tendsto_nhds_of_eventually_eq ((Metric.tendsto_nhds.mp hu ε hε).mono fun n hn ↦ ?_)
  rw [show {ω : Ω | ε ≤ dist (u n) c} = ∅ from
    eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hn h, measure_empty]

private lemma tendstoInMeasure_add [SeminormedAddCommGroup E] {f₁ f₂ : ℕ → Ω → E} {g₁ g₂ : Ω → E}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢; intro ε hε
  refine tendsto_measure_zero_of_subset_union (fun n ω hω ↦ ?_)
    (h₁ (ε / 2) (half_pos hε)) (h₂ (ε / 2) (half_pos hε))
  simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hlt
  have hnorm : ‖(f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω)‖ ≤ ‖f₁ n ω - g₁ ω‖ + ‖f₂ n ω - g₂ ω‖ := by
    simpa [add_sub_add_comm] using norm_add_le (f₁ n ω - g₁ ω) (f₂ n ω - g₂ ω)
  linarith

private lemma tendstoInMeasure_const_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℕ → Ω → E} {g : Ω → E} (h : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω ↦ c • f n ω) atTop (fun ω ↦ c • g ω) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢; intro ε hε; have hden : 0 < |c| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / (|c| + 1)) (div_pos hε hden)) (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, ← smul_sub, norm_smul, Real.norm_eq_abs] at hω ⊢
  rw [div_le_iff₀ hden]; exact hω.trans (by nlinarith [norm_nonneg (f n ω - g ω)])

private lemma tendstoInMeasure_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℕ → Ω → E} {g₁ g₂ : Ω → E}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω - f₂ n ω) atTop (fun ω ↦ g₁ ω - g₂ ω) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using
    tendstoInMeasure_add h₁ (tendstoInMeasure_const_smul (-1 : ℝ) h₂)

private lemma tendstoInMeasure_smul_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Ω → ℝ} {c : ℝ} {W : ℕ → Ω → E} (hf : TendstoInMeasure P f atTop (fun _ ↦ c))
    (hW : TendstoInMeasure P W atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ f n ω • W n ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hf hW ⊢; intro ε hε; have hden : 0 < |c| + 1 := by positivity
  refine tendsto_measure_zero_of_subset_union (fun n ω hω ↦ ?_)
    (hf 1 one_pos) (hW (ε / (|c| + 1)) (div_pos hε hden))
  simp only [Set.mem_ofPred_eq, sub_zero, norm_smul, Real.norm_eq_abs, mem_union] at hω ⊢
  by_contra! hlt
  have hf1 : |f n ω| < |c| + 1 := by linarith [abs_sub_abs_le_abs_sub (f n ω) c, hlt.1]
  have hmul := mul_lt_mul'' hf1 hlt.2 (abs_nonneg _) (norm_nonneg _)
  rw [mul_div_cancel₀ _ hden.ne'] at hmul; exact not_lt_of_ge hω hmul

private lemma tendstoInMeasure_mul_const {f₁ f₂ : ℕ → Ω → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop (fun _ ↦ c₁))
    (h₂ : TendstoInMeasure P f₂ atTop (fun _ ↦ c₂)) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω * f₂ n ω) atTop (fun _ ↦ c₁ * c₂) := by
  have hsub : TendstoInMeasure P (fun n ω ↦ f₂ n ω - c₂) atTop (fun _ ↦ 0) := by
    simpa using tendstoInMeasure_sub h₂ (tendstoInMeasure_const c₂)
  have hprod : TendstoInMeasure P (fun n ω ↦ f₁ n ω * (f₂ n ω - c₂)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_smul_zero h₁ hsub
  have hlin : TendstoInMeasure P (fun n ω ↦ c₂ * f₁ n ω) atTop (fun _ ↦ c₂ * c₁) :=
    tendstoInMeasure_const_smul c₂ h₁
  refine (tendstoInMeasure_add hprod hlin).congr
    (fun n ↦ ae_of_all _ fun ω ↦ by dsimp; ring) (ae_of_all _ fun _ ↦ by dsimp; ring)

end TendstoInMeasureHelpers

/-- **$L^2$ / Chebyshev weak law of large numbers for empirical tail averages**:
if $(Y_{n,i})_{i \in \mathrm{Fin}(n+1)}$ are pairwise independent with distribution matching $Y_0$,
$h : \mathbb{R} \to \mathbb{R}$ is Borel measurable,
$a_n^{-1} \mathbb{E}[h(Y_0)\mathbf{1}\{Y_0 \ge y_n\}] \to L$, and
$((n + 1) a_n^2)^{-1} \mathbb{E}[h(Y_0)^2\mathbf{1}\{Y_0 \ge y_n\}] \to 0$, then
$((n + 1) a_n)^{-1} \sum_{i=1}^{n+1} h(Y_{n,i})\mathbf{1}\{Y_{n,i} \ge y_n\}
\stackrel{\mathbb{P}}{\to} L$. -/
theorem tendstoInMeasure_sampleAvg_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ}
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    {h : ℝ → ℝ} (hh : Measurable h) {y a : ℕ → ℝ} {L : ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ (if y n ≤ Y₀ ω then h (Y₀ ω) else 0) ^ 2) P)
    (hmean : Tendsto
      (fun (n : ℕ) ↦ (a n)⁻¹ * ∫ ω, (if y n ≤ Y₀ ω then h (Y₀ ω) else 0) ∂P) atTop (𝓝 L))
    (hvar : Tendsto (fun (n : ℕ) ↦ (((n : ℝ) + 1) * (a n) ^ 2)⁻¹ *
      ∫ ω, (if y n ≤ Y₀ ω then h (Y₀ ω) else 0) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (a n)⁻¹ * (((n : ℝ) + 1)⁻¹ *
      ∑ i : Fin (n + 1), if y n ≤ Y n ω i then h (Y n ω i) else 0)) atTop (fun _ ↦ L) := by
  let φ : ℕ → ℝ → ℝ := fun n t ↦ if y n ≤ t then h t else 0
  have hφ_meas (n : ℕ) : Measurable (φ n) := Measurable.ite measurableSet_Ici hh measurable_const
  let Z₀ : ℕ → Ω → ℝ := fun n ω ↦ φ n (Y₀ ω)
  let Z : (n : ℕ) → Fin (n + 1) → Ω → ℝ := fun n i ω ↦ φ n (Y n ω i)
  have hZ_id (n : ℕ) (i : Fin (n + 1)) : IdentDistrib (Z n i) (Z₀ n) P P :=
    (hY_id n i).comp (hφ_meas n)
  have hZ_indep (n : ℕ) :
      Set.Pairwise (↑(Finset.univ : Finset (Fin (n + 1)))) fun i j ↦ Z n i ⟂ᵢ[P] Z n j :=
    fun i _ j _ hij ↦ (hY_indep n hij).comp (hφ_meas n) (hφ_meas n)
  let S : ℕ → Ω → ℝ := fun n ω ↦ (a n)⁻¹ * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), Z n i ω)
  let μ : ℕ → ℝ := fun n ↦ (a n)⁻¹ * ∫ ω, Z₀ n ω ∂P
  have hdiff : TendstoInMeasure P (fun n ω ↦ S n ω - μ n) atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε; have hdiv : Tendsto
        (fun (n : ℕ) ↦ (((n : ℝ) + 1) * (a n) ^ 2)⁻¹ * (∫ ω, (Z₀ n ω) ^ 2 ∂P) / ε ^ 2)
        atTop (𝓝 0) := by simpa only [zero_div] using hvar.div_const (ε ^ 2)
    have hbound : Tendsto (fun (n : ℕ) ↦ ENNReal.ofReal
        ((((n : ℝ) + 1) * (a n) ^ 2)⁻¹ * (∫ ω, (Z₀ n ω) ^ 2 ∂P) / ε ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ bot_le) (hint.mono fun n hn_int ↦ ?_)
    have hZ₀_meas : AEStronglyMeasurable (Z₀ n) P :=
      ((hφ_meas n).comp_aemeasurable (hY_id 0 0).aemeasurable_snd).aestronglyMeasurable
    have hZ₀_lp : MemLp (Z₀ n) 2 P := (memLp_two_iff_integrable_sq hZ₀_meas).mpr hn_int
    have hZ_lp (i : Fin (n + 1)) : MemLp (Z n i) 2 P := (hZ_id n i).symm.memLp_snd hZ₀_lp
    have hS_eq : S n = (((n : ℝ) + 1) * a n)⁻¹ • ∑ i : Fin (n + 1), Z n i := by
      ext ω; simp only [S, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_inv_rev, mul_assoc]
    have hS_lp : MemLp (S n) 2 P := by
      rw [hS_eq]; exact (memLp_finsetSum' _ fun i _ ↦ hZ_lp i).const_smul _
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hS_mean : ∫ ω, S n ω ∂P = μ n := by
      simp only [S, μ, integral_const_mul]
      rw [integral_finsetSum _ fun i _ ↦ (hZ_lp i).integrable one_le_two]
      have hsum : (∑ i : Fin (n + 1), ∫ ω, Z n i ω ∂P) = ((n : ℝ) + 1) * ∫ ω, Z₀ n ω ∂P := by
        simp_rw [(hZ_id n _).integral_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [hsum, inv_mul_cancel_left₀ hn_ne]
    have hS_var : variance (S n) P ≤ (((n : ℝ) + 1) * (a n) ^ 2)⁻¹ * ∫ ω, (Z₀ n ω) ^ 2 ∂P := by
      rw [hS_eq, variance_smul, IndepFun.variance_sum (fun i _ ↦ hZ_lp i) (hZ_indep n)]
      have hsum : (∑ i : Fin (n + 1), variance (Z n i) P) = ((n : ℝ) + 1) * variance (Z₀ n) P := by
        simp_rw [(hZ_id n _).variance_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hcoef : ((((n : ℝ) + 1) * a n)⁻¹) ^ 2 * (((n : ℝ) + 1) * variance (Z₀ n) P) =
          (((n : ℝ) + 1) * (a n) ^ 2)⁻¹ * variance (Z₀ n) P := by field_simp [hn_ne]
      rw [hsum, hcoef]
      exact mul_le_mul_of_nonneg_left (variance_le_expectation_sq hZ₀_meas) (by positivity)
    have hcheb := meas_ge_le_variance_div_sq hS_lp hε
    simp only [sub_zero, Real.norm_eq_abs, ← hS_mean]
    exact hcheb.trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hS_var (by positivity)))
  refine (tendstoInMeasure_add hdiff (tendstoInMeasure_of_tendsto_const hmean)).congr
    (fun n ↦ ae_of_all _ fun ω ↦ by simp [S, Z, μ, Z₀, φ]) (ae_of_all _ fun _ ↦ by simp)

/-- General Karamata weak law of large numbers under $(A_1)$ for regularly varying $\varphi$. -/
theorem tendstoInMeasure_tailSampleAvg_of_isRegularlyVarying {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {f : ℝ → ℝ} {γ_Y : ℝ}
    (hA1 : AssumptionA1 P Y₀ f γ_Y) {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ}
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    {φ : ℝ → ℝ} {r : ℝ} (hφ : Measurable φ) (hrv : IsRegularlyVarying φ r)
    (hr : r * γ_Y < 1) (h2r : 2 * r * γ_Y < 1) {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (φ (y n) * survivalFun (P.map Y₀) (y n))⁻¹ * (((n : ℝ) + 1)⁻¹ *
        ∑ i : Fin (n + 1), if y n ≤ Y n ω i then φ (Y n ω i) else 0))
      atTop (fun _ ↦ 1 / (1 - r * γ_Y)) := by
  have hrv_sq : IsRegularlyVarying (fun t ↦ (φ t) ^ 2) (2 * r) := by
    simpa only [sq, two_mul] using hrv.mul hrv
  have hite_sq (z : ℝ) (ω : Ω) :
      (if z ≤ Y₀ ω then φ (Y₀ ω) else 0) ^ 2 = if z ≤ Y₀ ω then (φ (Y₀ ω)) ^ 2 else 0 := by
    split_ifs <;> simp
  have hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ (if y n ≤ Y₀ ω then φ (Y₀ ω) else 0) ^ 2) P := by
    filter_upwards [hy.eventually
      (hA1.eventually_integrable_tailMoment (hφ.pow_const 2) hrv_sq h2r)] with n hn
    simpa only [hite_sq] using hn
  have h1mr : 1 - r * γ_Y ≠ 0 := by linarith
  have h1m2r : 1 - 2 * r * γ_Y ≠ 0 := by linarith
  have hmean : Tendsto (fun (n : ℕ) ↦ (φ (y n) * survivalFun (P.map Y₀) (y n))⁻¹ *
      ∫ ω, (if y n ≤ Y₀ ω then φ (Y₀ ω) else 0) ∂P) atTop (𝓝 (1 / (1 - r * γ_Y))) := by
    have hne : ∀ᶠ z in atTop, (1 / (1 - r * γ_Y)) * φ z * survivalFun (P.map Y₀) z ≠ 0 :=
      hrv.eventually_pos.mono fun z hz ↦
        mul_ne_zero (mul_ne_zero (one_div_ne_zero h1mr) hz.ne') (hA1.survivalFun_pos z).ne'
    have heq := (isEquivalent_iff_tendsto_one hne).mp (hA1.isEquivalent_tailMoment hφ hrv hr)
    have hmul := (heq.comp hy).const_mul (1 / (1 - r * γ_Y)); rw [mul_one] at hmul
    refine hmul.congr' ((hy.eventually hrv.eventually_pos).mono fun n hφn ↦ ?_)
    dsimp only [Function.comp_apply, Pi.div_apply]
    field_simp [h1mr, (hA1.survivalFun_pos (y n)).ne', hφn.ne']
  have hvar : Tendsto
      (fun (n : ℕ) ↦ (((n : ℝ) + 1) * (φ (y n) * survivalFun (P.map Y₀) (y n)) ^ 2)⁻¹ *
        ∫ ω, (if y n ≤ Y₀ ω then φ (Y₀ ω) else 0) ^ 2 ∂P) atTop (𝓝 0) := by
    have hne : ∀ᶠ z in atTop, (1 / (1 - 2 * r * γ_Y)) * (φ z) ^ 2 * survivalFun (P.map Y₀) z ≠ 0 :=
      hrv.eventually_pos.mono fun z hz ↦
        mul_ne_zero (mul_ne_zero (one_div_ne_zero h1m2r) (pow_ne_zero 2 hz.ne'))
          (hA1.survivalFun_pos z).ne'
    have heq := (isEquivalent_iff_tendsto_one hne).mp
      (hA1.isEquivalent_tailMoment (hφ.pow_const 2) hrv_sq h2r)
    have hprod : Tendsto (fun n : ℕ ↦
        (((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n))⁻¹ * (1 / (1 - 2 * r * γ_Y)) *
          ((∫ ω, (if y n ≤ Y₀ ω then (φ (Y₀ ω)) ^ 2 else 0) ∂P) /
            ((1 / (1 - 2 * r * γ_Y)) * (φ (y n)) ^ 2 * survivalFun (P.map Y₀) (y n))))
        atTop (𝓝 (0 * (1 / (1 - 2 * r * γ_Y)) * 1)) :=
      ((tendsto_inv_atTop_zero.comp hnF).mul_const _).mul (heq.comp hy)
    rw [zero_mul, zero_mul] at hprod
    refine hprod.congr' ((hy.eventually hrv.eventually_pos).mono fun n hφn ↦ ?_)
    dsimp only [Function.comp_apply, Pi.div_apply]; have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp_rw [hite_sq]; field_simp [h1m2r, (hA1.survivalFun_pos (y n)).ne', hφn.ne', hn_ne]
  exact tendstoInMeasure_sampleAvg_of_pairwise_indep hY_id hY_indep hφ hint hmean hvar

/-- Under $(A_1)$, $y_n \to +\infty$, and $(n + 1)\bar F(y_n) \to +\infty$,
$\hat{\bar F}(y_n) / \bar F(y_n) \stackrel{\mathbb{P}}{\longrightarrow} 1$. -/
theorem tendstoInMeasure_empSurvival_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {f : ℝ → ℝ} {γ_Y : ℝ}
    (hA1 : AssumptionA1 P Y₀ f γ_Y) {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ}
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ empSurvival (Y n ω) (y n) / survivalFun (P.map Y₀) (y n))
      atTop (fun _ ↦ 1) := by
  have h := tendstoInMeasure_tailSampleAvg_of_isRegularlyVarying hA1 hY_id hY_indep
    (φ := fun _ ↦ (1 : ℝ)) (r := 0) measurable_const
    (isSlowlyVarying_const one_pos).isRegularlyVarying (by norm_num) (by norm_num) hy hnF
  refine h.congr (fun n ↦ ae_of_all _ fun ω ↦ by simp [empSurvival_def, div_eq_inv_mul])
    (ae_of_all _ fun _ ↦ by norm_num)

/-- Under $(A_1)$ with $2\gamma_Y < 1$, $y_n \to +\infty$, and $(n + 1)\bar F(y_n) \to +\infty$,
$\hat m_Y(y_n) / (y_n \bar F(y_n)) \stackrel{\mathbb{P}}{\longrightarrow} 1 / (1 - \gamma_Y)$. -/
theorem tendstoInMeasure_empTailMoment_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {f : ℝ → ℝ} {γ_Y : ℝ}
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (h2γ : 2 * γ_Y < 1) {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ}
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ empTailMoment (Y n ω) (y n) / (y n * survivalFun (P.map Y₀) (y n)))
      atTop (fun _ ↦ 1 / (1 - γ_Y)) := by
  have hrv_id : IsRegularlyVarying (fun t : ℝ ↦ t) 1 :=
    (isRegularlyVarying_rpow 1).congr ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ Real.rpow_one t)
  have h := tendstoInMeasure_tailSampleAvg_of_isRegularlyVarying hA1 hY_id hY_indep
    measurable_id' hrv_id (by linarith [hA1.γ_lt_one]) (by linarith) hy hnF
  refine h.congr (fun n ↦ ae_of_all _ fun ω ↦ by simp [empTailMoment_def, div_eq_inv_mul])
    (ae_of_all _ fun _ ↦ by dsimp; ring)

/-- Under $(A_1)$ and $(A_2)$, with $y_n \to +\infty$ and $(n + 1)\bar F(y_n) \to +\infty$, the
empirical signal tail cross-covariance satisfies
$\hat s_n / (\lambda_2(\gamma_Y, c)\, y_n\, g(y_n)\, \bar F(y_n)^2)
\stackrel{\mathbb{P}}{\longrightarrow} 1$. -/
theorem tendstoInMeasure_signalTailCov_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {f g : ℝ → ℝ} {γ_Y c : ℝ}
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (hA2 : AssumptionA2 g γ_Y c)
    {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ}
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i * g (Y n ω i)) /
        (eplsAsympConst γ_Y c * y n * g (y n) * (survivalFun (P.map Y₀) (y n)) ^ 2))
      atTop (fun _ ↦ 1) := by
  have h2γ : 2 * γ_Y < 1 := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  have hrv_id : IsRegularlyVarying (fun t : ℝ ↦ t) 1 :=
    (isRegularlyVarying_rpow 1).congr ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ Real.rpow_one t)
  have hrv_tg : IsRegularlyVarying (fun t : ℝ ↦ t * g t) (c + 1) := by
    simpa only [add_comm (1 : ℝ) c] using hrv_id.mul hA2.2.2.2
  have hU1 := tendstoInMeasure_empSurvival_div hA1 hY_id hY_indep hy hnF
  have hU2 := tendstoInMeasure_tailSampleAvg_of_isRegularlyVarying hA1 hY_id hY_indep
    (measurable_id'.mul hA2.2.2.1) hrv_tg
    (by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]) (by nlinarith [hA2.2.1]) hy hnF
  have hU3 := tendstoInMeasure_empTailMoment_div hA1 h2γ hY_id hY_indep hy hnF
  have hU4 := tendstoInMeasure_tailSampleAvg_of_isRegularlyVarying hA1 hY_id hY_indep
    hA2.2.2.1 hA2.2.2.2 (by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1])
    (by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]) hy hnF
  have hdiff := tendstoInMeasure_sub
    (tendstoInMeasure_mul_const hU1 hU2) (tendstoInMeasure_mul_const hU3 hU4)
  have h1 : 0 < 1 - (c + 1) * γ_Y := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  have h2 : 0 < 1 - c * γ_Y := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  have h3 : 0 < 1 - γ_Y := by linarith [hA1.γ_lt_one]
  have hconst : 1 * (1 / (1 - (c + 1) * γ_Y)) -
      (1 / (1 - γ_Y)) * (1 / (1 - c * γ_Y)) = eplsAsympConst γ_Y c := by
    rw [one_mul, one_div_mul_one_div_rev, sub_inv_eq_eplsAsympConst h1.ne' h2.ne' h3.ne']
  have hlam_pos : 0 < eplsAsympConst γ_Y c := eplsAsympConst_pos hA1.γ_pos hA2.1 hA2.2.1
  have hscaled := tendstoInMeasure_const_smul (eplsAsympConst γ_Y c)⁻¹ hdiff
  simp only [smul_eq_mul, hconst, inv_mul_cancel₀ hlam_pos.ne'] at hscaled
  refine hscaled.congr' ((hy.eventually
    ((eventually_gt_atTop (0 : ℝ)).and hA2.2.2.2.eventually_pos)).mono fun n ⟨hyn, hgyn⟩ ↦
    ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.mul_apply]
  have hsum_eq : (∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i * g (Y n ω i)) =
      empSurvival (Y n ω) (y n) * (((n : ℝ) + 1)⁻¹ *
        ∑ i : Fin (n + 1), if y n ≤ Y n ω i then Y n ω i * g (Y n ω i) else 0) -
      empTailMoment (Y n ω) (y n) * (((n : ℝ) + 1)⁻¹ *
        ∑ i : Fin (n + 1), if y n ≤ Y n ω i then g (Y n ω i) else 0) := by
    have hterm (i : Fin (n + 1)) : eplsWeight (Y n ω) (y n) i * g (Y n ω i) =
        empSurvival (Y n ω) (y n) * (((n : ℝ) + 1)⁻¹ *
          if y n ≤ Y n ω i then Y n ω i * g (Y n ω i) else 0) -
        empTailMoment (Y n ω) (y n) * (((n : ℝ) + 1)⁻¹ *
          if y n ≤ Y n ω i then g (Y n ω i) else 0) := by
      rw [eplsWeight_def, Nat.cast_add, Nat.cast_one]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_eq]; field_simp [(hA1.survivalFun_pos (y n)).ne', hyn.ne', hgyn.ne', hlam_pos.ne']

/-! ### 3. Young / Hölder Noise Tail Cross-Covariance Bound and Unconditional Proposition 2 -/

private lemma tendstoInMeasure_zero_of_norm_le_integrable {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {W : ℕ → Ω → E} {U : ℕ → Ω → ℝ}
    (hWU : ∀ᶠ n in atTop, ∀ ω, ‖W n ω‖ ≤ U n ω) (hU_int : ∀ᶠ n in atTop, Integrable (U n) P)
    (hU_lim : Tendsto (fun n ↦ ∫ ω, U n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P W atTop (fun _ ↦ 0) := by
  have hU : TendstoInMeasure P U atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, U n ω ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hU_lim
    refine hlim.congr' ((hWU.and hU_int).mono fun n ⟨hn_le, hn_int⟩ ↦ ?_)
    dsimp only; have hnn : ∀ ω, 0 ≤ U n ω := fun ω ↦ (norm_nonneg _).trans (hn_le ω)
    have hsub : (U n - fun _ : Ω ↦ (0 : ℝ)) = U n := sub_zero (U n)
    rw [hsub, eLpNorm_one_eq_lintegral_eNorm hn_int.1,
      ofReal_integral_eq_lintegral_ofReal hn_int (ae_of_all _ hnn)]
    exact lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal (hnn ω)]
  rw [tendstoInMeasure_iff_norm] at hU ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hU ε hε)
    (Eventually.of_forall fun _ ↦ bot_le) (hWU.mono fun n hn ↦ measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  exact hω.trans ((hn ω).trans (le_abs_self _))

/-- Young's inequality bound on the weighted empirical noise tail average for $r \in [0, 1]$. -/
private lemma tendstoInMeasure_weightedNoiseTailAvg_zero {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Y₀ : Ω → ℝ} {f g : ℝ → ℝ} {ε₀ : Ω → E} {γ_Y c q : ℝ}
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (hA2 : AssumptionA2 g γ_Y c) (hA3 : AssumptionA3 P ε₀ γ_Y c q)
    {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ} {ε : (n : ℕ) → Ω → Fin (n + 1) → E}
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hε_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ ε n ω i) ε₀ P P)
    {y : ℕ → ℝ} (hy : Tendsto y atTop atTop) (hrate : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (survivalFun (P.map Y₀) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2)
      atTop (𝓝 0)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : TendstoInMeasure P (fun (n : ℕ) ω ↦
      (√(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) /
        ((y n) ^ r * g (y n) * survivalFun (P.map Y₀) (y n))) •
      (((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1),
        (if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) • ε n ω i)) atTop (fun _ ↦ 0) := by
  have hcγ_pos : 0 < c * γ_Y := mul_pos hA2.1 hA1.γ_pos
  have h2cγ : 2 * (c * γ_Y) < 1 := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  have hq_gt_two : 2 < q := ((lt_div_iff₀ hcγ_pos).mpr h2cγ).trans hA3.1
  have hq_gt_one : 1 < q := one_lt_two.trans hq_gt_two; let q' : ℝ := q / (q - 1)
  have hpq : q.HolderConjugate q' := .conjExponent hq_gt_one; have hq'_pos : 0 < q' := hpq.symm.pos
  have hq'_lt_two : q' < 2 := by
    dsimp only [q']; rw [div_lt_iff₀ (sub_pos.mpr hq_gt_one)]; linarith
  have hrq' : r * q' ≤ 2 := by nlinarith
  have hrq'γ : r * q' * γ_Y < 1 := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  let S : ℕ → ℝ := fun n ↦ survivalFun (P.map Y₀) (y n)
  let δ : ℕ → ℝ := fun n ↦ √(((n : ℝ) + 1) * (S n) ^ (1 - 2 / q) / (g (y n)) ^ 2)
  let B : (n : ℕ) → Fin (n + 1) → Ω → ℝ := fun n i ω ↦
    if y n ≤ Y n ω i then (Y n ω i) ^ (r * q') else 0
  let B₀ : ℕ → Ω → ℝ := fun n ω ↦ if y n ≤ Y₀ ω then (Y₀ ω) ^ (r * q') else 0
  let U : ℕ → Ω → ℝ := fun n ω ↦ δ n * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1),
    (‖ε n ω i‖ ^ q / q + B n i ω / (q' * (y n) ^ (r * q') * S n)))
  have hB_id (n : ℕ) (i : Fin (n + 1)) : IdentDistrib (B n i) (B₀ n) P P :=
    (hY_id n i).comp (Measurable.ite measurableSet_Ici (measurable_id.pow_const _) measurable_const)
  have hεq_id (n : ℕ) (i : Fin (n + 1)) :
      IdentDistrib (fun ω ↦ ‖ε n ω i‖ ^ q) (fun ω ↦ ‖ε₀ ω‖ ^ q) P P :=
    (hε_id n i).norm.comp (measurable_id.pow_const q)
  have hB₀_int : ∀ᶠ n in atTop, Integrable (B₀ n) P :=
    hy.eventually (hA1.eventually_integrable_tailMoment
      (measurable_id.pow_const (r * q')) (isRegularlyVarying_rpow (r * q')) hrq'γ)
  have hWU : ∀ᶠ (n : ℕ) in atTop, ∀ ω,
      ‖(√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n)) • (((n : ℝ) + 1)⁻¹ •
        ∑ i : Fin (n + 1), (if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) • ε n ω i)‖ ≤ U n ω := by
    filter_upwards [hy.eventually ((eventually_gt_atTop (0 : ℝ)).and hA2.2.2.2.eventually_pos)]
      with n ⟨hyn, hgyn⟩ ω
    have hSn : 0 < S n := hA1.survivalFun_pos (y n)
    have hyn_r : 0 < (y n) ^ r := Real.rpow_pos_of_pos hyn r
    have hMn : 0 < (y n) ^ r * (S n) ^ (1 / q') := mul_pos hyn_r (Real.rpow_pos_of_pos hSn _)
    have hcoef_eq : (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n)) *
        ((y n) ^ r * (S n) ^ (1 / q')) = δ n := by
      have hlhs_nonneg : 0 ≤ (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n)) *
          ((y n) ^ r * (S n) ^ (1 / q')) := by positivity
      rw [← Real.sqrt_sq hlhs_nonneg]; dsimp only [δ]; congr 1
      have h1 : (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n) *
          ((y n) ^ r * (S n) ^ (1 / q'))) ^ 2 =
          ((n : ℝ) + 1) * S n * ((S n) ^ (1 / q')) ^ 2 / ((g (y n)) ^ 2 * (S n) ^ 2) := by
        have hsq_sqrt : (√(((n : ℝ) + 1) * S n)) ^ 2 = ((n : ℝ) + 1) * S n :=
          Real.sq_sqrt (by positivity)
        calc (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n) *
              ((y n) ^ r * (S n) ^ (1 / q'))) ^ 2
            = (√(((n : ℝ) + 1) * S n) * (S n) ^ (1 / q') / (g (y n) * S n)) ^ 2 := by
              congr 1; field_simp [hyn_r.ne', hgyn.ne', hSn.ne']
          _ = (√(((n : ℝ) + 1) * S n)) ^ 2 * ((S n) ^ (1 / q')) ^ 2 /
              ((g (y n)) ^ 2 * (S n) ^ 2) := by ring
          _ = ((n : ℝ) + 1) * S n * ((S n) ^ (1 / q')) ^ 2 /
              ((g (y n)) ^ 2 * (S n) ^ 2) := by rw [hsq_sqrt]
      have h2 : S n * ((S n) ^ (1 / q')) ^ 2 = (S n) ^ (1 - 2 / q) * (S n) ^ 2 := by
        have hexp : 1 + 1 / q' * 2 = (1 - 2 / q) + 2 := by
          have hinv := hpq.inv_add_inv_eq_one; rw [one_div, div_eq_mul_inv]; linarith
        rw [← Real.rpow_natCast ((S n) ^ (1 / q')) 2, ← Real.rpow_mul hSn.le, Nat.cast_ofNat,
          ← Real.rpow_one_add' hSn.le (by linarith [hpq.symm.one_div_pos]), hexp,
          Real.rpow_add hSn, Real.rpow_two]
      rw [h1, mul_assoc ((n : ℝ) + 1), h2, ← mul_assoc,
        mul_div_mul_right _ _ (pow_ne_zero 2 hSn.ne')]
    have hterm (i : Fin (n + 1)) : ‖(if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) • ε n ω i‖ ≤
          ((y n) ^ r * (S n) ^ (1 / q')) *
            (‖ε n ω i‖ ^ q / q + B n i ω / (q' * (y n) ^ (r * q') * S n)) := by
      have hbi_nonneg : 0 ≤ if y n ≤ Y n ω i then (Y n ω i) ^ r else 0 := by
        split_ifs with hle
        · exact Real.rpow_nonneg (hyn.le.trans hle) r
        · exact le_rfl
      rw [norm_smul, Real.norm_of_nonneg hbi_nonneg,
        mul_comm (if y n ≤ Y n ω i then (Y n ω i) ^ r else 0)]
      have hyoung := Real.young_inequality_of_nonneg (norm_nonneg (ε n ω i))
        (div_nonneg hbi_nonneg hMn.le) hpq
      have hpow_div :
          ((if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) / ((y n) ^ r * (S n) ^ (1 / q'))) ^ q' /
            q' = B n i ω / (q' * (y n) ^ (r * q') * S n) := by
        rw [Real.div_rpow hbi_nonneg hMn.le, Real.mul_rpow hyn_r.le (by positivity),
          ← Real.rpow_mul hyn.le, ← Real.rpow_mul hSn.le,
          one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
        have hnum : (if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) ^ q' = B n i ω := by
          dsimp only [B]; split_ifs with hle
          · exact (Real.rpow_mul (hyn.le.trans hle) r q').symm
          · exact Real.zero_rpow hq'_pos.ne'
        rw [hnum, div_div]; ring
      rw [hpow_div] at hyoung; have hmul := mul_le_mul_of_nonneg_left hyoung hMn.le
      have hcancel : ((y n) ^ r * (S n) ^ (1 / q')) * (‖ε n ω i‖ *
          ((if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) / ((y n) ^ r * (S n) ^ (1 / q')))) =
          ‖ε n ω i‖ * if y n ≤ Y n ω i then (Y n ω i) ^ r else 0 := by
        rw [← mul_left_comm, mul_div_cancel₀ _ hMn.ne']
      rwa [hcancel] at hmul
    have hpos_scale : 0 ≤ √(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n) := by positivity
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos_scale,
      Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
    calc (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n)) *
          (((n : ℝ) + 1)⁻¹ * ‖∑ i : Fin (n + 1),
            (if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) • ε n ω i‖)
        ≤ (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n)) *
          (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1),
            ‖(if y n ≤ Y n ω i then (Y n ω i) ^ r else 0) • ε n ω i‖) := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n)) *
          (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ((y n) ^ r * (S n) ^ (1 / q')) *
            (‖ε n ω i‖ ^ q / q + B n i ω / (q' * (y n) ^ (r * q') * S n))) := by
          gcongr with i; exact hterm i
      _ = U n ω := by
          dsimp only [U]; rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc,
            mul_comm (√(((n : ℝ) + 1) * S n) / ((y n) ^ r * g (y n) * S n)) (((n : ℝ) + 1)⁻¹),
            mul_assoc (((n : ℝ) + 1)⁻¹), hcoef_eq]; ring
  have hU_int : ∀ᶠ n in atTop, Integrable (U n) P := by
    filter_upwards [hB₀_int] with n hn_B₀
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _ |>.const_mul _
    exact (((hεq_id n i).symm.integrable_snd hA3.2).div_const q).add
      (((hB_id n i).symm.integrable_snd hn_B₀).div_const _)
  have hU_lim : Tendsto (fun n ↦ ∫ ω, U n ω ∂P) atTop (𝓝 0) := by
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ, S, Function.comp_def, Real.sqrt_zero] using
        (continuous_sqrt.tendsto 0).comp hrate
    have h1mr : 1 - r * q' * γ_Y ≠ 0 := by linarith
    have hyS_ne : ∀ᶠ z in atTop,
        (1 / (1 - r * q' * γ_Y)) * z ^ (r * q') * survivalFun (P.map Y₀) z ≠ 0 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦
        mul_ne_zero (mul_ne_zero (one_div_ne_zero h1mr) (Real.rpow_pos_of_pos hz _).ne')
          (hA1.survivalFun_pos z).ne'
    have hK := (isEquivalent_iff_tendsto_one hyS_ne).mp
      (hA1.isEquivalent_tailMoment (measurable_id.pow_const (r * q'))
        (isRegularlyVarying_rpow (r * q')) hrq'γ)
    have hB_lim : Tendsto (fun n ↦ (∫ ω, B₀ n ω ∂P) / (q' * (y n) ^ (r * q') * S n))
        atTop (𝓝 ((1 / (q' * (1 - r * q' * γ_Y))) * 1)) := by
      refine ((hK.comp hy).const_mul (1 / (q' * (1 - r * q' * γ_Y)))).congr'
        ((hy.eventually (eventually_gt_atTop (0 : ℝ))).mono fun n hyn ↦ ?_)
      dsimp only [B₀, S, Function.comp_apply, Pi.div_apply]
      have h1mr' : 1 - q' * r * γ_Y ≠ 0 := by linarith
      field_simp [h1mr, h1mr', (hA1.survivalFun_pos (y n)).ne',
        (Real.rpow_pos_of_pos hyn _).ne', hq'_pos.ne']
    have hprod := hδ_lim.mul ((tendsto_const_nhds (x := (∫ ω, ‖ε₀ ω‖ ^ q ∂P) / q)).add hB_lim)
    rw [zero_mul] at hprod
    refine hprod.congr' (hB₀_int.mono fun n hn_B₀ ↦ ?_)
    dsimp only [U]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum (f := fun i ω ↦
        ‖ε n ω i‖ ^ q / q + B n i ω / (q' * (y n) ^ (r * q') * S n)) _ fun i _ ↦
        (((hεq_id n i).symm.integrable_snd hA3.2).div_const q).add
          (((hB_id n i).symm.integrable_snd hn_B₀).div_const _)]
    have hterm_int (i : Fin (n + 1)) :
        (∫ ω, (‖ε n ω i‖ ^ q / q + B n i ω / (q' * (y n) ^ (r * q') * S n)) ∂P) =
          (∫ ω, ‖ε₀ ω‖ ^ q ∂P) / q + (∫ ω, B₀ n ω ∂P) / (q' * (y n) ^ (r * q') * S n) := by
      rw [integral_add (((hεq_id n i).symm.integrable_snd hA3.2).div_const q)
        (((hB_id n i).symm.integrable_snd hn_B₀).div_const _),
        integral_div, integral_div, (hεq_id n i).integral_eq, (hB_id n i).integral_eq]
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp_rw [hterm_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ hn_ne]
  exact tendstoInMeasure_zero_of_norm_le_integrable hWU hU_int hU_lim

/-- Under $(A_1)$–$(A_3)$, $y_n \to +\infty$, $(n + 1)\bar F(y_n) \to +\infty$, and
$(n + 1)\bar F(y_n)^{1 - 2/q} / g(y_n)^2 \to 0$, the empirical noise tail cross-covariance
satisfies $\sqrt{(n + 1)\bar F(y_n)}\,\hat e_n / (\lambda_2(\gamma_Y, c)\, y_n\, g(y_n)\,
\bar F(y_n)^2) \stackrel{\mathbb{P}}{\longrightarrow} 0$. -/
theorem tendstoInMeasure_noiseTailCov_div {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Y₀ : Ω → ℝ} {f g : ℝ → ℝ} {ε₀ : Ω → E} {γ_Y c q : ℝ}
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (hA2 : AssumptionA2 g γ_Y c) (hA3 : AssumptionA3 P ε₀ γ_Y c q)
    {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ} {ε : (n : ℕ) → Ω → Fin (n + 1) → E}
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    (hε_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ ε n ω i) ε₀ P P)
    {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop)
    (hrate : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (survivalFun (P.map Y₀) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2)
      atTop (𝓝 0)) : TendstoInMeasure P (fun (n : ℕ) ω ↦
      (√(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) /
        (eplsAsympConst γ_Y c * y n * g (y n) * (survivalFun (P.map Y₀) (y n)) ^ 2)) •
      ∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i • ε n ω i) atTop (fun _ ↦ 0) := by
  have h2γ : 2 * γ_Y < 1 := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  have hU1 := tendstoInMeasure_empSurvival_div hA1 hY_id hY_indep hy hnF
  have hU3 := tendstoInMeasure_empTailMoment_div hA1 h2γ hY_id hY_indep hy hnF
  let W1 : ℕ → Ω → E := fun n ω ↦ (√(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) /
      (y n * g (y n) * survivalFun (P.map Y₀) (y n))) •
    (((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), (if y n ≤ Y n ω i then Y n ω i else 0) • ε n ω i)
  let W0 : ℕ → Ω → E := fun n ω ↦
    (√(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) / (g (y n) * survivalFun (P.map Y₀) (y n))) •
    (((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), (if y n ≤ Y n ω i then (1 : ℝ) else 0) • ε n ω i)
  have hW1 : TendstoInMeasure P W1 atTop (fun _ ↦ 0) :=
    (tendstoInMeasure_weightedNoiseTailAvg_zero hA1 hA2 hA3 hY_id hε_id hy hrate
      (r := 1) zero_le_one le_rfl).congr
      (fun n ↦ ae_of_all _ fun ω ↦ by simp [W1]) EventuallyEq.rfl
  have hW0 : TendstoInMeasure P W0 atTop (fun _ ↦ 0) :=
    (tendstoInMeasure_weightedNoiseTailAvg_zero hA1 hA2 hA3 hY_id hε_id hy hrate
      (r := 0) le_rfl zero_le_one).congr
      (fun n ↦ ae_of_all _ fun ω ↦ by simp [W0]) EventuallyEq.rfl
  have hdiff := tendstoInMeasure_const_smul (eplsAsympConst γ_Y c)⁻¹
    (tendstoInMeasure_sub (tendstoInMeasure_smul_zero hU1 hW1)
      (tendstoInMeasure_smul_zero hU3 hW0))
  simp only [sub_zero, smul_zero] at hdiff
  refine hdiff.congr' ((hy.eventually
    ((eventually_gt_atTop (0 : ℝ)).and hA2.2.2.2.eventually_pos)).mono fun n ⟨hyn, hgyn⟩ ↦
    ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [W1, W0]
  have hlam_ne : eplsAsympConst γ_Y c ≠ 0 := (eplsAsympConst_pos hA1.γ_pos hA2.1 hA2.2.1).ne'
  have hsum : (∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i • ε n ω i) =
      (empSurvival (Y n ω) (y n) * ((n : ℝ) + 1)⁻¹) •
        ∑ i : Fin (n + 1), (if y n ≤ Y n ω i then Y n ω i else 0) • ε n ω i -
      (empTailMoment (Y n ω) (y n) * ((n : ℝ) + 1)⁻¹) •
        ∑ i : Fin (n + 1), (if y n ≤ Y n ω i then (1 : ℝ) else 0) • ε n ω i := by
    have hterm (i : Fin (n + 1)) : eplsWeight (Y n ω) (y n) i • ε n ω i =
        (empSurvival (Y n ω) (y n) * ((n : ℝ) + 1)⁻¹) •
          ((if y n ≤ Y n ω i then Y n ω i else 0) • ε n ω i) -
        (empTailMoment (Y n ω) (y n) * ((n : ℝ) + 1)⁻¹) •
          ((if y n ≤ Y n ω i then (1 : ℝ) else 0) • ε n ω i) := by
      rw [eplsWeight_def, Nat.cast_add, Nat.cast_one, smul_smul, smul_smul, ← sub_smul]
      congr 1; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [hsum]; simp only [smul_sub, smul_smul]
  refine congr_arg₂ (· - ·) (congr_arg₂ (· • ·) ?_ rfl) (congr_arg₂ (· • ·) ?_ rfl) <;>
    field_simp [(hA1.survivalFun_pos (y n)).ne', hyn.ne', hgyn.ne', hlam_ne]

/-- **Proposition 2 (`\label{prop-recall}`, lines 222–229, Unconditional EPLS Consistency)**:
under $(A_0)$–$(A_3)$, pairwise independent i.i.d. observations $(Y_{n,i}, \varepsilon_{n,i})$,
and $y_n \to +\infty$ with $(n + 1)\bar F(y_n) \to +\infty$ and
$(n + 1)\bar F(y_n)^{1 - 2/q} / g(y_n)^2 \to 0$,
$\sqrt{(n + 1)\bar F(y_n)}(\hat\beta_{\mathrm{ml}}(y_n) - \beta) \stackrel{\mathbb{P}}{\to} 0$. -/
theorem prop_recall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {Y₀ : Ω → ℝ} {f g : ℝ → ℝ} {ε₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {β : EuclideanSpace ℝ (Fin p)} {γ_Y c q : ℝ}
    {X ε : (n : ℕ) → Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin p)}
    {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ} (hA0 : ∀ n (i : Fin (n + 1)),
      IsInverseRegressionModel (fun ω ↦ X n ω i) (fun ω ↦ ε n ω i) (fun ω ↦ Y n ω i) g β)
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (hA2 : AssumptionA2 g γ_Y c) (hA3 : AssumptionA3 P ε₀ γ_Y c q)
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    (hε_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ ε n ω i) ε₀ P P)
    {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop)
    (hrate : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (survivalFun (P.map Y₀) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2)
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) •
        (eplsEstimator (X n ω) (Y n ω) (y n) - β)) atTop (fun _ ↦ 0) := by
  have hβ : ‖β‖ = 1 := (hA0 0 0).1
  let s : ℕ → ℝ := fun n ↦ √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n))
  let S_n : ℕ → Ω → ℝ := fun n ω ↦ (∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i * g (Y n ω i)) /
      (eplsAsympConst γ_Y c * y n * g (y n) * (survivalFun (P.map Y₀) (y n)) ^ 2)
  let E_n : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    (1 / (eplsAsympConst γ_Y c * y n * g (y n) * (survivalFun (P.map Y₀) (y n)) ^ 2)) •
      ∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i • ε n ω i
  let B : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦ β + (S_n n ω)⁻¹ • E_n n ω
  have hs_pos (n : ℕ) : 0 < s n :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (hA1.survivalFun_pos (y n)))
  have hS_conv : TendstoInMeasure P S_n atTop (fun _ ↦ 1) :=
    tendstoInMeasure_signalTailCov_div hA1 hA2 hY_id hY_indep hy hnF
  have hE_conv : TendstoInMeasure P (fun n ω ↦ s n • E_n n ω) atTop (fun _ ↦ 0) :=
    (tendstoInMeasure_noiseTailCov_div hA1 hA2 hA3 hY_id hY_indep hε_id hy hnF hrate).congr
      (fun n ↦ ae_of_all _ fun ω ↦ by simp [s, E_n, smul_smul, div_eq_mul_inv]) EventuallyEq.rfl
  have hS_inv : TendstoInMeasure P (fun n ω ↦ (S_n n ω)⁻¹) atTop (fun _ ↦ 1) := by
    rw [tendstoInMeasure_iff_dist]; intro δ hδ; obtain ⟨η, hη_pos, hη⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hS_conv) η hη_pos) (fun _ ↦ bot_le)
      fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
    exact not_lt_of_ge hω (by simpa using hη hlt)
  have hB_conv : TendstoInMeasure P (fun n ω ↦ ((s n)⁻¹)⁻¹ • ((1 : ℝ)⁻¹ • B n ω - β))
      atTop (fun _ ↦ (0 : EuclideanSpace ℝ (Fin p))) :=
    (tendstoInMeasure_smul_zero hS_inv hE_conv).congr
      (fun n ↦ ae_of_all _ fun ω ↦ by simp [B, smul_smul, mul_comm (s n)]) EventuallyEq.rfl
  have hlem := lem_renormalised_sequence_in_prob (fun n ↦ inv_pos.mpr (hs_pos n)) (fun _ ↦ one_pos)
    (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hnF)) hβ hB_conv
  simp only [inv_inv, orthoProj_zero] at hlem
  have hbad : Tendsto (fun n ↦ P {ω | (1 : ℝ) / 2 ≤ ‖S_n n ω - 1‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_norm.mp hS_conv) ((1 : ℝ) / 2) (by norm_num)
  have hev_pos : ∀ᶠ n in atTop,
      0 < eplsAsympConst γ_Y c * y n * g (y n) * (survivalFun (P.map Y₀) (y n)) ^ 2 := by
    filter_upwards [hy.eventually ((eventually_gt_atTop (0 : ℝ)).and hA2.2.2.2.eventually_pos)]
      with n ⟨hyn, hgyn⟩
    have hlam : 0 < eplsAsympConst γ_Y c := eplsAsympConst_pos hA1.γ_pos hA2.1 hA2.2.1
    have hSn : 0 < survivalFun (P.map Y₀) (y n) := hA1.survivalFun_pos (y n); positivity
  rw [tendstoInMeasure_iff_norm] at hlem ⊢; intro δ hδ
  have hsum_zero : Tendsto (fun n ↦ P {ω | δ ≤ ‖s n • (‖B n ω‖⁻¹ • B n ω - β) - 0‖} +
        P {ω | (1 : ℝ) / 2 ≤ ‖S_n n ω - 1‖}) atTop (𝓝 0) := by
    rw [← zero_add (0 : ℝ≥0∞)]; exact (hlem δ hδ).add hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ bot_le)
    (hev_pos.mono fun n hΛ_pos ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _))
  by_cases hmem : (1 : ℝ) / 2 ≤ ‖S_n n ω - 1‖
  · exact Or.inr hmem
  · refine Or.inl ?_
    rw [not_le, Real.norm_eq_abs] at hmem
    have hSn_pos : 0 < S_n n ω := by linarith [(abs_lt.mp hmem).1]
    let Λ : ℝ := eplsAsympConst γ_Y c * y n * g (y n) * (survivalFun (P.map Y₀) (y n)) ^ 2
    have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'; let α : ℝ := Λ * S_n n ω
    have hα_pos : 0 < α := mul_pos hΛ_pos hSn_pos
    have hv_eq : eplsVec (X n ω) (Y n ω) (y n) = α • B n ω := by
      have hsig : (∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i * g (Y n ω i)) = α := by
        dsimp only [α, S_n, Λ]; exact (mul_div_cancel₀ _ hΛ_ne).symm
      have hnoi : (∑ i : Fin (n + 1), eplsWeight (Y n ω) (y n) i • ε n ω i) =
          (α * (S_n n ω)⁻¹) • E_n n ω := by
        dsimp only [α, E_n, Λ]; rw [smul_smul]
        have h1 : Λ * S_n n ω * (S_n n ω)⁻¹ * (1 / Λ) = 1 := by field_simp [hΛ_ne, hSn_pos.ne']
        rw [h1, one_smul]
      have hB_expand : α • B n ω = α • β + (α * (S_n n ω)⁻¹) • E_n n ω := by
        dsimp only [B]; rw [smul_add, smul_smul]
      rw [eplsVec_eq_signal_add_noise (X n ω) (ε n ω) (Y n ω) g β (fun i ↦ (hA0 n i).2 ω) (y n),
        hB_expand]
      exact congr_arg₂ (· + ·) (congr_arg (· • β) hsig) hnoi
    have hest_eq : eplsEstimator (X n ω) (Y n ω) (y n) = ‖B n ω‖⁻¹ • B n ω := by
      rw [eplsEstimator_def, hv_eq, norm_smul, Real.norm_of_nonneg hα_pos.le,
        mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one]
    simpa only [Set.mem_ofPred_eq, s, hest_eq] using hω

/-! ### 4. End-to-End Unconditional Consistency for Conjugate and Sparse SEPaLS -/

/-- **End-to-End Proposition 5 (`\label{prop-asymp-conj}`, lines 305–323)**:
under the assumptions of Proposition 2 (`(A₀)`–`(A₃)` and threshold conditions) and
$\theta_n \stackrel{\mathbb{P}}{\sim} c_\theta \sqrt{(n + 1)\bar F(y_n)} / \|\hat v(y_n)\|_2$
with $c_\theta > 0$,
$\sqrt{(n + 1)\bar F(y_n)}(\hat\beta_{\mathrm{map}}^{\mathrm{c}}(y_n) - \beta)
\stackrel{\mathbb{P}}{\longrightarrow} (\kappa_0 / c_\theta)\,P_\beta^\perp(\mu_0)$. -/
theorem prop_asymp_conj_of_assumptions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {Y₀ : Ω → ℝ} {f g : ℝ → ℝ} {ε₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {β : EuclideanSpace ℝ (Fin p)} {γ_Y c q c_θ : ℝ} (hc_θ : 0 < c_θ)
    (κ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin p))
    {X ε : (n : ℕ) → Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin p)}
    {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ} {y : ℕ → ℝ} {θ : ℕ → Ω → ℝ} (hA0 : ∀ n (i : Fin (n + 1)),
      IsInverseRegressionModel (fun ω ↦ X n ω i) (fun ω ↦ ε n ω i) (fun ω ↦ Y n ω i) g β)
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (hA2 : AssumptionA2 g γ_Y c) (hA3 : AssumptionA3 P ε₀ γ_Y c q)
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    (hε_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ ε n ω i) ε₀ P P)
    (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop)
    (hrate : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (survivalFun (P.map Y₀) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2)
      atTop (𝓝 0))
    (hθ : EquivInProb P θ (fun (n : ℕ) ω ↦ c_θ * √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) /
      ‖eplsVec (X n ω) (Y n ω) (y n)‖)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) •
        (conjMapEstimator (θ n ω) (X n ω) (Y n ω) (y n) κ₀ μ₀ - β))
      atTop (fun _ ↦ (κ₀ / c_θ) • orthoProj β μ₀) := prop_asymp_conj_sample
    (fun n ↦ Real.sqrt_pos.mpr (mul_pos (by positivity) (hA1.survivalFun_pos (y n))))
    (tendsto_sqrt_atTop.comp hnF) (hA0 0 0).1 hc_θ κ₀ μ₀
    (prop_recall hA0 hA1 hA2 hA3 hY_id hY_indep hε_id hy hnF hrate) hθ

/-- **End-to-End Proposition 7 (`\label{prop-asymp-sparse}`, lines 393–409)**:
under the assumptions of Proposition 2 (`(A₀)`–`(A₃)` and threshold conditions) and
$\theta_n \stackrel{\mathbb{P}}{\sim} c_\theta \sqrt{(n + 1)\bar F(y_n)} / \|\hat v(y_n)\|_2$
with $c_\theta > 0$ and $\lambda > 0$,
(1) for every $\beta_j \ne 0$,
$\sqrt{(n + 1)\bar F(y_n)}(\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) - \beta_j)
\stackrel{\mathbb{P}}{\longrightarrow} (\lambda / c_\theta)(\|\beta\|_1 \beta_j -
\mathrm{sign}(\beta_j))$, and (2) for every $\beta_j = 0$,
$\mathbb{P}(\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) = 0) \to 1$. -/
theorem prop_asymp_sparse_of_assumptions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {Y₀ : Ω → ℝ} {f g : ℝ → ℝ} {ε₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {β : EuclideanSpace ℝ (Fin p)} {γ_Y c q c_θ lam : ℝ} (hc_θ : 0 < c_θ) (hlam : 0 < lam)
    {X ε : (n : ℕ) → Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin p)}
    {Y : (n : ℕ) → Ω → Fin (n + 1) → ℝ} {y : ℕ → ℝ} {θ : ℕ → Ω → ℝ} (hA0 : ∀ n (i : Fin (n + 1)),
      IsInverseRegressionModel (fun ω ↦ X n ω i) (fun ω ↦ ε n ω i) (fun ω ↦ Y n ω i) g β)
    (hA1 : AssumptionA1 P Y₀ f γ_Y) (hA2 : AssumptionA2 g γ_Y c) (hA3 : AssumptionA3 P ε₀ γ_Y c q)
    (hY_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ Y n ω i) Y₀ P P)
    (hY_indep : ∀ n, Pairwise fun i j : Fin (n + 1) ↦ (fun ω ↦ Y n ω i) ⟂ᵢ[P] (fun ω ↦ Y n ω j))
    (hε_id : ∀ n (i : Fin (n + 1)), IdentDistrib (fun ω ↦ ε n ω i) ε₀ P P)
    (hy : Tendsto y atTop atTop)
    (hnF : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) atTop atTop)
    (hrate : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (survivalFun (P.map Y₀) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2)
      atTop (𝓝 0))
    (hθ : EquivInProb P θ (fun (n : ℕ) ω ↦ c_θ * √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) /
      ‖eplsVec (X n ω) (Y n ω) (y n)‖)) : (∀ j : Fin p, β j ≠ 0 → TendstoInMeasure P
        (fun (n : ℕ) ω ↦ √(((n : ℝ) + 1) * survivalFun (P.map Y₀) (y n)) *
          (sparseMapEstimator (θ n ω) (X n ω) (Y n ω) (y n) lam j - β j))
        atTop (fun _ ↦ (lam / c_θ) * (l1Norm β * β j - realSign (β j)))) ∧ (∀ j : Fin p, β j = 0 →
      Tendsto (fun n ↦ P.real {ω | sparseMapEstimator (θ n ω) (X n ω) (Y n ω) (y n) lam j = 0})
        atTop (𝓝 1)) := prop_asymp_sparse_sample
    (fun n ↦ Real.sqrt_pos.mpr (mul_pos (by positivity) (hA1.survivalFun_pos (y n))))
    (tendsto_sqrt_atTop.comp hnF) (hA0 0 0).1 hc_θ hlam
    (prop_recall hA0 hA1 hA2 hA3 hY_id hY_indep hε_id hy hnF hrate) hθ

/-! ### 5. Section 4.1 Pareto-Power Experimental Design Joint Non-Vacuity -/

/-- **Intended-domain joint non-vacuity for the Section 4.1 Pareto-power model
(`\label{sub-design}`, lines 423–456)**:
for every dimension $p \ge 2$ and every link exponent $c \in (0, 3/2)$ (covering the three
simulation exponents $c \in \{1, 1/2, 1/4\}$), the concrete probability measure
$P = \mathrm{volume}.\mathrm{withDensity}(\mathrm{simParetoDensity})$ on $\mathbb{R}$ with
$\gamma_Y = 1/5$, $Y_0 = \mathrm{id}$, $g(t) = t^c$, $\beta = \mathrm{simTrueBeta}\ p$,
$q = 6 / c > 1 / (c \gamma_Y)$, and $y_n = 2 (n + 1)^{6 / (30 + c)}$ jointly satisfies
`IsProbabilityMeasure P`, `AssumptionA1`, `AssumptionA2`, `AssumptionA3`,
`IsInverseRegressionModel`, and all three threshold rate conditions of Proposition 2. -/
theorem exists_sepals_pareto_design_nonvacuity {p : ℕ} (hp : 2 ≤ p)
    {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 3 / 2) :
    let P : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (simParetoDensity t))
    let g : ℝ → ℝ := fun t ↦ t ^ c
    let β : EuclideanSpace ℝ (Fin p) := simTrueBeta p
    let ε₀ : ℝ → EuclideanSpace ℝ (Fin p) := fun _ ↦ 0
    let X₀ : ℝ → EuclideanSpace ℝ (Fin p) := fun ω ↦ g ω • β
    let q : ℝ := 6 / c
    let y : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 1) ^ (6 / (30 + c))
    ∃ _ : IsProbabilityMeasure P,
      AssumptionA1 P id simParetoDensity (1 / 5) ∧ AssumptionA2 g (1 / 5) c ∧
      AssumptionA3 P ε₀ (1 / 5) c q ∧ IsInverseRegressionModel X₀ ε₀ id g β ∧
      Tendsto y atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map id) (y n)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1) * (survivalFun (P.map id) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2)
        atTop (𝓝 0) := by
  intro P g β ε₀ X₀ q y
  have hP_prob : IsProbabilityMeasure P := ⟨by
    dsimp only [P]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_of_integral_eq_one integral_simParetoDensity)
        (ae_of_all _ simParetoDensity_nonneg),
      integral_simParetoDensity, ENNReal.ofReal_one]⟩
  have hA1 : AssumptionA1 P id simParetoDensity (1 / 5) :=
    ⟨by norm_num, by norm_num, measurable_id, measurable_simParetoDensity,
      simParetoDensity_nonneg, Measure.map_id, isRegularlyVarying_simParetoDensity⟩
  have hA2 : AssumptionA2 g (1 / 5) c := assumptionA2_rpow_of_lt hc_pos hc_lt
  have hA3 : AssumptionA3 P ε₀ (1 / 5) c q := by
    refine ⟨?_, ?_⟩
    · dsimp only [q]; rw [show 1 / (c * (1 / 5)) = 5 / c by ring]
      exact div_lt_div_of_pos_right (by norm_num) hc_pos
    · have hq_pos : 0 < q := div_pos (by norm_num) hc_pos
      have hzero : (fun ω : ℝ ↦ ‖ε₀ ω‖ ^ q) = fun _ ↦ 0 := by
        ext ω; simp [ε₀, Real.zero_rpow hq_pos.ne']
      rw [hzero]; exact integrable_zero _ _ _
  have hA0 : IsInverseRegressionModel X₀ ε₀ id g β :=
    ⟨norm_simTrueBeta hp, fun ω ↦ by simp [X₀, ε₀]⟩
  have h30c_pos : 0 < 30 + c := by linarith
  have hα_pos : 0 < 6 / (30 + c) := div_pos (by norm_num) h30c_pos
  have hn1_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hy_top : Tendsto y atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two ((tendsto_rpow_atTop hα_pos).comp hn1_top)
  have hS_eq (n : ℕ) : survivalFun (P.map id) (y n) = ((n : ℝ) + 1) ^ (-30 / (30 + c)) := by
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := zero_lt_one.trans_le hn1_ge
    have hy_ge : 2 ≤ y n := by dsimp only [y]; linarith [Real.one_le_rpow hn1_ge hα_pos.le]
    rw [hA1.survivalFun_eq_setIntegral_Ioi (y n), setIntegral_Ioi_simParetoDensity hy_ge]
    dsimp only [y]; rw [mul_div_cancel_left₀ _ two_ne_zero, ← Real.rpow_mul hn1_pos.le]
    congr 1; ring
  have hnF_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map id) (y n))
      atTop atTop := by
    have hcongr : (fun n : ℕ ↦ ((n : ℝ) + 1) * survivalFun (P.map id) (y n)) =
        fun n : ℕ ↦ ((n : ℝ) + 1) ^ (c / (30 + c)) := by
      ext n; have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hS_eq n]; nth_rw 1 [← Real.rpow_one ((n : ℝ) + 1)]; rw [← Real.rpow_add hn1_pos]
      congr 1; field_simp [h30c_pos.ne']; ring
    rw [hcongr]; exact (tendsto_rpow_atTop (div_pos hc_pos h30c_pos)).comp hn1_top
  have hrate_zero : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1) * (survivalFun (P.map id) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2)
      atTop (𝓝 0) := by
    have hcongr : (fun n : ℕ ↦
        ((n : ℝ) + 1) * (survivalFun (P.map id) (y n)) ^ (1 - 2 / q) / (g (y n)) ^ 2) =
        fun n : ℕ ↦ (((2 : ℝ) ^ c) ^ 2)⁻¹ * (((n : ℝ) + 1) ^ (c / (30 + c)))⁻¹ := by
      ext n; have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnum : ((n : ℝ) + 1) * (survivalFun (P.map id) (y n)) ^ (1 - 2 / q) =
          ((n : ℝ) + 1) ^ ((11 * c) / (30 + c)) := by
        rw [hS_eq n, ← Real.rpow_mul hn1_pos.le]
        nth_rw 1 [← Real.rpow_one ((n : ℝ) + 1)]; rw [← Real.rpow_add hn1_pos]
        congr 1; dsimp only [q]; field_simp [h30c_pos.ne', hc_pos.ne']; ring
      have hden : (g (y n)) ^ 2 = ((2 : ℝ) ^ c) ^ 2 * ((n : ℝ) + 1) ^ ((12 * c) / (30 + c)) := by
        dsimp only [g, y]; rw [Real.mul_rpow zero_le_two (by positivity), mul_pow,
          ← Real.rpow_mul hn1_pos.le, ← Real.rpow_natCast (((n : ℝ) + 1) ^ _) 2,
          ← Real.rpow_mul hn1_pos.le, Nat.cast_ofNat]
        congr 2; ring
      have hpow_split : ((n : ℝ) + 1) ^ ((12 * c) / (30 + c)) =
          ((n : ℝ) + 1) ^ ((11 * c) / (30 + c)) * ((n : ℝ) + 1) ^ (c / (30 + c)) := by
        rw [← Real.rpow_add hn1_pos]; congr 1; ring
      have h2c_ne : ((2 : ℝ) ^ c) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos zero_lt_two c).ne'
      have h11_ne : ((n : ℝ) + 1) ^ ((11 * c) / (30 + c)) ≠ 0 :=
        (Real.rpow_pos_of_pos hn1_pos _).ne'
      rw [hnum, hden, hpow_split]; field_simp [h2c_ne, h11_ne]
    rw [hcongr]; simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (div_pos hc_pos h30c_pos)).comp hn1_top)).const_mul
      ((((2 : ℝ) ^ c) ^ 2)⁻¹)
  exact ⟨hP_prob, hA1, hA2, hA3, hA0, hy_top, hnF_top, hrate_zero⟩

end Papers.arxiv_2403_09503

end
