module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.LocalPolynomial
public import Papers.arxiv_2409_16585.Model
public import Papers.arxiv_2409_16585.RegimeComparison

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2409.16585`

Formal counterexamples verified under standard Lean axioms for the statement discrepancies in
`arXiv:2409.16585` (`ex_article_ReviewPhase2.tex`), complementing
the repaired formulations proved in `Model.lean` and the companion modules (including `L323`
duplicate `\tilde{R}_\infty` in `\label{lem:risk:monotonicity}`):

1. **Condition `h_low < 1` in `\Sigma_{\mathfrak{h}}(\beta, L)`** (`L152`, `L177–194`,
   `\label{l_2}` `L252`, `\label{l_infty}` `L295`): at `h_low = 1`, all four minimax risks vanish.
2. **Low-noise exponent `n^{-2\beta}` vs `n^{-\beta}`** (`\label{eq:addtive:minimax:2}`, `L190`):
   at `σ = 0`, `h_low = 1/4`, `β = 1`, `L = 1`, `c * n⁻¹ ≤ additiveMinimaxRiskLInf` rules out
   `O(n^{-2})`.
3. **Normalization `(n * h)⁻¹` in `\mathcal{B}_{nx}`** (`\label{eq:W*def}`, `L990–995`, `L994`):
   omitting `(n * h)⁻¹` in `\mathcal{B}_{nx}` makes weights sum to `2 ≠ 1` at `(0, 2, 1/4, 1/2)`.
4. **Bandwidth conditions and moment sum in `\label{basic properties of W}`** (`L1026–1036`,
   `L1029`): `equispacedRectGramMatrix 1 1 (1/3) 0 = 0` is singular with zero weight sum, and the
   partial moment sum up to `k = 1` instead of `n = 4` equals `-1/10 ≠ 0` at `(1, 4, 1/2, 1/2)`.
5. **Orlicz displays and squaring in `\label{basic properties of subgau and subexp}`** (`L368`,
   `L372`, `L379`): on `(ℝ, gaussianReal 0 1)` with `Z = id`, `‖Z‖_{ψ_2} = √(8/3)` while
   `‖Z^2‖_{ψ_1} = 8/3 ≠ √(8/3)`, and the exponential-free displays give `1/√2` and `1/2`.
6. **Square-root factor, bias exponent, and tail constant** (`L1101–1102`, `L1549`, `L1526`):
   `\label{passing from square to no square}` at `L1101–1102` writes `\mathfrak{h}^2` instead of
   `\mathfrak{h}^{-2}` (whereas `L1556` writes `1 / \mathfrak{h}`), `L1549` writes `h_n^{-\beta}`
   instead of `h_n^\beta`, and `L1526` omits `2` in `\int_A^\infty \exp(-\lambda\sqrt{s})\,ds`.
7. **Prefactor `2` in sub-exponential Bernstein inequality** (`L401–408`, `L404`): for a centered
   uniform Rademacher sign on `Bool`, `P(|Z_1| ≥ 1/2) = 1 > \exp(-c \min(\dots))` for all `c > 0`.
8. **Universal quantifier `"whenever \lambda_j < \lambda"` in `\label{lem:likelihoodratio2}`**
   (`L1145–1149`, `L1148`): for `m ≥ 2`, `P_{\nu_j}(\Lambda(\nu_0, \nu_j) > m^{-\lambda_j}) → 0`
   as `\lambda_j → -\infty`, so it cannot exceed `p^* > 0` for all `\lambda_j < \lambda`.
9. **Weak-noise inequality direction and unclamped strong-noise display in Section 2.1** (`L260`,
   `L266`): `L266` writes `R_2 \ll \tilde{R}_2` for `\sigma_n \ll 1`, reversing `\tilde{R}_2 \ll
   R_2`; `L260` drops `\min\{1, \dots\}` without `\sigma_n^4 = O(n)`, which fails at `\sigma_n = n`.
10. **Zero-weight boundary in `\label{lM}`** (`L392–399`): at `a = 0 \in \mathbb{R}^n_{\ge 0}` and
    `t = 1 \ge 0`, both weak (`\ge` and `\le`) tail probabilities equal `1 > \exp(-1)`.

## Main declarations

* Sections 1–2: `mem_boundedHolderClass_one_iff`, `speckleMinimaxRiskL2_h_low_one_eq_zero`,
  `speckleMinimaxRiskLInf_h_low_one_eq_zero`, `additiveMinimaxRiskL2_h_low_one_eq_zero`,
  `additiveMinimaxRiskLInf_h_low_one_eq_zero`, `additiveMinimaxRiskLInf_zero_ge_inv_n`,
  `not_additiveMinimaxRiskLInf_zero_isBigO_rpow_neg_two`.
* Sections 3–4: `unnormalizedRectGramMatrix`, `unnormalizedRectWeight`,
  `unnormalizedRectWeight_sum_ne_one_counterexample`, `rectLpeSingularity_counterexample`,
  `literal_partial_moment_sum_ne_zero_counterexample`.
* Section 5: `orliczPsiNorm_two_id_gaussianReal`, `orliczPsiNorm_one_sq_ne_self_counterexample`,
  `naiveSubgauFormula`, `naiveSubgauFormula_ne_orliczPsiNorm_counterexample`,
  `naiveSubexpFormula`, `naiveSubexpFormula_ne_orliczPsiNorm_counterexample`.
* Sections 6–10: `not_sq_sqrt_sub_le_h_low_sq`, `rpow_neg_beta_gt_rpow_beta_of_lt_one`,
  `tendsto_rpow_neg_beta_atTop_of_tendsto_zero`, `integral_Ioi_exp_neg_sqrt_at_zero_ne_one`,
  `rademacherMeasure`, `instIsProbabilityMeasureRademacherMeasure`, `rademacherSign`,
  `not_subexp_bernstein_without_two_factor`, `not_likelihoodRatio_gt_forall_lt_lam`,
  `not_speckleMinimaxRiskL2_isBigO_additiveMinimaxRiskL2_of_weak_noise`,
  `not_speckleMinimaxRiskL2_isLittleO_additiveMinimaxRiskL2_of_weak_noise`,
  `not_speckleMinimaxRiskL2_isTheta_unclamped_at_sigma_natCast`,
  `laurentMassart_weak_tail_zero_weights_counterexample`.

## Source correspondence & errata

`ex_article_ReviewPhase2.tex` (`arXiv:2409.16585`): `L152`,
`L177–194`, `L252`, `L295` (Sec. 1); `\label{eq:addtive:minimax:2}` `L190` (Sec. 2);
`\label{eq:W*def}` `L990–995` (Sec. 3); `\label{basic properties of W}` `L1026–1036` (Sec. 4);
`\label{basic properties of subgau and subexp}` `L368, L372, L379` (Sec. 5);
`\label{passing from square to no square}` `L1101–1102`, `L1526`, `L1549` (Sec. 6);
`\label{berstein's inequality for sub-exponential distribution}` `L401–408` (Sec. 7);
`\label{lem:likelihoodratio2}` `L1145–1149` (Sec. 8); `L260, L266` (Sec. 9);
`\label{lM}` `L392–399` (Sec. 10).
-/

public section
noncomputable section
open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology
namespace Papers.arxiv_2409_16585.Counterexamples
open Papers.arxiv_2409_16585

/-! ### 1. Condition `h_low < 1` in `Σ_h(β, L)` (`L152`, `L177–194`, `L252`, `L295`) -/
section BoundedHolderOne

/-- Membership in `boundedHolderClass 1 β L` holds if and only if `0 ≤ L` and `f x = 1` for every
`x ∈ [0, 1]`. -/
theorem mem_boundedHolderClass_one_iff {β L : ℝ} {f : ℝ → ℝ} :
    f ∈ boundedHolderClass 1 β L ↔ 0 ≤ L ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 1 := by
  rw [mem_boundedHolderClass_iff]
  refine ⟨fun ⟨hfH, hbd⟩ ↦ ⟨hfH.nonneg_const zero_lt_one, fun x hx ↦
      le_antisymm (hbd x hx).2 (hbd x hx).1⟩,
    fun ⟨hL, hEq⟩ ↦ ⟨(Real.isBetaHolderOn_const hL 1).congr fun x hx ↦ (hEq x hx).symm,
      fun x hx ↦ ⟨(hEq x hx).ge, (hEq x hx).le⟩⟩⟩

private lemma l2RiskOnUnit_const_one_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) {β L : ℝ}
    {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass 1 β L) : l2RiskOnUnit μ (fun _ _ ↦ 1) f = 0 := by
  have hEq := (mem_boundedHolderClass_one_iff.mp hf).2
  rw [l2RiskOnUnit_def, lintegral_congr (fun _ ↦ setLIntegral_eq_zero measurableSet_Icc
    fun x hx ↦ by simp [hEq x hx]), lintegral_zero]

private lemma lInfRiskOnUnit_const_one_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) {β L : ℝ}
    {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass 1 β L) : lInfRiskOnUnit μ (fun _ _ ↦ 1) f = 0 := by
  have hEq := (mem_boundedHolderClass_one_iff.mp hf).2
  have hae : (fun x : ℝ ↦ (1 : ℝ) - f x) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by simp [hEq x hx]
  rw [lInfRiskOnUnit_def, lintegral_congr (fun _ ↦ by rw [eLpNorm_congr_ae hae, eLpNorm_zero]),
    lintegral_zero]

/-- At `h_low = 1`, the speckle `L^2` minimax risk `speckleMinimaxRiskL2 n σ 1 β L` vanishes
identically via the constant estimator `1`. -/
theorem speckleMinimaxRiskL2_h_low_one_eq_zero (n : ℕ) (σ β L : ℝ) :
    speckleMinimaxRiskL2 n σ 1 β L = 0 :=
  (speckleMinimaxRiskL2_def n σ 1 β L).symm ▸ le_antisymm (iInf₂_le_of_le (fun _ _ ↦ (1 : ℝ))
    measurable_const (iSup₂_le fun _ hf ↦ (l2RiskOnUnit_const_one_eq_zero _ hf).le)) zero_le
/-- At `h_low = 1`, the speckle `L^∞` minimax risk `speckleMinimaxRiskLInf n σ 1 β L` vanishes
identically via the constant estimator `1`. -/
theorem speckleMinimaxRiskLInf_h_low_one_eq_zero (n : ℕ) (σ β L : ℝ) :
    speckleMinimaxRiskLInf n σ 1 β L = 0 :=
  (speckleMinimaxRiskLInf_def n σ 1 β L).symm ▸ le_antisymm (iInf₂_le_of_le (fun _ _ ↦ (1 : ℝ))
    measurable_const (iSup₂_le fun _ hf ↦ (lInfRiskOnUnit_const_one_eq_zero _ hf).le)) zero_le
/-- At `h_low = 1`, the additive `L^2` minimax risk `additiveMinimaxRiskL2 n σ 1 β L` vanishes
identically via the constant estimator `1`. -/
theorem additiveMinimaxRiskL2_h_low_one_eq_zero (n : ℕ) (σ β L : ℝ) :
    additiveMinimaxRiskL2 n σ 1 β L = 0 :=
  (additiveMinimaxRiskL2_def n σ 1 β L).symm ▸ le_antisymm (iInf₂_le_of_le (fun _ _ ↦ (1 : ℝ))
    measurable_const (iSup₂_le fun _ hf ↦ (l2RiskOnUnit_const_one_eq_zero _ hf).le)) zero_le
/-- At `h_low = 1`, the additive `L^∞` minimax risk `additiveMinimaxRiskLInf n σ 1 β L` vanishes
identically via the constant estimator `1`. -/
theorem additiveMinimaxRiskLInf_h_low_one_eq_zero (n : ℕ) (σ β L : ℝ) :
    additiveMinimaxRiskLInf n σ 1 β L = 0 :=
  (additiveMinimaxRiskLInf_def n σ 1 β L).symm ▸ le_antisymm (iInf₂_le_of_le (fun _ _ ↦ (1 : ℝ))
    measurable_const (iSup₂_le fun _ hf ↦ (lInfRiskOnUnit_const_one_eq_zero _ hf).le)) zero_le
end BoundedHolderOne

/-! ### 2. Low-Noise Exponent `n^{-2β}` vs `n^{-β}` in `\label{eq:addtive:minimax:2}` (`L190`) -/
section AdditiveLInfExponent

private lemma abs_normalizedSmoothBump_one_le_half (u : ℝ) :
    0 ≤ Real.normalizedSmoothBump 1 1 1 u ∧ Real.normalizedSmoothBump 1 1 1 u ≤ 1 / 2 := by
  refine ⟨Real.normalizedSmoothBump_nonneg zero_le_one zero_le_one u, ?_⟩
  by_cases hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  · have hdiff := (Real.contDiff_normalizedSmoothBump 1 1 1).differentiable (by simp)
    have hderiv : ∀ t : ℝ, ‖deriv (Real.normalizedSmoothBump 1 1 1) t‖ ≤ 1 / 2 := fun t ↦ by
      have h := Real.abs_iteratedDeriv_normalizedSmoothBump_le_mul (β := 1) zero_le_one
        zero_le_one t
      rw [Real.holderOrder_of_le_one le_rfl, zero_add, iteratedDeriv_one, one_mul] at h
      simpa only [Real.norm_eq_abs] using h
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff t)
      (fun t _ ↦ hderiv t) trivial trivial (x := -1 / 2) (y := u)
    rw [Real.normalizedSmoothBump_eq_zero_of_notMem 1 1 1 (fun h ↦ lt_irrefl (-1 / 2 : ℝ) h.1),
      sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdist : |u - (-1 / 2 : ℝ)| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact (le_abs_self _).trans (hmvt.trans (by linarith))
  · rw [Real.normalizedSmoothBump_eq_zero_of_notMem 1 1 1 hu]; norm_num
private lemma bumpWitness_mem_boundedHolderClass {n : ℕ} (hn : 1 ≤ n) :
    (fun x : ℝ ↦ 1 - (1 / (2 * (n : ℝ))) *
      Real.normalizedSmoothBump 1 1 1 ((x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ))))) ∈
      boundedHolderClass (1 / 4) 1 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hδ_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(show (1 : ℝ) ≤ n by exact_mod_cast hn)])
  have hbump : Real.IsBetaHolderOn 1 1 0 1 (fun x : ℝ ↦ (1 / (2 * (n : ℝ))) *
      Real.normalizedSmoothBump 1 1 1 ((x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ))))) := by
    simpa only [Real.rpow_one] using Real.isBetaHolderOn_normalizedSmoothBump (β := 1) (L := 1)
      (c := 1) (δ := 1 / (2 * (n : ℝ))) (a := 0) (b₀ := 1) one_pos one_pos zero_le_one le_rfl hδ
      zero_le_one (1 / (4 * (n : ℝ)))
  rw [mem_boundedHolderClass_iff]; refine ⟨?_, fun x _ ↦ ?_⟩
  · have hs := (Real.isBetaHolderOn_const (le_rfl : (0 : ℝ) ≤ 0) 1).sub hbump
    rwa [zero_add] at hs
  · obtain ⟨h0, hhalf⟩ := abs_normalizedSmoothBump_one_le_half
      ((x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ))))
    have hle : (1 / (2 * (n : ℝ))) *
        Real.normalizedSmoothBump 1 1 1 ((x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ)))) ≤ 1 / 4 :=
      (mul_le_mul hδ_le hhalf h0 (by norm_num)).trans_eq (by norm_num)
    exact ⟨by linarith, by linarith [mul_nonneg hδ.le h0]⟩
private lemma essSup_ge_of_measure_pos {α : Type*} [MeasurableSpace α] (ν₀ : Measure α)
    (h : α → ℝ≥0∞) (c : ℝ≥0∞) (hc : ν₀ {x | c ≤ h x} ≠ 0) : c ≤ essSup h ν₀ := by
  rw [essSup_eq_sInf]; exact le_sInf fun _ ha ↦ not_lt.mp fun hac ↦
    hc (measure_mono_null (fun _ hx ↦ hac.trans_le hx) ha)

/-- At `σ = 0`, `h_low = 1 / 4`, `β = 1`, and `L = 1`, the additive `L^∞` minimax risk is bounded
below by `c * n⁻¹` for a universal constant `c > 0` and all `n ≥ 1`. -/
theorem additiveMinimaxRiskLInf_zero_ge_inv_n :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ)⁻¹ ≤ (additiveMinimaxRiskLInf n 0 (1 / 4) 1 1).toReal := by
  let φ : ℝ → ℝ := Real.normalizedSmoothBump 1 1 1
  have hφ0 : 0 < φ 0 :=
    Real.normalizedSmoothBump_pos_of_mem zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩
  have hφ_cont : Continuous φ := (Real.contDiff_normalizedSmoothBump 1 1 1).continuous
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := 0))
    (φ 0 / 2) (half_pos hφ0)
  simp only [Real.dist_eq, sub_zero] at hr_ball
  let s : ℝ := min (r / 2) (1 / 4)
  have hs_pos : 0 < s := lt_min (half_pos hr_pos) (by norm_num)
  have hs_lt_r : s < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hs_le_q : s ≤ 1 / 4 := min_le_right _ _
  refine ⟨φ 0 / 8, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 0 < 1 / (2 * (n : ℝ)) := by positivity
  let ν₀ : ℝ → ℝ := fun _ ↦ 1
  let ν₁ : ℝ → ℝ := fun x ↦ 1 - (1 / (2 * (n : ℝ))) *
    φ ((x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ))))
  have hν₀_mem : ν₀ ∈ boundedHolderClass (1 / 4) 1 1 :=
    const_one_mem_boundedHolderClass (by norm_num) zero_le_one
  have hν₁_mem : ν₁ ∈ boundedHolderClass (1 / 4) 1 1 := bumpWitness_mem_boundedHolderClass hn
  have hmeas_eq : additiveSampleMeasure n 0 ν₁ = additiveSampleMeasure n 0 ν₀ := by
    rw [additiveSampleMeasure_def, additiveSampleMeasure_def]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    have hnot : (gridPoint n i - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ))) ∉
        Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun hmem ↦ by
      have hlt := hmem.2; rw [div_lt_iff₀ hδ] at hlt
      have hgrid : 1 / (n : ℝ) ≤ gridPoint n i := by
        rw [gridPoint_apply, div_le_div_iff_of_pos_right hn_pos]; linarith
      have hhalf : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) :=
        div_lt_div_of_pos_left zero_lt_one hn_pos (by linarith)
      have hsum : (1 / 2 : ℝ) * (1 / (2 * (n : ℝ))) + 1 / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
        ring
      linarith
    have hφz : φ ((gridPoint n i - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ)))) = 0 :=
      Real.normalizedSmoothBump_eq_zero_of_notMem 1 1 1 hnot
    change gaussianReal (1 - (1 / (2 * (n : ℝ))) *
      φ ((gridPoint n i - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ))))) _ = _
    rw [hφz, mul_zero, sub_zero]
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hdiff_eq : (fun x ↦ ν₀ x - ν₁ x) = fun x ↦
      (1 / (2 * (n : ℝ))) * φ ((x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ)))) :=
    funext fun x ↦ by change 1 - (1 - _) = _; ring
  have hdiff_cont : Continuous (fun x ↦ ν₀ x - ν₁ x) := hdiff_eq ▸
    continuous_const.mul (hφ_cont.comp ((continuous_id.sub continuous_const).div_const _))
  let a : ℝ := 1 / (4 * (n : ℝ)) - s / (2 * (n : ℝ))
  let b : ℝ := 1 / (4 * (n : ℝ)) + s / (2 * (n : ℝ))
  have hab : a < b := by dsimp [a, b]; linarith [show 0 < s / (2 * (n : ℝ)) by positivity]
  have hIoo_sub : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    have ha0 : 0 ≤ a := by
      dsimp [a]; rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hs_le_q, hn_pos]
    have h1 : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2 : s / (2 * (n : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hs_le_q, hn1]
    exact ⟨ha0.trans hx.1.le, hx.2.le.trans (by dsimp [b]; linarith)⟩
  have hpt_ge : ∀ x ∈ Set.Ioo a b,
      ENNReal.ofReal ((φ 0 / 4) * (n : ℝ)⁻¹) ≤ ‖ν₀ x - ν₁ x‖ₑ := fun x hx ↦ by
    have hu_abs : |(x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ)))| < r := by
      rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
      have hx1 : |x - 1 / (4 * (n : ℝ))| < s / (2 * (n : ℝ)) := abs_sub_lt_iff.mpr
        ⟨by dsimp [b] at hx; linarith [hx.2], by dsimp [a] at hx; linarith [hx.1]⟩
      calc |x - 1 / (4 * (n : ℝ))|
          < s * (1 / (2 * (n : ℝ))) := by simpa [div_eq_mul_inv] using hx1
        _ < r * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_right hs_lt_r hδ
    have hφu : φ 0 / 2 ≤ φ ((x - 1 / (4 * (n : ℝ))) / (1 / (2 * (n : ℝ)))) := by
      linarith [(abs_lt.mp (hr_ball hu_abs)).1]
    have hsub : (φ 0 / 4) * (n : ℝ)⁻¹ ≤ ν₀ x - ν₁ x := by
      rw [congrFun hdiff_eq x]
      exact (show (φ 0 / 4) * (n : ℝ)⁻¹ = (1 / (2 * (n : ℝ))) * (φ 0 / 2) by
        field_simp [hn_pos.ne']; ring).trans_le (mul_le_mul_of_nonneg_left hφu hδ.le)
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hsub.trans (le_abs_self _))
  have hvol_pos : ν {x | ENNReal.ofReal ((φ 0 / 4) * (n : ℝ)⁻¹) ≤ ‖ν₀ x - ν₁ x‖ₑ} ≠ 0 := by
    have hpos : 0 < ν {x | ENNReal.ofReal ((φ 0 / 4) * (n : ℝ)⁻¹) ≤ ‖ν₀ x - ν₁ x‖ₑ} := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦ ⟨hpt_ge x hx, hIoo_sub hx⟩)
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
    exact hpos.ne'
  have heLp_ge : ENNReal.ofReal ((φ 0 / 4) * (n : ℝ)⁻¹) ≤ eLpNorm (fun x ↦ ν₀ x - ν₁ x) ⊤ ν := by
    rw [eLpNorm_exponent_top hdiff_cont.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    exact essSup_ge_of_measure_pos ν _ _ hvol_pos
  have hrisk_le : ENNReal.ofReal ((φ 0 / 8) * (n : ℝ)⁻¹) ≤
      additiveMinimaxRiskLInf n 0 (1 / 4) 1 1 := by
    rw [additiveMinimaxRiskLInf_def]; refine le_iInf₂ fun νHat hν ↦ ?_
    let P := additiveSampleMeasure n 0 ν₀
    have : IsProbabilityMeasure P := instIsProbabilityMeasureAdditiveSampleMeasure n 0 ν₀
    let S := ⨆ g ∈ boundedHolderClass (1 / 4) 1 1,
      lInfRiskOnUnit (additiveSampleMeasure n 0 g) νHat g
    have h0 : lInfRiskOnUnit P νHat ν₀ ≤ S := le_iSup₂ (f := fun g (_ :
      g ∈ boundedHolderClass (1 / 4) 1 1) ↦ lInfRiskOnUnit (additiveSampleMeasure n 0 g) νHat g)
      ν₀ hν₀_mem
    have h1 : lInfRiskOnUnit P νHat ν₁ ≤ S := by
      dsimp only [P]; rw [← hmeas_eq]
      exact le_iSup₂ (f := fun g (_ : g ∈ boundedHolderClass (1 / 4) 1 1) ↦
        lInfRiskOnUnit (additiveSampleMeasure n 0 g) νHat g) ν₁ hν₁_mem
    have htri_y : ∀ y : Fin n → ℝ, eLpNorm (fun x ↦ ν₀ x - ν₁ x) ⊤ ν ≤
        eLpNorm (fun x ↦ νHat y x - ν₀ x) ⊤ ν + eLpNorm (fun x ↦ νHat y x - ν₁ x) ⊤ ν :=
      fun y ↦ (show (fun x ↦ ν₀ x - ν₁ x) = -(fun x ↦ νHat y x - ν₀ x) +
        (fun x ↦ νHat y x - ν₁ x) from funext fun x ↦ by dsimp [ν₀]; ring) ▸
        (eLpNorm_add_le le_top).trans_eq (by rw [eLpNorm_neg])
    have h2S : ENNReal.ofReal ((φ 0 / 4) * (n : ℝ)⁻¹) ≤ 2 * S := heLp_ge.trans (calc
      eLpNorm (fun x ↦ ν₀ x - ν₁ x) ⊤ ν = ∫⁻ _, eLpNorm (fun x ↦ ν₀ x - ν₁ x) ⊤ ν ∂P := by simp
      _ ≤ ∫⁻ y, (eLpNorm (fun x ↦ νHat y x - ν₀ x) ⊤ ν +
            eLpNorm (fun x ↦ νHat y x - ν₁ x) ⊤ ν) ∂P := lintegral_mono htri_y
      _ = lInfRiskOnUnit P νHat ν₀ + lInfRiskOnUnit P νHat ν₁ := by
          rw [lintegral_add_left (measurable_eLpNorm_restrict_Icc hν measurable_const),
            lInfRiskOnUnit_def, lInfRiskOnUnit_def]
      _ ≤ S + S := add_le_add h0 h1
      _ = 2 * S := (two_mul S).symm)
    rw [show (φ 0 / 4) * (n : ℝ)⁻¹ = 2 * ((φ 0 / 8) * (n : ℝ)⁻¹) by ring,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2S
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2S
  have hne_top : additiveMinimaxRiskLInf n 0 (1 / 4) 1 1 ≠ ⊤ :=
    ((additiveMinimaxRiskLInf_le_one n 0 (by norm_num)).trans_lt ENNReal.one_lt_top).ne
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono hne_top hrisk_le)

/-- At `σ = 0`, `h_low = 1 / 4`, `β = 1`, and `L = 1`, the additive `L^∞` minimax risk is not
`O(n^{-2})` as `n → ∞`. -/
theorem not_additiveMinimaxRiskLInf_zero_isBigO_rpow_neg_two :
    ¬ ((fun n : ℕ ↦ (additiveMinimaxRiskLInf n 0 (1 / 4) 1 1).toReal) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ))) := by
  intro hO
  obtain ⟨c, hc_pos, hc_ge⟩ := additiveMinimaxRiskLInf_zero_ge_inv_n
  obtain ⟨C, hC_bound⟩ := hO.bound; obtain ⟨N, hN⟩ := eventually_atTop.mp hC_bound
  let n : ℕ := max N (Nat.ceil (C / c) + 1)
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans (le_max_right N _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hbd := hN n (le_max_left N _)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbd
  have hmul : c * (n : ℝ)⁻¹ ≤ C * ((n : ℝ) ^ 2)⁻¹ := by
    have h1 := (hc_ge n hn1).trans hbd
    rwa [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast] at h1
  have hcn : c * (n : ℝ) ≤ C := by
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_pos_of_pos hn_pos).le
    rwa [show c * (n : ℝ)⁻¹ * (n : ℝ) ^ 2 = c * n by field_simp [hn_pos.ne'],
      show C * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 = C by field_simp [(sq_pos_of_pos hn_pos).ne']]
      at hmul2
  have hgt : C / c < (n : ℝ) := (Nat.le_ceil (C / c)).trans_lt (by
    exact_mod_cast (Nat.lt_succ_self _).trans_le (le_max_right N (Nat.ceil (C / c) + 1)))
  linarith [(div_lt_iff₀' hc_pos).mp hgt]

end AdditiveLInfExponent

/-! ### 3. Unnormalized Gram Matrix `B_{nx}` in `\label{eq:W*def}` (`L990–995`) -/

section UnnormalizedGram

/-- Unnormalized local-polynomial Gram matrix omitting the `(n * h)⁻¹` sample-bandwidth scaling
factor. -/
def unnormalizedRectGramMatrix (k n : ℕ) (h x : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  lpeGramMatrix k Finset.univ
    (fun i ↦ rectKernel ((lpeGridPoint n i - x) / h)) (lpeGridPoint n) h x

/-- Definitional unfolding of `unnormalizedRectGramMatrix`. -/
theorem unnormalizedRectGramMatrix_def (k n : ℕ) (h x : ℝ) :
    unnormalizedRectGramMatrix k n h x = lpeGramMatrix k Finset.univ
      (fun i ↦ rectKernel ((lpeGridPoint n i - x) / h)) (lpeGridPoint n) h x := by rfl
/-- Entrywise evaluation of `unnormalizedRectGramMatrix`. -/
@[simp, grind =]
theorem unnormalizedRectGramMatrix_apply (k n : ℕ) (h x : ℝ) (r c : Fin (k + 1)) :
    unnormalizedRectGramMatrix k n h x r c =
      ∑ i : Fin n, rectKernel ((lpeGridPoint n i - x) / h) *
        (lpeBasisVec k ((lpeGridPoint n i - x) / h) r *
          lpeBasisVec k ((lpeGridPoint n i - x) / h) c) := by
  rw [unnormalizedRectGramMatrix_def, lpeGramMatrix_apply]
/-- Local-polynomial weight retaining `(n * h)⁻¹` outside while inverting
`unnormalizedRectGramMatrix` without `(n * h)⁻¹` inside. -/
def unnormalizedRectWeight (k n : ℕ) (h x : ℝ) (i : Fin n) : ℝ :=
  (((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n i - x) / h)) *
    (lpeBasisVec k 0 ⬝ᵥ
      ((unnormalizedRectGramMatrix k n h x)⁻¹ *ᵥ lpeBasisVec k ((lpeGridPoint n i - x) / h)))
/-- Definitional unfolding of `unnormalizedRectWeight`. -/
theorem unnormalizedRectWeight_def (k n : ℕ) (h x : ℝ) (i : Fin n) :
    unnormalizedRectWeight k n h x i =
      (((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n i - x) / h)) *
        (lpeBasisVec k 0 ⬝ᵥ ((unnormalizedRectGramMatrix k n h x)⁻¹ *ᵥ
          lpeBasisVec k ((lpeGridPoint n i - x) / h))) := by rfl
/-- Pointwise evaluation of `unnormalizedRectWeight`. -/
@[simp, grind =]
theorem unnormalizedRectWeight_apply (k n : ℕ) (h x : ℝ) (i : Fin n) :
    unnormalizedRectWeight k n h x i =
      (((n : ℝ) * h)⁻¹ * rectKernel ((lpeGridPoint n i - x) / h)) *
        (((unnormalizedRectGramMatrix k n h x)⁻¹ *ᵥ
          lpeBasisVec k ((lpeGridPoint n i - x) / h)) 0) := by
  rw [unnormalizedRectWeight_def, lpeBasisVec_zero_dotProduct]

/-- At `k = 0`, `n = 2`, `h = 1 / 4`, and `x = 1 / 2`, the weights
`unnormalizedRectWeight 0 2 (1 / 4) (1 / 2)` sum to `2` rather than `1`. -/
theorem unnormalizedRectWeight_sum_ne_one_counterexample :
    ∑ i : Fin 2, unnormalizedRectWeight 0 2 (1 / 4) (1 / 2) i = 2 ∧
      ∑ i : Fin 2, unnormalizedRectWeight 0 2 (1 / 4) (1 / 2) i ≠ 1 := by
  have hk0 : rectKernel ((lpeGridPoint 2 0 - 1 / 2) / (1 / 4)) = 1 / 2 := by
    rw [rectKernel_apply, Set.indicator_of_mem]; simp [lpeGridPoint_apply]
  have hk1 : rectKernel ((lpeGridPoint 2 1 - 1 / 2) / (1 / 4)) = 0 := by
    rw [rectKernel_apply, Set.indicator_of_notMem]; simp [lpeGridPoint_apply]; norm_num
  have hB : unnormalizedRectGramMatrix 0 2 (1 / 4) (1 / 2) =
      Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    ext r c; fin_cases r; fin_cases c
    simp only [unnormalizedRectGramMatrix_apply, Fin.sum_univ_two, hk0, hk1, lpeBasisVec_apply,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero, Matrix.of_apply]
  have hBinv : (unnormalizedRectGramMatrix 0 2 (1 / 4) (1 / 2))⁻¹ =
      Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) := Matrix.inv_eq_right_inv <| by
    ext r c; fin_cases r; fin_cases c; rw [hB, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.one_apply_eq]; norm_num
  have hsum : ∑ i : Fin 2, unnormalizedRectWeight 0 2 (1 / 4) (1 / 2) i = 2 := by
    rw [Fin.sum_univ_two]
    simp only [unnormalizedRectWeight_apply, hk0, hk1, hBinv, mul_zero, zero_mul, add_zero]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp only [Matrix.of_apply, lpeBasisVec_apply, Fin.val_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Nat.cast_ofNat]; norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩
end UnnormalizedGram

/-! ### 4. Bandwidth Conditions and Moment Sum (`\label{basic properties of W}`, `L1026–1036`) -/
section BasicPropsOfW

/-- Without bandwidth conditions `h ≤ 1 / 2` and `n * h ≥ c_k`, at `k = 1`, `n = 1`, `h = 1 / 3`,
and `x = 0`, `equispacedRectGramMatrix 1 1 (1 / 3) 0` vanishes and its weights sum to `0 ≠ 1`. -/
theorem rectLpeSingularity_counterexample :
    equispacedRectGramMatrix 1 1 (1 / 3) 0 = 0 ∧
      (equispacedRectGramMatrix 1 1 (1 / 3) 0).det = 0 ∧
      ¬ (equispacedRectGramMatrix 1 1 (1 / 3) 0).PosDef ∧
      (∀ i : Fin 1, equispacedRectWeight 1 1 (1 / 3) 0 i = 0) ∧
      ∑ i : Fin 1, equispacedRectWeight 1 1 (1 / 3) 0 i ≠ 1 := by
  obtain ⟨hB, hnot_pd, hw, hsum⟩ := equispacedRectGramMatrix_singularity_counterexample
  exact ⟨hB, by rw [hB, Matrix.det_zero], hnot_pd, hw, hsum⟩

/-- At `k = 1`, `n = 4`, `h = 1 / 2`, and `x = 1 / 2`, the Gram matrix
`equispacedRectGramMatrix 1 4 (1 / 2) (1 / 2)` is nonsingular yet the partial moment sum
restricted to the single index `i = 0` equals `-1 / 10 ≠ 0`. -/
theorem literal_partial_moment_sum_ne_zero_counterexample :
    (lpeGridPoint 4 0 - 1 / 2) ^ 1 * equispacedRectWeight 1 4 (1 / 2) (1 / 2) 0 = -1 / 10 ∧
      (lpeGridPoint 4 0 - 1 / 2) ^ 1 * equispacedRectWeight 1 4 (1 / 2) (1 / 2) 0 ≠ 0 := by
  have hker : ∀ i : Fin 4, rectKernel ((lpeGridPoint 4 i - 1 / 2) / (1 / 2)) = 1 / 2 := fun i ↦ by
    rw [rectKernel_apply, Set.indicator_of_mem]; fin_cases i <;>
      simp [lpeGridPoint_apply] <;> norm_num
  have hB : equispacedRectGramMatrix 1 4 (1 / 2) (1 / 2) = Matrix.of (fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then (1 : ℝ) else 1 / 4)
      else (if c = 0 then (1 / 4 : ℝ) else 3 / 8)) := by
    ext r c; rw [equispacedRectGramMatrix_apply, Fin.sum_univ_four]; simp only [hker]
    fin_cases r <;> fin_cases c <;> simp only [lpeBasisVec_apply, lpeGridPoint_apply,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, Matrix.of_apply] <;> norm_num
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun r c : Fin 2 ↦
    if r = 0 then (if c = 0 then (6 / 5 : ℝ) else -4 / 5)
    else (if c = 0 then (-4 / 5 : ℝ) else 16 / 5))
  have hBinv : (equispacedRectGramMatrix 1 4 (1 / 2) (1 / 2))⁻¹ = Binv := by
    refine Matrix.inv_eq_right_inv ?_
    ext r c
    fin_cases r <;> fin_cases c
    all_goals
      rw [hB, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Binv, Matrix.of_apply, Matrix.one_apply_eq, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, ↓reduceIte]
      norm_num
  have hterm : (lpeGridPoint 4 0 - 1 / 2) ^ 1 *
      equispacedRectWeight 1 4 (1 / 2) (1 / 2) 0 = -1 / 10 := by
    rw [equispacedRectWeight_apply, hker 0, hBinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Binv, Matrix.of_apply, lpeBasisVec_apply, lpeGridPoint_apply, Fin.val_zero,
      Nat.cast_ofNat, ↓reduceIte]; norm_num
  exact ⟨hterm, by rw [hterm]; norm_num⟩
end BasicPropsOfW

/-! ### 5. Orlicz Displays and Squaring
(`L368`, `L372`, `L379`). -/
section SubgauAndSubexpErrata
private lemma exp_norm_id_div_rpow_two_eq (t x : ℝ) :
    Real.exp ((‖(id : ℝ → ℝ) x‖ / t) ^ (2 : ℝ)) = Real.exp ((1 / t ^ 2) * (1 * x ^ 2)) := by
  rw [id_eq, Real.norm_eq_abs, Real.rpow_two, div_pow, sq_abs]; ring_nf

/-- Exact `ψ_2`-Orlicz norm of the standard Gaussian coordinate `id : ℝ → ℝ` under
`gaussianReal 0 1`, equal to `√(8 / 3)`. -/
theorem orliczPsiNorm_two_id_gaussianReal :
    orliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = Real.sqrt (8 / 3) := by
  rw [orliczPsiNorm_eq_sInf]
  have hset : {t : ℝ | 0 < t ∧ ∫⁻ x, ENNReal.ofReal
      (Real.exp ((‖(id : ℝ → ℝ) x‖ / t) ^ (2 : ℝ)) - 1) ∂gaussianReal 0 1 ≤ 1} =
      Set.Ici (Real.sqrt (8 / 3)) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici, exp_norm_id_div_rpow_two_eq]
    let g : ℝ → ℝ := fun x ↦ Real.exp ((1 / t ^ 2) * (1 * x ^ 2))
    have hnn : ∀ᵐ x : ℝ ∂gaussianReal 0 1, 0 ≤ g x - 1 :=
      Filter.Eventually.of_forall fun _ ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity))
    refine ⟨fun ⟨ht, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
    · have hint_sub : Integrable (fun x ↦ g x - 1) (gaussianReal 0 1) :=
        (lintegral_ofReal_ne_top_iff_integrable (by dsimp [g]; fun_prop) hnn).mp
          (hle.trans_lt ENNReal.one_lt_top).ne
      have hint : Integrable g (gaussianReal 0 1) := (hint_sub.add (integrable_const 1)).congr
        (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
      have h2t : 2 * (1 / t ^ 2) * 1 < 1 :=
        (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1 / t ^ 2)).mp hint
      have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal h2t; simp only [mgf] at hmgf
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn,
        integral_sub hint (integrable_const 1), hmgf, integral_const, probReal_univ, one_smul,
        ENNReal.ofReal_le_one] at hle
      set u : ℝ := 1 - 2 / t ^ 2
      have hu_eq : 1 - 2 * (1 / t ^ 2) * 1 = u := by dsimp [u]; ring
      have hu_pos : 0 < u := by linarith
      rw [hu_eq, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
        ← Real.sqrt_eq_rpow] at hle
      have hpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hsqrt_ge : 1 / 2 ≤ Real.sqrt u := by
        have h1 := mul_le_mul_of_nonneg_right (show (Real.sqrt u)⁻¹ ≤ 2 by linarith) hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at h1; linarith
      have hu_ge : 1 / 4 ≤ u := by
        simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
          (Real.le_sqrt (by norm_num) hu_pos.le).mp hsqrt_ge
      have hdiv_le : 2 / t ^ 2 ≤ 3 / 4 := by dsimp [u] at hu_ge; linarith
      exact Real.sqrt_le_iff.mpr
        ⟨ht.le, by linarith [(div_le_iff₀ (sq_pos_of_pos ht)).mp hdiv_le]⟩
    · have ht : 0 < t := (Real.sqrt_pos.mpr (by norm_num)).trans_le hle
      have hdiv_le : 2 / t ^ 2 ≤ 3 / 4 :=
        (div_le_iff₀ (sq_pos_of_pos ht)).mpr (by linarith [(Real.sqrt_le_iff.mp hle).2])
      have h2t : 2 * (1 / t ^ 2) * 1 < 1 := by
        rw [show 2 * (1 / t ^ 2) * 1 = 2 / t ^ 2 by ring]; linarith
      have hint : Integrable g (gaussianReal 0 1) :=
        (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1 / t ^ 2)).mpr h2t
      have hint_sub : Integrable (fun x ↦ g x - 1) (gaussianReal 0 1) :=
        hint.sub (integrable_const 1)
      have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal h2t; simp only [mgf] at hmgf
      refine ⟨ht, ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn,
        integral_sub hint (integrable_const 1), hmgf, integral_const, probReal_univ, one_smul,
        ENNReal.ofReal_le_one]
      set u : ℝ := 1 - 2 * (1 / t ^ 2) * 1
      have hu_ge : 1 / 4 ≤ u := by
        dsimp [u]; rw [show 2 * (1 / t ^ 2) * 1 = 2 / t ^ 2 by ring]; linarith
      have hu_pos : 0 < u := by linarith
      have hsqrt_ge : 1 / 2 ≤ Real.sqrt u :=
        (Real.le_sqrt (by norm_num) hu_pos.le).mpr (by norm_num; exact hu_ge)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
        ← Real.sqrt_eq_rpow]
      have hinv_le : (Real.sqrt u)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr hu_pos) two_pos]; norm_num; exact hsqrt_ge
      linarith
  rw [hset, csInf_Ici]

/-- Under the standard Gaussian law `gaussianReal 0 1`, `orliczPsiNorm 1 (fun x ↦ x ^ 2)` equals
`8 / 3` whereas `orliczPsiNorm 2 id` equals `√(8 / 3)`, showing `‖X^2‖_{ψ_1} ≠ ‖X‖_{ψ_2}`. -/
theorem orliczPsiNorm_one_sq_ne_self_counterexample :
    orliczPsiNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 8 / 3 ∧
      orliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = Real.sqrt (8 / 3) ∧
      orliczPsiNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ≠
        orliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) := by
  have hsq : orliczPsiNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 8 / 3 := by
    rw [show (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ (id : ℝ → ℝ) x ^ 2 from rfl,
      orliczPsiNorm_one_sq_eq, orliczPsiNorm_two_id_gaussianReal, Real.sq_sqrt (by norm_num)]
  refine ⟨hsq, orliczPsiNorm_two_id_gaussianReal, fun heq ↦ ?_⟩
  rw [hsq, orliczPsiNorm_two_id_gaussianReal] at heq
  have hpow := congrArg (· ^ 2) heq; rw [Real.sq_sqrt (by norm_num)] at hpow; norm_num at hpow

/-- Exponential-free moment quantity `inf {t > 0 : E[X^2 / t^2] ≤ 2}`. -/
def naiveSubgauFormula {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∫ ω, X ω ^ 2 / t ^ 2 ∂μ ≤ 2}
/-- Definitional unfolding of `naiveSubgauFormula`. -/
theorem naiveSubgauFormula_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    naiveSubgauFormula X μ = sInf {t : ℝ | 0 < t ∧ ∫ ω, X ω ^ 2 / t ^ 2 ∂μ ≤ 2} := by rfl
/-- For `X = id` under `gaussianReal 0 1`, `naiveSubgauFormula` evaluates to `1 / √2`, which
differs from `orliczPsiNorm 2 id (gaussianReal 0 1) = √(8 / 3)`. -/
theorem naiveSubgauFormula_ne_orliczPsiNorm_counterexample :
    naiveSubgauFormula (id : ℝ → ℝ) (gaussianReal 0 1) = 1 / Real.sqrt 2 ∧
      naiveSubgauFormula (id : ℝ → ℝ) (gaussianReal 0 1) ≠
        orliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) := by
  have hint_sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hset : {t : ℝ | 0 < t ∧ ∫ x : ℝ, (id : ℝ → ℝ) x ^ 2 / t ^ 2 ∂gaussianReal 0 1 ≤ 2} =
      Set.Ici (1 / Real.sqrt 2) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici, id_eq, integral_div, hint_sq]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    refine ⟨fun ⟨ht, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
    · have ht2 : 1 / 2 ≤ t ^ 2 := by linarith [(div_le_iff₀ (sq_pos_of_pos ht)).mp hle]
      rw [div_le_iff₀ hs2]
      have hmul : 1 ≤ (t * Real.sqrt 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
      nlinarith [mul_pos ht hs2]
    · have ht : 0 < t := (div_pos one_pos hs2).trans_le hle
      refine ⟨ht, (div_le_iff₀ (sq_pos_of_pos ht)).mpr ?_⟩
      have hsq : 1 ≤ (t * Real.sqrt 2) ^ 2 := by nlinarith [(div_le_iff₀ hs2).mp hle]
      rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hnaive : naiveSubgauFormula (id : ℝ → ℝ) (gaussianReal 0 1) = 1 / Real.sqrt 2 :=
    (naiveSubgauFormula_def _ _).trans (hset ▸ csInf_Ici)
  refine ⟨hnaive, fun heq ↦ ?_⟩; rw [hnaive, orliczPsiNorm_two_id_gaussianReal] at heq
  have hpow := congrArg (· ^ 2) heq
  rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)] at hpow
  norm_num at hpow

/-- Exponential-free moment quantity `inf {t > 0 : E[|X| / t] ≤ 2}`. -/
def naiveSubexpFormula {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∫ ω, |X ω| / t ∂μ ≤ 2}
/-- Definitional unfolding of `naiveSubexpFormula`. -/
theorem naiveSubexpFormula_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    naiveSubexpFormula X μ = sInf {t : ℝ | 0 < t ∧ ∫ ω, |X ω| / t ∂μ ≤ 2} := by rfl
/-- For `X = fun x ↦ x ^ 2` under `gaussianReal 0 1`, `naiveSubexpFormula` evaluates to `1 / 2`,
which differs from `orliczPsiNorm 1 (fun x ↦ x ^ 2) (gaussianReal 0 1) = 8 / 3`. -/
theorem naiveSubexpFormula_ne_orliczPsiNorm_counterexample :
    naiveSubexpFormula (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 1 / 2 ∧
      naiveSubexpFormula (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ≠
        orliczPsiNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have hint_sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hset : {t : ℝ | 0 < t ∧ ∫ x : ℝ, |x ^ 2| / t ∂gaussianReal 0 1 ≤ 2} = Set.Ici (1 / 2) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici, abs_sq, integral_div, hint_sq]
    exact ⟨fun ⟨ht, hle⟩ ↦ by linarith [(div_le_iff₀ ht).mp hle],
      fun hle ↦ ⟨by linarith, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩⟩
  have hnaive : naiveSubexpFormula (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 1 / 2 :=
    (naiveSubexpFormula_def _ _).trans (hset ▸ csInf_Ici)
  refine ⟨hnaive, fun heq ↦ ?_⟩
  rw [hnaive, orliczPsiNorm_one_sq_ne_self_counterexample.1] at heq; norm_num at heq
end SubgauAndSubexpErrata

/-! ### 6. Square-Root Factor (`L1101–1102`), Bias Exponent (`L1549`), and Tail Factor (`L1526`)

`\label{passing from square to no square}` at `L1101–1102` writes `\mathfrak{h}^2` in place of
`\mathfrak{h}^{-2}` (whereas `L1556` writes `1 / \mathfrak{h}`), `L1549` writes `h_n^{-\beta}` in
place of `h_n^{\beta}`, and `L1526` omits `2` in `\int_A^\infty \exp(-\lambda\sqrt{s})\,ds`. -/
section SqrtFactorAndTailIntegral
/-- At `h_low = 1 / 2`, `gHat = 0`, and `f = 1 / 2`, `(√gHat - f)^2 = 1 / 4` strictly exceeds
`h_low^2 * (gHat - f^2)^2 = 1 / 64`, showing `h_low^{-2}` cannot be replaced by `h_low^2`. -/
theorem not_sq_sqrt_sub_le_h_low_sq :
    (1 / 2 : ℝ) ^ 2 * ((0 : ℝ) - (1 / 2 : ℝ) ^ 2) ^ 2 < (Real.sqrt 0 - (1 / 2 : ℝ)) ^ 2 ∧
      ¬ (∀ (h_low gHat f : ℝ), 0 < h_low → h_low ≤ f → f ≤ 1 → 0 ≤ gHat →
        (Real.sqrt gHat - f) ^ 2 ≤ h_low ^ 2 * (gHat - f ^ 2) ^ 2) := by
  refine ⟨by norm_num, fun hall ↦ ?_⟩
  have hbad := hall (1 / 2) 0 (1 / 2) (by norm_num) le_rfl (by norm_num) le_rfl; norm_num at hbad
/-- For every bandwidth `0 < h < 1` and smoothness `0 < β`, `h ^ β < 1 < h ^ (-β)`. -/
theorem rpow_neg_beta_gt_rpow_beta_of_lt_one {h β : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hβ : 0 < β) :
    h ^ β < 1 ∧ 1 < h ^ (-β) ∧ h ^ β < h ^ (-β) := by
  have hlt1 : h ^ β < 1 := Real.rpow_lt_one hh0.le hh1 hβ
  have hgt1 : 1 < h ^ (-β) :=
    (Real.rpow_neg hh0.le β).symm ▸ (one_lt_inv₀ (Real.rpow_pos_of_pos hh0 β)).mpr hlt1
  exact ⟨hlt1, hgt1, hlt1.trans hgt1⟩
/-- For any positive bandwidth sequence `h : ℕ → ℝ` tending to `0` and any `0 < β`, `h n ^ β → 0`
whereas `h n ^ (-β) → +∞`. -/
theorem tendsto_rpow_neg_beta_atTop_of_tendsto_zero {h : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hh_pos : ∀ n, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ h n ^ β) atTop (𝓝 0) ∧ Tendsto (fun n ↦ h n ^ (-β)) atTop atTop := by
  have hpos_tend : Tendsto (fun n ↦ h n ^ β) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hβ.ne'] using
      (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.comp hh_zero
  have hnhdsGT : Tendsto (fun n ↦ h n ^ β) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hpos_tend, Filter.Eventually.of_forall fun n ↦ Real.rpow_pos_of_pos (hh_pos n) β⟩
  exact ⟨hpos_tend, (tendsto_inv_nhdsGT_zero.comp hnhdsGT).congr fun n ↦
    (Real.rpow_neg (hh_pos n).le β).symm⟩
/-- At `A = 0` and `λ = 1`, the improper integral `∫_{s > 0} exp(-√s) ds` equals `2` rather than
`1`. -/
theorem integral_Ioi_exp_neg_sqrt_at_zero_ne_one :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt s) = 2 ∧
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt s) ≠ 1 := by
  let g : ℝ → ℝ := fun s ↦ -2 * (Real.sqrt s + 1) * Real.exp (-Real.sqrt s)
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    (by dsimp [g]; fun_prop : Continuous g).continuousWithinAt
  have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.exp (-Real.sqrt s)) s := fun s hs ↦ by
    have hs_ne : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Set.mem_Ioi.mp hs)
    have h1 := ((Real.hasDerivAt_sqrt hs_ne).add_const 1).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun y ↦ Real.exp (-Real.sqrt y))
        (Real.exp (-Real.sqrt s) * -(1 / (2 * Real.sqrt s))) s :=
      (Real.hasDerivAt_sqrt hs_ne).neg.exp
    refine (h1.mul h2).congr_deriv ?_; field_simp [hsq_pos.ne']; ring
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have ht1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hsum : Tendsto (fun u : ℝ ↦ -2 * (u * Real.exp (-u) + Real.exp (-u))) atTop (𝓝 0) := by
      simpa using (ht1.add Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (-2 : ℝ)
    exact (hsum.comp Real.tendsto_sqrt_atTop).congr fun s ↦ by dsimp [g, Function.comp_def]; ring
  have hint : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt s) = 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv
      (fun s _ ↦ (Real.exp_pos _).le) hg_tend]; simp [g]
  exact ⟨hint, by rw [hint]; norm_num⟩
end SqrtFactorAndTailIntegral

/-! ### 7. Prefactor `2` in Sub-Exponential Bernstein (`L401–408`, `L404`). -/
section SubexpBernsteinTwoFactor
/-- Uniform two-point probability measure `(1 / 2) • (δ_true + δ_false)` on `Bool`. -/
def rademacherMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
/-- Definitional unfolding of `rademacherMeasure`. -/
theorem rademacherMeasure_def :
    rademacherMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) := by rfl
/-- `rademacherMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureRademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  rw [rademacherMeasure_def, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
/-- Single-coordinate Rademacher sign family on `Bool` taking values `+1` and `-1`. -/
def rademacherSign : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
/-- Definitional unfolding of `rademacherSign`. -/
theorem rademacherSign_def : rademacherSign = fun _ b ↦ if b then 1 else -1 := by rfl
/-- Pointwise evaluation of `rademacherSign`. -/
@[simp, grind =] theorem rademacherSign_apply (j : Fin 1) (b : Bool) :
    rademacherSign j b = if b then 1 else -1 := by rfl
private lemma norm_rademacherSign (j : Fin 1) (b : Bool) : ‖rademacherSign j b‖ = 1 := by
  cases b <;> simp
private lemma nnnorm_rademacherSign (j : Fin 1) (b : Bool) : ‖rademacherSign j b‖₊ = 1 := by
  ext; exact norm_rademacherSign j b

/-- Under `rademacherMeasure`, `rademacherSign` is independent, centered, and sub-exponential with
`‖Z_0‖_{ψ_1} = 1 / log 2`, yet at `t = 1 / 2` the two-sided tail probability equals `1` and
strictly exceeds the prefactor-free exponential bound for every `c > 0`. -/
theorem not_subexp_bernstein_without_two_factor :
    iIndepFun rademacherSign rademacherMeasure ∧
      ∫ b, rademacherSign 0 b ∂rademacherMeasure = 0 ∧
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (rademacherSign 0) rademacherMeasure ≠ ⊤ ∧
      orliczPsiNorm 1 (rademacherSign 0) rademacherMeasure = 1 / Real.log 2 ∧
      ∀ c : ℝ, 0 < c →
        Real.exp (-c * min
          ((1 / 2 : ℝ) ^ 2 /
            ∑ j : Fin 1, orliczPsiNorm 1 (rademacherSign j) rademacherMeasure ^ 2)
          ((1 / 2 : ℝ) / Finset.univ.sup' Finset.univ_nonempty
            fun j ↦ orliczPsiNorm 1 (rademacherSign j) rademacherMeasure)) <
          rademacherMeasure.real
            {b : Bool | (1 / 2 : ℝ) ≤ |∑ j : Fin 1, rademacherSign j b|} := by
  have hindep : iIndepFun rademacherSign rademacherMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    rcases Finset.subset_singleton_iff.mp (show S ⊆ {0} from fun i _ ↦
      Finset.mem_singleton.mpr (Subsingleton.elim i 0)) with rfl | rfl
    · have hinter : (⋂ i ∈ (∅ : Finset (Fin 1)), rademacherSign i ⁻¹' sets i) = Set.univ := by
        ext; simp
      rw [Finset.prod_empty, hinter, measure_univ]
    · simp
  have hmean : ∫ b, rademacherSign 0 b ∂rademacherMeasure = 0 := by
    rw [rademacherMeasure_def, integral_smul_measure,
      integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
      integral_dirac]; simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
      (rademacherSign 0) rademacherMeasure ≠ ⊤ := by
    set r : ℝ≥0 := Real.toNNReal (1 / Real.log 2)
    have hr_pos : 0 < r := Real.toNNReal_pos.mpr (by positivity)
    have hr_coe : (r : ℝ) = 1 / Real.log 2 := Real.coe_toNNReal _ (by positivity)
    have hle : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (rademacherSign 0) rademacherMeasure ≤ (r : ℝ≥0∞) := by
      refine (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl)
        (Measurable.of_discrete.aestronglyMeasurable) hr_pos).mpr ?_
      have hpt : ∀ b : Bool, expPowerYoung 1 (‖rademacherSign 0 b‖₊ / r) = 1 := fun b ↦ by
        rw [nnnorm_rademacherSign, expPowerYoung_apply, NNReal.coe_div, NNReal.coe_one, hr_coe,
          one_div_one_div, Real.rpow_one, Real.exp_log two_pos]; norm_num
      rw [lintegral_congr hpt, lintegral_const, one_mul, measure_univ]
    exact (hle.trans_lt ENNReal.coe_lt_top).ne
  have horl : orliczPsiNorm 1 (rademacherSign 0) rademacherMeasure = 1 / Real.log 2 := by
    rw [orliczPsiNorm_eq_sInf]
    have hset : {t : ℝ | 0 < t ∧ ∫⁻ b : Bool, ENNReal.ofReal
        (Real.exp ((‖rademacherSign 0 b‖ / t) ^ (1 : ℝ)) - 1) ∂rademacherMeasure ≤ 1} =
        Set.Ici (1 / Real.log 2) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici, norm_rademacherSign, Real.rpow_one,
        lintegral_const, measure_univ, mul_one, ENNReal.ofReal_le_one, sub_le_iff_le_add,
        one_add_one_eq_two, ← Real.le_log_iff_exp_le two_pos]
      refine ⟨fun ⟨ht, hle⟩ ↦ (div_le_iff₀ hlog2).mpr
          (((div_le_iff₀ ht).mp hle).trans_eq (mul_comm _ _)), fun hle ↦ ?_⟩
      have ht : 0 < t := (div_pos one_pos hlog2).trans_le hle
      exact ⟨ht, (div_le_iff₀ ht).mpr (((div_le_iff₀ hlog2).mp hle).trans_eq (mul_comm _ _))⟩
    rw [hset, csInf_Ici]
  refine ⟨hindep, hmean, hfin, horl, fun c hc ↦ ?_⟩
  have huniv : {b : Bool | (1 / 2 : ℝ) ≤ |∑ j : Fin 1, rademacherSign j b|} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.sum_univ_one]
    have hn := norm_rademacherSign 0 b; rw [Real.norm_eq_abs] at hn; linarith
  rw [huniv, probReal_univ]
  have hK : 0 < orliczPsiNorm 1 (rademacherSign 0) rademacherMeasure := by rw [horl]; positivity
  have hsum_eq : ∑ j : Fin 1, orliczPsiNorm 1 (rademacherSign j) rademacherMeasure ^ 2 =
      orliczPsiNorm 1 (rademacherSign 0) rademacherMeasure ^ 2 := Fin.sum_univ_one _
  have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty
      fun j : Fin 1 ↦ orliczPsiNorm 1 (rademacherSign j) rademacherMeasure) =
      orliczPsiNorm 1 (rademacherSign 0) rademacherMeasure :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [Subsingleton.elim j 0])
      (Finset.le_sup' (f := fun j : Fin 1 ↦ orliczPsiNorm 1 (rademacherSign j) rademacherMeasure)
        (Finset.mem_univ 0))
  rw [hsum_eq, hsup_eq]
  have hmin_pos : 0 < min
      ((1 / 2 : ℝ) ^ 2 / orliczPsiNorm 1 (rademacherSign 0) rademacherMeasure ^ 2)
      ((1 / 2 : ℝ) / orliczPsiNorm 1 (rademacherSign 0) rademacherMeasure) :=
    lt_min (by positivity) (by positivity)
  exact Real.exp_lt_one_iff.mpr (by nlinarith)
end SubexpBernsteinTwoFactor

/-! ### 8. Universal Quantifier in `\label{lem:likelihoodratio2}` (`L1145–1149`, `L1148`) -/
section LikelihoodRatioQuantifier
/-- For any `n ≥ 1`, `m ≥ 2`, `σ : ℝ`, `h_low > 0`, `f₁ ∈ boundedHolderClass h_low β L`,
`pStar > 0`, and `lam : ℝ`, the speckle likelihood ratio `dP_1 / dP_{f₁}` cannot exceed
`m ^ (-lam_j)` with `P_{f₁}`-probability strictly above `pStar` for all `lam_j < lam`. -/
theorem not_likelihoodRatio_gt_forall_lt_lam {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (σ : ℝ)
    {h_low β L : ℝ} (hh : 0 < h_low) {f₁ : ℝ → ℝ} (hf₁ : f₁ ∈ boundedHolderClass h_low β L)
    {pStar : ℝ} (hp : 0 < pStar) (lam : ℝ) :
    ¬ (∀ lam_j : ℝ, lam_j < lam →
      pStar < (speckleSampleMeasure n σ f₁).real
        {y | ENNReal.ofReal ((m : ℝ) ^ (-lam_j)) <
          (speckleSampleMeasure n σ (fun _ ↦ 1)).rnDeriv (speckleSampleMeasure n σ f₁) y}) := by
  intro hall
  let P : Measure (Fin n → ℝ) := speckleSampleMeasure n σ f₁
  let R : (Fin n → ℝ) → ℝ≥0∞ := (speckleSampleMeasure n σ (fun _ ↦ 1)).rnDeriv P
  have hR_meas : Measurable R := Measure.measurable_rnDeriv _ _
  have hR_lt_top : ∀ᵐ y ∂P, R y ≠ ⊤ :=
    (rnDeriv_speckleSampleMeasure_const_one_ae hn σ hh hf₁).mono fun y hy ↦ by
      dsimp only [R, P]; rw [hy]; exact ENNReal.ofReal_ne_top
  have htop_zero : P {y | R y = ⊤} = 0 := by simpa only [ae_iff, not_ne_iff] using hR_lt_top
  let E : ℕ → Set (Fin n → ℝ) := fun k ↦ {y | ENNReal.ofReal ((m : ℝ) ^ k) < R y}
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hm)
  have hE_meas : ∀ k : ℕ, NullMeasurableSet (E k) P := fun _ ↦
    (measurableSet_lt measurable_const hR_meas).nullMeasurableSet
  have hE_anti : Antitone E := fun _ _ hjk _ hy ↦
    (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hm1.le hjk)).trans_lt hy
  have hiInter_sub : (⋂ k : ℕ, E k) ⊆ {y | R y = ⊤} := fun y hy ↦ by
    by_contra hne
    obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hm1).eventually
      (Filter.eventually_ge_atTop (R y).toReal) |>.exists
    have hlt : ENNReal.ofReal ((m : ℝ) ^ k) < R y := Set.mem_iInter.mp hy k
    have hle : R y ≤ ENNReal.ofReal ((m : ℝ) ^ k) :=
      ENNReal.ofReal_toReal hne ▸ ENNReal.ofReal_le_ofReal hk
    exact not_lt_of_ge hle hlt
  have hiInter_zero : P (⋂ k : ℕ, E k) = 0 := measure_mono_null hiInter_sub htop_zero
  have htend_meas : Tendsto (P ∘ E) atTop (𝓝 0) := by
    simpa only [hiInter_zero] using
      tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top P (E 0)⟩
  have htend_real : Tendsto (fun k : ℕ ↦ P.real (E k)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_real.eventually (Iio_mem_nhds hp))
  let k : ℕ := max K (Nat.ceil (-lam) + 1)
  have hk_lt : P.real (E k) < pStar := hK k (le_max_left K _)
  have hlam_lt : -(k : ℝ) < lam := by
    have hceil : -lam < (k : ℝ) := (Nat.le_ceil (-lam)).trans_lt
      (by exact_mod_cast (Nat.lt_succ_self _).trans_le (le_max_right K _))
    linarith
  have hbad := hall (-(k : ℝ)) hlam_lt; rw [neg_neg, Real.rpow_natCast] at hbad
  exact lt_irrefl pStar (hbad.trans hk_lt)
end LikelihoodRatioQuantifier

/-! ### 9. Section 2.1 Regime Comparison Discrepancies (`L260`, `L266`) -/
section RegimeComparisonErrata

/-- **Counterexample to the reversed weak-noise `O`/`≪` direction (`L266`)**: for `0 < h_low < 1`,
`0 < β`, `0 < L`, and any weak-noise sequence `σ =o[atTop] 1`, `speckleMinimaxRiskL2` is not even
`O(additiveMinimaxRiskL2)` along `atTop`. -/
theorem not_speckleMinimaxRiskL2_isBigO_additiveMinimaxRiskL2_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ¬ ((fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =O[Filter.atTop]
        (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal)) := by
  intro hbig
  have hlittle :=
    (hbig.trans_isLittleO
      (additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_weak_noise hh0 hh1 hβ hL hweak))
  obtain ⟨c, hc_pos, _, _, hbd⟩ := speckleMinimaxRiskL2_bounds hh0 hh1 hβ hL
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlittle.bound (by norm_num : (0 : ℝ) < 1 / 2))
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hr_pos : 0 < min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
    lt_min zero_lt_one
      (Real.rpow_pos_of_pos (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hn_pos) _)
  have hR_pos : 0 < (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal :=
    (mul_pos hc_pos hr_pos).trans_le (hbd σ n hn1).1
  have hhalf := hN n (le_max_right 1 N)
  rw [Real.norm_of_nonneg hR_pos.le] at hhalf
  linarith

/-- **Counterexample to `R_2 ≪ R̃_2` under weak additive noise (`L266`)**: for `0 < h_low < 1`,
`0 < β`, `0 < L`, and `σ =o[atTop] 1`, `R_2` is not `=o[atTop] R̃_2`. -/
theorem not_speckleMinimaxRiskL2_isLittleO_additiveMinimaxRiskL2_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ¬ ((fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =o[Filter.atTop]
        (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal)) :=
  fun ho ↦
    not_speckleMinimaxRiskL2_isBigO_additiveMinimaxRiskL2_of_weak_noise hh0 hh1 hβ hL hweak
      ho.isBigO

/-- **Counterexample to dropping `min 1 (·)` without `σ_n^4 = O(n)` (`L260`)**: the sequence
`σ n = n` satisfies `1 =o[atTop] σ`, yet `(speckleMinimaxRiskL2 n n h_low β L).toReal ≤ 1` cannot
be `Θ(((n^4 / n) ^ (2β / (2β + 1))))` because the unclamped rate diverges to `+∞`. -/
theorem not_speckleMinimaxRiskL2_isTheta_unclamped_at_sigma_natCast {h_low β L : ℝ}
    (hh0 : 0 ≤ h_low) (hβ : 0 < β) :
    ((fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
      ¬ ((fun n : ℕ ↦ (speckleMinimaxRiskL2 n (n : ℝ) h_low β L).toReal) =Θ[Filter.atTop]
          (fun n : ℕ ↦ (((n : ℝ) ^ 4 / (n : ℝ)) ^ (2 * β / (2 * β + 1))))) := by
  have hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · simpa [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Nat.cast_pos.mpr hn).ne'
  refine ⟨hstrong, fun hth ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hth.2.exists_pos
  set γ : ℝ := 6 * β / (2 * β + 1)
  have hγ_pos : 0 < γ := by positivity
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    hC.bound.and (hdiv.eventually (eventually_gt_atTop C))
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  obtain ⟨hbound, hgt⟩ := hN n (le_max_right 1 N)
  have hR_le : (speckleMinimaxRiskL2 n (n : ℝ) h_low β L).toReal ≤ 1 := by
    have hle1 := speckleMinimaxRiskL2_le_one n (n : ℝ) (β := β) (L := L) hh0
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
  have hrpow_eq : (((n : ℝ) ^ 4 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) = (n : ℝ) ^ γ := by
    have hcube : (n : ℝ) ^ 4 / (n : ℝ) = (n : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp [hn_pos.ne']
    rw [hcube, ← Real.rpow_mul hn_pos.le]
    congr 1; dsimp [γ]; ring
  rw [hrpow_eq, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    Real.norm_of_nonneg ENNReal.toReal_nonneg] at hbound
  linarith [mul_le_of_le_one_right hC_pos.le hR_le]

end RegimeComparisonErrata

/-! ### 10. Zero-Weight Boundary in `\label{lM}` (`L392–399`) -/
section LaurentMassartZeroWeight

/-- **Zero-weight counterexample for weak (`≥` and `≤`) tails in `\label{lM}` (`L392–399`)**: on
the canonical product Gaussian space `(Fin n → ℝ, ⨂_{i=1}^n N(0, 1))` with independent standard
Gaussian coordinates `Z i ω = ω i`, taking `a = 0` (`∀ i, 0 ≤ a i`) and `t = 1 ≥ 0` yields event
probability `1 > exp (-1)` for both weak inequalities (`L395` and `L398`). -/
theorem laurentMassart_weak_tail_zero_weights_counterexample (n : ℕ) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let Z : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
    let a : Fin n → ℝ := 0
    iIndepFun Z P ∧
      (∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P) ∧
      (∀ i : Fin n, 0 ≤ a i) ∧
      Real.exp (-1) <
        P.real {ω | 2 * √(∑ i : Fin n, a i ^ 2) * √1 + 2 * ‖a‖ * 1 ≤
          (∑ i : Fin n, a i * Z i ω ^ 2) - ∑ i : Fin n, a i} ∧
      Real.exp (-1) <
        P.real {ω | (∑ i : Fin n, a i * Z i ω ^ 2) - ∑ i : Fin n, a i ≤
          -2 * √(∑ i : Fin n, a i ^ 2) * √1} := by
  dsimp only
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) i).map_eq⟩
  refine ⟨hindep, hZ, fun _ ↦ le_rfl, ?_, ?_⟩
  · simp
  · simp

end LaurentMassartZeroWeight
end Papers.arxiv_2409_16585.Counterexamples
end
