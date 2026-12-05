module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Wen Chang, Yingzi XU, "Success
   probability of the $L_0$-regularized box-constrained Babai point and column permutation
   strategies", arXiv:2401.15815 (v1), https://arxiv.org/abs/2401.15815. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15815.LogConvexityAndLLLP
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Log-Convexity/Concavity Intervals and Geometric-Mean Success Probability Bounds

This module formalizes Lemma 4(5) and Theorem 5 (Section 4.4) of Chang and Xu
(`arXiv:2401.15815v1`), establishing:
- Existence and boundedness of the roots of `F''(ζ) = 0`, positivity and ordering
  `0 < \mu_1 \le \mu_2`, strict monotonicity/antitonicity of `F'` on `(-\infty, \ln \mu_1]` and
  `[\ln \mu_2, \infty)`, and strict convexity/concavity of `F` on those intervals (Lemma 4(5)).
- Geometric-mean lower and upper bounds `P^{RB}(R) \ge \rho(\bar\omega)^n` and
  `P^{RB}(R) \le \rho(\bar\omega)^n` with exact equality iff `r_{kk} = \omega` for all `k`
  (Theorem 5).

## Main declarations

* `exists_root_logRhoExpSecondDeriv`, `muOne_pos`, `muTwo_pos`, `muOne_le_muTwo`,
  `strictMonoOn_logRhoExpDeriv_Iic_log_muOne`, `strictAntiOn_logRhoExpDeriv_Ici_log_muTwo`,
  `strictConvexOn_logRhoExp_Iic_log_muOne`, `strictConcaveOn_logRhoExp_Ici_log_muTwo`:
  root existence, monotonicity of `F'`, and strict log-convexity/concavity (Lemma 4(5)).
* `diagGeomMean`, `diagGeomMean_def`, `diagGeomMean_pos`, `successProbRB_ge_geomMean_pow`,
  `successProbRB_le_geomMean_pow`, `successProbRB_eq_geomMean_pow_iff`: geometric-mean bounds
  and equality characterization (Theorem 5).

## Source correspondence

- `main.tex` (`arXiv:2401.15815v1`):
  - Section 4.4 (`\eqref{eq:mu12}`, Lemma `\label{le:dFmono}`): `exists_root_logRhoExpSecondDeriv`,
    `muOne_pos`, `muTwo_pos`, `muOne_le_muTwo`, `strictMonoOn_logRhoExpDeriv_Iic_log_muOne`,
    `strictAntiOn_logRhoExpDeriv_Ici_log_muTwo`, `strictConvexOn_logRhoExp_Iic_log_muOne`,
    `strictConcaveOn_logRhoExp_Ici_log_muTwo`.
  - Section 4.4 (Theorem `\label{th:mingapsp}`, `\eqref{eq:lb}`, `\eqref{eq:ub}`):
    `diagGeomMean`, `successProbRB_ge_geomMean_pow`, `successProbRB_le_geomMean_pow`,
    `successProbRB_eq_geomMean_pow_iff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Matrix Topology

namespace Papers.arxiv_2401_15815

/-! ### 1. Root existence for `F''`, monotonicity of `F'`, and convexity/concavity of `F` -/

private noncomputable def blamP (M : ℕ) (p : ℝ) : ℝ := Real.log ((1 - p) / (p / (2 * (M : ℝ))))

private lemma blamP_nonneg {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : 0 ≤ blamP M p := by
  simpa [lambdaStar_def, blamP] using lambdaStar_nonneg hM hp0 hpM 1

private lemma blamP_pos_iff {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    0 < blamP M p ↔ p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
  simpa [lambdaStar_def, blamP] using lambdaStar_pos_iff hM hp0 hpM zero_lt_one

private lemma gammaThreshold_pos' {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p : ℝ} (hblam : 0 < blamP M p) : 0 < gammaThreshold M p i := by
  have : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  rw [gammaThreshold_def]; exact Real.sqrt_pos.mpr (div_pos hblam (by nlinarith))

private lemma le_jIndexGamma_iff' {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M - 1)
    {p γ : ℝ} (hblam : 0 ≤ blamP M p) (hγ : 0 < γ) :
    M - i + 1 ≤ jIndexGamma M (blamP M p) γ ↔ γ ≤ gammaThreshold M p i := by
  have hjr : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - i + 1 by omega)
  have hrad : 0 ≤ 1 + blamP M p / γ ^ 2 := by positivity
  rw [jIndexGamma_def, le_min_iff, iff_true_intro (show M - i + 1 ≤ M by omega), true_and]
  have hfl := Nat.le_floor_iff (n := M - i)
    (by positivity : 0 ≤ (1 / 2) * Real.sqrt (1 + blamP M p / γ ^ 2))
  have h1 : M - i + 1 ≤ ⌊(1 / 2) * Real.sqrt (1 + blamP M p / γ ^ 2)⌋₊ + 1 ↔
      2 * ((M - i : ℕ) : ℝ) ≤ Real.sqrt (1 + blamP M p / γ ^ 2) :=
    ⟨fun h ↦ by have := hfl.mp (by omega); linarith,
     fun h ↦ by have := hfl.mpr (by linarith); omega⟩
  have h2 : 2 * ((M - i : ℕ) : ℝ) ≤ Real.sqrt (1 + blamP M p / γ ^ 2) ↔
      (2 * ((M - i : ℕ) : ℝ)) ^ 2 ≤ 1 + blamP M p / γ ^ 2 := by
    conv_rhs => rw [← Real.sq_sqrt hrad]
    rw [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcast : ((M - i + 1 : ℕ) : ℝ) = ((M - i : ℕ) : ℝ) + 1 := by push_cast; ring
  have hden : 0 < (2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3) := by nlinarith
  have hsq : gammaThreshold M p i ^ 2 =
      blamP M p / ((2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3)) := by
    rw [gammaThreshold_def]; exact Real.sq_sqrt (div_nonneg hblam (by nlinarith))
  have h3 : (2 * ((M - i : ℕ) : ℝ)) ^ 2 ≤ 1 + blamP M p / γ ^ 2 ↔
      γ ≤ gammaThreshold M p i := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos hγ),
      show ((2 * ((M - i : ℕ) : ℝ)) ^ 2 - 1) =
        (2 * ((M - i + 1 : ℕ) : ℝ) - 1) * (2 * ((M - i + 1 : ℕ) : ℝ) - 3) by rw [hcast]; ring,
      mul_comm _ (γ ^ 2), ← le_div_iff₀ hden, ← hsq, sq_le_sq,
      abs_of_pos hγ, abs_of_nonneg (by rw [gammaThreshold_def]; positivity)]
  exact h1.trans (h2.trans h3)

private lemma jIndexGamma_eq_on_Ioc {M i : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hi1 : 1 ≤ i) (hiM : i ≤ M) {ζ : ℝ}
    (hlo : logGammaEndpoint M p (i - 1) < (ζ : EReal))
    (hhi : (ζ : EReal) ≤ logGammaEndpoint M p i) :
    jIndexGamma M (blamP M p) (Real.exp ζ) = M - i + 1 := by
  have hblam : 0 < blamP M p := (blamP_pos_iff (by omega : 1 ≤ M) hp0 hpM.le).mpr hpM
  have hγ : 0 < Real.exp ζ := Real.exp_pos ζ
  have hub : jIndexGamma M (blamP M p) (Real.exp ζ) ≤ M - i + 1 := by
    by_cases hi1_eq : i = 1
    · subst hi1_eq; have := jIndexGamma_le M (blamP M p) (Real.exp ζ); omega
    · have h1 : 1 ≤ i - 1 := by omega
      have h2 : i - 1 ≤ M - 1 := by omega
      have hne1 : i - 1 ≠ 0 := by omega
      have hne2 : i - 1 ≠ M := by omega
      simp only [logGammaEndpoint_def, hne1, hne2, ↓reduceIte, EReal.coe_lt_coe_iff,
        Real.log_lt_iff_lt_exp (gammaThreshold_pos' h1 h2 hblam)] at hlo
      by_contra hgt; push Not at hgt
      have hle := (le_jIndexGamma_iff' h1 h2 hblam.le hγ).mp (by omega)
      linarith
  have hlb : M - i + 1 ≤ jIndexGamma M (blamP M p) (Real.exp ζ) := by
    by_cases hiM_eq : i = M
    · subst hiM_eq; rw [Nat.sub_self, zero_add]
      exact one_le_jIndexGamma (by omega : 1 ≤ i) _ _
    · have h2 : i ≤ M - 1 := by omega
      have hne1 : i ≠ 0 := by omega
      simp only [logGammaEndpoint_def, hne1, hiM_eq, ↓reduceIte, EReal.coe_le_coe_iff,
        Real.le_log_iff_exp_le (gammaThreshold_pos' hi1 h2 hblam)] at hhi
      exact (le_jIndexGamma_iff' hi1 h2 hblam.le hγ).mpr hhi
  exact le_antisymm hub hlb

private lemma continuous_rhoRBBranchSecondDeriv_exp (M j : ℕ) (hj1 : 1 ≤ j) (p blam : ℝ) :
    Continuous (fun ζ : ℝ ↦
      (2 / Real.sqrt Real.pi) *
        (-(2 * ((M : ℝ) - (j : ℝ)) / (M : ℝ)) * p * Real.exp ζ * Real.exp (-(Real.exp ζ) ^ 2) +
          (1 / 2) * (1 - p) * (2 * (j : ℝ) - 1) *
            Real.exp (-(blam / (2 * (2 * (j : ℝ) - 1) * Real.exp ζ) +
              (1 / 2) * (2 * (j : ℝ) - 1) * Real.exp ζ) ^ 2) *
            (blam ^ 2 / ((2 * (j : ℝ) - 1) ^ 2 * (Real.exp ζ) ^ 3) -
              (2 * (j : ℝ) - 1) ^ 2 * Real.exp ζ))) := by
  have ha : (2 * (j : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  have hexp := Real.continuous_exp
  have htheta : Continuous
      (fun ζ : ℝ ↦ blam / (2 * (2 * (j : ℝ) - 1) * Real.exp ζ) +
        (1 / 2) * (2 * (j : ℝ) - 1) * Real.exp ζ) :=
    (continuous_const.div₀ (continuous_const.mul hexp)
      fun ζ ↦ mul_ne_zero (mul_ne_zero two_ne_zero ha) (Real.exp_pos ζ).ne').add
      (continuous_const.mul hexp)
  refine continuous_const.mul ((continuous_const.mul hexp |>.mul
    (hexp.pow 2 |>.neg.rexp)).add ?_)
  refine (continuous_const.mul (htheta.pow 2 |>.neg.rexp)).mul ?_
  exact (continuous_const.div₀ (continuous_const.mul (hexp.pow 3))
    fun ζ ↦ mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 3 (Real.exp_pos ζ).ne')).sub
    (continuous_const.mul hexp)

private lemma continuousOn_logRhoExpSecondDeriv_Ioc {M i : ℕ} {p : ℝ} (hM : 2 ≤ M) (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    ContinuousOn (logRhoExpSecondDeriv M p)
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) ≤ logGammaEndpoint M p i} := by
  have hM1 : 1 ≤ M := by omega
  let j := M - i + 1
  have hj1 : 1 ≤ j := by omega
  have hsec : ContinuousOn (fun ζ : ℝ ↦
      rhoRBGammaSecondDeriv M p (blamP M p) (Real.exp ζ))
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) ≤ logGammaEndpoint M p i} := by
    refine (continuous_rhoRBBranchSecondDeriv_exp M j hj1 p (blamP M p)).continuousOn.congr ?_
    intro ζ hζ
    beta_reduce
    rw [rhoRBGammaSecondDeriv_def, jIndexGamma_eq_on_Ioc hM hp0 hpM hi1 hiM hζ.1 hζ.2]
  have hdr : ContinuousOn (fun ζ : ℝ ↦ rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ))
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) ≤ logGammaEndpoint M p i} :=
    ((continuousOn_rhoRBGammaDeriv hM1 hp0 hpM.le).comp_continuous
      Real.continuous_exp Real.exp_pos).continuousOn
  have hr : ContinuousOn (fun ζ : ℝ ↦ rhoRBGamma M p (blamP M p) (Real.exp ζ))
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) ≤ logGammaEndpoint M p i} :=
    ((continuousOn_rhoRBGamma hM1 hp0 hpM.le).comp_continuous
      Real.continuous_exp Real.exp_pos).continuousOn
  have hne : ∀ ζ : ℝ, rhoRBGamma M p (blamP M p) (Real.exp ζ) ≠ 0 := fun ζ ↦ by
    have h1 := rhoRB_pos hM1 hp0 hpM.le (lambdaStar_nonneg hM1 hp0 hpM.le 1) zero_lt_one
      (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.exp_pos ζ))
    rw [rhoRB_eq_rhoRBGamma hM1 p _ one_ne_zero
      (mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) (Real.exp_pos ζ).ne'),
      lambdaStar_def] at h1
    have h2 : Real.sqrt 2 * Real.exp ζ / (Real.sqrt 2 * 1) = Real.exp ζ := by
      rw [mul_one]; exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)
    have hbl : 1 ^ 2 * Real.log ((1 - p) / (p / (2 * (M : ℝ)))) / 1 ^ 2 = blamP M p := by
      dsimp only [blamP]; ring
    rw [h2, hbl] at h1
    exact h1.ne'
  suffices h : ContinuousOn (fun ζ : ℝ ↦
      rhoRBGammaSecondDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2 +
      rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * Real.exp ζ -
      (rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * Real.exp ζ) ^ 2)
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) ≤ logGammaEndpoint M p i} by
    exact h.congr fun ζ _ ↦ by dsimp only [blamP]; rw [logRhoExpSecondDeriv_def]
  have hq1 : ContinuousOn (fun ζ : ℝ ↦
      rhoRBGammaSecondDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2)
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) ≤ logGammaEndpoint M p i} :=
    (hsec.div₀ hr fun ζ _ ↦ hne ζ).mul (Real.continuous_exp.pow 2).continuousOn
  have hterm : ContinuousOn (fun ζ : ℝ ↦
      rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * Real.exp ζ)
      {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
        (ζ : EReal) ≤ logGammaEndpoint M p i} :=
    (hdr.div₀ hr fun ζ _ ↦ hne ζ).mul Real.continuous_exp.continuousOn
  exact (hq1.add hterm).sub (hterm.pow 2)

private lemma intervalIndex_mem {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (ζ : ℝ) :
    let k := M + 1 - jIndexGamma M (blamP M p) (Real.exp ζ)
    1 ≤ k ∧ k ≤ M ∧
      logGammaEndpoint M p (k - 1) < (ζ : EReal) ∧
      (ζ : EReal) ≤ logGammaEndpoint M p k := by
  have hM1 : 1 ≤ M := by omega
  have hblam : 0 < blamP M p := (blamP_pos_iff hM1 hp0 hpM.le).mpr hpM
  have hγ : 0 < Real.exp ζ := Real.exp_pos ζ
  set j := jIndexGamma M (blamP M p) (Real.exp ζ)
  have hj1 : 1 ≤ j := one_le_jIndexGamma hM1 _ _
  have hjM : j ≤ M := jIndexGamma_le M _ _
  set k := M + 1 - j
  refine ⟨by omega, by omega, ?_, ?_⟩
  · by_cases hk1 : k = 1
    · simp [hk1, logGammaEndpoint_def, EReal.bot_lt_coe]
    · have h1 : 1 ≤ k - 1 := by omega
      have h2 : k - 1 ≤ M - 1 := by omega
      have hne1 : k - 1 ≠ 0 := by omega
      have hne2 : k - 1 ≠ M := by omega
      simp only [logGammaEndpoint_def, hne1, hne2, ↓reduceIte, EReal.coe_lt_coe_iff,
        Real.log_lt_iff_lt_exp (gammaThreshold_pos' h1 h2 hblam)]
      by_contra hle; push Not at hle
      have hj_ge := (le_jIndexGamma_iff' h1 h2 hblam.le hγ).mpr hle
      omega
  · by_cases hkM : k = M
    · simp [hkM, logGammaEndpoint_def, show M ≠ 0 by omega, le_top]
    · have h1 : 1 ≤ k := by omega
      have h2 : k ≤ M - 1 := by omega
      have hne1 : k ≠ 0 := by omega
      simp only [logGammaEndpoint_def, hne1, hkM, ↓reduceIte, EReal.coe_le_coe_iff,
        Real.le_log_iff_exp_le (gammaThreshold_pos' h1 h2 hblam)]
      exact (le_jIndexGamma_iff' h1 h2 hblam.le hγ).mp (by omega)

private lemma exists_root_of_pos_at_left {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    ∀ {z₀ z₁ : ℝ}, z₀ ≤ z₁ → 0 < logRhoExpSecondDeriv M p z₀ →
      logRhoExpSecondDeriv M p z₁ ≤ 0 →
      ∃ ζ : ℝ, z₀ ≤ ζ ∧ ζ ≤ z₁ ∧ logRhoExpSecondDeriv M p ζ = 0 := by
  have hM1 : 1 ≤ M := by omega
  have hblam : 0 < blamP M p := (blamP_pos_iff hM1 hp0 hpM.le).mpr hpM
  suffices h : ∀ (d : ℕ) {z₀ z₁ : ℝ},
      (M + 1 - jIndexGamma M (blamP M p) (Real.exp z₁)) -
        (M + 1 - jIndexGamma M (blamP M p) (Real.exp z₀)) = d →
      z₀ ≤ z₁ → 0 < logRhoExpSecondDeriv M p z₀ →
      logRhoExpSecondDeriv M p z₁ ≤ 0 →
      ∃ ζ : ℝ, z₀ ≤ ζ ∧ ζ ≤ z₁ ∧ logRhoExpSecondDeriv M p ζ = 0 by
    intro z₀ z₁ hz₀₁ hpos hle
    exact h _ rfl hz₀₁ hpos hle
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro z₀ z₁ hd hz₀₁ hpos hle
    obtain ⟨hk₀1, hk₀M, hlo₀, hhi₀⟩ := intervalIndex_mem hM hp0 hpM z₀
    obtain ⟨hk₁1, hk₁M, hlo₁, hhi₁⟩ := intervalIndex_mem hM hp0 hpM z₁
    set k₀ := M + 1 - jIndexGamma M (blamP M p) (Real.exp z₀)
    set k₁ := M + 1 - jIndexGamma M (blamP M p) (Real.exp z₁)
    by_cases heq : k₀ = k₁
    · have hsub : Set.Icc z₀ z₁ ⊆ {ζ : ℝ | logGammaEndpoint M p (k₁ - 1) < (ζ : EReal) ∧
          (ζ : EReal) ≤ logGammaEndpoint M p k₁} := by
        intro ζ hζ
        refine ⟨lt_of_lt_of_le (heq ▸ hlo₀) (EReal.coe_le_coe_iff.mpr hζ.1),
          le_trans (EReal.coe_le_coe_iff.mpr hζ.2) hhi₁⟩
      have hcont := (continuousOn_logRhoExpSecondDeriv_Ioc hM hp0 hpM hk₁1 hk₁M).mono hsub
      obtain ⟨ζ, hζ_mem, hζ_eq⟩ := intermediate_value_Icc' hz₀₁ hcont ⟨hle, hpos.le⟩
      exact ⟨ζ, hζ_mem.1, hζ_mem.2, hζ_eq⟩
    · have hk_lt : k₀ < k₁ := by
        by_contra hge; push Not at hge
        have hlt : k₁ < k₀ := lt_of_le_of_ne hge (Ne.symm heq)
        have h1 : (z₁ : EReal) ≤ logGammaEndpoint M p k₁ := hhi₁
        have h2 : logGammaEndpoint M p (k₀ - 1) < (z₀ : EReal) := hlo₀
        have hk₁_ne0 : k₁ ≠ 0 := by omega
        have hk₁_neM : k₁ ≠ M := by omega
        have hk₀_ne0 : k₀ - 1 ≠ 0 := by omega
        have hk₀_neM : k₀ - 1 ≠ M := by omega
        simp only [logGammaEndpoint_def, hk₁_ne0, hk₁_neM, hk₀_ne0, hk₀_neM, ↓reduceIte,
          EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at h1 h2
        have hmon : gammaThreshold M p k₁ ≤ gammaThreshold M p (k₀ - 1) := by
          by_cases hkeq : k₁ = k₀ - 1
          · rw [hkeq]
          · have h2' : (2 : ℝ) ≤ ((M - (k₀ - 1) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 ≤ M - (k₀ - 1) + 1 by omega)
            have h3' : ((M - (k₀ - 1) + 1 : ℕ) : ℝ) < ((M - k₁ + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show M - (k₀ - 1) + 1 < M - k₁ + 1 by omega)
            rw [gammaThreshold_def, gammaThreshold_def]
            exact Real.sqrt_le_sqrt
              (div_le_div_of_nonneg_left hblam.le (by nlinarith) (by nlinarith))
        have hlog_mon := Real.log_le_log (gammaThreshold_pos' hk₁1 (by omega) hblam) hmon
        linarith
      let i := k₁ - 1
      have hi1 : 1 ≤ i := by omega
      have hiM : i ≤ M - 1 := by omega
      set ζᵢ := Real.log (gammaThreshold M p i)
      have hz₀_le : z₀ ≤ ζᵢ := by
        have h1 : (z₀ : EReal) ≤ logGammaEndpoint M p k₀ := hhi₀
        have hk₀_ne0 : k₀ ≠ 0 := by omega
        have hk₀_neM : k₀ ≠ M := by omega
        simp only [logGammaEndpoint_def, hk₀_ne0, hk₀_neM, ↓reduceIte, EReal.coe_le_coe_iff] at h1
        by_cases hkeq : k₀ = i
        · rwa [hkeq] at h1
        · have h2' : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ≤ M - i + 1 by omega)
          have h3' : ((M - i + 1 : ℕ) : ℝ) < ((M - k₀ + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show M - i + 1 < M - k₀ + 1 by omega)
          have hmon : gammaThreshold M p k₀ ≤ gammaThreshold M p i := by
            rw [gammaThreshold_def, gammaThreshold_def]
            exact Real.sqrt_le_sqrt
              (div_le_div_of_nonneg_left hblam.le (by nlinarith) (by nlinarith))
          exact h1.trans (Real.log_le_log (gammaThreshold_pos' hk₀1 (by omega) hblam) hmon)
      have hζᵢ_lt : ζᵢ < z₁ := by
        have h1 : logGammaEndpoint M p i < (z₁ : EReal) := hlo₁
        have hi_ne0 : i ≠ 0 := by omega
        have hi_neM : i ≠ M := by omega
        simpa only [logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_lt_coe_iff] using h1
      by_cases hmid : logRhoExpSecondDeriv M p ζᵢ ≤ 0
      · have hk_mid : M + 1 - jIndexGamma M (blamP M p) (Real.exp ζᵢ) = i := by
          have hexp : Real.exp ζᵢ = gammaThreshold M p i :=
            Real.exp_log (gammaThreshold_pos' hi1 hiM hblam)
          have hj_eq : jIndexGamma M (blamP M p) (Real.exp ζᵢ) = M - i + 1 := by
            rw [hexp]
            obtain ⟨jg, hjg⟩ : ∃ jg, jg = jIndexGamma M (blamP M p) (gammaThreshold M p i) :=
              ⟨_, rfl⟩
            rw [← hjg]
            exact le_antisymm
              (by by_contra hgt; rw [hjg] at hgt; push Not at hgt
                  have hj_le := jIndexGamma_le M (blamP M p) (gammaThreshold M p i)
                  have h1 : 1 ≤ i - 1 := by omega
                  have h2 : i - 1 ≤ M - 1 := by omega
                  have hge_sub : M - (i - 1) + 1 ≤
                      jIndexGamma M (blamP M p) (gammaThreshold M p i) := by omega
                  have hle' := (le_jIndexGamma_iff' h1 h2 hblam.le
                    (gammaThreshold_pos' hi1 hiM hblam)).mp hge_sub
                  have h3' : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show 2 ≤ M - i + 1 by omega)
                  have h4' : ((M - i + 1 : ℕ) : ℝ) < ((M - (i - 1) + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show M - i + 1 < M - (i - 1) + 1 by omega)
                  have hlt' : gammaThreshold M p (i - 1) < gammaThreshold M p i := by
                    rw [gammaThreshold_def, gammaThreshold_def]
                    exact Real.sqrt_lt_sqrt (div_nonneg hblam.le (by nlinarith))
                      (div_lt_div_of_pos_left hblam (by nlinarith) (by nlinarith))
                  linarith)
              (by rw [hjg]; exact (le_jIndexGamma_iff' hi1 hiM hblam.le
                (gammaThreshold_pos' hi1 hiM hblam)).mpr le_rfl)
          omega
        obtain ⟨ζ, h1, h2, h3⟩ := ih (i - k₀) (by omega)
          (by rw [hk_mid]) hz₀_le hpos hmid
        exact ⟨ζ, h1, h2.trans hζᵢ_lt.le, h3⟩
      · push Not at hmid
        obtain ⟨l₁, l₂, hl12, ht1, ht2⟩ :=
          tendsto_logRhoExpSecondDeriv_nhdsLT_lt_nhdsGT hM hp0 hpM hi1 hiM
        have hcont_left : ContinuousWithinAt (logRhoExpSecondDeriv M p) (Set.Iic ζᵢ) ζᵢ := by
          have hi_ne0 : i ≠ 0 := by omega
          have hi_neM : i ≠ M := by omega
          have hlo_ep : logGammaEndpoint M p (i - 1) < (ζᵢ : EReal) := by
            by_cases hi1_eq : i = 1
            · simp [hi1_eq, logGammaEndpoint_def, EReal.bot_lt_coe]
            · have h1 : 1 ≤ i - 1 := by omega
              have h2 : i - 1 ≤ M - 1 := by omega
              have h3' : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 2 ≤ M - i + 1 by omega)
              have h4' : ((M - i + 1 : ℕ) : ℝ) < ((M - (i - 1) + 1 : ℕ) : ℝ) := by
                exact_mod_cast (show M - i + 1 < M - (i - 1) + 1 by omega)
              have hlt' : gammaThreshold M p (i - 1) < gammaThreshold M p i := by
                rw [gammaThreshold_def, gammaThreshold_def]
                exact Real.sqrt_lt_sqrt (div_nonneg hblam.le (by nlinarith))
                  (div_lt_div_of_pos_left hblam (by nlinarith) (by nlinarith))
              simp only [logGammaEndpoint_def, show i - 1 ≠ 0 by omega, show i - 1 ≠ M by omega,
                ↓reduceIte, EReal.coe_lt_coe_iff]
              exact Real.log_lt_log (gammaThreshold_pos' h1 h2 hblam) hlt'
          have hhi_ep : (ζᵢ : EReal) ≤ logGammaEndpoint M p i := by
            simp only [logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_le_coe_iff]
            exact le_rfl
          have hnhds : {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
              (ζ : EReal) ≤ logGammaEndpoint M p i} ∈ 𝓝[Set.Iic ζᵢ] ζᵢ := by
            have hopen : IsOpen {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal)} := by
              by_cases hi1_eq : i = 1
              · simp [hi1_eq, logGammaEndpoint_def, EReal.bot_lt_coe]
              · simp only [logGammaEndpoint_def, show i - 1 ≠ 0 by omega, show i - 1 ≠ M by omega,
                  ↓reduceIte, EReal.coe_lt_coe_iff]
                exact isOpen_Ioi
            refine Filter.inter_mem
              (s := {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal)})
              (t := {ζ : ℝ | (ζ : EReal) ≤ logGammaEndpoint M p i})
              (nhdsWithin_le_nhds (hopen.mem_nhds hlo_ep)) ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            simp only [logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_le_coe_iff]
            exact hx
          exact ((continuousOn_logRhoExpSecondDeriv_Ioc hM hp0 hpM hi1 (by omega)) ζᵢ
            ⟨hlo_ep, hhi_ep⟩).mono_of_mem_nhdsWithin hnhds
        have ht1' : Tendsto (logRhoExpSecondDeriv M p) (𝓝[<] ζᵢ)
            (𝓝 (logRhoExpSecondDeriv M p ζᵢ)) :=
          hcont_left.tendsto.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
        have hl1_eq : l₁ = logRhoExpSecondDeriv M p ζᵢ := tendsto_nhds_unique ht1 ht1'
        have hl2_pos : 0 < l₂ := by linarith
        have hev_pos : ∀ᶠ z in 𝓝[>] ζᵢ, 0 < logRhoExpSecondDeriv M p z :=
          ht2.eventually (Ioi_mem_nhds hl2_pos)
        have hev_lt : ∀ᶠ z in 𝓝[>] ζᵢ, z < z₁ :=
          nhdsWithin_le_nhds (Iio_mem_nhds hζᵢ_lt)
        have hev_gt : ∀ᶠ z in 𝓝[>] ζᵢ, ζᵢ < z :=
          eventually_nhdsWithin_of_forall fun _ hz ↦ hz
        obtain ⟨z', hz'_gt, hz'_pos, hz'_lt⟩ := (hev_gt.and (hev_pos.and hev_lt)).exists
        have hsub : Set.Icc z' z₁ ⊆ {ζ : ℝ | logGammaEndpoint M p (k₁ - 1) < (ζ : EReal) ∧
            (ζ : EReal) ≤ logGammaEndpoint M p k₁} := by
          intro ζ hζ
          refine ⟨lt_of_lt_of_le (by
            have hi_ne0 : i ≠ 0 := by omega
            have hi_neM : i ≠ M := by omega
            simpa only [i, logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_lt_coe_iff]
              using hz'_gt) (EReal.coe_le_coe_iff.mpr hζ.1),
            le_trans (EReal.coe_le_coe_iff.mpr hζ.2) hhi₁⟩
        have hcont := (continuousOn_logRhoExpSecondDeriv_Ioc hM hp0 hpM hk₁1 hk₁M).mono hsub
        obtain ⟨ζ, hζ_mem, hζ_eq⟩ := intermediate_value_Icc' hz'_lt.le hcont ⟨hle, hz'_pos.le⟩
        exact ⟨ζ, hz₀_le.trans (hz'_gt.le.trans hζ_mem.1), hζ_mem.2, hζ_eq⟩

private lemma exists_root_of_neg_at_right {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hpM : p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    ∀ {z₀ z₁ : ℝ}, z₀ ≤ z₁ → 0 ≤ logRhoExpSecondDeriv M p z₀ →
      logRhoExpSecondDeriv M p z₁ < 0 →
      ∃ ζ : ℝ, z₀ ≤ ζ ∧ ζ ≤ z₁ ∧ logRhoExpSecondDeriv M p ζ = 0 := by
  have hM1 : 1 ≤ M := by omega
  have hblam : 0 < blamP M p := (blamP_pos_iff hM1 hp0 hpM.le).mpr hpM
  suffices h : ∀ (d : ℕ) {z₀ z₁ : ℝ},
      (M + 1 - jIndexGamma M (blamP M p) (Real.exp z₁)) -
        (M + 1 - jIndexGamma M (blamP M p) (Real.exp z₀)) = d →
      z₀ ≤ z₁ → 0 ≤ logRhoExpSecondDeriv M p z₀ →
      logRhoExpSecondDeriv M p z₁ < 0 →
      ∃ ζ : ℝ, z₀ ≤ ζ ∧ ζ ≤ z₁ ∧ logRhoExpSecondDeriv M p ζ = 0 by
    intro z₀ z₁ hz₀₁ hge hneg
    exact h _ rfl hz₀₁ hge hneg
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro z₀ z₁ hd hz₀₁ hge hneg
    obtain ⟨hk₀1, hk₀M, hlo₀, hhi₀⟩ := intervalIndex_mem hM hp0 hpM z₀
    obtain ⟨hk₁1, hk₁M, hlo₁, hhi₁⟩ := intervalIndex_mem hM hp0 hpM z₁
    set k₀ := M + 1 - jIndexGamma M (blamP M p) (Real.exp z₀)
    set k₁ := M + 1 - jIndexGamma M (blamP M p) (Real.exp z₁)
    by_cases heq : k₀ = k₁
    · have hsub : Set.Icc z₀ z₁ ⊆ {ζ : ℝ | logGammaEndpoint M p (k₁ - 1) < (ζ : EReal) ∧
          (ζ : EReal) ≤ logGammaEndpoint M p k₁} := by
        intro ζ hζ
        refine ⟨lt_of_lt_of_le (heq ▸ hlo₀) (EReal.coe_le_coe_iff.mpr hζ.1),
          le_trans (EReal.coe_le_coe_iff.mpr hζ.2) hhi₁⟩
      have hcont := (continuousOn_logRhoExpSecondDeriv_Ioc hM hp0 hpM hk₁1 hk₁M).mono hsub
      obtain ⟨ζ, hζ_mem, hζ_eq⟩ := intermediate_value_Icc' hz₀₁ hcont ⟨hneg.le, hge⟩
      exact ⟨ζ, hζ_mem.1, hζ_mem.2, hζ_eq⟩
    · have hk_lt : k₀ < k₁ := by
        by_contra hge'; push Not at hge'
        have hlt : k₁ < k₀ := lt_of_le_of_ne hge' (Ne.symm heq)
        have h1 : (z₁ : EReal) ≤ logGammaEndpoint M p k₁ := hhi₁
        have h2 : logGammaEndpoint M p (k₀ - 1) < (z₀ : EReal) := hlo₀
        have hk₁_ne0 : k₁ ≠ 0 := by omega
        have hk₁_neM : k₁ ≠ M := by omega
        have hk₀_ne0 : k₀ - 1 ≠ 0 := by omega
        have hk₀_neM : k₀ - 1 ≠ M := by omega
        simp only [logGammaEndpoint_def, hk₁_ne0, hk₁_neM, hk₀_ne0, hk₀_neM, ↓reduceIte,
          EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at h1 h2
        have hmon : gammaThreshold M p k₁ ≤ gammaThreshold M p (k₀ - 1) := by
          by_cases hkeq : k₁ = k₀ - 1
          · rw [hkeq]
          · have h2' : (2 : ℝ) ≤ ((M - (k₀ - 1) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 ≤ M - (k₀ - 1) + 1 by omega)
            have h3' : ((M - (k₀ - 1) + 1 : ℕ) : ℝ) < ((M - k₁ + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show M - (k₀ - 1) + 1 < M - k₁ + 1 by omega)
            rw [gammaThreshold_def, gammaThreshold_def]
            exact Real.sqrt_le_sqrt
              (div_le_div_of_nonneg_left hblam.le (by nlinarith) (by nlinarith))
        have hlog_mon := Real.log_le_log (gammaThreshold_pos' hk₁1 (by omega) hblam) hmon
        linarith
      let i := k₁ - 1
      have hi1 : 1 ≤ i := by omega
      have hiM : i ≤ M - 1 := by omega
      set ζᵢ := Real.log (gammaThreshold M p i)
      have hz₀_le : z₀ ≤ ζᵢ := by
        have h1 : (z₀ : EReal) ≤ logGammaEndpoint M p k₀ := hhi₀
        have hk₀_ne0 : k₀ ≠ 0 := by omega
        have hk₀_neM : k₀ ≠ M := by omega
        simp only [logGammaEndpoint_def, hk₀_ne0, hk₀_neM, ↓reduceIte, EReal.coe_le_coe_iff] at h1
        by_cases hkeq : k₀ = i
        · rwa [hkeq] at h1
        · have h2' : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ≤ M - i + 1 by omega)
          have h3' : ((M - i + 1 : ℕ) : ℝ) < ((M - k₀ + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show M - i + 1 < M - k₀ + 1 by omega)
          have hmon : gammaThreshold M p k₀ ≤ gammaThreshold M p i := by
            rw [gammaThreshold_def, gammaThreshold_def]
            exact Real.sqrt_le_sqrt
              (div_le_div_of_nonneg_left hblam.le (by nlinarith) (by nlinarith))
          exact h1.trans (Real.log_le_log (gammaThreshold_pos' hk₀1 (by omega) hblam) hmon)
      have hζᵢ_lt : ζᵢ < z₁ := by
        have h1 : logGammaEndpoint M p i < (z₁ : EReal) := hlo₁
        have hi_ne0 : i ≠ 0 := by omega
        have hi_neM : i ≠ M := by omega
        simpa only [logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_lt_coe_iff] using h1
      obtain ⟨l₁, l₂, hl12, ht1, ht2⟩ :=
        tendsto_logRhoExpSecondDeriv_nhdsLT_lt_nhdsGT hM hp0 hpM hi1 hiM
      have hcont_left : ContinuousWithinAt (logRhoExpSecondDeriv M p) (Set.Iic ζᵢ) ζᵢ := by
        have hi_ne0 : i ≠ 0 := by omega
        have hi_neM : i ≠ M := by omega
        have hlo_ep : logGammaEndpoint M p (i - 1) < (ζᵢ : EReal) := by
          by_cases hi1_eq : i = 1
          · simp [hi1_eq, logGammaEndpoint_def, EReal.bot_lt_coe]
          · have h1 : 1 ≤ i - 1 := by omega
            have h2 : i - 1 ≤ M - 1 := by omega
            have h3' : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 ≤ M - i + 1 by omega)
            have h4' : ((M - i + 1 : ℕ) : ℝ) < ((M - (i - 1) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show M - i + 1 < M - (i - 1) + 1 by omega)
            have hlt' : gammaThreshold M p (i - 1) < gammaThreshold M p i := by
              rw [gammaThreshold_def, gammaThreshold_def]
              exact Real.sqrt_lt_sqrt (div_nonneg hblam.le (by nlinarith))
                (div_lt_div_of_pos_left hblam (by nlinarith) (by nlinarith))
            simp only [logGammaEndpoint_def, show i - 1 ≠ 0 by omega, show i - 1 ≠ M by omega,
              ↓reduceIte, EReal.coe_lt_coe_iff]
            exact Real.log_lt_log (gammaThreshold_pos' h1 h2 hblam) hlt'
        have hhi_ep : (ζᵢ : EReal) ≤ logGammaEndpoint M p i := by
          simp only [logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_le_coe_iff]
          exact le_rfl
        have hnhds : {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal) ∧
            (ζ : EReal) ≤ logGammaEndpoint M p i} ∈ 𝓝[Set.Iic ζᵢ] ζᵢ := by
          have hopen : IsOpen {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal)} := by
            by_cases hi1_eq : i = 1
            · simp [hi1_eq, logGammaEndpoint_def, EReal.bot_lt_coe]
            · simp only [logGammaEndpoint_def, show i - 1 ≠ 0 by omega, show i - 1 ≠ M by omega,
                ↓reduceIte, EReal.coe_lt_coe_iff]
              exact isOpen_Ioi
          refine Filter.inter_mem
            (s := {ζ : ℝ | logGammaEndpoint M p (i - 1) < (ζ : EReal)})
            (t := {ζ : ℝ | (ζ : EReal) ≤ logGammaEndpoint M p i})
            (nhdsWithin_le_nhds (hopen.mem_nhds hlo_ep)) ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          simp only [logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_le_coe_iff]
          exact hx
        exact ((continuousOn_logRhoExpSecondDeriv_Ioc hM hp0 hpM hi1 (by omega)) ζᵢ
          ⟨hlo_ep, hhi_ep⟩).mono_of_mem_nhdsWithin hnhds
      have ht1' : Tendsto (logRhoExpSecondDeriv M p) (𝓝[<] ζᵢ)
          (𝓝 (logRhoExpSecondDeriv M p ζᵢ)) :=
        hcont_left.tendsto.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
      have hl1_eq : l₁ = logRhoExpSecondDeriv M p ζᵢ := tendsto_nhds_unique ht1 ht1'
      by_cases hl2_le : l₂ ≤ 0
      · have hmid_neg : logRhoExpSecondDeriv M p ζᵢ < 0 := by linarith
        have hk_mid : M + 1 - jIndexGamma M (blamP M p) (Real.exp ζᵢ) = i := by
          have hexp : Real.exp ζᵢ = gammaThreshold M p i :=
            Real.exp_log (gammaThreshold_pos' hi1 hiM hblam)
          have hj_eq : jIndexGamma M (blamP M p) (Real.exp ζᵢ) = M - i + 1 := by
            rw [hexp]
            obtain ⟨jg, hjg⟩ : ∃ jg, jg = jIndexGamma M (blamP M p) (gammaThreshold M p i) :=
              ⟨_, rfl⟩
            rw [← hjg]
            exact le_antisymm
              (by by_contra hgt; rw [hjg] at hgt; push Not at hgt
                  have hj_le := jIndexGamma_le M (blamP M p) (gammaThreshold M p i)
                  have h1 : 1 ≤ i - 1 := by omega
                  have h2 : i - 1 ≤ M - 1 := by omega
                  have hge_sub : M - (i - 1) + 1 ≤
                      jIndexGamma M (blamP M p) (gammaThreshold M p i) := by omega
                  have hle' := (le_jIndexGamma_iff' h1 h2 hblam.le
                    (gammaThreshold_pos' hi1 hiM hblam)).mp hge_sub
                  have h3' : (2 : ℝ) ≤ ((M - i + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show 2 ≤ M - i + 1 by omega)
                  have h4' : ((M - i + 1 : ℕ) : ℝ) < ((M - (i - 1) + 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show M - i + 1 < M - (i - 1) + 1 by omega)
                  have hlt' : gammaThreshold M p (i - 1) < gammaThreshold M p i := by
                    rw [gammaThreshold_def, gammaThreshold_def]
                    exact Real.sqrt_lt_sqrt (div_nonneg hblam.le (by nlinarith))
                      (div_lt_div_of_pos_left hblam (by nlinarith) (by nlinarith))
                  linarith)
              (by rw [hjg]; exact (le_jIndexGamma_iff' hi1 hiM hblam.le
                (gammaThreshold_pos' hi1 hiM hblam)).mpr le_rfl)
          omega
        obtain ⟨ζ, h1, h2, h3⟩ := ih (i - k₀) (by omega)
          (by rw [hk_mid]) hz₀_le hge hmid_neg
        exact ⟨ζ, h1, h2.trans hζᵢ_lt.le, h3⟩
      · push Not at hl2_le
        have hev_pos : ∀ᶠ z in 𝓝[>] ζᵢ, 0 < logRhoExpSecondDeriv M p z :=
          ht2.eventually (Ioi_mem_nhds hl2_le)
        have hev_lt : ∀ᶠ z in 𝓝[>] ζᵢ, z < z₁ :=
          nhdsWithin_le_nhds (Iio_mem_nhds hζᵢ_lt)
        have hev_gt : ∀ᶠ z in 𝓝[>] ζᵢ, ζᵢ < z :=
          eventually_nhdsWithin_of_forall fun _ hz ↦ hz
        obtain ⟨z', hz'_gt, hz'_pos, hz'_lt⟩ := (hev_gt.and (hev_pos.and hev_lt)).exists
        have hsub : Set.Icc z' z₁ ⊆ {ζ : ℝ | logGammaEndpoint M p (k₁ - 1) < (ζ : EReal) ∧
            (ζ : EReal) ≤ logGammaEndpoint M p k₁} := by
          intro ζ hζ
          refine ⟨lt_of_lt_of_le (by
            have hi_ne0 : i ≠ 0 := by omega
            have hi_neM : i ≠ M := by omega
            simpa only [i, logGammaEndpoint_def, hi_ne0, hi_neM, ↓reduceIte, EReal.coe_lt_coe_iff]
              using hz'_gt) (EReal.coe_le_coe_iff.mpr hζ.1),
            le_trans (EReal.coe_le_coe_iff.mpr hζ.2) hhi₁⟩
        have hcont := (continuousOn_logRhoExpSecondDeriv_Ioc hM hp0 hpM hk₁1 hk₁M).mono hsub
        obtain ⟨ζ, hζ_mem, hζ_eq⟩ := intermediate_value_Icc' hz'_lt.le hcont ⟨hneg.le, hz'_pos.le⟩
        exact ⟨ζ, hz₀_le.trans (hz'_gt.le.trans hζ_mem.1), hζ_mem.2, hζ_eq⟩

private lemma continuous_logRhoExpSecondDeriv_of_eq_boundary {M : ℕ} (hM : 1 ≤ M) {p : ℝ}
    (hp0 : 0 < p) (hp_eq : p = 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Continuous (logRhoExpSecondDeriv M p) := by
  have hb0 : blamP M p = 0 := by
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have h2M1 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [blamP]; rw [hp_eq]
    have h1 : (1 - 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) /
        (2 * (M : ℝ) / (2 * (M : ℝ) + 1) / (2 * (M : ℝ))) = 1 := by
      field_simp [hM0, h2M1]; ring
    rw [h1, Real.log_one]
  have hj1 : ∀ ζ : ℝ, jIndexGamma M (blamP M p) (Real.exp ζ) = 1 := fun ζ ↦ by
    rw [hb0, jIndexGamma_def]
    simp only [zero_div, add_zero, Real.sqrt_one, mul_one]
    have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl, zero_add]
    exact min_eq_right hM
  have hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := hp_eq.le
  have hsec : Continuous (fun ζ : ℝ ↦
      rhoRBGammaSecondDeriv M p (blamP M p) (Real.exp ζ)) := by
    refine (continuous_rhoRBBranchSecondDeriv_exp M 1 le_rfl p (blamP M p)).congr fun ζ ↦ ?_
    rw [rhoRBGammaSecondDeriv_def, hj1 ζ]
  have hdr : Continuous (fun ζ : ℝ ↦ rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ)) :=
    (continuousOn_rhoRBGammaDeriv hM hp0 hpM).comp_continuous Real.continuous_exp Real.exp_pos
  have hr : Continuous (fun ζ : ℝ ↦ rhoRBGamma M p (blamP M p) (Real.exp ζ)) :=
    (continuousOn_rhoRBGamma hM hp0 hpM).comp_continuous Real.continuous_exp Real.exp_pos
  have hne : ∀ ζ : ℝ, rhoRBGamma M p (blamP M p) (Real.exp ζ) ≠ 0 := fun ζ ↦ by
    have h1 := rhoRB_pos hM hp0 hpM (lambdaStar_nonneg hM hp0 hpM 1) zero_lt_one
      (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.exp_pos ζ))
    rw [rhoRB_eq_rhoRBGamma hM p _ one_ne_zero
      (mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) (Real.exp_pos ζ).ne'),
      lambdaStar_def] at h1
    have h2 : Real.sqrt 2 * Real.exp ζ / (Real.sqrt 2 * 1) = Real.exp ζ := by
      rw [mul_one]; exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)
    have hbl : 1 ^ 2 * Real.log ((1 - p) / (p / (2 * (M : ℝ)))) / 1 ^ 2 = blamP M p := by
      dsimp only [blamP]; ring
    rw [h2, hbl] at h1
    exact h1.ne'
  suffices h : Continuous (fun ζ : ℝ ↦
      rhoRBGammaSecondDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2 +
      rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * Real.exp ζ -
      (rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * Real.exp ζ) ^ 2) by
    exact h.congr fun ζ ↦ (logRhoExpSecondDeriv_def M p ζ).symm
  have hq1 : Continuous (fun ζ : ℝ ↦
      rhoRBGammaSecondDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * (Real.exp ζ) ^ 2) :=
    (hsec.div₀ hr hne).mul (Real.continuous_exp.pow 2)
  have hterm : Continuous (fun ζ : ℝ ↦
      rhoRBGammaDeriv M p (blamP M p) (Real.exp ζ) /
        rhoRBGamma M p (blamP M p) (Real.exp ζ) * Real.exp ζ) :=
    (hdr.div₀ hr hne).mul Real.continuous_exp
  exact (hq1.add hterm).sub (hterm.pow 2)

private lemma bddBelow_zeroSet_logRhoExpSecondDeriv {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    BddBelow {ζ : ℝ | logRhoExpSecondDeriv M p ζ = 0} := by
  obtain ⟨B, hB⟩ := eventually_atBot.mp (tendsto_logRhoExpSecondDeriv_atBot hM hp0 hpM).2
  refine ⟨B, fun ζ hζ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hpos := hB ζ hlt.le
  have hzero : logRhoExpSecondDeriv M p ζ = 0 := hζ
  linarith

private lemma bddAbove_zeroSet_logRhoExpSecondDeriv {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    BddAbove {ζ : ℝ | logRhoExpSecondDeriv M p ζ = 0} := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (tendsto_logRhoExpSecondDeriv_atTop hM hp0 hpM).2
  refine ⟨B, fun ζ hζ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hneg := hB ζ hgt.le
  have hzero : logRhoExpSecondDeriv M p ζ = 0 := hζ
  linarith

/-- Existence of at least one root of `F''(ζ) = 0` (`\eqref{eq:mu12}`). -/
theorem exists_root_logRhoExpSecondDeriv {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    ∃ ζ : ℝ, logRhoExpSecondDeriv M p ζ = 0 := by
  obtain ⟨B₁, hB₁⟩ := eventually_atBot.mp (tendsto_logRhoExpSecondDeriv_atBot hM hp0 hpM).2
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp (tendsto_logRhoExpSecondDeriv_atTop hM hp0 hpM).2
  set z₀ := min B₁ B₂
  set z₁ := max B₁ B₂
  have hz₀_pos : 0 < logRhoExpSecondDeriv M p z₀ := hB₁ z₀ (min_le_left _ _)
  have hz₁_neg : logRhoExpSecondDeriv M p z₁ < 0 := hB₂ z₁ (le_max_right _ _)
  have hz₀₁ : z₀ ≤ z₁ := min_le_max
  rcases eq_or_lt_of_le hM with rfl | hM2
  · obtain ⟨ζ, _, hζ⟩ := intermediate_value_Icc' hz₀₁
      (continuous_logRhoExpSecondDeriv_one hp0 (by push_cast at hpM; exact hpM)).continuousOn
      ⟨hz₁_neg.le, hz₀_pos.le⟩
    exact ⟨ζ, hζ⟩
  · rcases eq_or_lt_of_le hpM with hp_eq | hp_lt
    · obtain ⟨ζ, _, hζ⟩ := intermediate_value_Icc' hz₀₁
        (continuous_logRhoExpSecondDeriv_of_eq_boundary hM hp0 hp_eq).continuousOn
        ⟨hz₁_neg.le, hz₀_pos.le⟩
      exact ⟨ζ, hζ⟩
    · obtain ⟨ζ, _, _, hζ⟩ :=
        exists_root_of_pos_at_left hM2 hp0 hp_lt hz₀₁ hz₀_pos hz₁_neg.le
      exact ⟨ζ, hζ⟩

/-- `\mu_1 > 0` (`\eqref{eq:mu12}`). -/
theorem muOne_pos (M : ℕ) (p : ℝ) : 0 < muOne M p := by
  rw [muOne_def]; exact Real.exp_pos _

/-- `\mu_2 > 0` (`\eqref{eq:mu12}`). -/
theorem muTwo_pos (M : ℕ) (p : ℝ) : 0 < muTwo M p := by
  rw [muTwo_def]; exact Real.exp_pos _

/-- `\mu_1 \le \mu_2` (`\eqref{eq:mu12}`). -/
theorem muOne_le_muTwo {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    muOne M p ≤ muTwo M p := by
  have hne : {ζ : ℝ | logRhoExpSecondDeriv M p ζ = 0}.Nonempty :=
    exists_root_logRhoExpSecondDeriv hM hp0 hpM
  rw [muOne_def, muTwo_def, Real.exp_le_exp]
  exact csInf_le_csSup hne (bddBelow_zeroSet_logRhoExpSecondDeriv hM hp0 hpM)
    (bddAbove_zeroSet_logRhoExpSecondDeriv hM hp0 hpM)

private lemma logRhoExpSecondDeriv_pos_of_lt_log_muOne {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {ζ : ℝ} (hζ : ζ < Real.log (muOne M p)) :
    0 < logRhoExpSecondDeriv M p ζ := by
  rw [muOne_def, Real.log_exp] at hζ
  have hne : logRhoExpSecondDeriv M p ζ ≠ 0 := fun h0 ↦
    not_le_of_gt hζ (csInf_le (bddBelow_zeroSet_logRhoExpSecondDeriv hM hp0 hpM) h0)
  by_contra hle; push Not at hle
  have hlt : logRhoExpSecondDeriv M p ζ < 0 := lt_of_le_of_ne hle hne
  obtain ⟨B₁, hB₁⟩ := eventually_atBot.mp (tendsto_logRhoExpSecondDeriv_atBot hM hp0 hpM).2
  set z₀ := min B₁ (ζ - 1)
  have hz₀_lt : z₀ < ζ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hz₀_pos : 0 < logRhoExpSecondDeriv M p z₀ := hB₁ z₀ (min_le_left _ _)
  have hroot : ∃ r : ℝ, z₀ ≤ r ∧ r ≤ ζ ∧ logRhoExpSecondDeriv M p r = 0 := by
    rcases eq_or_lt_of_le hM with rfl | hM2
    · obtain ⟨r, hr_mem, hr⟩ := intermediate_value_Icc' hz₀_lt.le
        (continuous_logRhoExpSecondDeriv_one hp0 (by push_cast at hpM; exact hpM)).continuousOn
        ⟨hlt.le, hz₀_pos.le⟩
      exact ⟨r, hr_mem.1, hr_mem.2, hr⟩
    · rcases eq_or_lt_of_le hpM with hp_eq | hp_lt
      · obtain ⟨r, hr_mem, hr⟩ := intermediate_value_Icc' hz₀_lt.le
          (continuous_logRhoExpSecondDeriv_of_eq_boundary hM hp0 hp_eq).continuousOn
          ⟨hlt.le, hz₀_pos.le⟩
        exact ⟨r, hr_mem.1, hr_mem.2, hr⟩
      · exact exists_root_of_pos_at_left hM2 hp0 hp_lt hz₀_lt.le hz₀_pos hlt.le
  obtain ⟨r, _, hr_le, hr_eq⟩ := hroot
  have hinf := csInf_le (bddBelow_zeroSet_logRhoExpSecondDeriv hM hp0 hpM) hr_eq
  linarith

private lemma logRhoExpSecondDeriv_neg_of_gt_log_muTwo {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {ζ : ℝ} (hζ : Real.log (muTwo M p) < ζ) :
    logRhoExpSecondDeriv M p ζ < 0 := by
  rw [muTwo_def, Real.log_exp] at hζ
  have hne : logRhoExpSecondDeriv M p ζ ≠ 0 := fun h0 ↦
    not_le_of_gt hζ (le_csSup (bddAbove_zeroSet_logRhoExpSecondDeriv hM hp0 hpM) h0)
  by_contra hge; push Not at hge
  have hgt : 0 < logRhoExpSecondDeriv M p ζ := lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp (tendsto_logRhoExpSecondDeriv_atTop hM hp0 hpM).2
  set z₁ := max B₂ (ζ + 1)
  have hz₁_gt : ζ < z₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hz₁_neg : logRhoExpSecondDeriv M p z₁ < 0 := hB₂ z₁ (le_max_left _ _)
  have hroot : ∃ r : ℝ, ζ ≤ r ∧ r ≤ z₁ ∧ logRhoExpSecondDeriv M p r = 0 := by
    rcases eq_or_lt_of_le hM with rfl | hM2
    · obtain ⟨r, hr_mem, hr⟩ := intermediate_value_Icc' hz₁_gt.le
        (continuous_logRhoExpSecondDeriv_one hp0 (by push_cast at hpM; exact hpM)).continuousOn
        ⟨hz₁_neg.le, hgt.le⟩
      exact ⟨r, hr_mem.1, hr_mem.2, hr⟩
    · rcases eq_or_lt_of_le hpM with hp_eq | hp_lt
      · obtain ⟨r, hr_mem, hr⟩ := intermediate_value_Icc' hz₁_gt.le
          (continuous_logRhoExpSecondDeriv_of_eq_boundary hM hp0 hp_eq).continuousOn
          ⟨hz₁_neg.le, hgt.le⟩
        exact ⟨r, hr_mem.1, hr_mem.2, hr⟩
      · exact exists_root_of_neg_at_right hM2 hp0 hp_lt hz₁_gt.le hgt.le hz₁_neg
  obtain ⟨r, hr_ge, _, hr_eq⟩ := hroot
  have hsup := le_csSup (bddAbove_zeroSet_logRhoExpSecondDeriv hM hp0 hpM) hr_eq
  linarith

/-- Lemma 4(5a): `F'(ζ)` is strictly increasing on `(-\infty, \ln \mu_1]`. -/
theorem strictMonoOn_logRhoExpDeriv_Iic_log_muOne {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    StrictMonoOn (logRhoExpDeriv M p) (Set.Iic (Real.log (muOne M p))) := by
  let T : Finset ℝ := (Finset.Icc 1 (M - 1)).image (fun i ↦ Real.log (gammaThreshold M p i))
  suffices h : ∀ (k : ℕ) {a b : ℝ},
      (T.filter (fun t ↦ a < t ∧ t < b)).card = k →
      a < b → b ≤ Real.log (muOne M p) →
      logRhoExpDeriv M p a < logRhoExpDeriv M p b by
    intro a _ b hb hab
    exact h _ rfl hab hb
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b hk hab hb
    set Sab := T.filter (fun t ↦ a < t ∧ t < b)
    rcases Sab.eq_empty_or_nonempty with hemp | hne
    · have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b)
        (continuous_logRhoExpDeriv hM hp0 hpM).continuousOn fun ζ hζ ↦ by
          rw [interior_Icc] at hζ
          have hnot : ∀ i ∈ Finset.Icc 1 (M - 1), Real.exp ζ ≠ gammaThreshold M p i := by
            intro i hi heq
            have hmem : ζ ∈ Sab :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨i, hi, by rw [← heq, Real.log_exp]⟩, hζ.1, hζ.2⟩
            rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
          have hd := (hasDerivAt_logRhoExpDeriv_of_ne_threshold hM hp0 hpM hnot).deriv
          rw [hd]
          exact logRhoExpSecondDeriv_pos_of_lt_log_muOne hM hp0 hpM (lt_of_lt_of_le hζ.2 hb)
      exact hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
    · set t := Sab.min' hne
      have ht_mem : t ∈ Sab := Sab.min'_mem hne
      have ht_lt := (Finset.mem_filter.mp ht_mem).2
      have hleft_emp : T.filter (fun u ↦ a < u ∧ u < t) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        have hu_Sab : u ∈ Sab := Finset.mem_filter.mpr ⟨hu'.1, hu'.2.1, hu'.2.2.trans ht_lt.2⟩
        exact not_le_of_gt hu'.2.2 (Finset.min'_le Sab u hu_Sab)
      have hright_card : (T.filter (fun u ↦ t < u ∧ u < b)).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
        · have hu' := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hu'.1, ht_lt.1.trans hu'.2.1, hu'.2.2⟩
        · exact lt_irrefl t (Finset.mem_filter.mp (hsub ht_mem)).2.1
      exact (ih 0 (hk ▸ Finset.card_pos.mpr hne) (by rw [hleft_emp]; rfl) ht_lt.1
        (ht_lt.2.le.trans hb)).trans
        (ih _ hright_card rfl ht_lt.2 hb)

/-- Lemma 4(5b): `F'(ζ)` is strictly decreasing on `[\ln \mu_2, \infty)`. -/
theorem strictAntiOn_logRhoExpDeriv_Ici_log_muTwo {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    StrictAntiOn (logRhoExpDeriv M p) (Set.Ici (Real.log (muTwo M p))) := by
  let T : Finset ℝ := (Finset.Icc 1 (M - 1)).image (fun i ↦ Real.log (gammaThreshold M p i))
  suffices h : ∀ (k : ℕ) {a b : ℝ},
      (T.filter (fun t ↦ a < t ∧ t < b)).card = k →
      Real.log (muTwo M p) ≤ a → a < b →
      logRhoExpDeriv M p b < logRhoExpDeriv M p a by
    intro a ha b _ hab
    exact h _ rfl ha hab
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b hk ha hab
    set Sab := T.filter (fun t ↦ a < t ∧ t < b)
    rcases Sab.eq_empty_or_nonempty with hemp | hne
    · have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b)
        (continuous_logRhoExpDeriv hM hp0 hpM).continuousOn fun ζ hζ ↦ by
          rw [interior_Icc] at hζ
          have hnot : ∀ i ∈ Finset.Icc 1 (M - 1), Real.exp ζ ≠ gammaThreshold M p i := by
            intro i hi heq
            have hmem : ζ ∈ Sab :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨i, hi, by rw [← heq, Real.log_exp]⟩, hζ.1, hζ.2⟩
            rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
          have hd := (hasDerivAt_logRhoExpDeriv_of_ne_threshold hM hp0 hpM hnot).deriv
          rw [hd]
          exact logRhoExpSecondDeriv_neg_of_gt_log_muTwo hM hp0 hpM (lt_of_le_of_lt ha hζ.1)
      exact hanti (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
    · set t := Sab.min' hne
      have ht_mem : t ∈ Sab := Sab.min'_mem hne
      have ht_lt := (Finset.mem_filter.mp ht_mem).2
      have hleft_emp : T.filter (fun u ↦ a < u ∧ u < t) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        have hu_Sab : u ∈ Sab := Finset.mem_filter.mpr ⟨hu'.1, hu'.2.1, hu'.2.2.trans ht_lt.2⟩
        exact not_le_of_gt hu'.2.2 (Finset.min'_le Sab u hu_Sab)
      have hright_card : (T.filter (fun u ↦ t < u ∧ u < b)).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
        · have hu' := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hu'.1, ht_lt.1.trans hu'.2.1, hu'.2.2⟩
        · exact lt_irrefl t (Finset.mem_filter.mp (hsub ht_mem)).2.1
      exact (ih _ hright_card rfl (ha.trans ht_lt.1.le) ht_lt.2).trans
        (ih 0 (hk ▸ Finset.card_pos.mpr hne) (by rw [hleft_emp]; rfl) ha ht_lt.1)

/-- Strict convexity of `F(ζ) = \ln(\rho_k^{RB}(e^\zeta))` on `(-\infty, \ln \mu_1]`
(Theorem 5 proof). -/
theorem strictConvexOn_logRhoExp_Iic_log_muOne {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    StrictConvexOn ℝ (Set.Iic (Real.log (muOne M p))) (logRhoExp M p) :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Iic _)
    (fun ζ _ ↦ (hasDerivAt_logRhoExp hM hp0 hpM ζ).continuousAt.continuousWithinAt)
    (((strictMonoOn_logRhoExpDeriv_Iic_log_muOne hM hp0 hpM).mono interior_subset).congr
      fun ζ _ ↦ (hasDerivAt_logRhoExp hM hp0 hpM ζ).deriv.symm)

/-- Strict concavity of `F(ζ) = \ln(\rho_k^{RB}(e^\zeta))` on `[\ln \mu_2, \infty)`
(Theorem 5 proof). -/
theorem strictConcaveOn_logRhoExp_Ici_log_muTwo {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    StrictConcaveOn ℝ (Set.Ici (Real.log (muTwo M p))) (logRhoExp M p) :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _)
    (fun ζ _ ↦ (hasDerivAt_logRhoExp hM hp0 hpM ζ).continuousAt.continuousWithinAt)
    (((strictAntiOn_logRhoExpDeriv_Ici_log_muTwo hM hp0 hpM).mono interior_subset).congr
      fun ζ _ ↦ (hasDerivAt_logRhoExp hM hp0 hpM ζ).deriv.symm)

/-! ### 2. Geometric-mean lower and upper bounds on `P^{RB}(R)` (Theorem 5) -/

/-- Geometric mean `\omega = (\prod_{k=1}^n r_{kk})^{1/n}` of the diagonal entries of `R`
(Theorem 5). -/
noncomputable def diagGeomMean {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∏ k : Fin n, R k k) ^ ((n : ℝ)⁻¹)

/-- Definitional expansion of `diagGeomMean`. -/
theorem diagGeomMean_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    diagGeomMean R = (∏ k : Fin n, R k k) ^ ((n : ℝ)⁻¹) := by rfl

/-- Positivity of `diagGeomMean R` when `0 < R k k` for all `k`. -/
theorem diagGeomMean_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ k : Fin n, 0 < R k k) :
    0 < diagGeomMean R :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hdiag k) _

private lemma rhoRB_lambdaStar_eq_exp_logRhoExp {M : ℕ} (hM : 1 ≤ M) {p σ r : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hr : 0 < r) :
    rhoRB M p (lambdaStar M p σ) σ r =
      Real.exp (logRhoExp M p (Real.log (r / (Real.sqrt 2 * σ)))) := by
  have hgam : 0 < r / (Real.sqrt 2 * σ) := by positivity
  rw [rhoRB_eq_rhoRBGamma hM p _ hσ.ne' hr.ne', lambdaStar_def, logRhoExp_def, Real.exp_log hgam]
  have hpos := rhoRB_pos hM hp0 hpM (lambdaStar_nonneg hM hp0 hpM σ) hσ hr
  rw [rhoRB_eq_rhoRBGamma hM p _ hσ.ne' hr.ne', lambdaStar_def] at hpos
  have hbl : σ ^ 2 * Real.log ((1 - p) / (p / (2 * (M : ℝ)))) / σ ^ 2 =
      Real.log ((1 - p) / (p / (2 * (M : ℝ)))) := by
    field_simp [hσ.ne']
  rw [hbl] at hpos ⊢
  exact (Real.exp_log hpos).symm

private lemma log_diagGeomMean_div {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ k : Fin n, 0 < R k k) :
    Real.log (diagGeomMean R / (Real.sqrt 2 * σ)) =
      ∑ k : Fin n, (n : ℝ)⁻¹ * Real.log (R k k / (Real.sqrt 2 * σ)) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hprod_pos : 0 < ∏ k : Fin n, R k k := Finset.prod_pos fun k _ ↦ hdiag k
  have hden_pos : 0 < Real.sqrt 2 * σ := by positivity
  rw [diagGeomMean_def, Real.log_div (Real.rpow_pos_of_pos hprod_pos _).ne' hden_pos.ne',
    Real.log_rpow hprod_pos, Real.log_prod fun k _ ↦ (hdiag k).ne', ← Finset.mul_sum]
  have hsplit : Real.log (Real.sqrt 2 * σ) =
      (n : ℝ)⁻¹ * ∑ _k : Fin n, Real.log (Real.sqrt 2 * σ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hnR]
  rw [hsplit, ← mul_sub, ← Finset.sum_sub_distrib (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.log_div (hdiag k).ne' hden_pos.ne']

private lemma successProbRB_lambdaStar_eq_exp_sum {n M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ k : Fin n, 0 < R k k) :
    successProbRB M p (lambdaStar M p σ) σ R =
      Real.exp (∑ k : Fin n, logRhoExp M p (Real.log (R k k / (Real.sqrt 2 * σ)))) := by
  rw [successProbRB_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ ↦
    rhoRB_lambdaStar_eq_exp_logRhoExp hM hp0 hpM hσ (hdiag k)

/-- Theorem 5(1) (`\label{th:mingapsp}`, `\eqref{eq:lb}`): at `\lambda = \lambda^*`, if
`r_{kk} \le \sqrt{2}\sigma\mu_1` for all `k`, then `P^{RB}(R) \ge (\rho(\bar\omega))^n`. -/
theorem successProbRB_ge_geomMean_pow {n M : ℕ} {p σ : ℝ} (hn : 0 < n) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ k : Fin n, 0 < R k k)
    (hub : ∀ k : Fin n, R k k ≤ Real.sqrt 2 * σ * muOne M p) :
    (rhoRB M p (lambdaStar M p σ) σ (diagGeomMean R)) ^ n ≤
      successProbRB M p (lambdaStar M p σ) σ R := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hden_pos : 0 < Real.sqrt 2 * σ := by positivity
  have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Real.log (R k k / (Real.sqrt 2 * σ)) ∈ Set.Iic (Real.log (muOne M p)) := fun k _ ↦
    Real.log_le_log (div_pos (hdiag k) hden_pos)
      ((div_le_iff₀ hden_pos).mpr (by linarith [hub k]))
  have hsum_w : ∑ _k ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hnR]
  have hjen := (strictConvexOn_logRhoExp_Iic_log_muOne hM hp0 hpM).convexOn.map_sum_le
    (t := Finset.univ) (w := fun _ ↦ (n : ℝ)⁻¹)
    (p := fun k ↦ Real.log (R k k / (Real.sqrt 2 * σ)))
    (fun _ _ ↦ by positivity) hsum_w hmem
  simp only [smul_eq_mul] at hjen
  rw [← log_diagGeomMean_div hn hσ hdiag, ← Finset.mul_sum] at hjen
  have hmul : (n : ℝ) * logRhoExp M p (Real.log (diagGeomMean R / (Real.sqrt 2 * σ))) ≤
      ∑ k : Fin n, logRhoExp M p (Real.log (R k k / (Real.sqrt 2 * σ))) := by
    have h1 := mul_le_mul_of_nonneg_left hjen (Nat.cast_nonneg n)
    rwa [← mul_assoc, mul_inv_cancel₀ hnR, one_mul] at h1
  rw [successProbRB_lambdaStar_eq_exp_sum hM hp0 hpM hσ hdiag,
    rhoRB_lambdaStar_eq_exp_logRhoExp hM hp0 hpM hσ (diagGeomMean_pos hdiag),
    ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hmul

/-- Theorem 5(2) (`\label{th:mingapsp}`, `\eqref{eq:ub}`): at `\lambda = \lambda^*`, if
`r_{kk} \ge \sqrt{2}\sigma\mu_2` for all `k`, then `P^{RB}(R) \le (\rho(\bar\omega))^n`. -/
theorem successProbRB_le_geomMean_pow {n M : ℕ} {p σ : ℝ} (hn : 0 < n) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ k : Fin n, 0 < R k k)
    (hlb : ∀ k : Fin n, Real.sqrt 2 * σ * muTwo M p ≤ R k k) :
    successProbRB M p (lambdaStar M p σ) σ R ≤
      (rhoRB M p (lambdaStar M p σ) σ (diagGeomMean R)) ^ n := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hden_pos : 0 < Real.sqrt 2 * σ := by positivity
  have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Real.log (R k k / (Real.sqrt 2 * σ)) ∈ Set.Ici (Real.log (muTwo M p)) := fun k _ ↦
    Real.log_le_log (muTwo_pos M p)
      ((le_div_iff₀ hden_pos).mpr (by linarith [hlb k]))
  have hsum_w : ∑ _k ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hnR]
  have hjen := (strictConcaveOn_logRhoExp_Ici_log_muTwo hM hp0 hpM).concaveOn.neg.map_sum_le
    (t := Finset.univ) (w := fun _ ↦ (n : ℝ)⁻¹)
    (p := fun k ↦ Real.log (R k k / (Real.sqrt 2 * σ)))
    (fun _ _ ↦ by positivity) hsum_w hmem
  simp only [Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hjen
  rw [← log_diagGeomMean_div hn hσ hdiag, ← Finset.mul_sum] at hjen
  have hmul : ∑ k : Fin n, logRhoExp M p (Real.log (R k k / (Real.sqrt 2 * σ))) ≤
      (n : ℝ) * logRhoExp M p (Real.log (diagGeomMean R / (Real.sqrt 2 * σ))) := by
    have h1 := mul_le_mul_of_nonneg_left hjen (Nat.cast_nonneg n)
    rwa [← mul_assoc, mul_inv_cancel₀ hnR, one_mul] at h1
  rw [successProbRB_lambdaStar_eq_exp_sum hM hp0 hpM hσ hdiag,
    rhoRB_lambdaStar_eq_exp_logRhoExp hM hp0 hpM hσ (diagGeomMean_pos hdiag),
    ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hmul

/-- Equality characterization in Theorem 5: under either diagonal bound
`r_{kk} \le \sqrt{2}\sigma\mu_1` or `r_{kk} \ge \sqrt{2}\sigma\mu_2`, equality
`P^{RB}(R) = (\rho(\bar\omega))^n` holds if and only if `r_{kk} = \omega` for all `k`. -/
theorem successProbRB_eq_geomMean_pow_iff {n M : ℕ} {p σ : ℝ} (hn : 0 < n) (hM : 1 ≤ M)
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ k : Fin n, 0 < R k k)
    (hbound : (∀ k : Fin n, R k k ≤ Real.sqrt 2 * σ * muOne M p) ∨
      (∀ k : Fin n, Real.sqrt 2 * σ * muTwo M p ≤ R k k)) :
    successProbRB M p (lambdaStar M p σ) σ R =
      (rhoRB M p (lambdaStar M p σ) σ (diagGeomMean R)) ^ n ↔
    ∀ k : Fin n, R k k = diagGeomMean R := by
  refine ⟨fun heq ↦ ?_, fun hconst ↦ ?_⟩
  · have hnR : (n : ℝ) ≠ 0 := by positivity
    have hden_pos : 0 < Real.sqrt 2 * σ := by positivity
    have hsum_w : ∑ _k ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hnR]
    have heq_sum : ∑ k : Fin n, (n : ℝ)⁻¹ *
        logRhoExp M p (Real.log (R k k / (Real.sqrt 2 * σ))) =
        logRhoExp M p (∑ k : Fin n, (n : ℝ)⁻¹ *
          Real.log (R k k / (Real.sqrt 2 * σ))) := by
      rw [← log_diagGeomMean_div hn hσ hdiag, ← Finset.mul_sum]
      rw [successProbRB_lambdaStar_eq_exp_sum hM hp0 hpM hσ hdiag,
        rhoRB_lambdaStar_eq_exp_logRhoExp hM hp0 hpM hσ (diagGeomMean_pos hdiag),
        ← Real.exp_nat_mul] at heq
      have hlog := Real.exp_injective heq
      have h1 : (n : ℝ)⁻¹ * ∑ k : Fin n, logRhoExp M p (Real.log (R k k / (Real.sqrt 2 * σ))) =
          (n : ℝ)⁻¹ *
            ((n : ℝ) * logRhoExp M p (Real.log (diagGeomMean R / (Real.sqrt 2 * σ)))) :=
        congrArg _ hlog
      rwa [← mul_assoc, inv_mul_cancel₀ hnR, one_mul] at h1
    have htau_const : ∀ k : Fin n,
        Real.log (R k k / (Real.sqrt 2 * σ)) =
          Real.log (diagGeomMean R / (Real.sqrt 2 * σ)) := by
      rcases hbound with hub | hlb
      · have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            Real.log (R k k / (Real.sqrt 2 * σ)) ∈ Set.Iic (Real.log (muOne M p)) := fun k _ ↦
          Real.log_le_log (div_pos (hdiag k) hden_pos)
            ((div_le_iff₀ hden_pos).mpr (by linarith [hub k]))
        have hiff := (strictConvexOn_logRhoExp_Iic_log_muOne hM hp0 hpM).map_sum_eq_iff
          (t := Finset.univ) (w := fun _ ↦ (n : ℝ)⁻¹)
          (p := fun k ↦ Real.log (R k k / (Real.sqrt 2 * σ)))
          (fun _ _ ↦ by positivity) hsum_w hmem
        simp only [smul_eq_mul] at hiff
        intro k
        have hk := hiff.mp heq_sum.symm k (Finset.mem_univ k)
        rwa [← log_diagGeomMean_div hn hσ hdiag] at hk
      · have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            Real.log (R k k / (Real.sqrt 2 * σ)) ∈ Set.Ici (Real.log (muTwo M p)) := fun k _ ↦
          Real.log_le_log (muTwo_pos M p)
            ((le_div_iff₀ hden_pos).mpr (by linarith [hlb k]))
        have hiff := (strictConcaveOn_logRhoExp_Ici_log_muTwo hM hp0 hpM).map_sum_eq_iff
          (t := Finset.univ) (w := fun _ ↦ (n : ℝ)⁻¹)
          (p := fun k ↦ Real.log (R k k / (Real.sqrt 2 * σ)))
          (fun _ _ ↦ by positivity) hsum_w hmem
        simp only [smul_eq_mul] at hiff
        intro k
        have hk := hiff.mp heq_sum.symm k (Finset.mem_univ k)
        rwa [← log_diagGeomMean_div hn hσ hdiag] at hk
    intro k
    have hdiv := Real.log_injOn_pos (div_pos (hdiag k) hden_pos)
      (div_pos (diagGeomMean_pos hdiag) hden_pos) (htau_const k)
    exact div_left_inj₀ hden_pos.ne' |>.mp hdiv
  · rw [successProbRB_def]
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_2401_15815
