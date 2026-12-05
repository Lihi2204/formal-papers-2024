module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.GoodNoise

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Freedman Concentration on Stopping-Time Intervals (`arxiv-2404.14758`)

Formalizes Theorem 4 (`\ref{freedman_concentration}`) and Remark 5 (`\eqref{Freedman_conclusion_1}`,
`\eqref{Freedman_conclusion_2}`, `\eqref{Freedman_conclusion_3}`) of `arXiv:2404.14758`:

1. `pathwise_freedman_segment_mul`: pathwise contraction envelope across `[L_i, T_i]` from good
   gradient noise and `< 26/27` clamped log-error crossings.
2. `theorem4_freedman_concentration_cond_mul`: conditional Freedman concentration on `[L_i, T_i]`
   given any `A ∈ ℱ k` of positive measure on which `k ≤ L_i`, bundling `goodNoiseFrom k`.
3. `theorem4_freedman_concentration_mul` and `theorem4_freedman_concentration`
   (Theorem 4, `\ref{freedman_concentration}`): unconditional multiplicative and logarithmic forms
   with failure probability at most `δ * (b / n)`.
4. `remark5a_freedman_conclusion_1`, `remark5b_freedman_conclusion_2`, and
   `remark5c_freedman_conclusion_3`: standalone corollaries for Remark 5(a)–(c).
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal RealInnerProductSpace
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2404_14758

section FreedmanConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

private lemma exp_four_gt_54 : (54 : ℝ) < Real.exp 4 := by
  have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h2_gt : (7.38 : ℝ) < Real.exp 2 := by
    rw [h2]; nlinarith
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
  rw [h4]; nlinarith

private lemma freedman_tail_le_third_delta_b_div_n {n b : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hb : 0 < b) {delta : ℝ} (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta))) :
    let L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    Real.exp (-(26 / 27 : ℝ) ^ 2 / (2 * (11 / (40 * L) + (3 / (25 * L)) * (26 / 27) / 3))) ≤
      (1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ))) := by
  intro L
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hL_pos : 0 < L := by linarith
  have hexp_L : Real.exp (-L) = delta * ((b : ℝ) / (n : ℝ)) := by
    have hratio : 0 < (n : ℝ) / ((b : ℝ) * delta) := div_pos hn_pos (mul_pos hb_pos hδ0)
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log hratio, inv_div]
    ring
  have hthird : Real.exp (-L / 3) ≤ 1 / 3 := by
    have h27 : (27 : ℝ) < Real.exp L := by
      have he4 : (54 : ℝ) < Real.exp 4 := exp_four_gt_54
      have heL : Real.exp 4 ≤ Real.exp L := Real.exp_le_exp.mpr hlog
      linarith
    have hpow : Real.exp (L / 3) ^ 3 = Real.exp L := by
      rw [pow_three, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h3_le : (3 : ℝ) ≤ Real.exp (L / 3) := by
      by_contra hlt
      have h1 : Real.exp (L / 3) < 3 := lt_of_not_ge hlt
      have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
      rw [hpow] at h2
      linarith
    rw [show -L / 3 = -(L / 3) by ring, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h3_le |>.trans_eq (by norm_num)
  have hexp_eq : -(26 / 27 : ℝ) ^ 2 /
      (2 * (11 / (40 * L) + (3 / (25 * L)) * (26 / 27) / 3)) = -(67600 / 45711 : ℝ) * L := by
    have hL0 : L ≠ 0 := hL_pos.ne'
    field_simp
    ring
  have hexp_le : -(67600 / 45711 : ℝ) * L ≤ -(4 / 3 : ℝ) * L := by
    nlinarith [hL_pos]
  calc
    Real.exp (-(26 / 27 : ℝ) ^ 2 / (2 * (11 / (40 * L) + (3 / (25 * L)) * (26 / 27) / 3)))
        = Real.exp (-(67600 / 45711 : ℝ) * L) := by rw [hexp_eq]
    _ ≤ Real.exp (-(4 / 3 : ℝ) * L) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (-L) * Real.exp (-L / 3) := by
          rw [← Real.exp_add]
          congr 1; ring
    _ ≤ (delta * ((b : ℝ) / (n : ℝ))) * (1 / 3 : ℝ) := by
          rw [hexp_L]
          exact mul_le_mul_of_nonneg_left hthird (by positivity)
    _ = (1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ))) := mul_comm _ _

private lemma tMax_stepDrift_le {n b tMax : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) (hb : 0 < b)
    (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ)) {delta : ℝ} (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta))) :
    (tMax : ℝ) * stepDrift n b delta ≤ 1 / 27 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hexp_L :
      delta * ((b : ℝ) / (n : ℝ)) = Real.exp (-Real.log ((n : ℝ) / ((b : ℝ) * delta))) := by
    have hratio : 0 < (n : ℝ) / ((b : ℝ) * delta) := div_pos hn_pos (mul_pos hb_pos hδ0)
    rw [Real.exp_neg, Real.exp_log hratio, inv_div]
    ring
  have h54 : delta * ((b : ℝ) / (n : ℝ)) ≤ 1 / 54 := by
    rw [hexp_L, Real.exp_neg]
    have he4 : (54 : ℝ) < Real.exp 4 := exp_four_gt_54
    have heL : 54 ≤ Real.exp (Real.log ((n : ℝ) / ((b : ℝ) * delta))) :=
      he4.le.trans (Real.exp_le_exp.mpr hlog)
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr heL |>.trans_eq (by norm_num)
  calc
    (tMax : ℝ) * stepDrift n b delta
        = 2 * ((tMax : ℝ) * (b : ℝ) / (n : ℝ)) * (delta * ((b : ℝ) / (n : ℝ))) := by
            rw [stepDrift_def]; field_simp
    _ ≤ 2 * 1 * (1 / 54 : ℝ) := by
          have htb : (tMax : ℝ) * (b : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr htMax
          exact mul_le_mul (mul_le_mul_of_nonneg_left htb (by norm_num)) h54
            (by positivity) (by norm_num)
    _ = 1 / 27 := by norm_num

private lemma norm_sq_bounds_of_between_resume_stopping (P : FiniteSumProblem ι n)
    (xStar : EuclideanSpace ℝ ι) (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    {i k : ℕ} {ω : EpochSample n b tMax}
    (hLk_le : resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ k)
    (hk_lt : k < stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) :
    P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 ≤
        Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 ∧
      (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 := by
  have hktMax : k < tMax :=
    lt_of_lt_of_le hk_lt (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω i)
  rcases eq_or_lt_of_le hLk_le with hEq | hLt
  · rw [← hEq]
    cases i with
    | zero =>
      rw [resumeTime_zero, innerIterate_zero]
      have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hsq : 0 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 := sq_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
    | succ j =>
      have hres_lt : resumeTime P xStar Hhat eta xtilde alpha gamma ω (j + 1) < tMax :=
        hEq.symm ▸ hktMax
      have hrp := resumePred_of_resumeTime_succ_lt P xStar Hhat eta xtilde alpha gamma ω j hres_lt
      exact ⟨hrp.2, hrp.1⟩
  · have hns := not_stopPred_between P xStar Hhat eta xtilde alpha gamma ω i k hLt hk_lt
    rw [stopPred_iff] at hns
    push Not at hns
    exact ⟨hns.1, hns.2⟩

private lemma innerIterate_eq_xStar_of_xtilde_eq (P : FiniteSumProblem ι n)
    {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) {b tMax : ℕ} (ω : EpochSample n b tMax) (k : ℕ) :
    innerIterate P Hhat eta xStar ω k = xStar := by
  induction k with
  | zero => exact innerIterate_zero P Hhat eta xStar ω
  | succ k ih =>
    by_cases hk : k < tMax
    · rw [innerIterate_succ_of_lt _ _ _ _ _ hk, ih, svrnStep_def, svrgGrad_self,
        P.obj_hasLipschitzGrad.grad_eq_zero_of_isMin hxStar]
      simp
    · rw [innerIterate_succ_of_le _ _ _ _ _ (not_lt.mp hk), ih]

private lemma rho_le_1_div_128 {alpha eta rho : ℝ} (hα : 1 ≤ alpha)
    (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha)) :
    rho ≤ 1 / 128 := by
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  rw [hρ_eq, div_le_iff₀ (by positivity)]
  have hdiv : 1 / (4 * Real.sqrt alpha) ≤ (1 / 128 : ℝ) * (32 * Real.sqrt alpha) := by
    have hmul : 1 ≤ Real.sqrt alpha * Real.sqrt alpha := by nlinarith
    rw [show (1 / 128 : ℝ) * (32 * Real.sqrt alpha) = Real.sqrt alpha / 4 by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [heta1]

private lemma one_sub_rho_pos {alpha eta rho : ℝ} (hα : 1 ≤ alpha)
    (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha)) :
    0 < 1 - rho := by
  have h := rho_le_1_div_128 hα heta1 hρ_eq
  linarith

/-- Bounds `0 ≤ 1 - ρ ≤ 1` for `ρ = η / (32 √α)` when `α ≥ 1` and `0 ≤ η ≤ 1 / (4 √α)`. -/
theorem one_sub_rho_bounds {alpha eta rho : ℝ} (hα : 1 ≤ alpha)
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha)) :
    0 ≤ 1 - rho ∧ 1 - rho ≤ 1 := by
  have hρ0 : 0 ≤ rho := by
    have hsα : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr (by linarith)
    rw [hρ_eq]; positivity
  have hρ1 := rho_le_1_div_128 hα heta1 hρ_eq
  exact ⟨by linarith, by linarith⟩

/-- Pathwise contraction on `[L_i, T_i]` given good noise from `L_i` and `logErrorProcess < 26/27`.
-/
theorem pathwise_freedman_segment_mul (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta rho : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    {i : ℕ} {ω : EpochSample n b tMax}
    (hnoise : ∀ k ∈ Finset.Ico (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) tMax,
      goodNoiseAt P xStar Hhat eta xtilde delta k ω)
    (hlog_proc : ∀ m : ℕ,
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta
        (96 * eta * Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * Real.sqrt alpha *
          noiseParamM P b * Real.log ((n : ℝ) / ((b : ℝ) * delta))) i m ω < 26 / 27) :
    ∀ m : ℕ, resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m →
      m ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i →
      P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) ^ 2 ≤
        Real.exp 2 * (1 - rho) ^ (2 * (m - resumeTime P xStar Hhat eta xtilde alpha gamma ω i)) *
          P.localNorm xStar
            (innerIterate P Hhat eta xtilde ω
              (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 := by
  set Li := resumeTime P xStar Hhat eta xtilde alpha gamma ω i
  set Ti := stoppingTime P xStar Hhat eta xtilde alpha gamma ω i
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  set ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
  set s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
  have hL_pos : 0 < L := by linarith
  have hL_sq_lt : (96 : ℝ) ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * L ^ 4 := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have h1 : (96 : ℝ) ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * L ^ 2 := by nlinarith
    have h2 : (800 : ℝ) ^ 2 * L ^ 2 ≤ (800 : ℝ) ^ 2 * L ^ 4 := by nlinarith
    linarith
  have hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa / gamma < (n : ℝ) := by
    have hnum_lt : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa <
        (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa := by
      have hpos : 0 < beta ^ 2 * P.kappa := mul_pos (sq_pos_of_pos hbeta) P.kappa_pos
      calc
        (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa
            = ((96 : ℝ) ^ 2 * L ^ 2) * (beta ^ 2 * P.kappa) := by ring
        _ < ((800 : ℝ) ^ 2 * L ^ 4) * (beta ^ 2 * P.kappa) :=
            mul_lt_mul_of_pos_right hL_sq_lt hpos
        _ = (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa := by ring
    exact (div_lt_div_of_pos_right hnum_lt hγ).trans_le hn_freedman
  have hb_cond : (b : ℝ) < gamma * (n : ℝ) / ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2) := by
    have hb_pos : 0 < (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 := by positivity
    have hbig : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 := by
      calc
        (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 = ((96 : ℝ) ^ 2 * L ^ 2) * beta ^ 2 := by ring
        _ < ((800 : ℝ) ^ 2 * L ^ 4) * beta ^ 2 :=
            mul_lt_mul_of_pos_right hL_sq_lt (sq_pos_of_pos hbeta)
        _ = (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 := by ring
    exact hb_freedman.trans_lt (div_lt_div_of_pos_left (mul_pos hγ P.n_pos) hb_pos hbig)
  have hM_nn : 0 ≤ noiseParamM P b := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    rw [noiseParamM_def]; split_ifs <;> positivity
  have hs_nn : 0 ≤ s := by dsimp [s, ω_bv]; positivity
  intro m hm_lo hm_hi
  by_cases hx_eq : xtilde = xStar
  · subst hx_eq
    rw [innerIterate_eq_xStar_of_xtilde_eq P hxStar Hhat eta ω m,
      innerIterate_eq_xStar_of_xtilde_eq P hxStar Hhat eta ω Li, sub_self,
      FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, le_refl]
  · have hgood : ∀ k < tMax, Li ≤ k → k < Ti →
        let xk := innerIterate P Hhat eta xtilde ω k
        let Ek := stepCondMean P xStar Hhat eta xtilde b xk
        let xnext := innerIterate P Hhat eta xtilde ω (k + 1)
        (1 + s)⁻¹ * Ek ≤ P.localNorm xStar (xnext - xStar) ∧
          P.localNorm xStar (xnext - xStar) ≤ (1 + s) * Ek := by
      intro k hk hLik hkTi
      obtain ⟨hxt_hi, hxt_lo⟩ := norm_sq_bounds_of_between_resume_stopping P xStar Hhat eta xtilde
        alpha gamma hn_kap hLik hkTi
      have hna := (goodNoiseAt_iff P xStar Hhat eta xtilde delta k ω).mp
        (hnoise k (Finset.mem_Ico.mpr ⟨hLik, hk⟩)) hk hxt_hi
      have h8 := (lemma8_high_prob_pointwise P hxStar hb hH heps0 heps heta0 heta1.le hη_eq
        hbeta hγ hlog hn_cond hb_cond hxtilde hxt_hi hxt_lo).2 (ω ⟨k, hk⟩) hna
      rwa [← innerIterate_succ_of_lt P Hhat eta xtilde ω hk] at h8
    have htel := logErrorProcess_telescoping P hxStar hb hH heps0 heps heta0 heta1 heta2 hη_eq
      hγ hbg_ratio hs_nn hn_kap hρ_eq hxtilde hx_eq hm_lo hm_hi hgood (delta := delta)
    have hTi_le : Ti ≤ tMax := stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω i
    have hm_sub_le : ((m - Li : ℕ) : ℝ) ≤ (tMax : ℝ) :=
      Nat.cast_le.mpr ((Nat.sub_le m Li).trans (hm_hi.trans hTi_le))
    have hdrift_le : ((m - Li : ℕ) : ℝ) * stepDrift n b delta ≤ 1 / 27 := by
      have h1 := mul_le_mul_of_nonneg_right hm_sub_le (stepDrift_nonneg n b hδ0.le)
      exact h1.trans (tMax_stepDrift_le P.n_pos hb htMax hδ0 hlog)
    have hlog_le : Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) /
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar)) +
        ((m - Li : ℕ) : ℝ) * Real.log (1 / (1 - rho)) ≤ 1 := by
      linarith [htel, hlog_proc m, hdrift_le]
    have h1ρ_pos : 0 < 1 - rho := one_sub_rho_pos hH.1 heta1.le hρ_eq
    rcases eq_or_lt_of_le hm_lo with rfl | hLi_lt_m
    · simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
      have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      exact le_mul_of_one_le_left (sq_nonneg _) he2
    · have hLi_lt_Ti : Li < Ti := lt_of_lt_of_le hLi_lt_m hm_hi
      have hΔtilde_pos : 0 < P.localNorm xStar (xtilde - xStar) := by
        by_contra h
        have h0 : P.localNorm xStar (xtilde - xStar) = 0 :=
          le_antisymm (not_lt.mp h) (Optimization.hessianLocalNorm_nonneg _ _ _)
        exact hx_eq (sub_eq_zero.mp ((Optimization.hessianLocalNorm_eq_zero_iff
          (P.posDef_hess xStar) _).mp h0))
      have hLi_bounds := norm_sq_bounds_of_between_resume_stopping P xStar Hhat eta xtilde
        alpha gamma hn_kap le_rfl hLi_lt_Ti
      have hκ_pos : 0 < P.kappa := P.kappa_pos
      have hα_pos : 0 < alpha := by linarith [hH.1]
      have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
      have hcoeff_pos : 0 < P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
      have hLi_sq_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar) ^ 2 :=
        lt_of_lt_of_le (mul_pos hcoeff_pos (sq_pos_of_pos hΔtilde_pos)) hLi_bounds.2
      have hLi_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar) :=
        lt_of_le_of_ne (Optimization.hessianLocalNorm_nonneg _ _ _)
          (Ne.symm (sq_pos_iff.mp hLi_sq_pos))
      set nm := P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar)
      set nL := P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar)
      by_cases hnm0 : nm = 0
      · rw [hnm0, sq, zero_mul]
        positivity
      · have hnm_pos : 0 < nm :=
          lt_of_le_of_ne (Optimization.hessianLocalNorm_nonneg _ _ _) (Ne.symm hnm0)
        have hexp_mon := Real.exp_le_exp.mpr hlog_le
        have hpow_pos : 0 < (1 - rho) ^ (m - Li) := pow_pos h1ρ_pos _
        have hpow_eq : Real.exp (((m - Li : ℕ) : ℝ) * Real.log (1 / (1 - rho))) =
            ((1 - rho) ^ (m - Li))⁻¹ := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr h1ρ_pos),
            Real.rpow_natCast, one_div, inv_pow]
        rw [Real.exp_add, Real.exp_log (div_pos hnm_pos hLi_pos), hpow_eq] at hexp_mon
        have hlin : nm ≤ Real.exp 1 * (1 - rho) ^ (m - Li) * nL := by
          have h1 := mul_le_mul_of_nonneg_right hexp_mon (mul_pos hpow_pos hLi_pos).le
          refine le_trans (le_of_eq ?_) h1 |>.trans_eq ?_
          · field_simp [hLi_pos.ne', hpow_pos.ne']
          · ring
        have hsq := pow_le_pow_left₀ (Optimization.hessianLocalNorm_nonneg _ _ _) hlin 2
        refine hsq.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, Nat.cast_ofNat, mul_one,
          mul_comm (m - Li) 2]

/-- Conditional Freedman concentration on `[L_i, T_i]` given any `A ∈ ℱ k` with positive measure
on which `k ≤ L_i`, bundling `goodNoiseFrom k` and the `[L_i, T_i]` contraction envelope. -/
theorem theorem4_freedman_concentration_cond_mul (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta rho : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (i k : ℕ) {A : Set (EpochSample n b tMax)}
    (hA : MeasurableSet[epochFiltration n b tMax k] A)
    (hA_ne : epochMeasure n b tMax A ≠ 0)
    (hAk : ∀ ω ∈ A, k ≤ resumeTime P xStar Hhat eta xtilde alpha gamma ω i) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      ((epochMeasure n b tMax)[|A]).real
        {ω : EpochSample n b tMax |
          (∀ j ∈ Finset.Ico k tMax, goodNoiseAt P xStar Hhat eta xtilde delta j ω) ∧
            ∀ m : ℕ, resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m →
              m ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i →
              P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) ^ 2 ≤
                Real.exp 2 *
                  (1 - rho) ^ (2 * (m - resumeTime P xStar Hhat eta xtilde alpha gamma ω i)) *
                  P.localNorm xStar
                    (innerIterate P Hhat eta xtilde ω
                      (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2} := by
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  set ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
  set s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
  set μ := epochMeasure n b tMax
  set ℱ := epochFiltration n b tMax
  set M := logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i
  have hsetup := submartingale_setup_pqv P hxStar hb hbn htMax hH heps0 heps heta0 heta1.le
    hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde i
  have hSM : Supermartingale M ℱ μ := hsetup.1
  have hL2 : ∀ m, MemLp (M m) 2 μ := fun m ↦ by
    have hsm := ((hSM.stronglyMeasurable m).mono (ℱ.le m)).aestronglyMeasurable (μ := μ)
    exact MemLp.of_bound hsm (∑ ω' : EpochSample n b tMax, |M m ω'|)
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (M m x)) (Finset.mem_univ ω))
  have hL_pos : 0 < L := by linarith
  have hM_nn : 0 ≤ noiseParamM P b := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    rw [noiseParamM_def]; split_ifs <;> positivity
  have hs_nn : 0 ≤ s := by dsimp [s, ω_bv]; positivity
  have hs_le : s ≤ 3 / (25 * L) := (hsetup.2.2.2 0 (fun _ _ ↦ 0)).1
  have hbf_pos : 0 < 3 / (25 * L) := by positivity
  have hinc_ub : ∀ j (ω : EpochSample n b tMax), M (j + 1) ω - M j ω ≤ 3 / (25 * L) :=
    fun j ω ↦ by
      have h1 := hsetup.2.1 j ω
      have h2 : Real.log (1 + s) ≤ s := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s)
        linarith
      exact h1.trans (h2.trans hs_le)
  have hM_zero : ∀ m ≤ k, ∀ ω ∈ A, M m ω = 0 := fun m hm ω hω ↦
    logErrorProcess_eq_zero_of_le_resumeTime P xStar Hhat eta xtilde alpha gamma delta s i m ω
      (hm.trans (hAk ω hω))
  have hPQV_le : ∀ m (ω : EpochSample n b tMax),
      predictableQuadVariation M ℱ μ m ω ≤ 11 / (40 * L) :=
    fun m ω ↦ (hsetup.2.2.2 m ω).2
  have hfreed := cond_measureReal_freedman_le hSM hL2 hbf_pos.le hinc_ub hA hA_ne hM_zero
    (by norm_num : (0 : ℝ) ≤ 26 / 27) (by positivity : 0 < 11 / (40 * L)) hPQV_le
  have hfreed_tail := hfreed.trans (freedman_tail_le_third_delta_b_div_n P.n_pos hb hδ0 hlog)
  have hnoise_tail := measureReal_goodNoiseFrom_compl_cond_le P hb htMax hH heps0 heps heta0
    heta1.le hxtilde hδ0 hδ1 hlog hA hA_ne
  set G : Set (EpochSample n b tMax) :=
    {ω : EpochSample n b tMax |
      (∀ j ∈ Finset.Ico k tMax, goodNoiseAt P xStar Hhat eta xtilde delta j ω) ∧
        ∀ m : ℕ, resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m →
          m ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i →
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) ^ 2 ≤
            Real.exp 2 *
              (1 - rho) ^ (2 * (m - resumeTime P xStar Hhat eta xtilde alpha gamma ω i)) *
              P.localNorm xStar
                (innerIterate P Hhat eta xtilde ω
                  (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2}
  have hsub : A ∩ Gᶜ ⊆
      (goodNoiseFrom P xStar Hhat eta xtilde delta (b := b) (tMax := tMax) k)ᶜ ∪
        {ω : EpochSample n b tMax | ∃ m : ℕ, (26 / 27 : ℝ) ≤ M m ω} := by
    rintro ω ⟨hωA, hωG⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, mem_goodNoiseFrom_iff, Set.mem_ofPred_eq,
      not_or, not_exists, not_not, not_le] at hnot
    have hnoise_k := hnot.1
    have hlog_m := hnot.2
    have hnoise_Li :
        ∀ j ∈ Finset.Ico (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) tMax,
          goodNoiseAt P xStar Hhat eta xtilde delta j ω := fun j hj ↦
      hnoise_k j (Finset.mem_Ico.mpr ⟨(hAk ω hωA).trans (Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2⟩)
    exact hωG ⟨hnoise_k, fun m hm1 hm2 ↦
      pathwise_freedman_segment_mul P hxStar hb htMax hH heps0 heps heta0 heta1 heta2 hη_eq
        hbeta hγ hδ0 hlog hn_kap hn_freedman hb_freedman hbg_ratio hρ_eq hxtilde hnoise_Li hlog_m
        m hm1 hm2⟩
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hA_ne
  have hcond_inter : (μ[|A]).real Gᶜ = (μ[|A]).real (A ∩ Gᶜ) := by
    simp_rw [Measure.real_def, ProbabilityTheory.cond_apply (ℱ.le k A hA)]
    rw [← Set.inter_assoc, Set.inter_self]
  have hfail : (μ[|A]).real Gᶜ ≤ delta * ((b : ℝ) / (n : ℝ)) := by
    have h1 := measureReal_mono (μ := μ[|A]) hsub
    have h2 : (μ[|A]).real
        ((goodNoiseFrom P xStar Hhat eta xtilde delta (b := b) (tMax := tMax) k)ᶜ ∪
          {ω : EpochSample n b tMax | ∃ m : ℕ, (26 / 27 : ℝ) ≤ M m ω}) ≤
        (μ[|A]).real (goodNoiseFrom P xStar Hhat eta xtilde delta (b := b) (tMax := tMax) k)ᶜ +
          (μ[|A]).real {ω : EpochSample n b tMax | ∃ m : ℕ, (26 / 27 : ℝ) ≤ M m ω} :=
      measureReal_union_le _ _
    have hsum : (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) +
        (1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ))) ≤ delta * ((b : ℝ) / (n : ℝ)) := by
      have hnn : 0 ≤ delta * ((b : ℝ) / (n : ℝ)) := by positivity
      linarith
    rw [hcond_inter]
    exact h1.trans (h2.trans (add_le_add hnoise_tail hfreed_tail |>.trans hsum))
  have hmeas_G : MeasurableSet G := (Set.toFinite G).measurableSet
  have hc := measureReal_compl (μ := μ[|A]) hmeas_G
  rw [probReal_univ] at hc
  linarith

/-- Freedman concentration on `[L_i, T_i]` (multiplicative form): across any active segment
`[L_i, T_i]`, `‖Δ_m‖_H² ≤ e² (1 - ρ)^{2(m - L_i)} ‖Δ_{L_i}‖_H²` holds simultaneously with
probability at least `1 - δ (b / n)`. -/
theorem theorem4_freedman_concentration_mul (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta rho : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (i : ℕ) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          ∀ m : ℕ, resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m →
            m ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i →
            P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) ^ 2 ≤
              Real.exp 2 *
                (1 - rho) ^ (2 * (m - resumeTime P xStar Hhat eta xtilde alpha gamma ω i)) *
                P.localNorm xStar
                  (innerIterate P Hhat eta xtilde ω
                    (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2} := by
  have hcond := theorem4_freedman_concentration_cond_mul P hxStar hb hbn htMax hH heps0 heps
    heta0 heta1 heta2 hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman
    hbg_ratio hρ_eq hxtilde i 0 (@MeasurableSet.univ _ (epochFiltration n b tMax 0)) (by simp)
    (fun ω _ ↦ Nat.zero_le _)
  rw [cond_univ] at hcond
  exact hcond.trans (measureReal_mono fun _ hω ↦ hω.2)

/-- Freedman concentration on `[L_i, T_i]` (logarithmic form): when `xtilde ≠ xStar`,
`Real.log (‖Δ_m‖_H / ‖Δ_{L_i}‖_H) ≤ 1 + (m - L_i) * Real.log (1 - ρ)` holds across
`L_i ≤ m ≤ T_i` with probability at least `1 - δ (b / n)`. -/
theorem theorem4_freedman_concentration (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    (hx_ne : xtilde ≠ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta rho : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hρ_eq : rho = eta / (32 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (i : ℕ) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          ∀ m : ℕ, resumeTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m →
            m ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω i →
            Real.log
                (P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) /
                  P.localNorm xStar
                    (innerIterate P Hhat eta xtilde ω
                      (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar)) ≤
              1 + ((m - resumeTime P xStar Hhat eta xtilde alpha gamma ω i : ℕ) : ℝ) *
                Real.log (1 - rho)} := by
  have hcond := theorem4_freedman_concentration_cond_mul P hxStar hb hbn htMax hH heps0 heps
    heta0 heta1 heta2 hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman
    hbg_ratio hρ_eq hxtilde i 0 (@MeasurableSet.univ _ (epochFiltration n b tMax 0)) (by simp)
    (fun _ _ ↦ Nat.zero_le _)
  rw [cond_univ] at hcond
  have h1ρ_pos : 0 < 1 - rho := one_sub_rho_pos hH.1 heta1.le hρ_eq
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  have hL_pos : 0 < L := by linarith
  have hL_sq_lt : (96 : ℝ) ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * L ^ 4 := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have h1 : (96 : ℝ) ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * L ^ 2 := by nlinarith
    have h2 : (800 : ℝ) ^ 2 * L ^ 2 ≤ (800 : ℝ) ^ 2 * L ^ 4 := by nlinarith
    linarith
  have hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa / gamma < (n : ℝ) := by
    have hnum_lt : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa <
        (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa := by
      have hpos : 0 < beta ^ 2 * P.kappa := mul_pos (sq_pos_of_pos hbeta) P.kappa_pos
      calc
        (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa
            = ((96 : ℝ) ^ 2 * L ^ 2) * (beta ^ 2 * P.kappa) := by ring
        _ < ((800 : ℝ) ^ 2 * L ^ 4) * (beta ^ 2 * P.kappa) :=
            mul_lt_mul_of_pos_right hL_sq_lt hpos
        _ = (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa := by ring
    exact (div_lt_div_of_pos_right hnum_lt hγ).trans_le hn_freedman
  have hb_cond : (b : ℝ) < gamma * (n : ℝ) / ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2) := by
    have hb_pos : 0 < (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 := by positivity
    have hbig : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 := by
      calc
        (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 = ((96 : ℝ) ^ 2 * L ^ 2) * beta ^ 2 := by ring
        _ < ((800 : ℝ) ^ 2 * L ^ 4) * beta ^ 2 :=
            mul_lt_mul_of_pos_right hL_sq_lt (sq_pos_of_pos hbeta)
        _ = (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 := by ring
    exact hb_freedman.trans_lt (div_lt_div_of_pos_left (mul_pos hγ P.n_pos) hb_pos hbig)
  have hΔtilde_pos : 0 < P.localNorm xStar (xtilde - xStar) := by
    by_contra h
    have h0 : P.localNorm xStar (xtilde - xStar) = 0 :=
      le_antisymm (not_lt.mp h) (Optimization.hessianLocalNorm_nonneg _ _ _)
    exact hx_ne (sub_eq_zero.mp ((Optimization.hessianLocalNorm_eq_zero_iff
      (P.posDef_hess xStar) _).mp h0))
  refine hcond.trans (measureReal_mono fun ω ⟨hnoise, hω⟩ m hm1 hm2 ↦ ?_)
  set Li := resumeTime P xStar Hhat eta xtilde alpha gamma ω i
  set Ti := stoppingTime P xStar Hhat eta xtilde alpha gamma ω i
  set nm := P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar)
  set nL := P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li - xStar)
  rcases eq_or_lt_of_le hm1 with rfl | hLi_lt_m
  · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    by_cases hn0 : nL = 0
    · simp [nm, nL, hn0]
    · simp [nm, nL, div_self hn0]
  · have hLi_lt_Ti : Li < Ti := lt_of_lt_of_le hLi_lt_m hm2
    have hκ_pos : 0 < P.kappa := P.kappa_pos
    have hα : 1 ≤ alpha := hH.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
    have hcoeff_pos : 0 < P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
    have hLi_bounds := norm_sq_bounds_of_between_resume_stopping P xStar Hhat eta xtilde
      alpha gamma hn_kap le_rfl hLi_lt_Ti
    have hnL_sq_pos : 0 < nL ^ 2 :=
      lt_of_lt_of_le (mul_pos hcoeff_pos (sq_pos_of_pos hΔtilde_pos)) hLi_bounds.2
    have hnL_pos : 0 < nL :=
      lt_of_le_of_ne (Optimization.hessianLocalNorm_nonneg _ _ _)
        (Ne.symm (sq_pos_iff.mp hnL_sq_pos))
    set k := m - 1
    have hLik : Li ≤ k := Nat.le_pred_of_lt hLi_lt_m
    have hkTi : k < Ti := by omega
    have hk_tMax : k < tMax := lt_of_lt_of_le hkTi (stoppingTime_le _ _ _ _ _ _ _ _ _)
    have hk_eq : k + 1 = m := by omega
    have hk_bounds := norm_sq_bounds_of_between_resume_stopping P xStar Hhat eta xtilde
      alpha gamma hn_kap hLik hkTi
    have hk_sq_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 :=
      lt_of_lt_of_le (mul_pos hcoeff_pos (sq_pos_of_pos hΔtilde_pos)) hk_bounds.2
    have hk_pos : 0 < P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) :=
      lt_of_le_of_ne (Optimization.hessianLocalNorm_nonneg _ _ _)
        (Ne.symm (sq_pos_iff.mp hk_sq_pos))
    have hbv := (lemma6_bounded_variation P hxStar hb hH heps0 heps heta0 heta1.le hγ hxtilde
      hk_bounds.1 hk_bounds.2).1
    have hEk_pos : 0 < stepCondMean P xStar Hhat eta xtilde b
        (innerIterate P Hhat eta xtilde ω k) := by
      rw [stepCondMean_def]
      exact lt_of_lt_of_le (mul_pos (by norm_num) hk_pos) hbv
    have hna := (goodNoiseAt_iff P xStar Hhat eta xtilde delta k ω).mp
      (hnoise k (Finset.mem_Ico.mpr ⟨Nat.zero_le k, hk_tMax⟩)) hk_tMax hk_bounds.1
    have h8 := lemma8_high_prob_pointwise P hxStar hb hH heps0 heps heta0 heta1.le hη_eq hbeta
      hγ hlog hn_cond hb_cond hxtilde hk_bounds.1 hk_bounds.2
    have hlow := (h8.2 (ω ⟨k, hk_tMax⟩) hna).1
    rw [← innerIterate_succ_of_lt P Hhat eta xtilde ω hk_tMax, hk_eq] at hlow
    have hEk_def : stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω k) =
        ∫ β0 : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β0
          (innerIterate P Hhat eta xtilde ω k) - xStar) ∂(uniformBatch n b) :=
      stepCondMean_def _ _ _ _ _ _ _
    have hnm_pos : 0 < nm := by
      rw [hEk_def] at hEk_pos
      exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith [h8.1.1])) hEk_pos) hlow
    have hsq := hω m hm1 hm2
    have hsq' : nm ^ 2 ≤ (Real.exp 1 * (1 - rho) ^ (m - Li) * nL) ^ 2 := by
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, Nat.cast_ofNat, mul_one,
        mul_comm (m - Li) 2]
    have hlin : nm ≤ Real.exp 1 * (1 - rho) ^ (m - Li) * nL :=
      (sq_le_sq₀ hnm_pos.le (mul_nonneg (mul_nonneg (Real.exp_pos 1).le
        (pow_nonneg h1ρ_pos.le _)) hnL_pos.le)).mp hsq'
    have hdiv_le : nm / nL ≤ Real.exp 1 * (1 - rho) ^ (m - Li) :=
      (div_le_iff₀ hnL_pos).mpr hlin
    have hlog_le := Real.log_le_log (div_pos hnm_pos hnL_pos) hdiv_le
    refine hlog_le.trans_eq ?_
    rw [Real.log_mul (Real.exp_pos 1).ne' (pow_ne_zero _ h1ρ_pos.ne'), Real.log_exp, Real.log_pow]

/-- Endpoint overshoot bound at `T_i`: with probability at least `1 - δ (b / n)`,
`‖Δ_{T_i}‖_H^2 ≤ e^2 ‖Δ_{L_i}‖_H^2`. -/
theorem remark5a_freedman_conclusion_1 (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (i : ℕ) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          P.localNorm xStar
              (innerIterate P Hhat eta xtilde ω
                (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 ≤
            Real.exp 2 *
              P.localNorm xStar
                (innerIterate P Hhat eta xtilde ω
                  (resumeTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2} := by
  set rho := eta / (32 * Real.sqrt alpha)
  have hmul := theorem4_freedman_concentration_mul P hxStar hb hbn htMax hH heps0 heps heta0
    heta1 heta2 hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman hbg_ratio
    (rho := rho) rfl hxtilde i
  have h1ρ := one_sub_rho_bounds hH.1 heta0 heta1.le rfl
  refine hmul.trans (measureReal_mono fun ω hω ↦ ?_)
  set Li := resumeTime P xStar Hhat eta xtilde alpha gamma ω i
  set Ti := stoppingTime P xStar Hhat eta xtilde alpha gamma ω i
  have hTi := hω Ti (resumeTime_le_stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) le_rfl
  have hpow_le1 : (1 - rho) ^ (2 * (Ti - Li)) ≤ 1 := pow_le_one₀ h1ρ.1 h1ρ.2
  have hfac : Real.exp 2 * (1 - rho) ^ (2 * (Ti - Li)) ≤ Real.exp 2 := by
    have := mul_le_mul_of_nonneg_left hpow_le1 (Real.exp_pos 2).le
    rwa [mul_one] at this
  exact hTi.trans (mul_le_mul_of_nonneg_right hfac (sq_nonneg _))

/-- First stopping-time overshoot bound (`i = 0`): with probability at least `1 - δ (b / n)`,
`‖Δ_{T_0}‖_H^2 ≤ e^2 ‖Δ̃‖_H^2`. -/
theorem remark5b_freedman_conclusion_2 (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta)) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          P.localNorm xStar
              (innerIterate P Hhat eta xtilde ω
                (stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0) - xStar) ^ 2 ≤
            Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2} := by
  have h5a := remark5a_freedman_conclusion_1 P hxStar hb hbn htMax hH heps0 heps heta0 heta1 heta2
    hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman hbg_ratio hxtilde 0
  refine h5a.trans (measureReal_mono fun ω hω ↦ ?_)
  simpa only [resumeTime_zero, innerIterate_zero] using hω

/-- High-probability lower-exit implication at `T_0`: with probability at least `1 - δ (b / n)`,
if `T_0 < tMax` then `‖Δ_{T_0}‖_H^2 < (κ α^2 γ / n) ‖Δ̃‖_H^2`. -/
theorem remark5c_freedman_conclusion_3 (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta)) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 < tMax →
            P.localNorm xStar
                (innerIterate P Hhat eta xtilde ω
                  (stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0) - xStar) ^ 2 <
              (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                P.localNorm xStar (xtilde - xStar) ^ 2} := by
  have h5b := remark5b_freedman_conclusion_2 P hxStar hb hbn htMax hH heps0 heps heta0 heta1 heta2
    hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman hbg_ratio hxtilde
  refine h5b.trans (measureReal_mono fun ω hω hT0_lt ↦ ?_)
  have hsp := stopPred_of_stoppingTime_lt P xStar Hhat eta xtilde alpha gamma ω 0 hT0_lt
  rw [stopPred_iff] at hsp
  exact hsp.resolve_left (not_lt.mpr hω)

end FreedmanConcentration

end Papers.arxiv_2404_14758
