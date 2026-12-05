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

public import Papers.arxiv_2404_14758.StoppingBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local High-Probability Convergence of `Mb-SVRN` (`arxiv-2404.14758`)

Formalizes Theorem 5 (`\ref{final_result}`) and Theorem 1 (`\ref{main_result}`) of
`arXiv:2404.14758`:

1. `log_seven_implies_five`: elementary implication from the Theorem 5 sample-size threshold
   $n > c_1 \kappa \alpha^2 \ln(2 c_1 \kappa \alpha^2 / \delta)^7$ to
   $n > c_1 \kappa \alpha^2 \ln(n / \delta)^5$ and $\ln(n / \delta) > 20$.
2. `theorem5_single_epoch_strong` and `theorem5_single_epoch`: single outer-epoch contraction
   `f(x_{n/b}) - f(x^*) ≤ (c_3 κ α^2 ln(n/δ)^3 / n) (f(xtilde) - f(x^*))` and neighborhood
   preservation `x_{n/b} ∈ localNeighborhood P xStar (eps0 * eta)` with probability at least
   `1 - (23 / 24) * δ` (hence `≥ 1 - 2 * δ`).
3. `theorem5_final_result_union` and `theorem5_final_result` (Theorem 5, `\ref{final_result}`;
   Theorem 1, `\ref{main_result}`): multi-epoch product-measure convergence over `s` outer epochs
   using `MeasureTheory.measurePreserving_piFinSuccAbove`, yielding both the `1 - 2 * s * δ` union
   bound and the `1 - 2 * δ` scaled-`δ` bound.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal RealInnerProductSpace
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2404_14758

section LocalConvergenceProofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

private lemma exp_four_gt_54_lc : (54 : ℝ) < Real.exp 4 := by
  have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h2_gt : (7.38 : ℝ) < Real.exp 2 := by
    rw [h2]; nlinarith
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
  rw [h4]; nlinarith

private lemma exp_four_lt_55_lc : Real.exp 4 < (55 : ℝ) := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h2_lt : Real.exp 2 < (7.39 : ℝ) := by
    rw [h2]; nlinarith [Real.exp_pos 1]
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
  rw [h4]; nlinarith [Real.exp_pos 2]

/-- Sample-size threshold implication: if `c_1 = 400 * 1280 * 32^2` and
`n > c_1 * κ * α^2 * (ln(2 * c_1 * κ * α^2 / δ))^7` (with `1 ≤ κ`, `1 ≤ α`, `0 < δ ≤ 1`), then
`20 < ln(n / δ)` and `c_1 * κ * α^2 * (ln(n / δ))^5 < n`. -/
lemma log_seven_implies_five {kappa alpha delta n_val : ℝ}
    (hκ : 1 ≤ kappa) (hα : 1 ≤ alpha) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hn : (400 * 1280 * 32 ^ 2 : ℝ) * kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * kappa * alpha ^ 2 / delta)) ^ 7 < n_val) :
    20 < Real.log (n_val / delta) ∧
      (400 * 1280 * 32 ^ 2 : ℝ) * kappa * alpha ^ 2 * (Real.log (n_val / delta)) ^ 5 < n_val := by
  set c1 : ℝ := 400 * 1280 * 32 ^ 2
  set A : ℝ := c1 * kappa * alpha ^ 2
  set M : ℝ := 2 * A / delta
  set y : ℝ := n_val / delta
  have hA_pos : 0 < A := by dsimp [A, c1]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hn' : A * (Real.log M) ^ 7 < n_val := by
    simpa only [M, A, c1, mul_assoc] using hn
  have hy_pos : 0 < y := by
    have hn_pos : 0 < n_val := by
      have hnonneg : 0 ≤ A * (Real.log M) ^ 7 := by
        have hM_ge1 : 1 ≤ M := by
          dsimp [M, A, c1]
          have h1 : 1 ≤ kappa * alpha ^ 2 := by nlinarith [sq_nonneg alpha]
          have h2 : (1 : ℝ) ≤ 2 * (400 * 1280 * 32 ^ 2 : ℝ) * (kappa * alpha ^ 2) := by linarith
          rw [le_div_iff₀ hδ0]
          linarith
        exact mul_nonneg hA_pos.le (pow_nonneg (Real.log_nonneg hM_ge1) 7)
      linarith [hn']
    dsimp [y]; positivity
  have he20_lt : Real.exp 20 < (55 : ℝ) ^ 5 := by
    have hpow : Real.exp 20 = Real.exp 4 ^ 5 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hpow]
    exact pow_lt_pow_left₀ exp_four_lt_55_lc (Real.exp_pos 4).le (by norm_num)
  have h55_lt_M : (55 : ℝ) ^ 5 < M := by
    dsimp [M, A, c1]
    have hka : 1 ≤ kappa * alpha ^ 2 := by nlinarith [sq_nonneg alpha]
    have hnum : (55 : ℝ) ^ 5 * delta < 2 * (400 * 1280 * 32 ^ 2 : ℝ) * (kappa * alpha ^ 2) := by
      have h1 : (55 : ℝ) ^ 5 * delta ≤ (55 : ℝ) ^ 5 * 1 := by
        exact mul_le_mul_of_nonneg_left hδ1 (by norm_num)
      have h2 : (55 : ℝ) ^ 5 * 1 < 2 * (400 * 1280 * 32 ^ 2 : ℝ) := by norm_num
      have h3 : 2 * (400 * 1280 * 32 ^ 2 : ℝ) ≤
          2 * (400 * 1280 * 32 ^ 2 : ℝ) * (kappa * alpha ^ 2) :=
        le_mul_of_one_le_right (by norm_num) hka
      linarith
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlogM : 20 < Real.log M := by
    rw [← Real.log_exp 20]
    exact Real.log_lt_log (Real.exp_pos 20) (he20_lt.trans h55_lt_M)
  have hy_gt_thm : (M / 2) * (Real.log M) ^ 7 < y := by
    have hdiv := div_lt_div_of_pos_right hn' hδ0
    refine hdiv.trans_eq' ?_
    dsimp [M, y]
    ring
  have hM_lt_y : M < y := by
    have hlog7 : (2 : ℝ) < (Real.log M) ^ 7 := by
      have h1 : (20 : ℝ) ^ 7 < (Real.log M) ^ 7 :=
        pow_lt_pow_left₀ hlogM (by norm_num) (by norm_num)
      linarith
    have hmul : M < (M / 2) * (Real.log M) ^ 7 := by
      have := mul_lt_mul_of_pos_left hlog7 (by positivity : 0 < M / 2)
      linarith
    exact hmul.trans hy_gt_thm
  have hlog_y : 20 < Real.log y := hlogM.trans (Real.log_lt_log hM_pos hM_lt_y)
  have hy_five : (M / 2) * (Real.log y) ^ 5 < y := by
    rcases le_or_gt y (M ^ 2) with hy_le | hy_gt
    · have hlog_le : Real.log y ≤ 2 * Real.log M := by
        have h1 : Real.log y ≤ Real.log (M ^ 2) := Real.log_le_log hy_pos hy_le
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hpow5 : (Real.log y) ^ 5 ≤ 32 * (Real.log M) ^ 5 := by
        have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log y) hlog_le 5
        linarith [show (2 * Real.log M) ^ 5 = 32 * (Real.log M) ^ 5 by ring]
      have h32 : (32 : ℝ) ≤ (Real.log M) ^ 2 := by nlinarith [hlogM]
      have hpow7 : (Real.log y) ^ 5 ≤ (Real.log M) ^ 7 := by
        calc
          (Real.log y) ^ 5 ≤ 32 * (Real.log M) ^ 5 := hpow5
          _ ≤ (Real.log M) ^ 2 * (Real.log M) ^ 5 :=
              mul_le_mul_of_nonneg_right h32 (pow_nonneg (by linarith) 5)
          _ = (Real.log M) ^ 7 := by ring
      have hmul := mul_le_mul_of_nonneg_left hpow7 (by positivity : 0 ≤ M / 2)
      exact hmul.trans_lt hy_gt_thm
    · have hM_le_sq : M ≤ Real.sqrt y := Real.le_sqrt_of_sq_le hy_gt.le
      have hlog_40 : 40 < Real.log y := by
        have h1 : Real.log (M ^ 2) < Real.log y := Real.log_lt_log (sq_pos_of_pos hM_pos) hy_gt
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        linarith
      set u := Real.log y
      set z := u / 10
      have hz_gt : 4 < z := by dsimp [z]; linarith
      have hexp_z : 9 * z < Real.exp z := by
        have hexp4 := exp_four_gt_54_lc
        have hexp_sub := Real.add_one_le_exp (z - 4)
        have hexp_eq : Real.exp z = Real.exp 4 * Real.exp (z - 4) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpos_z4 : 0 < z - 3 := by linarith
        have h1 : 54 * (z - 3) < Real.exp 4 * (z - 3) := mul_lt_mul_of_pos_right hexp4 hpos_z4
        have h2 : Real.exp 4 * (z - 3) ≤ Real.exp 4 * Real.exp (z - 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 4).le
        rw [← hexp_eq] at h2
        linarith [h1.trans_le h2]
      have hpow5_exp : (9 * z) ^ 5 < Real.sqrt y := by
        have h1 : (9 * z) ^ 5 < (Real.exp z) ^ 5 :=
          pow_lt_pow_left₀ hexp_z (by positivity) (by norm_num)
        have h2 : (Real.exp z) ^ 5 = Real.exp (u / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp [z]; ring
        have h3 : Real.exp (u / 2) = Real.sqrt y := by
          have hsq : Real.exp (u / 2) ^ 2 = y := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by push_cast; ring,
              Real.exp_log hy_pos]
          rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
        rwa [h2, h3] at h1
      have hu5_lt : u ^ 5 / 2 < Real.sqrt y := by
        have h50 : u ^ 5 / 2 ≤ (9 * z) ^ 5 := by
          have hz_nn : 0 ≤ z ^ 5 := pow_nonneg (by linarith) 5
          have heq1 : u ^ 5 / 2 = 50000 * z ^ 5 := by dsimp [z]; ring
          have heq2 : (9 * z) ^ 5 = 59049 * z ^ 5 := by ring
          linarith
        exact h50.trans_lt hpow5_exp
      have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
      calc
        (M / 2) * u ^ 5 ≤ (Real.sqrt y / 2) * u ^ 5 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_le_sq zero_le_two)
              (pow_nonneg (by linarith) 5)
        _ = Real.sqrt y * (u ^ 5 / 2) := by ring
        _ < Real.sqrt y * Real.sqrt y := mul_lt_mul_of_pos_left hu5_lt hsq_pos
        _ = y := Real.mul_self_sqrt hy_pos.le
  refine ⟨hlog_y, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hy_five hδ0
  have hlhs : (400 * 1280 * 32 ^ 2 : ℝ) * kappa * alpha ^ 2 * (Real.log (n_val / delta)) ^ 5 =
      (M / 2) * (Real.log y) ^ 5 * delta := by
    dsimp [M, A, c1, y]
    field_simp [hδ0.ne']
  have hrhs : y * delta = n_val := by
    dsimp [y]
    field_simp [hδ0.ne']
  rw [hlhs, ← hrhs]
  exact hmul

/-- Pathwise contraction across one outer epoch on the intersection of `goodNoiseEpoch` and
`logErrorProcess < 26/27` for all `i < tMax`. -/
private lemma pathwise_epoch_contraction (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    (htMax_eq : tMax = n / b)
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hβ_lower : 32 * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa)) ≤ beta)
    (hγ : 0 < gamma) (hγ1 : 1 ≤ gamma) (hδ0 : 0 < delta)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap2 : 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    {ω : EpochSample n b tMax}
    (hgood_noise : ω ∈ goodNoiseEpoch P xStar Hhat eta xtilde delta (b := b) (tMax := tMax))
    (hgood_log : ∀ i ∈ Finset.range tMax, ∀ m : ℕ,
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta
        (96 * eta * Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * Real.sqrt alpha *
          noiseParamM P b * Real.log ((n : ℝ) / ((b : ℝ) * delta))) i m ω < 26 / 27) :
    P.localNorm xStar (innerIterate P Hhat eta xtilde ω tMax - xStar) ^ 2 ≤
      2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
        P.localNorm xStar (xtilde - xStar) ^ 2 := by
  set rho := eta / (32 * Real.sqrt alpha)
  have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
  have hα_nn : 0 ≤ alpha := by linarith [hH.1]
  have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
  have hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1 := by linarith
  have h1ρ := one_sub_rho_bounds hH.1 heta0 heta1.le rfl
  have hpow_end := one_sub_rho_pow_two_tMax_le_local P.n_pos hb hbn htMax_eq hH.1 P.kappa_pos
    heta0 heta1.le hη_eq hbeta hβ_lower hγ1 rfl
  have hnoise_all : ∀ k ∈ Finset.Ico 0 tMax, goodNoiseAt P xStar Hhat eta xtilde delta k ω :=
    (mem_goodNoiseEpoch_iff P xStar Hhat eta xtilde delta ω).mp hgood_noise
  have hind : ∀ i < tMax,
      P.localNorm xStar (innerIterate P Hhat eta xtilde ω
          (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 ≤
        2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          P.localNorm xStar (xtilde - xStar) ^ 2 ∧
      (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax →
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω
            (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
            P.localNorm xStar (xtilde - xStar) ^ 2) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hnoise0 : ∀ k ∈ Finset.Ico (resumeTime P xStar Hhat eta xtilde alpha gamma ω 0) tMax,
          goodNoiseAt P xStar Hhat eta xtilde delta k ω := fun k hk ↦
        hnoise_all k (Finset.mem_Ico.mpr ⟨Nat.zero_le k, (Finset.mem_Ico.mp hk).2⟩)
      have hseg := pathwise_freedman_segment_mul P hxStar hb htMax hH heps0 heps heta0 heta1
        heta2 hη_eq hbeta hγ hδ0 hlog hn_kap hn_freedman hb_freedman hbg_ratio (rho := rho) rfl
        hxtilde hnoise0 (hgood_log 0 (Finset.mem_range.mpr (Nat.div_pos hbn hb |> fun h ↦
          htMax_eq.symm ▸ h)))
      set T0 := stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0
      have hT0_spec := hseg T0 (by rw [resumeTime_zero]; exact Nat.zero_le T0) le_rfl
      rw [resumeTime_zero, innerIterate_zero, Nat.sub_zero] at hT0_spec
      have he2_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
      have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hsq_nn : 0 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 := sq_nonneg _
      rcases eq_or_lt_of_le (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω 0) with
        hT0_eq | hT0_lt
      · refine ⟨?_, fun hlt ↦ absurd hlt (by omega)⟩
        have hT0' : T0 = tMax := hT0_eq
        rw [hT0'] at hT0_spec ⊢
        have h1 := mul_le_mul_of_nonneg_left hpow_end he2_nn
        have h2 := mul_le_mul_of_nonneg_right h1 hsq_nn
        exact hT0_spec.trans (h2.trans_eq (by ring))
      · have hpow_le1 : (1 - rho) ^ (2 * T0) ≤ 1 := pow_le_one₀ h1ρ.1 h1ρ.2
        have hle_e2 : P.localNorm xStar (innerIterate P Hhat eta xtilde ω T0 - xStar) ^ 2 ≤
            Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hpow_le1 he2_nn
          have h2 := mul_le_mul_of_nonneg_right h1 hsq_nn
          linarith [hT0_spec]
        have hstop := stopPred_of_stoppingTime_lt P xStar Hhat eta xtilde alpha gamma ω 0 hT0_lt
        rw [stopPred_iff] at hstop
        dsimp only [T0] at hle_e2
        have hlt_low := hstop.resolve_left (not_lt.mpr hle_e2)
        refine ⟨hlt_low.le.trans ?_, fun _ ↦ hlt_low⟩
        have h1 : (1 : ℝ) ≤ 2 * Real.exp 2 := by linarith only [he2_ge1]
        exact (le_mul_of_one_le_left (mul_nonneg hc_nn hsq_nn) h1).trans_eq (by ring)
    | succ i ih =>
      intro hi1
      obtain ⟨ih_upper, ih_lt⟩ := ih (Nat.lt_of_succ_lt hi1)
      set Ti := stoppingTime P xStar Hhat eta xtilde alpha gamma ω i
      set Li1 := resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)
      set Ti1 := stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)
      rcases eq_or_lt_of_le (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω i) with
        hTi_eq | hTi_lt
      · have hLi1_eq : Li1 = tMax := by
          dsimp only [Li1]
          rw [resumeTime_succ, hTi_eq, firstAfter_self_eq]
        have hTi1_eq : Ti1 = tMax := by
          dsimp only [Ti1]
          rw [stoppingTime_succ, show resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) =
            tMax from hLi1_eq, firstAfter_self_eq]
        rw [show Ti1 = tMax from hTi1_eq]
        have hTi' : Ti = tMax := hTi_eq
        rw [hTi'] at ih_upper
        exact ⟨ih_upper, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
      · have hTi_lo := ih_lt hTi_lt
        have hnoise_Ti : ∀ k ∈ Finset.Ico Ti tMax, goodNoiseAt P xStar Hhat eta xtilde delta k ω :=
          fun k hk ↦ hnoise_all k (Finset.mem_Ico.mpr ⟨Nat.zero_le k, (Finset.mem_Ico.mp hk).2⟩)
        have hres := (pathwise_resume_bound_of_lt P hxStar hb hbn htMax hH heps0 heps heta0
          heta1 hη_eq hbeta hγ hδ0 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde
          hTi_lt hTi_lo hnoise_Ti).2
        have hnoise_Li1 : ∀ k ∈ Finset.Ico Li1 tMax,
            goodNoiseAt P xStar Hhat eta xtilde delta k ω := fun k hk ↦
          hnoise_all k (Finset.mem_Ico.mpr ⟨Nat.zero_le k, (Finset.mem_Ico.mp hk).2⟩)
        have hseg := pathwise_freedman_segment_mul P hxStar hb htMax hH heps0 heps heta0 heta1
          heta2 hη_eq hbeta hγ hδ0 hlog hn_kap hn_freedman hb_freedman hbg_ratio (rho := rho) rfl
          hxtilde hnoise_Li1 (hgood_log (i + 1) (Finset.mem_range.mpr hi1))
        have hT1 := hseg Ti1 (resumeTime_le_stoppingTime P xStar Hhat eta xtilde alpha gamma ω
          (i + 1)) le_rfl
        have hpow_le1 : (1 - rho) ^ (2 * (Ti1 - Li1)) ≤ 1 := pow_le_one₀ h1ρ.1 h1ρ.2
        have he2_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
        have hLi1_nn : 0 ≤ P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li1 - xStar) ^ 2 :=
          sq_nonneg _
        have hsq_nn : 0 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 := sq_nonneg _
        have hupper : P.localNorm xStar (innerIterate P Hhat eta xtilde ω Ti1 - xStar) ^ 2 ≤
            2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2 := by
          calc
            P.localNorm xStar (innerIterate P Hhat eta xtilde ω Ti1 - xStar) ^ 2
                ≤ Real.exp 2 * (1 - rho) ^ (2 * (Ti1 - Li1)) *
                    P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li1 - xStar) ^ 2 := hT1
            _ ≤ Real.exp 2 * 1 *
                  P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li1 - xStar) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le1 he2_nn) hLi1_nn
            _ = Real.exp 2 * P.localNorm xStar (innerIterate P Hhat eta xtilde ω Li1 - xStar) ^ 2 :=
                  by rw [mul_one]
            _ ≤ Real.exp 2 * (2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                  P.localNorm xStar (xtilde - xStar) ^ 2) :=
                  mul_le_mul_of_nonneg_left hres he2_nn
            _ = 2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                  P.localNorm xStar (xtilde - xStar) ^ 2 := by ring
        refine ⟨hupper, fun hTi1_lt ↦ ?_⟩
        have hle_e2 : P.localNorm xStar (innerIterate P Hhat eta xtilde ω Ti1 - xStar) ^ 2 ≤
            Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
          have h1 : 2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2 ≤
              Real.exp 2 * 1 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
            have h2 := mul_le_mul_of_nonneg_left hn_kap2 he2_nn
            nlinarith only [h2, hsq_nn]
          exact hupper.trans (h1.trans_eq (by ring))
        have hstop := stopPred_of_stoppingTime_lt P xStar Hhat eta xtilde alpha gamma ω (i + 1)
          hTi1_lt
        rw [stopPred_iff] at hstop
        dsimp only [Ti1] at hle_e2 ⊢
        exact hstop.resolve_left (not_lt.mpr hle_e2)
  have htMax_pos : 1 ≤ tMax := by
    rw [htMax_eq]
    exact Nat.div_pos hbn hb
  have hlast_lt : tMax - 1 < tMax := Nat.sub_lt htMax_pos zero_lt_one
  have hge_tMax : tMax ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω (tMax - 1) := by
    have h1 := (stoppingTime_ge_add P xStar Hhat eta xtilde alpha gamma ω (tMax - 1)).1
    have hmin : min (2 * (tMax - 1) + 1) tMax = tMax := min_eq_right (by omega)
    rwa [hmin] at h1
  have hTlast_eq : stoppingTime P xStar Hhat eta xtilde alpha gamma ω (tMax - 1) = tMax :=
    le_antisymm (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω (tMax - 1)) hge_tMax
  have hres := (hind (tMax - 1) hlast_lt).1
  rwa [hTlast_eq] at hres
where
  one_sub_rho_pow_two_tMax_le_local {n b tMax : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
      (hb : 0 < b) (hbn : b ≤ n) (htMax_eq : tMax = n / b)
      {alpha beta gamma kappa eta rho : ℝ} (hα : 1 ≤ alpha) (hκ_pos : 0 < kappa)
      (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
      (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
      (hbeta : 0 < beta) (hβ_lower : 32 * Real.log ((n : ℝ) / (2 * alpha ^ 2 * kappa)) ≤ beta)
      (hγ1 : 1 ≤ gamma) (hρ_eq : rho = eta / (32 * Real.sqrt alpha)) :
      (1 - rho) ^ (2 * tMax) ≤ 2 * (kappa * alpha ^ 2 * gamma / (n : ℝ)) := by
    have ⟨h1ρ_nn, _⟩ := one_sub_rho_bounds hα heta0 heta1 hρ_eq
    have h1ρ_exp : 1 - rho ≤ Real.exp (-rho) := by
      have h := Real.add_one_le_exp (-rho)
      linarith
    have hpow_exp : (1 - rho) ^ (2 * tMax) ≤ Real.exp (-((2 * (tMax : ℝ)) * rho)) := by
      have h1 := pow_le_pow_left₀ h1ρ_nn h1ρ_exp (2 * tMax)
      refine h1.trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have htMax_pos : 1 ≤ tMax := by
      rw [htMax_eq]
      exact Nat.div_pos hbn hb
    have hn_lt : n < tMax * b + b := by
      rw [htMax_eq]
      exact Nat.lt_div_mul_add hb
    have hn_le_2tb : (n : ℝ) ≤ 2 * (tMax : ℝ) * (b : ℝ) := by
      have hb_le : b ≤ tMax * b := Nat.le_mul_of_pos_left b htMax_pos
      have hnat : n ≤ 2 * tMax * b := by nlinarith
      exact_mod_cast hnat
    have hsα_ne : Real.sqrt alpha ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hρ_simpl : rho = (b : ℝ) * beta / (32 * (n : ℝ)) := by
      rw [hρ_eq, hη_eq]
      field_simp
    have hexp_ge : Real.log ((n : ℝ) / (2 * alpha ^ 2 * kappa)) ≤ 2 * (tMax : ℝ) * rho := by
      have h1 : beta / 32 ≤ 2 * (tMax : ℝ) * rho := by
        have htb_ge : 1 ≤ 2 * (tMax : ℝ) * (b : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr hn_le_2tb
        have heq : 2 * (tMax : ℝ) * rho =
            (2 * (tMax : ℝ) * (b : ℝ) / (n : ℝ)) * (beta / 32) := by
          rw [hρ_simpl]
          field_simp [hn_pos.ne']
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_right htb_ge (by positivity : 0 ≤ beta / 32)
        linarith
      have h2 : Real.log ((n : ℝ) / (2 * alpha ^ 2 * kappa)) ≤ beta / 32 := by linarith
      exact h2.trans h1
    have harg_pos : 0 < (n : ℝ) / (2 * alpha ^ 2 * kappa) := by
      have hα_pos : 0 < alpha := by linarith
      positivity
    have hexp_le : Real.exp (-((2 * (tMax : ℝ)) * rho)) ≤ 2 * alpha ^ 2 * kappa / (n : ℝ) := by
      calc
        Real.exp (-((2 * (tMax : ℝ)) * rho))
            ≤ Real.exp (-Real.log ((n : ℝ) / (2 * alpha ^ 2 * kappa))) :=
              Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
        _ = 2 * alpha ^ 2 * kappa / (n : ℝ) := by
              rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
    have hγ_le : 2 * alpha ^ 2 * kappa / (n : ℝ) ≤ 2 * (kappa * alpha ^ 2 * gamma / (n : ℝ)) := by
      have hnn : 0 ≤ 2 * (kappa * alpha ^ 2 / (n : ℝ)) := by positivity
      calc
        2 * alpha ^ 2 * kappa / (n : ℝ) = 2 * (kappa * alpha ^ 2 / (n : ℝ)) * 1 := by ring
        _ ≤ 2 * (kappa * alpha ^ 2 / (n : ℝ)) * gamma := mul_le_mul_of_nonneg_left hγ1 hnn
        _ = 2 * (kappa * alpha ^ 2 * gamma / (n : ℝ)) := by ring
    exact hpow_exp.trans (hexp_le.trans hγ_le)

/-- Single-epoch local high-probability contraction (`s = 1`), preserving
`localNeighborhood P xStar (eps0 * eta)` with probability at least `1 - (23 / 24) * δ`. -/
theorem theorem5_single_epoch_strong (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (htMax_eq : tMax = n / b)
    {alpha eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hn_thm4 : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 / delta)) ^ 7 < (n : ℝ))
    (hb_thm4 : (b : ℝ) < min
      ((n : ℝ) / (128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))))
      ((n : ℝ) / (500 * (Real.log ((n : ℝ) / delta)) ^ 3)))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha *
      (32 * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) / (n : ℝ))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta)) :
    let c3 : ℝ := 6 * Real.exp 2 * 1280 * 32 ^ 2
    1 - (23 / 24 : ℝ) * delta ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          let xend := innerIterate P Hhat eta xtilde ω tMax
          P.obj xend - P.obj xStar ≤
            (c3 * P.kappa * alpha ^ 2 * (Real.log ((n : ℝ) / delta)) ^ 3 / (n : ℝ)) *
              (P.obj xtilde - P.obj xStar) ∧
            xend ∈ localNeighborhood P xStar (eps0 * eta)} := by
  intro c3
  have hα : 1 ≤ alpha := hH.1
  have hκ : 1 ≤ P.kappa := P.one_le_kappa
  have hα_pos : 0 < alpha := by linarith
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsα_pos : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr hα_pos
  have hsα_ge1 : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  obtain ⟨hlog_nδ_gt20, hn_five⟩ := log_seven_implies_five hκ hα hδ0 hδ1 hn_thm4
  set L0 := Real.log ((n : ℝ) / delta)
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  set beta := 32 * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))
  set gamma := 1280 * beta ^ 2 * L
  have hb_lt1 : (b : ℝ) <
      (n : ℝ) / (128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) :=
    lt_of_lt_of_le hb_thm4 (min_le_left _ _)
  have hb_lt2 : (b : ℝ) < (n : ℝ) / (500 * L0 ^ 3) :=
    lt_of_lt_of_le hb_thm4 (min_le_right _ _)
  have h500_ge55 : (55 : ℝ) ≤ 500 * L0 ^ 3 := by
    have hL03 : (20 : ℝ) ^ 3 < L0 ^ 3 := pow_lt_pow_left₀ hlog_nδ_gt20 (by norm_num) (by norm_num)
    linarith
  have hb_lt_55 : (b : ℝ) < (n : ℝ) / 55 :=
    hb_lt2.trans_le (div_le_div_of_nonneg_left hn_pos.le (by norm_num) h500_ge55)
  have hbn_real : (b : ℝ) ≤ (n : ℝ) := by linarith [hb_lt_55]
  have hbn : b ≤ n := by exact_mod_cast hbn_real
  have htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ) := by
    rw [htMax_eq]
    exact_mod_cast Nat.div_mul_le_self n b
  have hlog : 4 ≤ L := by
    have harg1 : (55 : ℝ) < (n : ℝ) / (b : ℝ) := (lt_div_iff₀ hb_pos).mpr (by linarith [hb_lt_55])
    have harg2 : (n : ℝ) / (b : ℝ) ≤ (n : ℝ) / ((b : ℝ) * delta) := by
      rw [div_le_div_iff₀ hb_pos (mul_pos hb_pos hδ0)]
      have : (b : ℝ) * delta ≤ (b : ℝ) * 1 := mul_le_mul_of_nonneg_left hδ1 hb_pos.le
      nlinarith
    have he4_lt : Real.exp 4 < (n : ℝ) / ((b : ℝ) * delta) :=
      exp_four_lt_55_lc.trans (harg1.trans_le harg2)
    have hlt := Real.log_lt_log (Real.exp_pos 4) he4_lt
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hL_le_L0 : L ≤ L0 := by
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hdiv : (n : ℝ) / ((b : ℝ) * delta) ≤ (n : ℝ) / delta := by
      rw [div_le_div_iff₀ (mul_pos hb_pos hδ0) hδ0]
      nlinarith [mul_le_mul_of_nonneg_right hb_ge1 hδ0.le]
    exact Real.log_le_log (div_pos hn_pos (mul_pos hb_pos hδ0)) hdiv
  have hn_div_e1 : Real.exp 1 < (n : ℝ) / (2 * alpha ^ 2 * P.kappa) := by
    have h20_5 : (20 : ℝ) ^ 5 < L0 ^ 5 := pow_lt_pow_left₀ hlog_nδ_gt20 (by norm_num) (by norm_num)
    have hn_big : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * 20 ^ 5 < (n : ℝ) := by
      have h1 : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * 20 ^ 5 <
          (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * L0 ^ 5 :=
        mul_lt_mul_of_pos_left h20_5 (by positivity)
      exact h1.trans hn_five
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hnum : (3 : ℝ) * (2 * alpha ^ 2 * P.kappa) < (n : ℝ) := by
      have hpos : 0 < P.kappa * alpha ^ 2 := by positivity
      linarith
    exact he1.trans ((lt_div_iff₀ (by positivity : 0 < 2 * alpha ^ 2 * P.kappa)).mpr hnum)
  have hlog_kap_gt1 : 1 < Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa)) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hn_div_e1
    rwa [Real.log_exp] at h
  have hlog_kap_le_L0 : Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa)) ≤ L0 := by
    have h2ak_ge : delta ≤ 2 * alpha ^ 2 * P.kappa := by
      have h1 : 1 ≤ alpha ^ 2 * P.kappa := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hα) hκ
      linarith only [h1, hδ1]
    have hdiv : (n : ℝ) / (2 * alpha ^ 2 * P.kappa) ≤ (n : ℝ) / delta := by
      rw [div_le_div_iff₀ (by positivity) hδ0]
      exact mul_le_mul_of_nonneg_left h2ak_ge hn_pos.le
    exact Real.log_le_log (div_pos hn_pos (by positivity)) hdiv
  have hbeta_gt32 : 32 < beta := by dsimp [beta]; linarith only [hlog_kap_gt1]
  have hbeta_pos : 0 < beta := by linarith only [hbeta_gt32]
  have hbeta_le_L0 : beta ≤ 32 * L0 := by dsimp [beta]; linarith only [hlog_kap_le_L0]
  have hγ_pos : 0 < gamma := by dsimp [gamma]; positivity
  have hγ1 : 1 ≤ gamma := by
    dsimp [gamma]
    have hb2 : 1 ≤ beta ^ 2 := one_le_pow₀ (by linarith only [hbeta_gt32])
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hb2) (by linarith only [hlog])
  have hbg_ratio : 3 * beta / gamma < 1 / 16 := by
    dsimp [gamma]
    have hden_pos : 0 < 1280 * beta ^ 2 * L := by positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith only [hbeta_gt32, hlog]
  have heta0 : 0 ≤ eta := by rw [hη_eq]; positivity
  have heta1 : eta < 1 / (4 * Real.sqrt alpha) := by
    have h1 : (b : ℝ) * (4 * alpha * beta) < (n : ℝ) := by
      have hden_pos : 0 < 128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa)) := by
        positivity
      have hmul := (lt_div_iff₀ hden_pos).mp hb_lt1
      refine hmul.trans_eq' ?_
      dsimp [beta]; ring
    rw [hη_eq, div_lt_div_iff₀ hn_pos (by positivity)]
    have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt hα_pos.le
    calc
      (b : ℝ) * Real.sqrt alpha * beta * (4 * Real.sqrt alpha)
          = (b : ℝ) * (4 * (Real.sqrt alpha * Real.sqrt alpha) * beta) := by ring
      _ = (b : ℝ) * (4 * alpha * beta) := by rw [hsq]
      _ < (n : ℝ) := h1
      _ = 1 * (n : ℝ) := (one_mul _).symm
  have heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa) := by
    have hrpow : alpha ^ ((3 : ℝ) / 2) = alpha * Real.sqrt alpha := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hα_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have h48_lt : 48 * alpha ^ 2 * P.kappa * beta < (n : ℝ) := by
      have hL04 : 1 ≤ L0 ^ 4 := one_le_pow₀ (by linarith only [hlog_nδ_gt20])
      have h1 : 48 * alpha ^ 2 * P.kappa * beta ≤ 48 * 32 * P.kappa * alpha ^ 2 * L0 := by
        have hpos : 0 ≤ 48 * alpha ^ 2 * P.kappa := by positivity
        linarith only [mul_le_mul_of_nonneg_left hbeta_le_L0 hpos]
      have h2 : 48 * 32 * P.kappa * alpha ^ 2 * L0 ≤
          (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * L0 ^ 5 := by
        have hle : L0 ≤ L0 ^ 5 := by
          have : 0 ≤ L0 := by linarith only [hlog_nδ_gt20]
          calc
            L0 = L0 * 1 := (mul_one _).symm
            _ ≤ L0 * L0 ^ 4 := mul_le_mul_of_nonneg_left hL04 this
            _ = L0 ^ 5 := by ring
        have h48_32 : (48 * 32 : ℝ) ≤ 400 * 1280 * 32 ^ 2 := by norm_num
        have hcoeff : (48 * 32 : ℝ) * (P.kappa * alpha ^ 2) ≤
            (400 * 1280 * 32 ^ 2 : ℝ) * (P.kappa * alpha ^ 2) :=
          mul_le_mul_of_nonneg_right h48_32 (by positivity)
        have hmul := mul_le_mul hcoeff hle (by positivity) (by positivity)
        calc
          48 * 32 * P.kappa * alpha ^ 2 * L0 =
              (48 * 32 : ℝ) * (P.kappa * alpha ^ 2) * L0 := by ring
          _ ≤ (400 * 1280 * 32 ^ 2 : ℝ) * (P.kappa * alpha ^ 2) * L0 ^ 5 := hmul
          _ = (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * L0 ^ 5 := by ring
      exact (h1.trans h2).trans_lt hn_five
    rw [hη_eq, hrpow, lt_div_iff₀ (by positivity)]
    have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt hα_pos.le
    calc
      (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ) * (48 * (alpha * Real.sqrt alpha) * P.kappa)
          = (b : ℝ) * ((48 * alpha * (Real.sqrt alpha * Real.sqrt alpha) * P.kappa * beta) /
              (n : ℝ)) := by ring
      _ = (b : ℝ) * ((48 * alpha ^ 2 * P.kappa * beta) / (n : ℝ)) := by rw [hsq]; ring
      _ < (b : ℝ) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hn_pos).mpr h48_lt) hb_pos
      _ = (b : ℝ) := mul_one _
  have hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa / gamma ≤ (n : ℝ) := by
    have heq : (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa / gamma = 500 * P.kappa * L ^ 3 := by
      dsimp [gamma]
      have hβ0 : beta ≠ 0 := hbeta_pos.ne'
      have hL0' : L ≠ 0 := by linarith only [hlog]
      field_simp
      ring
    rw [heq]
    have hL3_le : L ^ 3 ≤ L0 ^ 5 := by
      have hL3 : L ^ 3 ≤ L0 ^ 3 := pow_le_pow_left₀ (by linarith only [hlog]) hL_le_L0 3
      have hL02 : 1 ≤ L0 ^ 2 := one_le_pow₀ (by linarith only [hlog_nδ_gt20])
      have hL03_nn : 0 ≤ L0 ^ 3 := pow_nonneg (by linarith only [hlog_nδ_gt20]) 3
      calc
        L ^ 3 ≤ L0 ^ 3 := hL3
        _ = L0 ^ 3 * 1 := (mul_one _).symm
        _ ≤ L0 ^ 3 * L0 ^ 2 := mul_le_mul_of_nonneg_left hL02 hL03_nn
        _ = L0 ^ 5 := by ring
    have h1 :
        500 * P.kappa * L ^ 3 ≤ (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * L0 ^ 5 := by
      have hka : P.kappa ≤ P.kappa * alpha ^ 2 := le_mul_of_one_le_right hκ_pos.le (one_le_pow₀ hα)
      have h500' : 500 * P.kappa ≤ (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa := by linarith only [hκ_pos]
      have h500 : 500 * P.kappa ≤ (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 :=
        h500'.trans ((mul_le_mul_of_nonneg_left hka (by norm_num)).trans_eq (by ring))
      exact mul_le_mul h500 hL3_le (pow_nonneg (by linarith only [hlog]) 3) (by positivity)
    exact h1.trans hn_five.le
  have hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) / ((800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4) := by
    have heq : gamma * (n : ℝ) / ((800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4) =
        (n : ℝ) / (500 * L ^ 3) := by
      dsimp [gamma]
      have hβ0 : beta ≠ 0 := hbeta_pos.ne'
      have hL0' : L ≠ 0 := by linarith only [hlog]
      field_simp
      ring
    rw [heq]
    have hL3 : 500 * L ^ 3 ≤ 500 * L0 ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlog]) hL_le_L0 3)
        (by norm_num)
    exact hb_lt2.le.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) hL3)
  have he2_lt8 : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [h2]; nlinarith only [he1, Real.exp_pos 1]
  have hc_upper6 : 6 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) ≤
      c3 * P.kappa * alpha ^ 2 * L0 ^ 3 / (n : ℝ) := by
    have heq : 6 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) =
        c3 * P.kappa * alpha ^ 2 * ((beta / 32) ^ 2 * L) / (n : ℝ) := by
      dsimp [c3, gamma]
      ring
    rw [heq]
    have hprod : (beta / 32) ^ 2 * L ≤ L0 ^ 3 := by
      have h1 : (beta / 32) ^ 2 ≤ L0 ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hbeta_le_L0]) 2
      have h2 := mul_le_mul h1 hL_le_L0 (by linarith only [hlog]) (by positivity)
      exact h2.trans_eq (by ring)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by positivity)) hn_pos.le
  have h6e2_lt_1 : c3 * P.kappa * alpha ^ 2 * L0 ^ 3 / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    have hc3_lt : c3 < 400 * 1280 * 32 ^ 2 := by
      dsimp [c3]
      nlinarith only [he2_lt8]
    have hL03_le5 : L0 ^ 3 ≤ L0 ^ 5 := by
      have hL02 : 1 ≤ L0 ^ 2 := one_le_pow₀ (by linarith only [hlog_nδ_gt20])
      calc
        L0 ^ 3 = L0 ^ 3 * 1 := (mul_one _).symm
        _ ≤ L0 ^ 3 * L0 ^ 2 := mul_le_mul_of_nonneg_left hL02 (by positivity)
        _ = L0 ^ 5 := by ring
    have hc3_ka : c3 * P.kappa * alpha ^ 2 ≤
        (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc3_lt.le hκ_pos.le) (sq_nonneg alpha)
    have h1 : c3 * P.kappa * alpha ^ 2 * L0 ^ 3 ≤
        (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * L0 ^ 5 :=
      mul_le_mul hc3_ka hL03_le5 (by positivity) (by positivity)
    exact h1.trans_lt hn_five
  have hn_kap2 : 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) ≤ 1 := by
    have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
    have h2le : (2 : ℝ) ≤ 6 * Real.exp 2 := by linarith only [he2_ge1]
    exact (mul_le_mul_of_nonneg_right h2le hc_nn).trans (hc_upper6.trans h6e2_lt_1.le)
  have hn_kap2_e2 : 2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) ≤ 1 := by
    have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
    have h2le : 2 * Real.exp 2 ≤ 6 * Real.exp 2 := by linarith only [(Real.exp_pos 2).le]
    exact (mul_le_mul_of_nonneg_right h2le hc_nn).trans (hc_upper6.trans h6e2_lt_1.le)
  have hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1 := by
    have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
    linarith only [hn_kap2, hc_nn]
  set μ := epochMeasure n b tMax
  set s_bv := 96 * eta * Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * Real.sqrt alpha *
    noiseParamM P b * L
  set goodNoise := goodNoiseEpoch P xStar Hhat eta xtilde delta (b := b) (tMax := tMax)
  let badLog : ℕ → Set (EpochSample n b tMax) := fun i ↦
    {ω : EpochSample n b tMax |
      ∃ m : ℕ, (26 / 27 : ℝ) ≤
        logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s_bv i m ω}
  set goodEvent : Set (EpochSample n b tMax) :=
    goodNoise ∩ {ω | ∀ i ∈ Finset.range tMax, ¬ ω ∈ badLog i}
  have hnoise_fail : μ.real goodNoiseᶜ ≤ (5 / 8 : ℝ) * delta := by
    have h1 := measureReal_goodNoiseEpoch_compl_le P hb htMax hH heps0 heps heta0 heta1.le
      hxtilde hδ0 hδ1 hlog
    have hbn_div : (b : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hbn_real
    have h2 : (5 / 8 : ℝ) * delta * ((b : ℝ) / (n : ℝ)) ≤ (5 / 8 : ℝ) * delta * 1 :=
      mul_le_mul_of_nonneg_left hbn_div (by positivity)
    linarith only [h1, h2]
  have hlog_fail_i : ∀ i : ℕ, μ.real (badLog i) ≤ (1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ))) := by
    intro i
    have hsetup := submartingale_setup_pqv P hxStar hb hbn htMax hH heps0 heps heta0 heta1.le
      hη_eq hbeta_pos hγ_pos hδ0 hδ1 hlog le_rfl hn_kap hn_freedman hb_freedman hxtilde i
    have hSM := hsetup.1
    have hL2 : ∀ m, MemLp (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s_bv i m) 2
        μ := fun m ↦ by
      have hsm := ((hSM.stronglyMeasurable m).mono
        ((epochFiltration n b tMax).le m)).aestronglyMeasurable (μ := μ)
      exact MemLp.of_bound hsm
        (∑ ω' : EpochSample n b tMax,
          |logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s_bv i m ω'|)
        (ae_of_all μ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum
            (fun x _ ↦ abs_nonneg
              (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s_bv i m x))
            (Finset.mem_univ ω))
    have hL_pos : 0 < L := by linarith only [hlog]
    have hM_nn : 0 ≤ noiseParamM P b := by
      rw [noiseParamM_def]; split_ifs <;> positivity
    have hs_nn : 0 ≤ s_bv := by dsimp [s_bv]; positivity
    have hs_le : s_bv ≤ 3 / (25 * L) := (hsetup.2.2.2 0 (fun _ _ ↦ 0)).1
    have hinc_ub : ∀ j ω,
        logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s_bv i (j + 1) ω -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s_bv i j ω ≤
          3 / (25 * L) := fun j ω ↦ by
      have h1 := hsetup.2.1 j ω
      have h2 : Real.log (1 + s_bv) ≤ s_bv := by
        have := Real.log_le_sub_one_of_pos (by linarith only [hs_nn] : 0 < 1 + s_bv)
        linarith only [this]
      exact h1.trans (h2.trans hs_le)
    have hfreed := cond_measureReal_freedman_le hSM hL2 (by positivity : 0 ≤ 3 / (25 * L))
      hinc_ub (@MeasurableSet.univ _ (epochFiltration n b tMax 0)) (by simp)
      (fun m hm ω _ ↦ logErrorProcess_eq_zero_of_le_resumeTime P xStar Hhat eta xtilde alpha
        gamma delta s_bv i m ω (hm.trans (Nat.zero_le _)))
      (by norm_num : (0 : ℝ) ≤ 26 / 27) (by positivity : 0 < 11 / (40 * L))
      (fun m ω ↦ (hsetup.2.2.2 m ω).2)
    rw [cond_univ] at hfreed
    refine hfreed.trans ?_
    have hexp_L : Real.exp (-L) = delta * ((b : ℝ) / (n : ℝ)) := by
      dsimp [L]
      rw [Real.exp_neg, Real.exp_log (div_pos hn_pos (mul_pos hb_pos hδ0)), inv_div]
      ring
    have hthird : Real.exp (-L / 3) ≤ 1 / 3 := by
      have h27 : (27 : ℝ) < Real.exp L := by
        have h1 : (54 : ℝ) < Real.exp 4 := exp_four_gt_54_lc
        have h2 : Real.exp 4 ≤ Real.exp L := Real.exp_le_exp.mpr hlog
        linarith only [h1, h2]
      have hpow : Real.exp (L / 3) ^ 3 = Real.exp L := by
        rw [pow_three, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have h3_le : (3 : ℝ) ≤ Real.exp (L / 3) := by
        by_contra hlt
        have h1 : Real.exp (L / 3) < 3 := lt_of_not_ge hlt
        have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
        rw [hpow] at h2
        linarith only [h2, h27]
      rw [show -L / 3 = -(L / 3) by ring, Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h3_le |>.trans_eq (by norm_num)
    have hexp_eq : -(26 / 27 : ℝ) ^ 2 /
        (2 * (11 / (40 * L) + (3 / (25 * L)) * (26 / 27) / 3)) = -(67600 / 45711 : ℝ) * L := by
      have hL0' : L ≠ 0 := hL_pos.ne'
      field_simp
      ring
    have hexp_le : -(67600 / 45711 : ℝ) * L ≤ -(4 / 3 : ℝ) * L := by linarith only [hL_pos]
    calc
      Real.exp (-(26 / 27 : ℝ) ^ 2 / (2 * (11 / (40 * L) + (3 / (25 * L)) * (26 / 27) / 3)))
          = Real.exp (-(67600 / 45711 : ℝ) * L) := by rw [hexp_eq]
      _ ≤ Real.exp (-(4 / 3 : ℝ) * L) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-L) * Real.exp (-L / 3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (delta * ((b : ℝ) / (n : ℝ))) * (1 / 3 : ℝ) := by
            rw [hexp_L]; exact mul_le_mul_of_nonneg_left hthird (by positivity)
      _ = (1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ))) := mul_comm _ _
  have hlog_union : μ.real (⋃ i ∈ Finset.range tMax, badLog i) ≤ (1 / 3 : ℝ) * delta := by
    have hmeas := measure_biUnion_finset_le (μ := μ) (Finset.range tMax) badLog
    have hfin : ∑ i ∈ Finset.range tMax, μ (badLog i) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ _
    have hsum : μ.real (⋃ i ∈ Finset.range tMax, badLog i) ≤
        ∑ i ∈ Finset.range tMax, μ.real (badLog i) := by
      simp only [Measure.real_def]
      exact ((ENNReal.toReal_le_toReal (measure_ne_top μ _) hfin).mpr hmeas).trans_eq
        (ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _)
    have hle1 : ∑ i ∈ Finset.range tMax, μ.real (badLog i) ≤
        ∑ _i ∈ Finset.range tMax, (1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ))) :=
      Finset.sum_le_sum fun i _ ↦ hlog_fail_i i
    calc
      μ.real (⋃ i ∈ Finset.range tMax, badLog i)
          ≤ ∑ _i ∈ Finset.range tMax, (1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ))) :=
            hsum.trans hle1
      _ = (tMax : ℝ) * ((1 / 3 : ℝ) * (delta * ((b : ℝ) / (n : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((tMax : ℝ) * (b : ℝ) / (n : ℝ)) * ((1 / 3 : ℝ) * delta) := by
            field_simp [hn_pos.ne']
      _ ≤ 1 * ((1 / 3 : ℝ) * delta) :=
            mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr htMax) (by positivity)
      _ = (1 / 3 : ℝ) * delta := one_mul _
  have hgood_prob : 1 - (23 / 24 : ℝ) * delta ≤ μ.real goodEvent := by
    have hcompl_eq : goodEventᶜ = goodNoiseᶜ ∪ ⋃ i ∈ Finset.range tMax, badLog i := by
      ext ω
      simp [goodEvent, badLog]
    have hfail : μ.real goodEventᶜ ≤ (23 / 24 : ℝ) * delta := by
      rw [hcompl_eq]
      have hu := measureReal_union_le (μ := μ) goodNoiseᶜ (⋃ i ∈ Finset.range tMax, badLog i)
      linarith only [hu, hnoise_fail, hlog_union]
    have hc := measureReal_compl (μ := μ) (Set.toFinite goodEvent).measurableSet
    rw [probReal_univ] at hc
    linarith only [hc, hfail]
  refine hgood_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hω_noise : ω ∈ goodNoise := hω.1
  have hω_log : ∀ i ∈ Finset.range tMax, ∀ m : ℕ,
      logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s_bv i m ω < 26 / 27 := by
    intro i hi m
    have hnot : ω ∉ badLog i := hω.2 i hi
    dsimp [badLog] at hnot
    push Not at hnot
    exact hnot m
  have hsq_contr := pathwise_epoch_contraction P hxStar hb hbn htMax htMax_eq hH heps0 heps
    heta0 heta1 heta2 hη_eq hbeta_pos le_rfl hγ_pos hγ1 hδ0 hlog le_rfl hn_kap2
    hn_freedman hb_freedman hbg_ratio hxtilde hω_noise hω_log
  set xend := innerIterate P Hhat eta xtilde ω tMax
  have hsq_le : P.localNorm xStar (xend - xStar) ^ 2 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 :=
    hsq_contr.trans (mul_le_of_le_one_left (sq_nonneg _) hn_kap2_e2)
  have hlin_le : P.localNorm xStar (xend - xStar) ≤ P.localNorm xStar (xtilde - xStar) :=
    (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg _ _ _)
      (Optimization.hessianLocalNorm_nonneg _ _ _)).mp hsq_le
  have hxend_mem : xend ∈ localNeighborhood P xStar (eps0 * eta) := by
    rw [mem_localNeighborhood_iff] at hxtilde ⊢
    exact hlin_le.trans_lt hxtilde
  refine ⟨?_, hxend_mem⟩
  have heps_eta_pos : 0 < eps0 * eta := by
    rw [mem_localNeighborhood_iff] at hxtilde
    have hcoeff : 0 < P.mu ^ ((3 : ℝ) / 2) / P.L :=
      div_pos (Real.rpow_pos_of_pos P.hmu_pos _) P.hL_pos
    exact (mul_pos_iff_of_pos_left hcoeff).mp
      ((Optimization.hessianLocalNorm_nonneg P.obj xStar _).trans_lt hxtilde)
  have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have he2_eps_eta : Real.exp 2 * eps0 * eta ≤ 1 / 32 := by
    have h1 : Real.exp 2 * eps0 ≤ 1 / (8 * Real.sqrt alpha) := by
      have hmul := mul_le_mul_of_nonneg_left heps.le (Real.exp_pos 2).le
      refine hmul.trans_eq ?_
      have he0 : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
      field_simp
    have h2 : (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) ≤ 1 / 32 := by
      have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt hα_pos.le
      have heq : (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) = 1 / (32 * alpha) := by
        calc
          (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha))
              = 1 / (32 * (Real.sqrt alpha * Real.sqrt alpha)) := by ring
          _ = 1 / (32 * alpha) := by rw [hsq]
      rw [heq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hα])
    exact (mul_le_mul h1 heta1.le heta0 (by positivity)).trans h2
  have heps_eta_le : eps0 * eta ≤ 1 / 32 := by
    nlinarith only [he2_ge1, he2_eps_eta, heps_eta_pos]
  have hxStar_mem1 := mem_localNeighborhood_self P xStar heps_eta_pos
  have hr_pos : 0 < Real.exp 2 * eps0 * eta := by
    rw [mul_assoc]
    exact mul_pos (Real.exp_pos 2) heps_eta_pos
  have hxStar_mem2 := mem_localNeighborhood_self P xStar hr_pos
  have hxend_mem2 : xend ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) := by
    have he2_sq : P.localNorm xStar (xend - xStar) ^ 2 ≤
        Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
      have he2_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
      calc
        P.localNorm xStar (xend - xStar) ^ 2
            ≤ 2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                P.localNorm xStar (xtilde - xStar) ^ 2 := hsq_contr
        _ = Real.exp 2 * (2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ))) *
              P.localNorm xStar (xtilde - xStar) ^ 2 := by ring
        _ ≤ Real.exp 2 * 1 * P.localNorm xStar (xtilde - xStar) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_kap2 he2_nn) (sq_nonneg _)
        _ = Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by rw [mul_one]
    exact mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde he2_sq
  have hgrad0 : P.grad xStar = 0 := P.obj_hasLipschitzGrad.grad_eq_zero_of_isMin hxStar
  have hbreg_end := (bregman_bounds_localNeighborhood P hxStar_mem2 hxend_mem2).2
  rw [hgrad0, inner_zero_left, sub_zero] at hbreg_end
  have hbreg_tilde := (bregman_bounds_localNeighborhood P hxStar_mem1 hxtilde).1
  rw [hgrad0, inner_zero_left, sub_zero] at hbreg_tilde
  have hfxend_le : P.obj xend - P.obj xStar ≤ P.localNorm xStar (xend - xStar) ^ 2 := by
    have hcoeff : (1 / 2 : ℝ) * (1 + Real.exp 2 * eps0 * eta) ≤ 1 := by
      linarith only [he2_eps_eta]
    have h1 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (P.localNorm xStar (xend - xStar)))
    linarith only [hbreg_end, h1]
  have hnorm_tilde_le :
      P.localNorm xStar (xtilde - xStar) ^ 2 ≤ 3 * (P.obj xtilde - P.obj xStar) := by
    have hinv : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * (1 / (1 + eps0 * eta)) := by
      have h1 : 1 + eps0 * eta ≤ 3 / 2 := by linarith only [heps_eta_le]
      have h2 := one_div_le_one_div_of_le (by positivity : 0 < 1 + eps0 * eta) h1
      linarith only [h2]
    have h1 := mul_le_mul_of_nonneg_right hinv (sq_nonneg (P.localNorm xStar (xtilde - xStar)))
    linarith only [hbreg_tilde, h1]
  have hobj_gap_nn : 0 ≤ P.obj xtilde - P.obj xStar := sub_nonneg.mpr (hxStar (Set.mem_univ _))
  calc
    P.obj xend - P.obj xStar ≤ P.localNorm xStar (xend - xStar) ^ 2 := hfxend_le
    _ ≤ 2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          P.localNorm xStar (xtilde - xStar) ^ 2 := hsq_contr
    _ ≤ 2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          (3 * (P.obj xtilde - P.obj xStar)) :=
          mul_le_mul_of_nonneg_left hnorm_tilde_le (by positivity)
    _ = (6 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ))) *
          (P.obj xtilde - P.obj xStar) := by ring
    _ ≤ (c3 * P.kappa * alpha ^ 2 * L0 ^ 3 / (n : ℝ)) *
          (P.obj xtilde - P.obj xStar) :=
          mul_le_mul_of_nonneg_right hc_upper6 hobj_gap_nn

/-- Single-epoch local convergence (`s = 1`): with probability at least `1 - 2 * δ`,
`f(x_{n/b}) - f(x^*) ≤ (c_3 κ α^2 ln(n/δ)^3 / n) (f(x̃) - f(x^*))`. -/
theorem theorem5_single_epoch (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (htMax_eq : tMax = n / b)
    {alpha eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hn_thm4 : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 / delta)) ^ 7 < (n : ℝ))
    (hb_thm4 : (b : ℝ) < min
      ((n : ℝ) / (128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))))
      ((n : ℝ) / (500 * (Real.log ((n : ℝ) / delta)) ^ 3)))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha *
      (32 * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) / (n : ℝ))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta)) :
    let c3 : ℝ := 6 * Real.exp 2 * 1280 * 32 ^ 2
    1 - 2 * delta ≤
      (epochMeasure n b tMax).real
        {ω : EpochSample n b tMax |
          P.obj (innerIterate P Hhat eta xtilde ω tMax) - P.obj xStar ≤
            (c3 * P.kappa * alpha ^ 2 * (Real.log ((n : ℝ) / delta)) ^ 3 / (n : ℝ)) *
              (P.obj xtilde - P.obj xStar)} := by
  intro c3
  have hstr := theorem5_single_epoch_strong P hxStar hb htMax_eq hH heps0 heps hδ0 hδ1 hn_thm4
    hb_thm4 hη_eq hxtilde
  have h1 : 1 - 2 * delta ≤ 1 - (23 / 24 : ℝ) * delta := by linarith
  exact h1.trans (hstr.trans (measureReal_mono fun _ hω ↦ hω.1))

private lemma outerIterate_eq_of_lt_eq (P : FiniteSumProblem ι n)
    (H_oracle : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : ℕ) (eta : ℝ) (tMax s : ℕ)
    (x0 : EuclideanSpace ℝ ι) {ω ω' : MultiEpochSample n b tMax s} {k : ℕ} (hk : k ≤ s)
    (hagree : ∀ j : Fin s, (j : ℕ) < k → ω j = ω' j) :
    outerIterate P H_oracle b eta tMax s x0 ω k =
      outerIterate P H_oracle b eta tMax s x0 ω' k := by
  induction k with
  | zero => simp only [outerIterate_zero]
  | succ m ih =>
    have hm : m < s := hk
    rw [outerIterate_succ_of_lt P H_oracle b eta tMax s x0 ω hm,
      outerIterate_succ_of_lt P H_oracle b eta tMax s x0 ω' hm]
    have ihm := ih hm.le fun j hj ↦ hagree j (hj.trans (Nat.lt_succ_self m))
    have hcoord : ω ⟨m, hm⟩ = ω' ⟨m, hm⟩ := hagree ⟨m, hm⟩ (Nat.lt_succ_self m)
    rw [ihm, hcoord]

/-- Multi-epoch union bound: across `s` outer epochs of `Mb-SVRN` with `tMax = n / b` inner
steps each, with probability at least `1 - 2 * s * δ`,
`f(x_s) - f(x^*) ≤ (c_3 κ α^2 ln(n/δ)^3 / n)^s (f(x_0) - f(x^*))`. -/
theorem theorem5_final_result_union (P : FiniteSumProblem ι n)
    (H_oracle : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {xStar x0 : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax s : ℕ} (hb : 0 < b) (htMax_eq : tMax = n / b)
    {alpha eps0 eta delta : ℝ}
    (hH : ∀ x ∈ localNeighborhood P xStar (eps0 * eta), IsHessianApprox P alpha x (H_oracle x))
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hn_thm4 : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 / delta)) ^ 7 < (n : ℝ))
    (hb_thm4 : (b : ℝ) < min
      ((n : ℝ) / (128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))))
      ((n : ℝ) / (500 * (Real.log ((n : ℝ) / delta)) ^ 3)))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha *
      (32 * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) / (n : ℝ))
    (hx0 : x0 ∈ localNeighborhood P xStar (eps0 * eta)) :
    let c3 : ℝ := 6 * Real.exp 2 * 1280 * 32 ^ 2
    1 - 2 * (s : ℝ) * delta ≤
      (multiEpochMeasure n b tMax s).real
        {ω : MultiEpochSample n b tMax s |
          P.obj (outerIterate P H_oracle b eta tMax s x0 ω s) - P.obj xStar ≤
            (c3 * P.kappa * alpha ^ 2 * (Real.log ((n : ℝ) / delta)) ^ 3 / (n : ℝ)) ^ s *
              (P.obj x0 - P.obj xStar)} := by
  intro c3
  cases s with
  | zero =>
    simp only [outerIterate_zero, pow_zero, one_mul, le_refl, Set.ofPred_true,
      probReal_univ, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  | succ s' =>
    set R : ℝ := c3 * P.kappa * alpha ^ 2 * (Real.log ((n : ℝ) / delta)) ^ 3 / (n : ℝ)
    let stepGood : Fin (s' + 1) → Set (MultiEpochSample n b tMax (s' + 1)) := fun k ↦
      {ω : MultiEpochSample n b tMax (s' + 1) |
        let xk := outerIterate P H_oracle b eta tMax (s' + 1) x0 ω k
        let xnext := innerIterate P (H_oracle xk) eta xk (ω k) tMax
        xk ∈ localNeighborhood P xStar (eps0 * eta) →
          P.obj xnext - P.obj xStar ≤ R * (P.obj xk - P.obj xStar) ∧
            xnext ∈ localNeighborhood P xStar (eps0 * eta)}
    set μs := multiEpochMeasure n b tMax (s' + 1)
    have hstep_fail : ∀ k : Fin (s' + 1), μs.real (stepGood k)ᶜ ≤ (23 / 24 : ℝ) * delta := by
      intro k
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (s' + 1) ↦ EpochSample n b tMax) k
      have hmp : MeasurePreserving e μs
          ((epochMeasure n b tMax).prod (multiEpochMeasure n b tMax s')) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (s' + 1) ↦ epochMeasure n b tMax) k
      have hind_eq : μs.real (stepGood k)ᶜ =
          ∫ ω : MultiEpochSample n b tMax (s' + 1),
            (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μs := by
        rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, smul_eq_mul,
          mul_one]
      have hcomp :
          ∫ ω : MultiEpochSample n b tMax (s' + 1),
              (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μs =
            ∫ p : EpochSample n b tMax × MultiEpochSample n b tMax s',
              (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e.symm p)
                ∂((epochMeasure n b tMax).prod (multiEpochMeasure n b tMax s')) :=
        (hmp.symm.integral_comp' (g := fun ω ↦ (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)).symm
      have hfub :
          ∫ p : EpochSample n b tMax × MultiEpochSample n b tMax s',
              (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e.symm p)
                ∂((epochMeasure n b tMax).prod (multiEpochMeasure n b tMax s')) =
            ∫ ω' : MultiEpochSample n b tMax s',
              (∫ η0 : EpochSample n b tMax,
                (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e.symm (η0, ω'))
                  ∂(epochMeasure n b tMax)) ∂(multiEpochMeasure n b tMax s') :=
        integral_prod_symm _ Integrable.of_finite
      have hfiber : ∀ ω' : MultiEpochSample n b tMax s',
          (∫ η0 : EpochSample n b tMax,
            (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e.symm (η0, ω'))
              ∂(epochMeasure n b tMax)) ≤ (23 / 24 : ℝ) * delta := by
        intro ω'
        let η_def : EpochSample n b tMax := fun _ _ ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
        set xk := outerIterate P H_oracle b eta tMax (s' + 1) x0 (e.symm (η_def, ω')) k
        have hxk_eq : ∀ η0 : EpochSample n b tMax,
            outerIterate P H_oracle b eta tMax (s' + 1) x0 (e.symm (η0, ω')) k = xk := by
          intro η0
          refine outerIterate_eq_of_lt_eq P H_oracle b eta tMax (s' + 1) x0 k.isLt.le ?_
          intro j hj
          have hj_ne : j ≠ k := fun h ↦ by simp [h] at hj
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj_ne
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
          simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
        have hcoord_eq : ∀ η0 : EpochSample n b tMax, (e.symm (η0, ω')) k = η0 := fun η0 ↦ by
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
          exact Fin.insertNth_apply_same (α := fun _ ↦ EpochSample n b tMax) k η0 ω'
        by_cases hxk : xk ∈ localNeighborhood P xStar (eps0 * eta)
        · set singleBad : Set (EpochSample n b tMax) :=
            {η0 : EpochSample n b tMax |
              ¬ (P.obj (innerIterate P (H_oracle xk) eta xk η0 tMax) - P.obj xStar ≤
                  R * (P.obj xk - P.obj xStar) ∧
                innerIterate P (H_oracle xk) eta xk η0 tMax ∈
                  localNeighborhood P xStar (eps0 * eta))}
          have hfun_eq : (fun η0 : EpochSample n b tMax ↦
                (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e.symm (η0, ω'))) =
              singleBad.indicator (fun _ ↦ (1 : ℝ)) := by
            ext η0
            by_cases hmem : e.symm (η0, ω') ∈ (stepGood k)ᶜ
            · have hmem' : η0 ∈ singleBad := by
                rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hmem
                dsimp only [stepGood] at hmem
                rw [hxk_eq η0, hcoord_eq η0] at hmem
                dsimp only [singleBad, Set.mem_ofPred_eq]
                exact fun hcond ↦ hmem (fun _ ↦ hcond)
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
            · have hmem' : η0 ∉ singleBad := by
                rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hmem
                dsimp only [stepGood] at hmem
                rw [hxk_eq η0, hcoord_eq η0] at hmem
                dsimp only [singleBad, Set.mem_ofPred_eq]
                exact fun hcond ↦ hmem (fun h ↦ hcond (h hxk))
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
          rw [hfun_eq, integral_indicator (Set.toFinite _).measurableSet, setIntegral_const,
            smul_eq_mul, mul_one]
          have hsing := theorem5_single_epoch_strong P hxStar hb htMax_eq (hH xk hxk) heps0 heps
            hδ0 hδ1 hn_thm4 hb_thm4 hη_eq hxk
          dsimp only at hsing
          have hcompl := measureReal_compl (μ := epochMeasure n b tMax)
            (Set.toFinite singleBad).measurableSet
          rw [probReal_univ] at hcompl
          have hset_compl : singleBadᶜ =
              {η0 : EpochSample n b tMax |
                P.obj (innerIterate P (H_oracle xk) eta xk η0 tMax) - P.obj xStar ≤
                  R * (P.obj xk - P.obj xStar) ∧
                innerIterate P (H_oracle xk) eta xk η0 tMax ∈
                  localNeighborhood P xStar (eps0 * eta)} := by
            ext η0; simp [singleBad]
          rw [hset_compl] at hcompl
          dsimp only [R, c3] at hcompl
          linarith
        · have hzero : (fun η0 : EpochSample n b tMax ↦
                (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e.symm (η0, ω'))) =
              fun _ ↦ (0 : ℝ) := by
            ext η0
            refine Set.indicator_of_notMem ?_ _
            rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
            dsimp only [stepGood]
            rw [hxk_eq η0]
            intro hmem
            exact absurd hmem hxk
          rw [hzero, integral_zero]
          positivity
      rw [hind_eq, hcomp, hfub]
      calc
        ∫ ω' : MultiEpochSample n b tMax s',
            (∫ η0 : EpochSample n b tMax,
              (stepGood k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (e.symm (η0, ω'))
                ∂(epochMeasure n b tMax)) ∂(multiEpochMeasure n b tMax s')
            ≤ ∫ _ : MultiEpochSample n b tMax s', (23 / 24 : ℝ) * delta
                ∂(multiEpochMeasure n b tMax s') :=
              integral_mono Integrable.of_finite (integrable_const _) hfiber
        _ = (23 / 24 : ℝ) * delta := by rw [integral_const, probReal_univ, one_smul]
    set allGood : Set (MultiEpochSample n b tMax (s' + 1)) := ⋂ k : Fin (s' + 1), stepGood k
    have hprob_all : 1 - 2 * ((s' + 1 : ℕ) : ℝ) * delta ≤ μs.real allGood := by
      have hcompl_eq : allGoodᶜ = ⋃ k : Fin (s' + 1), (stepGood k)ᶜ := by
        ext ω; simp [allGood]
      have hfail : μs.real allGoodᶜ ≤ 2 * ((s' + 1 : ℕ) : ℝ) * delta := by
        have huni : allGoodᶜ =
            ⋃ k ∈ (Finset.univ : Finset (Fin (s' + 1))), (stepGood k)ᶜ := by
          rw [hcompl_eq]
          simp
        rw [huni]
        have hmeas := measure_biUnion_finset_le (μ := μs) Finset.univ (fun k ↦ (stepGood k)ᶜ)
        have hfin : ∑ k : Fin (s' + 1), μs (stepGood k)ᶜ ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top μs _
        have hsum : μs.real (⋃ k ∈ (Finset.univ : Finset (Fin (s' + 1))), (stepGood k)ᶜ) ≤
            ∑ k : Fin (s' + 1), μs.real (stepGood k)ᶜ := by
          simp only [Measure.real_def]
          exact ((ENNReal.toReal_le_toReal (measure_ne_top μs _) hfin).mpr hmeas).trans_eq
            (ENNReal.toReal_sum fun k _ ↦ measure_ne_top μs _)
        have hsum_le : ∑ k : Fin (s' + 1), μs.real (stepGood k)ᶜ ≤
            ∑ _k : Fin (s' + 1), (23 / 24 : ℝ) * delta :=
          Finset.sum_le_sum fun k _ ↦ hstep_fail k
        calc
          μs.real (⋃ k ∈ (Finset.univ : Finset (Fin (s' + 1))), (stepGood k)ᶜ)
              ≤ ∑ _k : Fin (s' + 1), (23 / 24 : ℝ) * delta := hsum.trans hsum_le
          _ = ((s' + 1 : ℕ) : ℝ) * ((23 / 24 : ℝ) * delta) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ 2 * ((s' + 1 : ℕ) : ℝ) * delta := by
                have hnn : 0 ≤ ((s' + 1 : ℕ) : ℝ) * delta := by positivity
                linarith
      have hc := measureReal_compl (μ := μs) (Set.toFinite allGood).measurableSet
      rw [probReal_univ] at hc
      linarith
    refine hprob_all.trans (measureReal_mono fun ω hω ↦ ?_)
    have hR_nn : 0 ≤ R := by
      have hα : 1 ≤ alpha := hH x0 hx0 |>.1
      have hκ : 1 ≤ P.kappa := P.one_le_kappa
      have hlog0 : 20 < Real.log ((n : ℝ) / delta) :=
        (log_seven_implies_five hκ hα hδ0 hδ1 hn_thm4).1
      dsimp [R, c3]
      positivity
    have hind : ∀ m ≤ s' + 1,
        P.obj (outerIterate P H_oracle b eta tMax (s' + 1) x0 ω m) - P.obj xStar ≤
          R ^ m * (P.obj x0 - P.obj xStar) ∧
        outerIterate P H_oracle b eta tMax (s' + 1) x0 ω m ∈
          localNeighborhood P xStar (eps0 * eta) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [outerIterate_zero, pow_zero, one_mul]
        exact ⟨le_rfl, hx0⟩
      | succ k ih =>
        intro hk
        have hk_lt : k < s' + 1 := hk
        obtain ⟨ih_obj, ih_mem⟩ := ih hk_lt.le
        have hgk := Set.mem_iInter.mp hω ⟨k, hk_lt⟩ ih_mem
        rw [outerIterate_succ_of_lt P H_oracle b eta tMax (s' + 1) x0 ω hk_lt]
        refine ⟨?_, hgk.2⟩
        calc
          P.obj (innerIterate P (H_oracle (outerIterate P H_oracle b eta tMax (s' + 1) x0 ω k))
              eta (outerIterate P H_oracle b eta tMax (s' + 1) x0 ω k) (ω ⟨k, hk_lt⟩) tMax) -
              P.obj xStar
              ≤ R * (P.obj (outerIterate P H_oracle b eta tMax (s' + 1) x0 ω k) - P.obj xStar) :=
                hgk.1
          _ ≤ R * (R ^ k * (P.obj x0 - P.obj xStar)) := mul_le_mul_of_nonneg_left ih_obj hR_nn
          _ = R ^ (k + 1) * (P.obj x0 - P.obj xStar) := by ring
    exact (hind (s' + 1) le_rfl).1

/-- Multi-epoch local high-probability convergence across `s` outer epochs: scaling the per-epoch
failure budget to `δ / max s 1` yields a `1 - 2 * δ` probability bound with contraction factor
`c_3 κ α^2 (ln(n max(s, 1) / δ))^3 / n` per epoch. -/
theorem theorem5_final_result (P : FiniteSumProblem ι n)
    (H_oracle : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {xStar x0 : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax s : ℕ} (hb : 0 < b) (htMax_eq : tMax = n / b)
    {alpha eps0 eta delta : ℝ}
    (hH : ∀ x ∈ localNeighborhood P xStar (eps0 * eta), IsHessianApprox P alpha x (H_oracle x))
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hn_thm4 : (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 *
      (Real.log (2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * max (s : ℝ) 1 / delta)) ^ 7 <
        (n : ℝ))
    (hb_thm4 : (b : ℝ) < min
      ((n : ℝ) / (128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))))
      ((n : ℝ) / (500 * (Real.log ((n : ℝ) * max (s : ℝ) 1 / delta)) ^ 3)))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha *
      (32 * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) / (n : ℝ))
    (hx0 : x0 ∈ localNeighborhood P xStar (eps0 * eta)) :
    let c3 : ℝ := 6 * Real.exp 2 * 1280 * 32 ^ 2
    1 - 2 * delta ≤
      (multiEpochMeasure n b tMax s).real
        {ω : MultiEpochSample n b tMax s |
          P.obj (outerIterate P H_oracle b eta tMax s x0 ω s) - P.obj xStar ≤
            (c3 * P.kappa * alpha ^ 2 *
              (Real.log ((n : ℝ) * max (s : ℝ) 1 / delta)) ^ 3 / (n : ℝ)) ^ s *
              (P.obj x0 - P.obj xStar)} := by
  intro c3
  set δ' : ℝ := delta / max (s : ℝ) 1
  have hmax_ge1 : (1 : ℝ) ≤ max (s : ℝ) 1 := le_max_right _ _
  have hmax_pos : (0 : ℝ) < max (s : ℝ) 1 := by linarith
  have hδ'0 : 0 < δ' := div_pos hδ0 hmax_pos
  have hδ'1 : δ' ≤ 1 := (div_le_one hmax_pos).mpr (hδ1.trans hmax_ge1)
  have hdiv_eq1 : 2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 / δ' =
      2 * (400 * 1280 * 32 ^ 2 : ℝ) * P.kappa * alpha ^ 2 * max (s : ℝ) 1 / delta := by
    dsimp [δ']; field_simp [hmax_pos.ne', hδ0.ne']
  have hdiv_eq2 : (n : ℝ) / δ' = (n : ℝ) * max (s : ℝ) 1 / delta := by
    dsimp [δ']; field_simp [hmax_pos.ne', hδ0.ne']
  have hn' := hdiv_eq1.symm ▸ hn_thm4
  have hb' := hdiv_eq2.symm ▸ hb_thm4
  have hunion := theorem5_final_result_union P H_oracle hxStar hb htMax_eq (s := s)
    hH heps0 heps hδ'0 hδ'1 hn' hb' hη_eq hx0
  rw [hdiv_eq2] at hunion
  have hs_le : (s : ℝ) * δ' ≤ delta := by
    dsimp [δ']
    have hs_le_max : (s : ℝ) ≤ max (s : ℝ) 1 := le_max_left _ _
    rw [mul_div_assoc', div_le_iff₀ hmax_pos]
    exact (mul_le_mul_of_nonneg_right hs_le_max hδ0.le).trans_eq (mul_comm _ _)
  have hprob_le : 1 - 2 * delta ≤ 1 - 2 * (s : ℝ) * δ' := by linarith
  exact hprob_le.trans hunion

end LocalConvergenceProofs

end Papers.arxiv_2404_14758
