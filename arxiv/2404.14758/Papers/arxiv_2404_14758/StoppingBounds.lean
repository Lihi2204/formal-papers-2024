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

public import Papers.arxiv_2404_14758.MartingaleConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First and Non-First Stopping-Time Bounds (`arxiv-2404.14758`)

Formalizes Lemmas 10 and 11 (`\ref{first_stopping time}` and `\ref{nonfirst_stopping_time}`) of
`arXiv:2404.14758`:

1. `lemma10_first_stopping_time` (`Lemma \ref{first_stopping time}`): unconditional high-probability
   bound `‖Δ_{T_0}‖_H^2 ≤ 2 e^2 (κ α^2 γ / n) ‖Δ̃‖_H^2` (together with the `< tMax` stop
   refinement `‖Δ_{T_0}‖_H^2 < (κ α^2 γ / n) ‖Δ̃‖_H^2`) with probability at least `1 - δ (b / n)`.
2. `lemma11_nonfirst_stopping_time` (`Lemma \ref{nonfirst_stopping_time}`): conditional
   high-probability bound at any subsequent stopping time `T_{i+1}` given
   `‖Δ_{T_i}‖_H^2 < (κ α^2 γ / n) ‖Δ̃‖_H^2`, proved rigorously by partitioning on the exact
   stopping value `T_i = k` at filtration level `ℱ k`.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal RealInnerProductSpace
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2404_14758

section StoppingTimeBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

private lemma one_sub_rho_pow_two_tMax_le {n b tMax : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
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

/-- Strong form of the high-probability bound on the first stopping time `T_0`: with probability
at least `1 - δ (b / n)`, both `‖Δ_{T_0}‖_H^2 ≤ 2 e^2 (κ α^2 γ / n) ‖Δ̃‖_H^2` and, whenever
`T_0 < tMax`, `‖Δ_{T_0}‖_H^2 < (κ α^2 γ / n) ‖Δ̃‖_H^2`. -/
theorem lemma10_first_stopping_time_strong (P : FiniteSumProblem ι n)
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
    (hγ : 0 < gamma) (hγ1 : 1 ≤ gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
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
            2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2 ∧
          (stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 < tMax →
            P.localNorm xStar
                (innerIterate P Hhat eta xtilde ω
                  (stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0) - xStar) ^ 2 <
              (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                P.localNorm xStar (xtilde - xStar) ^ 2)} := by
  set rho := eta / (32 * Real.sqrt alpha)
  have hmul := theorem4_freedman_concentration_mul P hxStar hb hbn htMax hH heps0 heps heta0
    heta1 heta2 hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman hbg_ratio
    (rho := rho) rfl hxtilde 0
  have h1ρ := one_sub_rho_bounds hH.1 heta0 heta1.le rfl
  have hpow_end := one_sub_rho_pow_two_tMax_le P.n_pos hb hbn htMax_eq hH.1 P.kappa_pos heta0
    heta1.le hη_eq hbeta hβ_lower hγ1 rfl
  refine hmul.trans (measureReal_mono fun ω hω ↦ ?_)
  set T0 := stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0
  have hT0_spec := hω T0 (by rw [resumeTime_zero]; exact Nat.zero_le T0) le_rfl
  rw [resumeTime_zero, innerIterate_zero, Nat.sub_zero] at hT0_spec
  have hT0_le : T0 ≤ tMax := stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω 0
  have he2_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hsq_nn : 0 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 := sq_nonneg _
  rcases eq_or_lt_of_le hT0_le with hT0_eq | hT0_lt
  · have hbound : P.localNorm xStar (innerIterate P Hhat eta xtilde ω T0 - xStar) ^ 2 ≤
        2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          P.localNorm xStar (xtilde - xStar) ^ 2 := by
      rw [hT0_eq] at hT0_spec ⊢
      have h1 := mul_le_mul_of_nonneg_left hpow_end he2_nn
      have h2 := mul_le_mul_of_nonneg_right h1 hsq_nn
      exact hT0_spec.trans (h2.trans_eq (by ring))
    exact ⟨hbound, fun hlt ↦ absurd (hT0_eq.symm.trans_lt hlt) (lt_irrefl tMax)⟩
  · have hpow_le1 : (1 - rho) ^ (2 * T0) ≤ 1 := pow_le_one₀ h1ρ.1 h1ρ.2
    have hle_e2 : P.localNorm xStar (innerIterate P Hhat eta xtilde ω T0 - xStar) ^ 2 ≤
        Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hpow_le1 he2_nn
      have h2 := mul_le_mul_of_nonneg_right h1 hsq_nn
      linarith [hT0_spec]
    have hstop := stopPred_of_stoppingTime_lt P xStar Hhat eta xtilde alpha gamma ω 0 hT0_lt
    rw [stopPred_iff] at hstop
    have hlt_low : P.localNorm xStar (innerIterate P Hhat eta xtilde ω T0 - xStar) ^ 2 <
        (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 :=
      hstop.resolve_left (not_lt.mpr hle_e2)
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    have hα_pos : 0 ≤ alpha := by linarith [hH.1]
    have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
    have hupper : P.localNorm xStar (innerIterate P Hhat eta xtilde ω T0 - xStar) ^ 2 ≤
        2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          P.localNorm xStar (xtilde - xStar) ^ 2 := by
      have h1 : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          P.localNorm xStar (xtilde - xStar) ^ 2 ≤
          2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
            P.localNorm xStar (xtilde - xStar) ^ 2 := by
        nlinarith [mul_nonneg hc_nn hsq_nn]
      exact hlt_low.le.trans h1
    exact ⟨hupper, fun _ ↦ hlt_low⟩

/-- Unconditional high-probability bound at the first stopping time `T_0`:
`P(‖Δ_{T_0}‖_H^2 ≤ 2 e^2 (κ α^2 γ / n) ‖Δ̃‖_H^2) ≥ 1 - δ (b / n)`. -/
theorem lemma10_first_stopping_time (P : FiniteSumProblem ι n)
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
    (hγ : 0 < gamma) (hγ1 : 1 ≤ gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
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
            2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2} :=
  (lemma10_first_stopping_time_strong P hxStar hb hbn htMax htMax_eq hH heps0 heps heta0 heta1
    heta2 hη_eq hbeta hβ_lower hγ hγ1 hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman
    hbg_ratio hxtilde).trans (measureReal_mono fun _ hω ↦ hω.1)

private lemma measurableSet_stoppingTime_eq (P : FiniteSumProblem ι n)
    (xStar : EuclideanSpace ℝ ι) (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde : EuclideanSpace ℝ ι)
    {b tMax : ℕ} (alpha gamma : ℝ) (i k : ℕ) :
    MeasurableSet[epochFiltration n b tMax k]
      {ω : EpochSample n b tMax | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k} := by
  let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
  cases k with
  | zero =>
    have heq : {ω : EpochSample n b tMax |
          stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = 0} =
        {ω : EpochSample n b tMax | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ 0} := by
      ext ω; simp
    rw [heq]
    exact (measurableSet_resumeTime_and_stoppingTime P xStar Hhat eta xtilde alpha gamma i).2 0
  | succ m =>
    have heq : {ω : EpochSample n b tMax |
          stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = m + 1} =
        {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m + 1} \
          {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i ≤ m} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      omega
    rw [heq]
    have h1 := (measurableSet_resumeTime_and_stoppingTime (b := b) (tMax := tMax)
      P xStar Hhat eta xtilde alpha gamma i).2 (m + 1)
    have h0 := (epochFiltration n b tMax).mono (Nat.le_succ m) _
      ((measurableSet_resumeTime_and_stoppingTime (b := b) (tMax := tMax)
        P xStar Hhat eta xtilde alpha gamma i).2 m)
    exact h1.diff h0

private lemma lemma11_cond_aux (P : FiniteSumProblem ι n)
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
    (i : ℕ) (E : Set (EpochSample n b tMax))
    (hE_meas : ∀ k < tMax, MeasurableSet[epochFiltration n b tMax k]
      (E ∩ {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k}))
    (hE_lo : ∀ ω ∈ E, P.localNorm xStar (innerIterate P Hhat eta xtilde ω
        (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
      (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hE_ne : epochMeasure n b tMax E ≠ 0) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      ((epochMeasure n b tMax)[|E]).real
        {ω : EpochSample n b tMax |
          P.localNorm xStar
              (innerIterate P Hhat eta xtilde ω
                (stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 ≤
            2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2} := by
  set μ := epochMeasure n b tMax
  set ℱ := epochFiltration n b tMax
  set rho := eta / (32 * Real.sqrt alpha)
  have h1ρ := one_sub_rho_bounds hH.1 heta0 heta1.le rfl
  set G : Set (EpochSample n b tMax) :=
    {ω : EpochSample n b tMax |
      P.localNorm xStar
          (innerIterate P Hhat eta xtilde ω
            (stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 ≤
        2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
          P.localNorm xStar (xtilde - xStar) ^ 2}
  let A : ℕ → Set (EpochSample n b tMax) := fun k ↦
    E ∩ {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k}
  have hDisj : (Finset.range (tMax + 1) : Set ℕ).PairwiseDisjoint A := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hE_union : E = ⋃ k ∈ Finset.range (tMax + 1), A k := by
    ext ω
    simp only [A, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · intro hω
      refine ⟨stoppingTime P xStar Hhat eta xtilde alpha gamma ω i, ?_, hω, rfl⟩
      exact Nat.lt_succ_of_le (stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω i)
    · rintro ⟨k, _, hω, _⟩
      exact hω
  have hEG_union : E ∩ G = ⋃ k ∈ Finset.range (tMax + 1), (A k ∩ G) := by
    rw [hE_union, Set.iUnion₂_inter]
  have hDisj_G : (Finset.range (tMax + 1) : Set ℕ).PairwiseDisjoint (fun k ↦ A k ∩ G) :=
    hDisj.mono fun _ ↦ Set.inter_subset_left
  have hpiece : ∀ k ∈ Finset.range (tMax + 1),
      (1 - delta * ((b : ℝ) / (n : ℝ))) * μ.real (A k) ≤ μ.real (A k ∩ G) := by
    intro k hk_range
    by_cases hAk_ne : μ (A k) = 0
    · have hr0 : μ.real (A k) = 0 := by simp [Measure.real_def, hAk_ne]
      rw [hr0, mul_zero]
      exact measureReal_nonneg
    · have hk_le : k ≤ tMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
      rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
      · have hsub : A k ⊆ G := by
          intro ω hω
          have hTi : stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = tMax :=
            hω.2.trans hk_eq
          have hLi1 : resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) = tMax := by
            rw [resumeTime_succ, hTi, firstAfter_self_eq]
          have hTi1 : stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) = tMax := by
            rw [stoppingTime_succ, hLi1, firstAfter_self_eq]
          change P.localNorm xStar (innerIterate P Hhat eta xtilde ω
              (stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 ≤
            2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2
          rw [hTi1]
          have hlo := hE_lo ω hω.1
          rw [hTi] at hlo
          have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
          have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
          have hα_nn : 0 ≤ alpha := by linarith [hH.1]
          have hc_nn : 0 ≤ P.kappa * alpha ^ 2 * gamma / (n : ℝ) := by positivity
          have hsq_nn : 0 ≤ P.localNorm xStar (xtilde - xStar) ^ 2 := sq_nonneg _
          nlinarith [mul_nonneg hc_nn hsq_nn]
        rw [Set.inter_eq_left.mpr hsub]
        have hfac : 1 - delta * ((b : ℝ) / (n : ℝ)) ≤ 1 := by
          have : 0 ≤ delta * ((b : ℝ) / (n : ℝ)) := by positivity
          linarith
        exact mul_le_of_le_one_left measureReal_nonneg hfac
      · have hAk_meas : MeasurableSet[ℱ k] (A k) := hE_meas k hk_lt
        have hAk_amb : MeasurableSet (A k) := (ℱ.le k) _ hAk_meas
        have hAk_le_Li1 : ∀ ω ∈ A k,
            k ≤ resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) := by
          intro ω hω
          rw [← hω.2]
          exact stoppingTime_le_resumeTime_succ P xStar Hhat eta xtilde alpha gamma ω i
        have hcond := theorem4_freedman_concentration_cond_mul P hxStar hb hbn htMax hH heps0 heps
          heta0 heta1 heta2 hη_eq hbeta hγ hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman
          hbg_ratio (rho := rho) rfl hxtilde (i + 1) k hAk_meas hAk_ne hAk_le_Li1
        set Gcond : Set (EpochSample n b tMax) :=
          {ω : EpochSample n b tMax |
            (∀ j ∈ Finset.Ico k tMax, goodNoiseAt P xStar Hhat eta xtilde delta j ω) ∧
              ∀ m : ℕ, resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) ≤ m →
                m ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1) →
                P.localNorm xStar (innerIterate P Hhat eta xtilde ω m - xStar) ^ 2 ≤
                  Real.exp 2 *
                    (1 - rho) ^ (2 * (m - resumeTime P xStar Hhat eta xtilde alpha gamma ω
                      (i + 1))) *
                    P.localNorm xStar
                      (innerIterate P Hhat eta xtilde ω
                        (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2}
        have hsub : A k ∩ Gcond ⊆ A k ∩ G := by
          rintro ω ⟨hωA, hnoise, hseg⟩
          refine ⟨hωA, ?_⟩
          have hTi_lt : stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax := by
            rw [hωA.2]; exact hk_lt
          have hTi_lo := hE_lo ω hωA.1
          have hnoise_Ti : ∀ j ∈ Finset.Ico
              (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) tMax,
              goodNoiseAt P xStar Hhat eta xtilde delta j ω := by
            intro j hj
            rw [hωA.2] at hj
            exact hnoise j hj
          have hres := (pathwise_resume_bound_of_lt P hxStar hb hbn htMax hH heps0 heps heta0
            heta1 hη_eq hbeta hγ hδ0 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde
            hTi_lt hTi_lo hnoise_Ti).2
          have hT1 := hseg (stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1))
            (resumeTime_le_stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) le_rfl
          have hpow_le1 : (1 - rho) ^ (2 * (stoppingTime P xStar Hhat eta xtilde alpha gamma ω
              (i + 1) - resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1))) ≤ 1 :=
            pow_le_one₀ h1ρ.1 h1ρ.2
          have he2_nn : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
          have hLi1_nn : 0 ≤ P.localNorm xStar (innerIterate P Hhat eta xtilde ω
              (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 :=
            sq_nonneg _
          have hstep1 : Real.exp 2 * (1 - rho) ^ (2 * (stoppingTime P xStar Hhat eta xtilde alpha
              gamma ω (i + 1) - resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1))) *
              P.localNorm xStar (innerIterate P Hhat eta xtilde ω
                (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 ≤
              Real.exp 2 * (2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                P.localNorm xStar (xtilde - xStar) ^ 2) := by
            calc
              Real.exp 2 * (1 - rho) ^ (2 * (stoppingTime P xStar Hhat eta xtilde alpha gamma ω
                  (i + 1) - resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1))) *
                  P.localNorm xStar (innerIterate P Hhat eta xtilde ω
                    (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2
                  ≤ Real.exp 2 * 1 * P.localNorm xStar (innerIterate P Hhat eta xtilde ω
                      (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le1 he2_nn) hLi1_nn
              _ = Real.exp 2 * P.localNorm xStar (innerIterate P Hhat eta xtilde ω
                    (resumeTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 := by
                  rw [mul_one]
              _ ≤ Real.exp 2 * (2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                    P.localNorm xStar (xtilde - xStar) ^ 2) :=
                  mul_le_mul_of_nonneg_left hres he2_nn
          exact hT1.trans (hstep1.trans_eq (by ring))
        have hcond_eq : (μ[|A k]).real Gcond =
            (μ.real (A k))⁻¹ * μ.real (A k ∩ Gcond) := by
          rw [Measure.real_def, ProbabilityTheory.cond_apply hAk_amb, ENNReal.toReal_mul,
            ENNReal.toReal_inv, Measure.real_def, Measure.real_def]
        have hcond_G : (μ[|A k]).real Gcond ≤ (μ.real (A k))⁻¹ * μ.real (A k ∩ G) := by
          rw [hcond_eq]
          exact mul_le_mul_of_nonneg_left (measureReal_mono hsub)
            (inv_nonneg.mpr measureReal_nonneg)
        have hAk_pos : 0 < μ.real (A k) :=
          ENNReal.toReal_pos hAk_ne (measure_ne_top μ (A k))
        have hle := hcond.trans hcond_G
        have hmul := mul_le_mul_of_nonneg_right hle hAk_pos.le
        refine hmul.trans_eq ?_
        field_simp [hAk_pos.ne']
  have hsum_E : μ.real E = ∑ k ∈ Finset.range (tMax + 1), μ.real (A k) := by
    rw [hE_union, Measure.real_def,
      measure_biUnion_finset hDisj (fun _ _ ↦ (Set.toFinite _).measurableSet),
      ENNReal.toReal_sum fun k _ ↦ measure_ne_top μ (A k)]
    rfl
  have hsum_EG : μ.real (E ∩ G) = ∑ k ∈ Finset.range (tMax + 1), μ.real (A k ∩ G) := by
    rw [hEG_union, Measure.real_def,
      measure_biUnion_finset hDisj_G (fun _ _ ↦ (Set.toFinite _).measurableSet),
      ENNReal.toReal_sum fun k _ ↦ measure_ne_top μ (A k ∩ G)]
    rfl
  have htotal : (1 - delta * ((b : ℝ) / (n : ℝ))) * μ.real E ≤ μ.real (E ∩ G) := by
    rw [hsum_E, hsum_EG, Finset.mul_sum]
    exact Finset.sum_le_sum hpiece
  have hE_pos : 0 < μ.real E := ENNReal.toReal_pos hE_ne (measure_ne_top μ E)
  have hE_meas_amb : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [Measure.real_def, ProbabilityTheory.cond_apply hE_meas_amb, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def]
  rw [← div_eq_inv_mul, le_div_iff₀ hE_pos]
  exact htotal

/-- Conditional high-probability bound at any subsequent stopping time `T_{i+1}` given
`‖Δ_{T_i}‖_H^2 < (κ α^2 γ / n) ‖Δ̃‖_H^2`. -/
theorem lemma11_nonfirst_stopping_time (P : FiniteSumProblem ι n)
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
    (i : ℕ)
    (hEi_ne : epochMeasure n b tMax
      {ω : EpochSample n b tMax |
        P.localNorm xStar
            (innerIterate P Hhat eta xtilde ω
              (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} ≠
      0) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      ((epochMeasure n b tMax)[|{ω : EpochSample n b tMax |
          P.localNorm xStar
              (innerIterate P Hhat eta xtilde ω
                (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
            (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2}]).real
        {ω : EpochSample n b tMax |
          P.localNorm xStar
              (innerIterate P Hhat eta xtilde ω
                (stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 ≤
            2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2} := by
  refine lemma11_cond_aux P hxStar hb hbn htMax hH heps0 heps heta0 heta1 heta2 hη_eq hbeta hγ
    hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman hbg_ratio hxtilde i _ ?_
    (fun _ hω ↦ hω) hEi_ne
  intro k _
  let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
  have hSk : MeasurableSet
      {ω : EpochSample n b tMax | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k} :=
    measurableSet_stoppingTime_eq P xStar Hhat eta xtilde alpha gamma i k
  have hxk : StronglyMeasurable[epochFiltration n b tMax k]
      (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω k) :=
    stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k
  have hmeas_sq : Measurable
      (fun ω : EpochSample n b tMax ↦
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2) :=
    ((continuous_localNorm_sub_sq P xStar).comp_stronglyMeasurable hxk).measurable
  have hlt : MeasurableSet
      {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} :=
    hmeas_sq measurableSet_Iio
  have heq : {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω
          (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} ∩
        {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k} =
      {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} ∩
        {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
  rw [heq]
  exact hlt.inter hSk

/-- Refined conditional bound at `T_{i+1}` conditioned on the stopping event
`ℰ_i := {T_i < tMax ∧ ‖Δ_{T_i}‖_H^2 < (κ α^2 γ / n) ‖Δ̃‖_H^2}`. -/
theorem lemma11_nonfirst_stopping_time_lt (P : FiniteSumProblem ι n)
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
    (i : ℕ)
    (hEi_ne : epochMeasure n b tMax
      {ω : EpochSample n b tMax |
        stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax ∧
          P.localNorm xStar
              (innerIterate P Hhat eta xtilde ω
                (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
            (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} ≠
      0) :
    1 - delta * ((b : ℝ) / (n : ℝ)) ≤
      ((epochMeasure n b tMax)[|{ω : EpochSample n b tMax |
          stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax ∧
            P.localNorm xStar
                (innerIterate P Hhat eta xtilde ω
                  (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
              (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
                P.localNorm xStar (xtilde - xStar) ^ 2}]).real
        {ω : EpochSample n b tMax |
          P.localNorm xStar
              (innerIterate P Hhat eta xtilde ω
                (stoppingTime P xStar Hhat eta xtilde alpha gamma ω (i + 1)) - xStar) ^ 2 ≤
            2 * Real.exp 2 * (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) *
              P.localNorm xStar (xtilde - xStar) ^ 2} := by
  refine lemma11_cond_aux P hxStar hb hbn htMax hH heps0 heps heta0 heta1 heta2 hη_eq hbeta hγ
    hδ0 hδ1 hlog hγ_lower hn_kap hn_freedman hb_freedman hbg_ratio hxtilde i _ ?_
    (fun _ hω ↦ hω.2) hEi_ne
  intro k hk_lt
  let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
  have hSk : MeasurableSet
      {ω : EpochSample n b tMax | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k} :=
    measurableSet_stoppingTime_eq P xStar Hhat eta xtilde alpha gamma i k
  have hxk : StronglyMeasurable[epochFiltration n b tMax k]
      (fun ω : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω k) :=
    stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k
  have hmeas_sq : Measurable
      (fun ω : EpochSample n b tMax ↦
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2) :=
    ((continuous_localNorm_sub_sq P xStar).comp_stronglyMeasurable hxk).measurable
  have hlt : MeasurableSet
      {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} :=
    hmeas_sq measurableSet_Iio
  have heq : {ω : EpochSample n b tMax |
        stoppingTime P xStar Hhat eta xtilde alpha gamma ω i < tMax ∧
          P.localNorm xStar (innerIterate P Hhat eta xtilde ω
            (stoppingTime P xStar Hhat eta xtilde alpha gamma ω i) - xStar) ^ 2 <
            (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} ∩
        {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k} =
      {ω : EpochSample n b tMax |
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2} ∩
        {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω i = k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1.2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2 ▸ hk_lt, h2.symm ▸ h1⟩, h2⟩⟩
  rw [heq]
  exact hlt.inter hSk

end StoppingTimeBounds

end Papers.arxiv_2404_14758
