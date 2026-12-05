module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "An Optimal Selection
   Problem Associated with the Poisson Process", arXiv:2406.15616,
   https://arxiv.org/abs/2406.15616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15616.Hypergeometric
public import Papers.arxiv_2406_15616.OptimalStopping
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamDeriv
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Basic

/-!
# The Poisson Prior and Karamata–Stirling Critical Root Equation

This module formalizes the Poisson prior, posterior conditioning, Karamata–Stirling success
profile, conditional zero- and one-success rewards, and existence/uniqueness of the critical
roots from Section 4 ("The Poisson Prior", `CZ_20240918v1.tex` lines 269–311) of Zakaria Derbazi,
*An Optimal Selection Problem Associated with the Poisson Process* (`arXiv:2406.15616v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_15616.poissonPrior`, `Papers.arxiv_2406_15616.poissonPrior_nonneg`,
  `Papers.arxiv_2406_15616.poissonPrior_pos`, `Papers.arxiv_2406_15616.summable_poissonPrior`,
  `Papers.arxiv_2406_15616.tsum_poissonPrior`,
  `Papers.arxiv_2406_15616.summable_choose_mul_poissonPrior`,
  `Papers.arxiv_2406_15616.posteriorNorm_poissonPrior`,
  `Papers.arxiv_2406_15616.posteriorMass_poissonPrior`.
* `Papers.arxiv_2406_15616.karamataStirlingProfile`,
  `Papers.arxiv_2406_15616.karamataStirlingProfile_pos`,
  `Papers.arxiv_2406_15616.karamataStirlingProfile_le_one`,
  `Papers.arxiv_2406_15616.karamataStirlingProfile_lt_one`,
  `Papers.arxiv_2406_15616.karamataStirlingProfile_one`,
  `Papers.arxiv_2406_15616.zeroSuccessProb_karamataStirling`,
  `Papers.arxiv_2406_15616.oneSuccessProb_karamataStirling`,
  `Papers.arxiv_2406_15616.oneSuccessProb_karamataStirling_digamma`.
* `Papers.arxiv_2406_15616.poissonSuccessPGF`,
  `Papers.arxiv_2406_15616.poissonSuccessPGF_eq_tsum`,
  `Papers.arxiv_2406_15616.poissonSuccessPGF_eq_kummer_neg`,
  `Papers.arxiv_2406_15616.hasDerivAt_poissonSuccessPGF`,
  `Papers.arxiv_2406_15616.condZeroSuccess_poissonPrior_karamataStirling`,
  `Papers.arxiv_2406_15616.condOneSuccess_poissonPrior_karamataStirling`.
* `Papers.arxiv_2406_15616.kummerRootEquation`,
  `Papers.arxiv_2406_15616.kummerLogDerivRatio`,
  `Papers.arxiv_2406_15616.kummerLogDerivRatio_zero`,
  `Papers.arxiv_2406_15616.strictMonoOn_kummerLogDerivRatio`,
  `Papers.arxiv_2406_15616.continuousOn_kummerLogDerivRatio`,
  `Papers.arxiv_2406_15616.tendsto_kummerLogDerivRatio_atTop`,
  `Papers.arxiv_2406_15616.existsUnique_kummerCriticalRoot`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot_pos`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot_spec`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot_unique`,
  `Papers.arxiv_2406_15616.myopicCutoff_poissonPrior_karamataStirling`.

## Source correspondence

* `CZ_20240918v1.tex` (`arXiv:2406.15616v1`, lines 269–311):
  - `\eqref{x=(1-t)}` and Poisson posterior: `poissonPrior`, `posteriorNorm_poissonPrior`,
    `posteriorMass_poissonPrior`.
  - `\eqref{profile}`, `\eqref{s0}`, `\eqref{s0sm}` under Karamata–Stirling:
    `karamataStirlingProfile`, `zeroSuccessProb_karamataStirling`,
    `oneSuccessProb_karamataStirling`, `oneSuccessProb_karamataStirling_digamma`.
  - Success PGF and conditional rewards `\eqref{S0}`, `\eqref{S1}`: `poissonSuccessPGF`,
    `poissonSuccessPGF_eq_tsum`, `poissonSuccessPGF_eq_kummer_neg`,
    `hasDerivAt_poissonSuccessPGF`, `condZeroSuccess_poissonPrior_karamataStirling`,
    `condOneSuccess_poissonPrior_karamataStirling`.
  - `\eqref{root.eqn.poi}` and `\eqref{a-alpha}`: `kummerRootEquation`, `kummerLogDerivRatio`,
    `existsUnique_kummerCriticalRoot`, `kummerCriticalRoot`,
    `myopicCutoff_poissonPrior_karamataStirling`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_15616

open Filter Finset Polynomial Set
open scoped Nat Topology

/-! ### Poisson Prior and Posterior (`\eqref{x=(1-t)}`) -/

/-- Poisson probability mass function `\pi_n = e^{-\lambda} \lambda^n / n!` with rate `\lambda`. -/
@[expose] def poissonPrior (lam : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ n / (n ! : ℝ)

/-- Unfolding lemma for `poissonPrior`. -/
theorem poissonPrior_def (lam : ℝ) (n : ℕ) :
    poissonPrior lam n = Real.exp (-lam) * lam ^ n / (n ! : ℝ) := rfl

/-- Nonnegativity of `poissonPrior lam n` when `0 ≤ lam`. -/
theorem poissonPrior_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    0 ≤ poissonPrior lam n := by
  dsimp [poissonPrior]
  positivity

/-- Strict positivity of `poissonPrior lam n` when `0 < lam`. -/
theorem poissonPrior_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < poissonPrior lam n := by
  dsimp [poissonPrior]
  positivity

/-- Exponential power series sum `∑' n, x ^ n / n! = Real.exp x` on `ℝ`. -/
private theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp x

/-- The Poisson prior masses sum to `1` for every `lam : ℝ`. -/
theorem hasSum_poissonPrior (lam : ℝ) : HasSum (poissonPrior lam) 1 := by
  have h := (hasSum_pow_div_factorial lam).mul_left (Real.exp (-lam))
  have hexp : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hexp] at h
  refine h.congr_fun fun n ↦ ?_
  dsimp [poissonPrior]
  ring

/-- Summability of `poissonPrior lam` for all `lam : ℝ`. -/
theorem summable_poissonPrior (lam : ℝ) : Summable (poissonPrior lam) :=
  (hasSum_poissonPrior lam).summable

/-- Total probability mass `∑' n, poissonPrior lam n = 1`. -/
theorem tsum_poissonPrior (lam : ℝ) : ∑' n : ℕ, poissonPrior lam n = 1 :=
  (hasSum_poissonPrior lam).tsum_eq

private theorem choose_mul_poissonPrior_eq (lam : ℝ) (k j : ℕ) :
    (Nat.choose (k + j) k : ℝ) * poissonPrior lam (k + j) =
      (Real.exp (-lam) * lam ^ k / (k ! : ℝ)) * (lam ^ j / (j ! : ℝ)) := by
  have hcho_nat : Nat.choose (k + j) k * k ! * j ! = (k + j)! := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
  have hcho : (Nat.choose (k + j) k : ℝ) * (k ! : ℝ) * (j ! : ℝ) = ((k + j)! : ℝ) := by
    exact_mod_cast hcho_nat
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hkj_ne : ((k + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + j).factorial_ne_zero
  dsimp [poissonPrior]
  rw [pow_add]
  calc
    (Nat.choose (k + j) k : ℝ) * (Real.exp (-lam) * (lam ^ k * lam ^ j) / ((k + j)! : ℝ))
      = ((Nat.choose (k + j) k : ℝ) * (k ! : ℝ) * (j ! : ℝ)) *
          (Real.exp (-lam) * lam ^ k * lam ^ j) / ((k ! : ℝ) * (j ! : ℝ) * ((k + j)! : ℝ)) := by
          field_simp [hk_ne, hj_ne, hkj_ne]
    _ = ((k + j)! : ℝ) * (Real.exp (-lam) * lam ^ k * lam ^ j) /
          ((k ! : ℝ) * (j ! : ℝ) * ((k + j)! : ℝ)) := by
          rw [hcho]
    _ = (Real.exp (-lam) * lam ^ k / (k ! : ℝ)) * (lam ^ j / (j ! : ℝ)) := by
          field_simp [hk_ne, hj_ne, hkj_ne]

/-- Summability of the binomial-weighted Poisson prior series
`j ↦ \binom{k + j}{k} \pi_{k + j}`. -/
theorem summable_choose_mul_poissonPrior (lam : ℝ) (k : ℕ) :
    Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * poissonPrior lam (k + j)) := by
  have h := ((hasSum_pow_div_factorial lam).summable).mul_left
    (Real.exp (-lam) * lam ^ k / (k ! : ℝ))
  refine h.congr fun j ↦ (choose_mul_poissonPrior_eq lam k j).symm

private theorem tsum_choose_mul_poissonPrior_mul_pow (lam : ℝ) (k : ℕ) (t : ℝ) :
    (∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * poissonPrior lam (k + j) * (1 - t) ^ j) =
      Real.exp (-lam * t) * lam ^ k / (k ! : ℝ) := by
  have h := (hasSum_pow_div_factorial ((1 - t) * lam)).mul_left
    (Real.exp (-lam) * lam ^ k / (k ! : ℝ))
  have hterm : (fun j : ℕ ↦
      (Real.exp (-lam) * lam ^ k / (k ! : ℝ)) * (((1 - t) * lam) ^ j / (j ! : ℝ))) =
      fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * poissonPrior lam (k + j) * (1 - t) ^ j := by
    ext j
    rw [choose_mul_poissonPrior_eq, mul_pow]
    ring
  rw [hterm] at h
  rw [h.tsum_eq]
  have hexp : Real.exp (-lam) * Real.exp ((1 - t) * lam) = Real.exp (-lam * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-lam) * lam ^ k / (k ! : ℝ)) * Real.exp ((1 - t) * lam)
      = (Real.exp (-lam) * Real.exp ((1 - t) * lam)) * lam ^ k / (k ! : ℝ) := by ring
    _ = Real.exp (-lam * t) * lam ^ k / (k ! : ℝ) := by rw [hexp]

/-- Closed-form posterior normalization factor `f_k(t)` under a Poisson prior of rate `lam`. -/
theorem posteriorNorm_poissonPrior {lam t : ℝ} (_hlam : 0 < lam) (_ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    posteriorNorm (poissonPrior lam) k t = (Real.exp (-lam * t) * lam ^ k / (k ! : ℝ))⁻¹ := by
  rw [posteriorNorm_def, tsum_choose_mul_poissonPrior_mul_pow]

/-- Stationarity of increments: given `N_t = k` under a Poisson prior of rate `lam`, the
posterior distribution of `N - k` is Poisson with rescaled intensity `(1 - t) * lam`. -/
theorem posteriorMass_poissonPrior {lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k j : ℕ) :
    posteriorMass (poissonPrior lam) k t j = poissonPrior ((1 - t) * lam) j := by
  have hpre_pos : 0 < Real.exp (-lam * t) * lam ^ k / (k ! : ℝ) := by positivity
  rw [posteriorMass_def, posteriorNorm_poissonPrior hlam ht k, mul_assoc]
  have hexp : Real.exp (-lam) = Real.exp (-lam * t) * Real.exp (-((1 - t) * lam)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfac :
      (Nat.choose (k + j) k : ℝ) * poissonPrior lam (k + j) * (1 - t) ^ j =
        (Real.exp (-lam * t) * lam ^ k / (k ! : ℝ)) * poissonPrior ((1 - t) * lam) j := by
    rw [choose_mul_poissonPrior_eq, hexp, poissonPrior, mul_pow]
    ring
  rw [mul_assoc ((Real.exp (-lam * t) * lam ^ k / (k ! : ℝ))⁻¹),
    ← mul_assoc (Nat.choose (k + j) k : ℝ), hfac, inv_mul_cancel_left₀ hpre_pos.ne']

/-! ### Karamata–Stirling Success Profile (`\eqref{profile}`) -/

/-- Karamata–Stirling success profile `p_k = \theta / (\theta + k - 1)` for `k \ge 1`. -/
@[expose] def karamataStirlingProfile (theta : ℝ) (k : ℕ) : ℝ :=
  theta / (theta + (k : ℝ) - 1)

/-- Unfolding lemma for `karamataStirlingProfile`. -/
theorem karamataStirlingProfile_def (theta : ℝ) (k : ℕ) :
    karamataStirlingProfile theta k = theta / (theta + (k : ℝ) - 1) := rfl

/-- Strict positivity of `karamataStirlingProfile theta k` for `0 < theta` and `1 ≤ k`. -/
theorem karamataStirlingProfile_pos {theta : ℝ} (htheta : 0 < theta) {k : ℕ} (hk : 1 ≤ k) :
    0 < karamataStirlingProfile theta k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  dsimp [karamataStirlingProfile]
  exact div_pos htheta (by linarith)

/-- Upper bound `karamataStirlingProfile theta k ≤ 1` for `0 < theta` and `1 ≤ k`. -/
theorem karamataStirlingProfile_le_one {theta : ℝ} (htheta : 0 < theta) {k : ℕ} (hk : 1 ≤ k) :
    karamataStirlingProfile theta k ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  dsimp [karamataStirlingProfile]
  rw [div_le_one (by linarith)]
  linarith

/-- Strict upper bound `karamataStirlingProfile theta k < 1` for `0 < theta` and `2 ≤ k`. -/
theorem karamataStirlingProfile_lt_one {theta : ℝ} (htheta : 0 < theta) {k : ℕ} (hk : 2 ≤ k) :
    karamataStirlingProfile theta k < 1 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  dsimp [karamataStirlingProfile]
  rw [div_lt_one (by linarith)]
  linarith

/-- Specialization `\theta = 1` recovers the classical best-choice profile `p_k = 1 / k`. -/
theorem karamataStirlingProfile_one (k : ℕ) :
    karamataStirlingProfile 1 k = 1 / (k : ℝ) := by
  dsimp [karamataStirlingProfile]
  ring

private theorem ascPochhammer_eval_eq_prod (x : ℝ) (j : ℕ) :
    (ascPochhammer ℝ j).eval x = ∏ i ∈ Finset.range j, (x + (i : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private theorem one_sub_karamataStirling_add {theta : ℝ} (htheta : 0 < theta) (k i : ℕ) :
    1 - karamataStirlingProfile theta (k + 1 + i) =
      ((k : ℝ) + (i : ℝ)) / ((k : ℝ) + theta + (i : ℝ)) := by
  have hden : 0 < theta + ((k + 1 + i : ℕ) : ℝ) - 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) i]
  dsimp [karamataStirlingProfile]
  rw [one_sub_div hden.ne']
  push_cast
  congr 1 <;> ring

private theorem karamataStirling_odds_add {theta : ℝ} (htheta : 0 < theta) {k : ℕ} (hk : 1 ≤ k)
    (i : ℕ) :
    karamataStirlingProfile theta (k + 1 + i) /
        (1 - karamataStirlingProfile theta (k + 1 + i)) =
      theta * (1 / ((k : ℝ) + (i : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hki_ne : (k : ℝ) + (i : ℝ) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hkti_ne : (k : ℝ) + theta + (i : ℝ) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [one_sub_karamataStirling_add htheta k i]
  dsimp [karamataStirlingProfile]
  have hden : theta + ((k + 1 + i : ℕ) : ℝ) - 1 = (k : ℝ) + theta + (i : ℝ) := by
    push_cast; ring
  rw [hden]
  field_simp [hki_ne, hkti_ne]

/-- Rising-factorial formula for the zero-success probability `s_0(k + 1, k + j)` under the
Karamata–Stirling profile. -/
theorem zeroSuccessProb_karamataStirling {theta : ℝ} (htheta : 0 < theta) (k j : ℕ) :
    zeroSuccessProb (karamataStirlingProfile theta) (k + 1) (k + j) =
      (ascPochhammer ℝ j).eval (k : ℝ) / (ascPochhammer ℝ j).eval ((k : ℝ) + theta) := by
  rw [zeroSuccessProb_def, ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_nbij (fun m : ℕ ↦ m - (k + 1)) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
    (fun i hi ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_Icc] at hm
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    dsimp only at h
    omega
  · simp only [Finset.mem_coe, Finset.mem_range] at hi
    refine ⟨k + 1 + i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
    dsimp only
    omega
  · simp only [Finset.mem_Icc] at hm
    have hm_eq : k + 1 + (m - (k + 1)) = m := by omega
    conv_lhs => rw [← hm_eq]
    exact one_sub_karamataStirling_add htheta k (m - (k + 1))

/-- Rising-factorial and harmonic-sum formula for the one-success probability `s_1(k + 1, k + j)`
under the Karamata–Stirling profile. -/
theorem oneSuccessProb_karamataStirling {theta : ℝ} (htheta : 0 < theta) {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) :
    oneSuccessProb (karamataStirlingProfile theta) (k + 1) (k + j) =
      theta * ((ascPochhammer ℝ j).eval (k : ℝ) / (ascPochhammer ℝ j).eval ((k : ℝ) + theta)) *
        ∑ i ∈ Finset.range j, (1 / ((k : ℝ) + (i : ℝ))) := by
  rw [oneSuccessProb_def, zeroSuccessProb_karamataStirling htheta k j,
    mul_assoc theta, mul_left_comm theta]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun m : ℕ ↦ m - (k + 1)) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
    (fun i hi ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_Icc] at hm
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    dsimp only at h
    omega
  · simp only [Finset.mem_coe, Finset.mem_range] at hi
    refine ⟨k + 1 + i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
    dsimp only
    omega
  · simp only [Finset.mem_Icc] at hm
    have hm_eq : k + 1 + (m - (k + 1)) = m := by omega
    conv_lhs => rw [← hm_eq]
    exact karamataStirling_odds_add htheta hk (m - (k + 1))

/-- Digamma form of `oneSuccessProb_karamataStirling`. -/
theorem oneSuccessProb_karamataStirling_digamma {theta : ℝ} (htheta : 0 < theta) {k : ℕ}
    (hk : 1 ≤ k) (j : ℕ) :
    oneSuccessProb (karamataStirlingProfile theta) (k + 1) (k + j) =
      theta * ((ascPochhammer ℝ j).eval (k : ℝ) / (ascPochhammer ℝ j).eval ((k : ℝ) + theta)) *
        (Real.digamma ((k : ℝ) + j) - Real.digamma (k : ℝ)) := by
  rw [oneSuccessProb_karamataStirling htheta hk j,
    ← Real.sum_inv_add_eq_digamma_sub (Nat.cast_pos.mpr hk) j]
  simp only [one_div]

/-! ### Success PGF and Conditional Success Rewards (`\eqref{S0}`, `\eqref{S1}`) -/

/-- Probability generating function `z ↦ e^{-x} M(k + \theta z, k + \theta, x)` of the number of
successes after state `(t, k)` under a Poisson prior with remaining intensity `x = (1 - t) \lambda`
and Karamata–Stirling parameter `\theta`. -/
@[expose] def poissonSuccessPGF (k : ℕ) (theta x z : ℝ) : ℝ :=
  Real.exp (-x) * Real.kummerM ((k : ℝ) + theta * z) ((k : ℝ) + theta) x

/-- Unfolding lemma for `poissonSuccessPGF`. -/
theorem poissonSuccessPGF_def (k : ℕ) (theta x z : ℝ) :
    poissonSuccessPGF k theta x z =
      Real.exp (-x) * Real.kummerM ((k : ℝ) + theta * z) ((k : ℝ) + theta) x := rfl

/-- Power-series expansion of `poissonSuccessPGF` when `0 < k + theta`. -/
theorem poissonSuccessPGF_eq_tsum {k : ℕ} {theta : ℝ} (hkt : 0 < (k : ℝ) + theta) (x z : ℝ) :
    poissonSuccessPGF k theta x z =
      Real.exp (-x) *
        ∑' j : ℕ, ((ascPochhammer ℝ j).eval ((k : ℝ) + theta * z) /
          (ascPochhammer ℝ j).eval ((k : ℝ) + theta)) * (x ^ j / (j ! : ℝ)) := by
  rw [poissonSuccessPGF, kummerM_eq_tsum_pochhammer _ hkt x]

/-- Kummer transformation form `M(\theta - \theta z, k + \theta, -x)` of
`poissonSuccessPGF`. -/
theorem poissonSuccessPGF_eq_kummer_neg {k : ℕ} {theta : ℝ} (hkt : 0 < (k : ℝ) + theta)
    (x z : ℝ) :
    poissonSuccessPGF k theta x z =
      Real.kummerM (theta - theta * z) ((k : ℝ) + theta) (-x) := by
  have hb : ∀ n : ℕ, ((k : ℝ) + theta) + n ≠ 0 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [poissonSuccessPGF, Real.kummerM_kummer_transform ((k : ℝ) + theta * z) hb x,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  congr 1
  ring

/-- Derivative of `poissonSuccessPGF k theta x` with respect to `z`. -/
theorem hasDerivAt_poissonSuccessPGF {k : ℕ} {theta : ℝ} (hkt : 0 < (k : ℝ) + theta)
    {z : ℝ} (hktz : 0 < (k : ℝ) + theta * z) (x : ℝ) :
    HasDerivAt (poissonSuccessPGF k theta x)
      (theta * Real.exp (-x) *
        deriv (fun u ↦ Real.kummerM u ((k : ℝ) + theta) x) ((k : ℝ) + theta * z)) z := by
  have hM := Real.hasDerivAt_kummerM_fst hktz hkt x
  rw [← Real.deriv_kummerM_fst hktz hkt x] at hM
  have haff : HasDerivAt (fun w : ℝ ↦ (k : ℝ) + theta * w) theta z := by
    simpa using ((hasDerivAt_id z).const_mul theta).const_add (k : ℝ)
  have hcomp := (hM.comp z haff).const_mul (Real.exp (-x))
  refine hcomp.congr_deriv ?_
  ring

/-- Closed-form conditional zero-success reward `\mathcal{S}_0(t, k)` under a Poisson prior of
rate `lam` and Karamata–Stirling parameter `theta`. -/
theorem condZeroSuccess_poissonPrior_karamataStirling {lam theta : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    condZeroSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k =
      Real.exp (-((1 - t) * lam)) * Real.kummerM (k : ℝ) (theta + (k : ℝ)) ((1 - t) * lam) := by
  have hkt : 0 < (k : ℝ) + theta := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [condZeroSuccess_eq_tsum_posteriorMass, add_comm theta (k : ℝ),
    kummerM_eq_tsum_pochhammer (k : ℝ) hkt ((1 - t) * lam), ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [posteriorMass_poissonPrior hlam ht k j, zeroSuccessProb_karamataStirling htheta k j,
    poissonPrior]
  ring

/-- Closed-form conditional one-success reward `\mathcal{S}_1(t, k)` under a Poisson prior of
rate `lam` and Karamata–Stirling parameter `theta`. -/
theorem condOneSuccess_poissonPrior_karamataStirling {lam theta : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    condOneSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k =
      theta * Real.exp (-((1 - t) * lam)) *
        deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) ((1 - t) * lam)) (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have htk_pos : 0 < theta + (k : ℝ) := by linarith
  rw [condOneSuccess_eq_tsum_posteriorMass, Real.deriv_kummerM_fst hk_pos htk_pos ((1 - t) * lam),
    ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [posteriorMass_poissonPrior hlam ht k j, oneSuccessProb_karamataStirling htheta hk j,
    poissonPrior, add_comm (k : ℝ) theta]
  simp only [one_div]
  ring

/-! ### Critical Root Equation (`\eqref{root.eqn.poi}`), Critical Roots, and Cutoffs
(`\eqref{a-alpha}`) -/

/-- Critical root equation `\theta D_a M(k, \theta + k, x) - M(k, \theta + k, x) = 0`. -/
@[expose] def kummerRootEquation (k : ℕ) (theta x : ℝ) : Prop :=
  theta * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) -
    Real.kummerM (k : ℝ) (theta + (k : ℝ)) x = 0

/-- Unfolding lemma for `kummerRootEquation`. -/
theorem kummerRootEquation_def (k : ℕ) (theta x : ℝ) :
    kummerRootEquation k theta x ↔
      theta * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) -
        Real.kummerM (k : ℝ) (theta + (k : ℝ)) x = 0 := Iff.rfl

/-- Logarithmic parameter-derivative ratio `D_a M(k, \theta + k, x) / M(k, \theta + k, x)`. -/
@[expose] def kummerLogDerivRatio (k : ℕ) (theta x : ℝ) : ℝ :=
  deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) /
    Real.kummerM (k : ℝ) (theta + (k : ℝ)) x

/-- Unfolding lemma for `kummerLogDerivRatio`. -/
theorem kummerLogDerivRatio_def (k : ℕ) (theta x : ℝ) :
    kummerLogDerivRatio k theta x =
      deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) /
        Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := rfl

private theorem deriv_kummerM_fst_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    deriv (fun u ↦ Real.kummerM u b 0) a = 0 := by
  rw [Real.deriv_kummerM_fst ha hb 0, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- At `x = 0`, `kummerLogDerivRatio k theta 0 = 0`. -/
@[simp] theorem kummerLogDerivRatio_zero (k : ℕ) (theta : ℝ) (hk : 1 ≤ k) (htheta : 0 < theta) :
    kummerLogDerivRatio k theta 0 = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have htk_pos : 0 < theta + (k : ℝ) := by linarith
  rw [kummerLogDerivRatio, deriv_kummerM_fst_zero _ _ hk_pos htk_pos, zero_div]

private theorem sum_inv_add_pos_of_lt {a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m < n) :
    0 < ∑ j ∈ Finset.range n, (a + j)⁻¹ - ∑ j ∈ Finset.range m, (a + j)⁻¹ := by
  have hsub : ∑ j ∈ Finset.range m, (a + j)⁻¹ + (a + m)⁻¹ ≤ ∑ j ∈ Finset.range n, (a + j)⁻¹ := by
    rw [← Finset.sum_range_succ]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hmn)) ?_
    intro j _ _
    exact inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hm_pos : 0 < (a + (m : ℝ))⁻¹ := inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  linarith

/-- Strict monotonicity of `x ↦ kummerLogDerivRatio k theta x` on `[0, \infty)` for `1 ≤ k` and
`0 < theta`. -/
theorem strictMonoOn_kummerLogDerivRatio {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    StrictMonoOn (kummerLogDerivRatio k theta) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < theta + (k : ℝ) := by linarith
  have hMx : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) x :=
    Real.kummerM_pos_of_nonneg ha.le hc hx0
  have hMy : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) y :=
    Real.kummerM_pos_of_nonneg ha.le hc (hx0.trans hxy.le)
  rw [kummerLogDerivRatio, kummerLogDerivRatio, div_lt_div_iff₀ hMx hMy]
  let w : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval (k : ℝ) / ((ascPochhammer ℝ n).eval (theta + (k : ℝ)) * (n ! : ℝ))
  let p : ℕ → ℝ := fun n ↦ w n * y ^ n
  let q : ℕ → ℝ := fun n ↦ w n * x ^ n
  let H : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, ((k : ℝ) + j)⁻¹
  let S : ℕ → ℝ := fun N ↦
    (∑ n ∈ Finset.range N, p n * H n) * (∑ m ∈ Finset.range N, q m) -
      (∑ n ∈ Finset.range N, p n) * (∑ m ∈ Finset.range N, q m * H m)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by
    dsimp [w]
    exact div_pos (ascPochhammer_pos n (k : ℝ) ha)
      (mul_pos (ascPochhammer_pos n (theta + (k : ℝ)) hc)
        (Nat.cast_pos.mpr n.factorial_pos))
  have hpH_sum : Summable (fun n ↦ p n * H n) := by
    have hs := Real.summable_abs_kummerM_deriv_fst ha hc y
    refine Summable.of_norm (hs.congr fun n ↦ ?_)
    dsimp [p, w, H]; congr 1; ring
  have hqH_sum : Summable (fun n ↦ q n * H n) := by
    have hs := Real.summable_abs_kummerM_deriv_fst ha hc x
    refine Summable.of_norm (hs.congr fun n ↦ ?_)
    dsimp [q, w, H]; congr 1; ring
  have hp_sum : Summable p := (Real.hasSum_kummerM_of_pos (k : ℝ) hc y).summable
  have hq_sum : Summable q := (Real.hasSum_kummerM_of_pos (k : ℝ) hc x).summable
  have hS_lim : Tendsto S atTop (𝓝 ((∑' n, p n * H n) * (∑' m, q m) -
      (∑' n, p n) * (∑' m, q m * H m))) :=
    (hpH_sum.hasSum.tendsto_sum_nat.mul hq_sum.hasSum.tendsto_sum_nat).sub
      (hp_sum.hasSum.tendsto_sum_nat.mul hqH_sum.hasSum.tendsto_sum_nat)
  have hF_nonneg : ∀ n m : ℕ, m < n → 0 ≤ (p n * q m - p m * q n) * (H n - H m) := by
    intro n m hmn
    have hH : 0 ≤ H n - H m := (sum_inv_add_pos_of_lt ha hmn).le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
    have hd : d ≠ 0 := by omega
    have hpow : y ^ (m + d) * x ^ m - y ^ m * x ^ (m + d) =
        (x * y) ^ m * (y ^ d - x ^ d) := by
      rw [pow_add, pow_add, mul_pow]; ring
    have hdiff_pow : 0 ≤ y ^ d - x ^ d :=
      sub_nonneg.mpr (pow_le_pow_left₀ hx0 hxy.le d)
    have hnum : p (m + d) * q m - p m * q (m + d) =
        w (m + d) * w m * ((x * y) ^ m * (y ^ d - x ^ d)) := by
      dsimp [p, q]; rw [← hpow]; ring
    rw [hnum]
    exact mul_nonneg (mul_nonneg (mul_pos (hw_pos _) (hw_pos _)).le
      (mul_nonneg (pow_nonneg (mul_nonneg hx0 (hx0.trans hxy.le)) m) hdiff_pow)) hH
  have h10 : (p 1 * q 0 - p 0 * q 1) * (H 1 - H 0) = (y - x) / (theta + (k : ℝ)) := by
    dsimp [p, q, w, H]
    simp only [eval_one, ascPochhammer_one, eval_X, Nat.cast_one,
      pow_zero, pow_one, Finset.sum_singleton, Nat.cast_zero, add_zero, sub_zero]
    field_simp [ha.ne', hc.ne']
  have hS_ge : ∀ N : ℕ, 2 ≤ N → (y - x) / (theta + (k : ℝ)) ≤ S N := by
    intro N hN
    dsimp [S]
    rw [Real.sum_mul_sub_sum_mul_eq_sum_range_lt, ← h10]
    have h1N : 1 ∈ Finset.range N := Finset.mem_range.mpr hN
    have h01 : 0 ∈ Finset.range 1 := Finset.mem_range.mpr one_pos
    exact (Finset.single_le_sum (fun m hm ↦ hF_nonneg 1 m (Finset.mem_range.mp hm)) h01).trans
      (Finset.single_le_sum
        (fun n _ ↦ Finset.sum_nonneg fun m hm ↦ hF_nonneg n m (Finset.mem_range.mp hm)) h1N)
  have hlim_ge : (y - x) / (theta + (k : ℝ)) ≤
      (∑' n, p n * H n) * (∑' m, q m) - (∑' n, p n) * (∑' m, q m * H m) :=
    ge_of_tendsto hS_lim (eventually_atTop.mpr ⟨2, hS_ge⟩)
  rw [Real.deriv_kummerM_fst ha hc x, Real.deriv_kummerM_fst ha hc y,
    Real.kummerM_eq_tsum_of_pos (k : ℝ) hc x, Real.kummerM_eq_tsum_of_pos (k : ℝ) hc y]
  have hrew_px : (∑' n : ℕ, (ascPochhammer ℝ n).eval (k : ℝ) /
      ((ascPochhammer ℝ n).eval (theta + (k : ℝ)) * (n ! : ℝ)) *
      (∑ j ∈ Finset.range n, ((k : ℝ) + j)⁻¹) * x ^ n) = ∑' m, q m * H m := by
    refine tsum_congr fun n ↦ ?_; dsimp [q, w, H]; ring
  have hrew_py : (∑' n : ℕ, (ascPochhammer ℝ n).eval (k : ℝ) /
      ((ascPochhammer ℝ n).eval (theta + (k : ℝ)) * (n ! : ℝ)) *
      (∑ j ∈ Finset.range n, ((k : ℝ) + j)⁻¹) * y ^ n) = ∑' n, p n * H n := by
    refine tsum_congr fun n ↦ ?_; dsimp [p, w, H]; ring
  rw [hrew_px, hrew_py]
  have hpos_lb : 0 < (y - x) / (theta + (k : ℝ)) := div_pos (sub_pos.mpr hxy) hc
  linarith

/-- Continuity of `x ↦ kummerLogDerivRatio k theta x` on `[0, \infty)` for `1 ≤ k` and
`0 < theta`. -/
theorem continuousOn_kummerLogDerivRatio {k : ℕ} (hk : 1 ≤ k) {theta : ℝ}
    (htheta : 0 < theta) :
    ContinuousOn (kummerLogDerivRatio k theta) (Set.Ici (0 : ℝ)) := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < theta + (k : ℝ) := by linarith
  have hnum_cont : Continuous
      (fun x : ℝ ↦ deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    let R : ℝ := |x| + 1
    have hR : 0 < R := by positivity
    let c : ℕ → ℝ := fun n ↦
      (ascPochhammer ℝ n).eval (k : ℝ) / ((ascPochhammer ℝ n).eval (theta + (k : ℝ)) * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, ((k : ℝ) + j)⁻¹)
    have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
      dsimp [c]
      refine mul_nonneg (div_nonneg (ascPochhammer_pos n (k : ℝ) ha).le
        (mul_pos (ascPochhammer_pos n (theta + (k : ℝ)) hc)
          (Nat.cast_pos.mpr n.factorial_pos)).le)
        (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    have hc_sum : Summable (fun n : ℕ ↦ ‖c n * R ^ n‖) := by
      have hs := Real.summable_abs_kummerM_deriv_fst ha hc R
      refine hs.congr fun n ↦ ?_
      dsimp [c]
    have hcont_Icc : ContinuousOn (fun y : ℝ ↦ ∑' n : ℕ, (c n * y ^ n)) (Set.Icc (-R) R) := by
      refine continuousOn_tsum (u := fun n ↦ ‖c n * R ^ n‖) (fun n ↦ ?_) hc_sum (fun n y hy ↦ ?_)
      · exact ((continuous_pow n).const_mul (c n)).continuousOn
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nonneg n), abs_pow,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nonneg n),
          abs_of_nonneg (pow_nonneg hR.le n)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) n)
          (hc_nonneg n)
    have heq : (fun y : ℝ ↦ deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) y) (k : ℝ)) =
        fun y : ℝ ↦ ∑' n : ℕ, (c n * y ^ n) := by
      ext y; rw [Real.deriv_kummerM_fst ha hc y]
    rw [heq]
    have hx_mem : x ∈ Set.Ioo (-R) R := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    exact (hcont_Icc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hx_mem)
  have hden_cont : Continuous (fun x : ℝ ↦ Real.kummerM (k : ℝ) (theta + (k : ℝ)) x) :=
    Real.continuous_kummerM (k : ℝ) fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hnum_cont.continuousOn.div hden_cont.continuousOn fun x hx ↦
    (Real.kummerM_pos_of_nonneg ha.le hc hx).ne'

private theorem tendsto_harmonic_shifted_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (a + j)⁻¹) atTop atTop := by
  let M : ℕ := ⌈a⌉₊
  have haM : a ≤ (M : ℝ) := Nat.le_ceil a
  have hbase : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hshift : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + M), (1 / ((i : ℝ) + 1)))
      atTop atTop :=
    hbase.comp (tendsto_add_atTop_nat M)
  have hdiff : Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + M), (1 / ((i : ℝ) + 1)) -
        ∑ i ∈ Finset.range M, (1 / ((i : ℝ) + 1))) atTop atTop :=
    tendsto_atTop_add_const_right atTop
      (-(∑ i ∈ Finset.range M, (1 / ((i : ℝ) + 1)))) hshift
  refine tendsto_atTop_mono (fun n ↦ ?_) hdiff
  rw [add_comm n M, Finset.sum_range_add, add_sub_cancel_left]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [one_div]
  refine inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) ?_
  push_cast
  linarith

/-- Divergence `kummerLogDerivRatio k theta x → +∞` as `x → +∞` for `1 ≤ k` and `0 < theta`. -/
theorem tendsto_kummerLogDerivRatio_atTop {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    Tendsto (kummerLogDerivRatio k theta) atTop atTop := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < theta + (k : ℝ) := by linarith
  let w : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval (k : ℝ) / ((ascPochhammer ℝ n).eval (theta + (k : ℝ)) * (n ! : ℝ))
  let H : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, ((k : ℝ) + j)⁻¹
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by
    dsimp [w]
    exact div_pos (ascPochhammer_pos n (k : ℝ) ha)
      (mul_pos (ascPochhammer_pos n (theta + (k : ℝ)) hc)
        (Nat.cast_pos.mpr n.factorial_pos))
  rw [tendsto_atTop_atTop]
  intro B
  let B' : ℝ := max B 0 + 2
  have hB'_pos : 0 < B' := by positivity
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp (tendsto_harmonic_shifted_atTop ha) B'
  let N : ℕ := max N₀ 1
  have hHN : B' ≤ H N := hN₀ N (le_max_left _ _)
  have hN1 : 1 ≤ N := le_max_right _ _
  let C : ℝ := ∑ n ∈ Finset.range N, w n
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun n _ ↦ (hw_pos n).le
  refine ⟨max 1 (C * B' / w N), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hMx_pos : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) x :=
    Real.kummerM_pos_of_nonneg ha.le hc hx0.le
  have hM_sum : Summable (fun n : ℕ ↦ w n * x ^ n) :=
    (Real.hasSum_kummerM_of_pos (k : ℝ) hc x).summable
  have hD_sum : Summable (fun n : ℕ ↦ w n * H n * x ^ n) := by
    have hs := Real.summable_abs_kummerM_deriv_fst ha hc x
    refine Summable.of_norm (hs.congr fun n ↦ ?_)
    dsimp [w, H]
  have hhead_le : ∑ n ∈ Finset.range N, w n * x ^ n ≤ C * x ^ (N - 1) := by
    calc ∑ n ∈ Finset.range N, w n * x ^ n
        ≤ ∑ n ∈ Finset.range N, w n * x ^ (N - 1) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnN : n ≤ N - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hn)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hnN) (hw_pos n).le
      _ = C * x ^ (N - 1) := by rw [← Finset.sum_mul]
  have hMx_ge : w N * x ^ N ≤ Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := by
    rw [Real.kummerM_eq_tsum_of_pos (k : ℝ) hc x]
    exact hM_sum.le_tsum N fun n _ ↦ mul_nonneg (hw_pos n).le (pow_nonneg hx0.le n)
  have hpowN : x ^ N = x ^ (N - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_add, pow_one]
  have hhead_div :
      (∑ n ∈ Finset.range N, w n * x ^ n) / Real.kummerM (k : ℝ) (theta + (k : ℝ)) x ≤
        1 / B' := by
    have h1 : (∑ n ∈ Finset.range N, w n * x ^ n) / Real.kummerM (k : ℝ) (theta + (k : ℝ)) x ≤
        (C * x ^ (N - 1)) / (w N * x ^ N) :=
      div_le_div₀ (by positivity) hhead_le (mul_pos (hw_pos N) (pow_pos hx0 N)) hMx_ge
    have hxN1_ne : x ^ (N - 1) ≠ 0 := pow_ne_zero _ hx0.ne'
    have h2 : (C * x ^ (N - 1)) / (w N * x ^ N) = (C / w N) / x := by
      rw [hpowN]; field_simp [hxN1_ne, (hw_pos N).ne', hx0.ne']
    have h3 : (C / w N) / x ≤ 1 / B' := by
      rw [div_le_div_iff₀ hx0 hB'_pos, one_mul, div_mul_eq_mul_div, div_le_iff₀ (hw_pos N)]
      have hxb := (le_max_right (1 : ℝ) (C * B' / w N)).trans hx
      have hxb' := (div_le_iff₀ (hw_pos N)).mp hxb
      linarith
    linarith
  have hD_ge : H N * (Real.kummerM (k : ℝ) (theta + (k : ℝ)) x -
      ∑ n ∈ Finset.range N, w n * x ^ n) ≤
      deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) := by
    rw [Real.deriv_kummerM_fst ha hc x, Real.kummerM_eq_tsum_of_pos (k : ℝ) hc x,
      ← hD_sum.sum_add_tsum_nat_add N, ← hM_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hhead_nonneg : 0 ≤ ∑ n ∈ Finset.range N, w n * H n * x ^ n :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (hw_pos n).le
        (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])))
        (pow_nonneg hx0.le n)
    have htail_ge : H N * ∑' n : ℕ, w (n + N) * x ^ (n + N) ≤
        ∑' n : ℕ, w (n + N) * H (n + N) * x ^ (n + N) := by
      rw [← tsum_mul_left]
      refine ((hM_sum.comp_injective (add_left_injective N)).mul_left (H N)).tsum_le_tsum
        (fun n ↦ ?_) (hD_sum.comp_injective (add_left_injective N))
      have hH_le : H N ≤ H (n + N) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left N n))
          fun j _ _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
      calc H N * (w (n + N) * x ^ (n + N))
          = w (n + N) * H N * x ^ (n + N) := by ring
        _ ≤ w (n + N) * H (n + N) * x ^ (n + N) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le (hw_pos _).le)
              (pow_nonneg hx0.le _)
    linarith
  have hratio_ge : H N * (1 - (∑ n ∈ Finset.range N, w n * x ^ n) /
      Real.kummerM (k : ℝ) (theta + (k : ℝ)) x) ≤ kummerLogDerivRatio k theta x := by
    rw [kummerLogDerivRatio, le_div_iff₀ hMx_pos]
    calc H N * (1 - (∑ n ∈ Finset.range N, w n * x ^ n) /
            Real.kummerM (k : ℝ) (theta + (k : ℝ)) x) *
          Real.kummerM (k : ℝ) (theta + (k : ℝ)) x
        = H N * (Real.kummerM (k : ℝ) (theta + (k : ℝ)) x -
            ∑ n ∈ Finset.range N, w n * x ^ n) := by
          rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hMx_pos.ne']
      _ ≤ deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) := hD_ge
  have hH_nonneg : 0 ≤ H N := Finset.sum_nonneg fun j _ ↦
    inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h1_sub : 1 - 1 / B' ≤ 1 - (∑ n ∈ Finset.range N, w n * x ^ n) /
      Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := by linarith
  have h1_sub_nn : 0 ≤ 1 - 1 / B' := by
    have hB1 : 1 ≤ B' := by linarith [le_max_right B 0]
    rw [sub_nonneg, div_le_one hB'_pos]
    exact hB1
  have hprod : B' * (1 - 1 / B') ≤ H N * (1 - (∑ n ∈ Finset.range N, w n * x ^ n) /
      Real.kummerM (k : ℝ) (theta + (k : ℝ)) x) :=
    mul_le_mul hHN h1_sub h1_sub_nn hH_nonneg
  have hB'_simpl : B' * (1 - 1 / B') = B' - 1 := by
    field_simp [hB'_pos.ne']
  have hB_le : B ≤ B' - 1 := by linarith [le_max_left B 0]
  linarith

/-- Existence and uniqueness of the positive critical root `x > 0` solving
`\theta D_a M(k, \theta + k, x) - M(k, \theta + k, x) = 0` for `1 ≤ k` and `0 < theta`. -/
theorem existsUnique_kummerCriticalRoot {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    ∃! x ∈ Set.Ioi (0 : ℝ), kummerRootEquation k theta x := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < theta + (k : ℝ) := by linarith
  have heq_iff : ∀ x : ℝ, 0 ≤ x →
      (kummerRootEquation k theta x ↔ kummerLogDerivRatio k theta x = 1 / theta) := by
    intro x hx
    have hMx : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) x :=
      Real.kummerM_pos_of_nonneg ha.le hc hx
    rw [kummerRootEquation, kummerLogDerivRatio, sub_eq_zero, div_eq_iff hMx.ne']
    constructor
    · intro h
      have h1 : theta * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) =
          Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := by linarith
      have h2 := congrArg (fun v ↦ theta⁻¹ * v) h1
      rw [← mul_assoc, inv_mul_cancel₀ htheta.ne', one_mul, ← one_div] at h2
      exact h2
    · intro h
      have h1 := congrArg (fun v ↦ theta * v) h
      rw [← mul_assoc, mul_one_div_cancel htheta.ne', one_mul] at h1
      exact h1
  obtain ⟨R₀, hR₀⟩ :=
    tendsto_atTop_atTop.mp (tendsto_kummerLogDerivRatio_atTop hk htheta) (1 / theta)
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR_ge : 1 / theta ≤ kummerLogDerivRatio k theta R := hR₀ R (le_max_left _ _)
  have h0_le : kummerLogDerivRatio k theta 0 ≤ 1 / theta := by
    rw [kummerLogDerivRatio_zero k theta hk htheta]
    positivity
  obtain ⟨x, hx_mem, hx_val⟩ := intermediate_value_Icc hR_pos.le
    ((continuousOn_kummerLogDerivRatio hk htheta).mono Set.Icc_subset_Ici_self) ⟨h0_le, hR_ge⟩
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
    · rw [kummerLogDerivRatio_zero k theta hk htheta] at hx_val
      have : 0 < 1 / theta := by positivity
      linarith
    · exact hpos
  refine ⟨x, ⟨hx_pos, (heq_iff x hx_pos.le).mpr hx_val⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  have hy_val : kummerLogDerivRatio k theta y = 1 / theta := (heq_iff y hy_pos.le).mp hy_eq
  exact (strictMonoOn_kummerLogDerivRatio hk htheta).injOn hy_pos.le hx_pos.le
    (hy_val.trans hx_val.symm)

/-- The critical root `\gamma_k` solving
`\theta D_a M(k, \theta + k, x) - M(k, \theta + k, x) = 0`. -/
@[expose] def kummerCriticalRoot (k : ℕ) (theta : ℝ) : ℝ :=
  sInf {x ∈ Set.Ioi (0 : ℝ) | kummerRootEquation k theta x}

/-- Unfolding lemma for `kummerCriticalRoot`. -/
theorem kummerCriticalRoot_def (k : ℕ) (theta : ℝ) :
    kummerCriticalRoot k theta = sInf {x ∈ Set.Ioi (0 : ℝ) | kummerRootEquation k theta x} := rfl

private theorem kummerCriticalRoot_mem_and_spec {k : ℕ} (hk : 1 ≤ k) {theta : ℝ}
    (htheta : 0 < theta) :
    kummerCriticalRoot k theta ∈ Set.Ioi (0 : ℝ) ∧
      kummerRootEquation k theta (kummerCriticalRoot k theta) := by
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_kummerCriticalRoot hk htheta
  have hset : {x ∈ Set.Ioi (0 : ℝ) | kummerRootEquation k theta x} = {x₀} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ huniq x hx, fun h ↦ h ▸ hx₀⟩
  rw [kummerCriticalRoot, hset, csInf_singleton]
  exact hx₀

/-- Strict positivity `0 < kummerCriticalRoot k theta` for `1 ≤ k` and `0 < theta`. -/
theorem kummerCriticalRoot_pos {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    0 < kummerCriticalRoot k theta :=
  (kummerCriticalRoot_mem_and_spec hk htheta).1

/-- `kummerCriticalRoot k theta` satisfies `kummerRootEquation k theta`. -/
theorem kummerCriticalRoot_spec {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    kummerRootEquation k theta (kummerCriticalRoot k theta) :=
  (kummerCriticalRoot_mem_and_spec hk htheta).2

/-- Ratio identity `kummerLogDerivRatio k theta (kummerCriticalRoot k theta) = 1 / theta`. -/
theorem kummerLogDerivRatio_kummerCriticalRoot {k : ℕ} (hk : 1 ≤ k) {theta : ℝ}
    (htheta : 0 < theta) :
    kummerLogDerivRatio k theta (kummerCriticalRoot k theta) = 1 / theta := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < theta + (k : ℝ) := by linarith
  have hx := kummerCriticalRoot_pos hk htheta
  have hMx : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) (kummerCriticalRoot k theta) :=
    Real.kummerM_pos_of_nonneg ha.le hc hx.le
  have heq := kummerCriticalRoot_spec hk htheta
  rw [kummerRootEquation, sub_eq_zero] at heq
  rw [kummerLogDerivRatio, div_eq_iff hMx.ne']
  have h1 := congrArg (fun v ↦ theta⁻¹ * v) heq
  rw [← mul_assoc, inv_mul_cancel₀ htheta.ne', one_mul] at h1
  rw [one_div, h1]

/-- Uniqueness of the positive root `kummerCriticalRoot k theta`. -/
theorem kummerCriticalRoot_unique {k : ℕ} (hk : 1 ≤ k) {theta x : ℝ} (htheta : 0 < theta)
    (hx : 0 < x) (heq : kummerRootEquation k theta x) :
    x = kummerCriticalRoot k theta := by
  obtain ⟨_, _, huniq⟩ := existsUnique_kummerCriticalRoot hk htheta
  exact (huniq x ⟨hx, heq⟩).trans
    (huniq (kummerCriticalRoot k theta) (kummerCriticalRoot_mem_and_spec hk htheta)).symm

/-- Closed-form myopic cutoff `a_k = \max(0, 1 - \gamma_k / \lambda)` for a Poisson prior of rate
`lam` and Karamata–Stirling parameter `theta`. -/
theorem myopicCutoff_poissonPrior_karamataStirling {lam theta : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) {k : ℕ} (hk : 1 ≤ k) :
    myopicCutoff (poissonPrior lam) (karamataStirlingProfile theta) k =
      max 0 (1 - kummerCriticalRoot k theta / lam) := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < theta + (k : ℝ) := by linarith
  have hgamma_pos : 0 < kummerCriticalRoot k theta := kummerCriticalRoot_pos hk htheta
  have hratio_gamma : kummerLogDerivRatio k theta (kummerCriticalRoot k theta) = 1 / theta :=
    kummerLogDerivRatio_kummerCriticalRoot hk htheta
  have hmono := strictMonoOn_kummerLogDerivRatio hk htheta
  have hiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      condOneSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k ≤
        condZeroSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k ↔
      max 0 (1 - kummerCriticalRoot k theta / lam) ≤ t := by
    intro t ht
    let x : ℝ := (1 - t) * lam
    have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr ht.2) hlam.le
    have hMx : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) x :=
      Real.kummerM_pos_of_nonneg ha.le hc hx
    rw [condOneSuccess_poissonPrior_karamataStirling hlam htheta ht hk,
      condZeroSuccess_poissonPrior_karamataStirling hlam htheta ht k]
    change theta * Real.exp (-x) * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) ≤
      Real.exp (-x) * Real.kummerM (k : ℝ) (theta + (k : ℝ)) x ↔ _
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hstep1 :
        theta * Real.exp (-x) * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) ≤
          Real.exp (-x) * Real.kummerM (k : ℝ) (theta + (k : ℝ)) x ↔
        kummerLogDerivRatio k theta x ≤ 1 / theta := by
      rw [kummerLogDerivRatio, div_le_iff₀ hMx, one_div]
      constructor
      · intro h
        have h1 : theta * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) ≤
            Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr htheta.le)
        rwa [← mul_assoc, inv_mul_cancel₀ htheta.ne', one_mul] at h2
      · intro h
        have h1 := mul_le_mul_of_nonneg_left h htheta.le
        rw [← mul_assoc, mul_inv_cancel₀ htheta.ne', one_mul] at h1
        nlinarith
    have hstep2 : kummerLogDerivRatio k theta x ≤ 1 / theta ↔ x ≤ kummerCriticalRoot k theta := by
      rw [← hratio_gamma]
      exact hmono.le_iff_le hx hgamma_pos.le
    have hstep3 : x ≤ kummerCriticalRoot k theta ↔
        max 0 (1 - kummerCriticalRoot k theta / lam) ≤ t := by
      dsimp [x]
      rw [max_le_iff]
      refine ⟨fun h ↦ ⟨ht.1, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
      · have h1 := (le_div_iff₀ hlam).mpr h
        linarith
      · have h1 : 1 - t ≤ kummerCriticalRoot k theta / lam := by linarith
        exact (le_div_iff₀ hlam).mp h1
    exact hstep1.trans (hstep2.trans hstep3)
  let c : ℝ := max 0 (1 - kummerCriticalRoot k theta / lam)
  have hc_lt1 : c < 1 := by
    rw [max_lt_iff]
    refine ⟨zero_lt_one, ?_⟩
    have : 0 < kummerCriticalRoot k theta / lam := div_pos hgamma_pos hlam
    linarith
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hc_lt1.le⟩
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 |
    condOneSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k ≤
      condZeroSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k}
  have hc_in : c ∈ S := ⟨hc_mem, (hiff c hc_mem).mpr le_rfl⟩
  rw [myopicCutoff_def]
  exact le_antisymm (csInf_le ⟨0, fun t ht ↦ ht.1.1⟩ hc_in)
    (le_csInf ⟨c, hc_in⟩ fun t ht ↦ (hiff t ht.1).mp ht.2)

end Papers.arxiv_2406_15616

end
end
