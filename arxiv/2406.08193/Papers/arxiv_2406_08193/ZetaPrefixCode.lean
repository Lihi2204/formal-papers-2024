module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.MeanInequalities

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Zeta Reference Weights, Entropy Bounds, and Constructive Universal Binary Prefix Code

This module formalizes the tightened power-law (Zeta) maximum-entropy and Kraft prefix-code
bounds (`Theis & Yosri 2022`, Theorem 3.3), the constructive universal binary prefix-free code
`natZetaBinaryCode` on `ℕ`, and the concave communication-rate envelope `commRateBound` with its
threshold shift inequality used in Theorem 1 Part iii and Remark 4 of `arXiv:2406.08193v1`:

* **Zeta reference weights & entropy bound (`Theis & Yosri 2022`, Theorem 3.3)**:
  power-law sub-probability weights `zetaWeight`, discrete Shannon entropy bound
  `shannonEntropyReal_le_of_expectedLogRank_le` ($\mu + \log(\mu + 1) + 1$), and natural-log
  Kraft prefix-code lengths `zetaPrefixCodeLength` with `integral_zetaPrefixCodeLength_le`
  ($\mu + \log(\mu + 1) + 2$).
* **Binary Zeta lengths & universal prefix-free code on `ℕ`**: `zetaBinaryCodeLength`,
  monotonicity `zetaBinaryCodeLength_monotone`, Kraft sum bounds `sum_zetaBinaryCodeLength_le_one`
  and `sum_fin_zetaBinaryCodeLength_le_one`, expected-length bound
  `integral_zetaBinaryCodeLength_le`, and constructive prefix-free binary code
  `natZetaBinaryCode : ℝ → ℕ → List Bool` with `length_natZetaBinaryCode`,
  `isPrefixFreeCode_natZetaBinaryCode`, and `isPrefixFreeCode_fin_natZetaBinaryCode`.
* **Communication-rate envelope**: `commRateBound` ($x \mapsto x + \log(x + 1) + 4$), continuity,
  monotonicity, concavity, Jensen's inequality `integral_commRateBound_le`, and the threshold shift
  inequality `shift_one_add_exp_neg_one_le_commRateBound`.

## Main declarations

* `Papers.arxiv_2406_08193.zetaWeight`
* `Papers.arxiv_2406_08193.shannonEntropyReal_le_of_expectedLogRank_le`
* `Papers.arxiv_2406_08193.zetaPrefixCodeLength`
* `Papers.arxiv_2406_08193.kraft_sum_zetaPrefixCodeLength_le_one`
* `Papers.arxiv_2406_08193.integral_zetaPrefixCodeLength_le`
* `Papers.arxiv_2406_08193.zetaBinaryCodeLength`
* `Papers.arxiv_2406_08193.zetaBinaryCodeLength_monotone`
* `Papers.arxiv_2406_08193.sum_zetaBinaryCodeLength_le_one`
* `Papers.arxiv_2406_08193.sum_fin_zetaBinaryCodeLength_le_one`
* `Papers.arxiv_2406_08193.integral_zetaBinaryCodeLength_le`
* `Papers.arxiv_2406_08193.natZetaBinaryCode`
* `Papers.arxiv_2406_08193.length_natZetaBinaryCode`
* `Papers.arxiv_2406_08193.isPrefixFreeCode_natZetaBinaryCode`
* `Papers.arxiv_2406_08193.isPrefixFreeCode_fin_natZetaBinaryCode`
* `Papers.arxiv_2406_08193.commRateBound`
* `Papers.arxiv_2406_08193.concaveOn_commRateBound`
* `Papers.arxiv_2406_08193.integral_commRateBound_le`
* `Papers.arxiv_2406_08193.shift_one_add_exp_neg_one_le_commRateBound`

## Source correspondence

* `main.tex`, Section III Theorem 1 Part iii (lines 157–163),
  Remark 4 (lines 179, 184), and Section V Part iii (line 328), after `Theis & Yosri 2022`,
  Theorem 3.3 and Corollary 3.4.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators

/-! ### 1. Maximum-Entropy & Kraft Prefix-Code Rate Bounds (`Theis & Yosri 2022`, Theorem 3.3) -/

section PrefixCodeBounds

private theorem eps_div_rpow_le_sub {ε m : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hm : 2 ≤ m) :
    ε / m ^ (1 + ε) ≤ 1 / (m - 1) ^ ε - 1 / m ^ ε := by
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := ε) (w₂ := 1 - ε)
    (p₁ := (m - 1) / m) (p₂ := 1) hε₀.le (sub_nonneg.mpr hε₁) (by positivity) zero_le_one
    (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hm1_pos.le hm_pos.le] at hamgm
  have hstep : (m - 1) ^ ε / m ^ ε ≤ 1 - ε / m :=
    hamgm.trans_eq (by field_simp [hm_pos.ne']; ring)
  have hdiv := div_le_div_of_nonneg_right hstep (Real.rpow_pos_of_pos hm1_pos ε).le
  have hm1_ne : (m - 1) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hm1_pos ε).ne'
  have hdiv' : 1 / m ^ ε ≤ 1 / (m - 1) ^ ε - ε / (m * (m - 1) ^ ε) := by
    calc 1 / m ^ ε = (m - 1) ^ ε / m ^ ε / (m - 1) ^ ε := by field_simp [hm1_ne]
      _ ≤ (1 - ε / m) / (m - 1) ^ ε := hdiv
      _ = 1 / (m - 1) ^ ε - ε / (m * (m - 1) ^ ε) := by field_simp [hm1_ne, hm_pos.ne']
  have hle_m : m - 1 ≤ m := by linarith
  have hmono : m * (m - 1) ^ ε ≤ m ^ (1 + ε) := by
    rw [add_comm 1 ε, Real.rpow_add_one hm_pos.ne', mul_comm (m ^ ε) m]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm1_pos.le hle_m hε₀.le) hm_pos.le
  have hterm : ε / m ^ (1 + ε) ≤ ε / (m * (m - 1) ^ ε) :=
    div_le_div_of_nonneg_left hε₀.le (mul_pos hm_pos (Real.rpow_pos_of_pos hm1_pos ε)) hmono
  linarith

private theorem sum_eps_div_rpow_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∀ {N : ℕ}, 1 ≤ N →
      ∑ k : Fin N, ε / ((k : ℝ) + 1) ^ (1 + ε) ≤ ε + 1 - 1 / (N : ℝ) ^ ε
  | 0, hN => absurd hN (by decide)
  | 1, _ => by simp
  | n + 2, _ => by
      rw [Fin.sum_univ_castSucc]
      have hih := sum_eps_div_rpow_le hε₀ hε₁ (Nat.succ_le_succ (Nat.zero_le n))
      have hm : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith
      have hstep := eps_div_rpow_le_sub hε₀ hε₁ hm
      simp only [Fin.val_castSucc, Fin.val_last] at hih hstep ⊢
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) - 1 = ((n + 1 : ℕ) : ℝ) := by ring
      have hcast2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hstep
      rw [hcast2]
      linarith

/-- Power-law (Zeta) sub-probability reference weights on `Fin N` parameterized by target
expected log-rank $\mu \ge 0$:
$q_k(\mu) \coloneqq \frac{\epsilon}{\epsilon + 1} (k + 1)^{-(1 + \epsilon)}$ with
$\epsilon = (\mu + 1)^{-1}$. -/
def zetaWeight {N : ℕ} (μ : ℝ) (k : Fin N) : ℝ :=
  let ε := (μ + 1)⁻¹
  (ε / (ε + 1)) / ((k : ℝ) + 1) ^ (1 + ε)

/-- Definitional unfolding of `zetaWeight`. -/
theorem zetaWeight_def {N : ℕ} (μ : ℝ) (k : Fin N) :
    zetaWeight μ k =
      let ε := (μ + 1)⁻¹
      (ε / (ε + 1)) / ((k : ℝ) + 1) ^ (1 + ε) := by rfl

/-- For $\mu \ge 0$, every `zetaWeight μ k` is strictly positive. -/
theorem zetaWeight_pos {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (k : Fin N) : 0 < zetaWeight μ k := by
  dsimp [zetaWeight]
  have hε : 0 < (μ + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  exact div_pos (div_pos hε (by linarith)) (Real.rpow_pos_of_pos hk _)

/-- For $\mu \ge 0$, `zetaWeight μ k ≤ 1`. -/
theorem zetaWeight_le_one {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (k : Fin N) : zetaWeight μ k ≤ 1 := by
  dsimp [zetaWeight]
  have hε : 0 < (μ + 1)⁻¹ := inv_pos.mpr (by linarith)
  have h1 : (μ + 1)⁻¹ / ((μ + 1)⁻¹ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have h2 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 + (μ + 1)⁻¹) :=
    Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]) (by linarith)
  exact (div_le_self (by positivity) h2).trans h1

/-- For $\mu \ge 0$, the power-law weights satisfy $\sum_{k \in [N]} q_k(\mu) \le 1$. -/
theorem sum_zetaWeight_le_one {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    ∑ k : Fin N, zetaWeight μ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · set ε := (μ + 1)⁻¹
    have hε₀ : 0 < ε := inv_pos.mpr (by linarith)
    have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hrew : ∀ k : Fin N, zetaWeight μ k = (ε + 1)⁻¹ * (ε / ((k : ℝ) + 1) ^ (1 + ε)) := by
      intro k; dsimp [zetaWeight, ε]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hsum := sum_eps_div_rpow_le hε₀ hε₁ hN
    have hN_pos : 0 < 1 / (N : ℝ) ^ ε :=
      div_pos zero_lt_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) ε)
    calc (ε + 1)⁻¹ * ∑ k : Fin N, ε / ((k : ℝ) + 1) ^ (1 + ε)
        ≤ (ε + 1)⁻¹ * (ε + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by linarith)

/-- Exact negative log-likelihood of `zetaWeight μ k` for $\mu \ge 0$. -/
theorem neg_log_zetaWeight_eq {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (k : Fin N) :
    -Real.log (zetaWeight μ k) =
      Real.log (μ + 2) + (1 + (μ + 1)⁻¹) * Real.log ((k : ℝ) + 1) := by
  dsimp only [zetaWeight]
  set ε := (μ + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by linarith)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hlog_eps : -Real.log (ε / (ε + 1)) = Real.log (μ + 2) := by
    have hratio : (ε + 1) / ε = μ + 2 := by
      dsimp [ε]
      have hne : μ + 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [← Real.log_inv, inv_div, hratio]
  rw [Real.log_div (div_pos hε (by linarith)).ne' (Real.rpow_pos_of_pos hk _).ne',
    Real.log_rpow hk]
  linarith

/-- Tightened Zeta rank-bound inequality
$\log(\mu + 2) + (1 + (\mu + 1)^{-1})\mu \le \mu + \log(\mu + 1) + 1$. -/
theorem log_add_two_add_mul_le {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.log (μ + 2) + (1 + (μ + 1)⁻¹) * μ ≤ μ + Real.log (μ + 1) + 1 := by
  have hμ1_pos : 0 < μ + 1 := by linarith
  have hq_pos : 0 < 1 + (μ + 1)⁻¹ := by positivity
  have hprod : (μ + 1) * (1 + (μ + 1)⁻¹) = μ + 2 := by
    field_simp [hμ1_pos.ne']
    ring
  have hlog : Real.log (μ + 2) ≤ Real.log (μ + 1) + (μ + 1)⁻¹ := by
    rw [← hprod, Real.log_mul hμ1_pos.ne' hq_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hid : (μ + 1)⁻¹ + (1 + (μ + 1)⁻¹) * μ = μ + 1 := by
    have hcancel : (μ + 1) * (μ + 1)⁻¹ = 1 := mul_inv_cancel₀ hμ1_pos.ne'
    linarith
  linarith

private theorem integral_fin_eq_sum {N : ℕ} (ν : Measure (Fin N)) [IsFiniteMeasure ν]
    (f : Fin N → ℝ) : ∫ k, f k ∂ν = ∑ k : Fin N, ν.real {k} * f k := by
  rw [integral_fintype (f := f) (μ := ν) Integrable.of_finite]
  simp [smul_eq_mul]

private theorem sum_measureReal_singleton_fin {N : ℕ} (ν : Measure (Fin N))
    [IsProbabilityMeasure ν] : ∑ k : Fin N, ν.real {k} = 1 := by
  have h := integral_fin_eq_sum ν (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  exact h.symm

private lemma integral_neg_log_zetaWeight_le {N : ℕ} (ν : Measure (Fin N))
    [IsProbabilityMeasure ν] {μ : ℝ} (hμ : 0 ≤ μ)
    (hrank : ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν ≤ μ) :
    ∫ k : Fin N, -Real.log (zetaWeight μ k) ∂ν ≤ μ + Real.log (μ + 1) + 1 := by
  have hsum1 : ∑ k : Fin N, ν.real {k} = 1 := sum_measureReal_singleton_fin ν
  have hrhs : ∫ k : Fin N, -Real.log (zetaWeight μ k) ∂ν =
      Real.log (μ + 2) + (1 + (μ + 1)⁻¹) * ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν := by
    rw [integral_fin_eq_sum]
    simp_rw [neg_log_zetaWeight_eq hμ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum1, one_mul, integral_fin_eq_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmono :
      (1 + (μ + 1)⁻¹) * ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν ≤ (1 + (μ + 1)⁻¹) * μ :=
    mul_le_mul_of_nonneg_left hrank (by positivity)
  linarith [log_add_two_add_mul_le hμ]

/-- **Maximum-Entropy Bound under Expected Log-Rank** (`Theis & Yosri 2022`, Theorem 3.3): for
any probability measure $\nu$ on `Fin N` satisfying $\mathbb{E}_{K \sim \nu}[\log(K + 1)] \le \mu$
with $\mu \ge 0$, its Shannon entropy satisfies
$H(\nu) \le \mu + \log(\mu + 1) + 1$. -/
theorem shannonEntropyReal_le_of_expectedLogRank_le {N : ℕ} (ν : Measure (Fin N))
    [IsProbabilityMeasure ν] {μ : ℝ} (hμ : 0 ≤ μ)
    (hrank : ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν ≤ μ) :
    InformationTheory.shannonEntropyReal ν ≤ μ + Real.log (μ + 1) + 1 := by
  let p : Fin N → ℝ := fun k ↦ ν.real {k}
  let q : Fin N → ℝ := zetaWeight μ
  have hp_sum : ∑ k : Fin N, p k = 1 := sum_measureReal_singleton_fin ν
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv p q :=
    InformationTheory.discreteKLDiv_nonneg_of_sum_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ (zetaWeight_pos hμ k).le) ((sum_zetaWeight_le_one hμ).trans_eq hp_sum.symm)
      (fun k hqk ↦ absurd hqk (zetaWeight_pos hμ k).ne')
  rw [InformationTheory.discreteKLDiv_def] at hkl_nn
  have hterm : ∀ k : Fin N,
      (if p k = 0 then 0 else p k * Real.log (p k / q k)) =
        p k * (-Real.log (q k)) - Real.negMulLog (p k) := by
    intro k
    by_cases hpk : p k = 0
    · simp [hpk, Real.negMulLog]
    · simp only [hpk, ↓reduceIte, Real.negMulLog]
      rw [Real.log_div hpk (zetaWeight_pos hμ k).ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib] at hkl_nn
  have hent : InformationTheory.shannonEntropyReal ν ≤ ∑ k : Fin N, p k * (-Real.log (q k)) := by
    rw [InformationTheory.shannonEntropyReal_def]
    linarith
  have hbound := integral_neg_log_zetaWeight_le ν hμ hrank
  rw [integral_fin_eq_sum] at hbound
  exact hent.trans hbound

/-- Universal natural-log integer codeword-length assignment
$\ell_\mu(k) \coloneqq \lceil -\log q_k(\mu) \rceil$ on `Fin N` associated with target expected
log-rank $\mu \ge 0$. -/
def zetaPrefixCodeLength {N : ℕ} (μ : ℝ) (k : Fin N) : ℕ :=
  ⌈-Real.log (zetaWeight μ k)⌉₊

/-- Definitional unfolding of `zetaPrefixCodeLength`. -/
theorem zetaPrefixCodeLength_def {N : ℕ} (μ : ℝ) (k : Fin N) :
    zetaPrefixCodeLength μ k = ⌈-Real.log (zetaWeight μ k)⌉₊ := by rfl

/-- **Kraft's Inequality for `zetaPrefixCodeLength`**: for $\mu \ge 0$,
$\sum_{k \in [N]} \exp(-\ell_\mu(k)) \le 1$. -/
theorem kraft_sum_zetaPrefixCodeLength_le_one {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    ∑ k : Fin N, Real.exp (-(zetaPrefixCodeLength μ k : ℝ)) ≤ 1 := by
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_zetaWeight_le_one hμ)
  have hle : -Real.log (zetaWeight μ k) ≤ (zetaPrefixCodeLength μ k : ℝ) :=
    Nat.le_ceil _
  calc Real.exp (-(zetaPrefixCodeLength μ k : ℝ))
      ≤ Real.exp (Real.log (zetaWeight μ k)) := Real.exp_le_exp.mpr (by linarith)
    _ = zetaWeight μ k := Real.exp_log (zetaWeight_pos hμ k)

/-- **Expected Prefix-Code Length Bound** (`Theis & Yosri 2022`, Theorem 3.3): for any probability
measure $\nu$ on `Fin N` with $\mathbb{E}_{K \sim \nu}[\log(K + 1)] \le \mu$ and $\mu \ge 0$,
$\mathbb{E}_{K \sim \nu}[\ell_\mu(K)] \le \mu + \log(\mu + 1) + 2$. -/
theorem integral_zetaPrefixCodeLength_le {N : ℕ} (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
    {μ : ℝ} (hμ : 0 ≤ μ) (hrank : ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν ≤ μ) :
    ∫ k : Fin N, (zetaPrefixCodeLength μ k : ℝ) ∂ν ≤ μ + Real.log (μ + 1) + 2 := by
  have hpt : ∀ k : Fin N, (zetaPrefixCodeLength μ k : ℝ) ≤ -Real.log (zetaWeight μ k) + 1 := by
    intro k
    have hnn : 0 ≤ -Real.log (zetaWeight μ k) :=
      neg_nonneg.mpr (Real.log_nonpos (zetaWeight_pos hμ k).le (zetaWeight_le_one hμ k))
    exact (Nat.ceil_lt_add_one hnn).le
  have hle := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite (integrable_const 1), integral_const, probReal_univ,
    one_smul] at hle
  linarith [integral_neg_log_zetaWeight_le ν hμ hrank]

end PrefixCodeBounds

/-! ### 2. Binary Zeta Lengths & Constructive Universal Prefix-Free Code on `ℕ` -/

section BinaryZetaCode

/-- Binary (bit-length) Zeta codeword length assignment on `ℕ` parameterized by $\mu \ge 0$:
$\ell^{(2)}_\mu(k) \coloneqq \lceil -\log q_k(\mu) / \log 2 \rceil$. -/
def zetaBinaryCodeLength (μ : ℝ) (k : ℕ) : ℕ :=
  ⌈-Real.log ((let ε := (μ + 1)⁻¹; (ε / (ε + 1)) / ((k : ℝ) + 1) ^ (1 + ε))) / Real.log 2⌉₊

/-- Definitional unfolding of `zetaBinaryCodeLength`. -/
theorem zetaBinaryCodeLength_def (μ : ℝ) (k : ℕ) :
    zetaBinaryCodeLength μ k =
      ⌈-Real.log ((let ε := (μ + 1)⁻¹; (ε / (ε + 1)) / ((k : ℝ) + 1) ^ (1 + ε))) /
        Real.log 2⌉₊ := by rfl

private lemma zetaBinaryCodeLength_eq_fin {N : ℕ} (μ : ℝ) (k : Fin N) :
    zetaBinaryCodeLength μ (k : ℕ) = ⌈-Real.log (zetaWeight μ k) / Real.log 2⌉₊ := rfl

/-- For $\mu \ge 0$, `zetaBinaryCodeLength μ` is monotone nondecreasing on `ℕ`. -/
theorem zetaBinaryCodeLength_monotone {μ : ℝ} (hμ : 0 ≤ μ) :
    Monotone (zetaBinaryCodeLength μ) := by
  intro k₁ k₂ hk
  let N := k₂ + 1
  let i₁ : Fin N := ⟨k₁, Nat.lt_succ_of_le hk⟩
  let i₂ : Fin N := ⟨k₂, Nat.lt_succ_self k₂⟩
  change zetaBinaryCodeLength μ (i₁ : ℕ) ≤ zetaBinaryCodeLength μ (i₂ : ℕ)
  rw [zetaBinaryCodeLength_eq_fin, zetaBinaryCodeLength_eq_fin]
  refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le)
  rw [neg_log_zetaWeight_eq hμ i₁, neg_log_zetaWeight_eq hμ i₂]
  have hnonneg : (0 : ℝ) ≤ 1 + (μ + 1)⁻¹ := by positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hnonneg)
  · positivity
  · exact add_le_add (Nat.cast_le.mpr hk) le_rfl

/-- **Kraft's Inequality on `Fin N` for `zetaBinaryCodeLength`**: for $\mu \ge 0$,
$\sum_{k \in [N]} 2^{-\ell^{(2)}_\mu(k)} \le 1$. -/
theorem sum_fin_zetaBinaryCodeLength_le_one {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    ∑ k : Fin N, (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ (k : ℕ) ≤ 1 := by
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_zetaWeight_le_one hμ)
  rw [zetaBinaryCodeLength_eq_fin]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hceil : -Real.log (zetaWeight μ k) / Real.log 2 ≤
      (⌈-Real.log (zetaWeight μ k) / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
  have hmul : -Real.log (zetaWeight μ k) ≤
      (⌈-Real.log (zetaWeight μ k) / Real.log 2⌉₊ : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  calc (1 / 2 : ℝ) ^ ⌈-Real.log (zetaWeight μ k) / Real.log 2⌉₊
      = Real.exp (-(⌈-Real.log (zetaWeight μ k) / Real.log 2⌉₊ : ℝ) * Real.log 2) := by
          rw [hhalf, ← Real.exp_nat_mul]
          congr 1; ring
    _ ≤ Real.exp (Real.log (zetaWeight μ k)) := Real.exp_le_exp.mpr (by linarith)
    _ = zetaWeight μ k := Real.exp_log (zetaWeight_pos hμ k)

/-- **Kraft's Inequality on `Finset.range N` for `zetaBinaryCodeLength`**: for $\mu \ge 0$,
$\sum_{k < N} 2^{-\ell^{(2)}_\mu(k)} \le 1$. -/
theorem sum_zetaBinaryCodeLength_le_one {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ k ≤ 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_fin_zetaBinaryCodeLength_le_one hμ

/-- **Affine Expected Binary Prefix-Code Length Bound**: for any probability measure $\nu$ on
`Fin N` and $\mu \ge 0$,
$(\log 2)\,\mathbb{E}_{K \sim \nu}[\ell^{(2)}_\mu(K)] \le
\log(\mu + 2) + (1 + (\mu + 1)^{-1})\,\mathbb{E}_{K \sim \nu}[\log(K + 1)] + \log 2$. -/
theorem integral_zetaBinaryCodeLength_le_linear {N : ℕ} (ν : Measure (Fin N))
    [IsProbabilityMeasure ν] {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.log 2 * ∫ k : Fin N, (zetaBinaryCodeLength μ (k : ℕ) : ℝ) ∂ν ≤
      Real.log (μ + 2) + (1 + (μ + 1)⁻¹) * ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν +
        Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpt : ∀ k : Fin N,
      Real.log 2 * (zetaBinaryCodeLength μ (k : ℕ) : ℝ) ≤
        -Real.log (zetaWeight μ k) + Real.log 2 := by
    intro k
    rw [zetaBinaryCodeLength_eq_fin]
    have hnn : 0 ≤ -Real.log (zetaWeight μ k) / Real.log 2 :=
      div_nonneg
        (neg_nonneg.mpr (Real.log_nonpos (zetaWeight_pos hμ k).le (zetaWeight_le_one hμ k)))
        hlog2.le
    have hceil : (⌈-Real.log (zetaWeight μ k) / Real.log 2⌉₊ : ℝ) ≤
        -Real.log (zetaWeight μ k) / Real.log 2 + 1 := (Nat.ceil_lt_add_one hnn).le
    have hmul := mul_le_mul_of_nonneg_left hceil hlog2.le
    rwa [mul_add, mul_div_cancel₀ _ hlog2.ne', mul_one] at hmul
  rw [← integral_const_mul]
  have hle := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
    one_smul] at hle
  have hsum1 : ∑ k : Fin N, ν.real {k} = 1 := sum_measureReal_singleton_fin ν
  have hrhs : ∫ k : Fin N, -Real.log (zetaWeight μ k) ∂ν =
      Real.log (μ + 2) + (1 + (μ + 1)⁻¹) * ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν := by
    rw [integral_fin_eq_sum]
    simp_rw [neg_log_zetaWeight_eq hμ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum1, one_mul, integral_fin_eq_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- **Expected Binary Prefix-Code Length Bound** (`Theis & Yosri 2022`, Theorem 3.3): for any
probability measure $\nu$ on `Fin N` with $\mathbb{E}_{K \sim \nu}[\log(K + 1)] \le \mu$ and
$\mu \ge 0$,
$(\log 2)\,\mathbb{E}_{K \sim \nu}[\ell^{(2)}_\mu(K)] \le \mu + \log(\mu + 1) + 1 + \log 2$. -/
theorem integral_zetaBinaryCodeLength_le {N : ℕ} (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
    {μ : ℝ} (hμ : 0 ≤ μ) (hrank : ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν ≤ μ) :
    Real.log 2 * ∫ k : Fin N, (zetaBinaryCodeLength μ (k : ℕ) : ℝ) ∂ν ≤
      μ + Real.log (μ + 1) + 1 + Real.log 2 := by
  have hlin := integral_zetaBinaryCodeLength_le_linear ν hμ
  have hmono :
      (1 + (μ + 1)⁻¹) * ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν ≤ (1 + (μ + 1)⁻¹) * μ :=
    mul_le_mul_of_nonneg_left hrank (by positivity)
  linarith [log_add_two_add_mul_le hμ]

private def kraftPos (μ : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      (kraftPos μ k + 1) * 2 ^ (zetaBinaryCodeLength μ (k + 1) - zetaBinaryCodeLength μ k)

private def msbBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, x => msbBits m (x / 2) ++ [decide (x % 2 = 1)]

/-- Constructive universal prefix-free binary code on `ℕ` realizing lengths
`zetaBinaryCodeLength μ k` via sequential Kraft dyadic-interval allocation. -/
def natZetaBinaryCode (μ : ℝ) (k : ℕ) : List Bool :=
  msbBits (zetaBinaryCodeLength μ k) (kraftPos μ k)

private lemma kraftPos_eq_rec (μ : ℝ) (k : ℕ) :
    kraftPos μ k =
      Nat.rec 0
        (fun j p ↦ (p + 1) * 2 ^ (zetaBinaryCodeLength μ (j + 1) - zetaBinaryCodeLength μ j))
        k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [kraftPos, ih]

private lemma msbBits_eq_ofFn (m x : ℕ) :
    msbBits m x =
      List.ofFn fun i : Fin m ↦ decide ((x / 2 ^ (m - 1 - (i : ℕ))) % 2 = 1) := by
  induction m generalizing x with
  | zero => simp [msbBits]
  | succ m ih =>
    rw [msbBits, ih (x / 2), List.ofFn_succ', List.concat_eq_append]
    congr 1
    · congr 1
      funext i
      have hidx : m + 1 - 1 - (i.castSucc : ℕ) = m - 1 - (i : ℕ) + 1 := by
        have hi : (i : ℕ) < m := i.isLt
        simp only [Fin.val_castSucc]
        omega
      rw [hidx, pow_succ', ← Nat.div_div_eq_div_mul]
    · simp

/-- Definitional unfolding of `natZetaBinaryCode`. -/
theorem natZetaBinaryCode_def (μ : ℝ) (k : ℕ) :
    natZetaBinaryCode μ k =
      List.ofFn fun i : Fin (zetaBinaryCodeLength μ k) ↦
        decide
          (((Nat.rec 0
              (fun j p ↦
                (p + 1) * 2 ^ (zetaBinaryCodeLength μ (j + 1) - zetaBinaryCodeLength μ j))
              k) / 2 ^ (zetaBinaryCodeLength μ k - 1 - (i : ℕ))) % 2 = 1) := by
  rw [natZetaBinaryCode, msbBits_eq_ofFn, kraftPos_eq_rec]

private lemma length_msbBits (m x : ℕ) : (msbBits m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [msbBits, ih]

/-- Codeword length identity for `natZetaBinaryCode`. -/
@[simp, grind =]
theorem length_natZetaBinaryCode (μ : ℝ) (k : ℕ) :
    (natZetaBinaryCode μ k).length = zetaBinaryCodeLength μ k :=
  length_msbBits _ _

private lemma kraftPos_add_one_eq_sum {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    ((kraftPos μ k + 1 : ℕ) : ℝ) =
      (2 : ℝ) ^ zetaBinaryCodeLength μ k *
        ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ j := by
  induction k with
  | zero =>
    simp [kraftPos]
  | succ k ih =>
    have hle : zetaBinaryCodeLength μ k ≤ zetaBinaryCodeLength μ (k + 1) :=
      zetaBinaryCodeLength_monotone hμ (Nat.le_succ k)
    have hpow :
        (2 : ℝ) ^ zetaBinaryCodeLength μ k *
            (2 : ℝ) ^ (zetaBinaryCodeLength μ (k + 1) - zetaBinaryCodeLength μ k) =
          (2 : ℝ) ^ zetaBinaryCodeLength μ (k + 1) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hunit : (2 : ℝ) ^ zetaBinaryCodeLength μ (k + 1) *
        (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ (k + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc ((kraftPos μ (k + 1) + 1 : ℕ) : ℝ)
        = ((kraftPos μ k + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ (zetaBinaryCodeLength μ (k + 1) - zetaBinaryCodeLength μ k) + 1 := by
          simp [kraftPos]
      _ = ((2 : ℝ) ^ zetaBinaryCodeLength μ k *
            ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ j) *
            (2 : ℝ) ^ (zetaBinaryCodeLength μ (k + 1) - zetaBinaryCodeLength μ k) + 1 := by
          rw [ih]
      _ = (∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ j) *
            ((2 : ℝ) ^ zetaBinaryCodeLength μ k *
              (2 : ℝ) ^ (zetaBinaryCodeLength μ (k + 1) - zetaBinaryCodeLength μ k)) +
            (2 : ℝ) ^ zetaBinaryCodeLength μ (k + 1) *
              (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ (k + 1) := by
          rw [hunit]; ring
      _ = (2 : ℝ) ^ zetaBinaryCodeLength μ (k + 1) *
            ∑ j ∈ Finset.range (k + 2), (1 / 2 : ℝ) ^ zetaBinaryCodeLength μ j := by
          rw [hpow]
          conv_rhs => rw [Finset.sum_range_succ, mul_add]
          ring

private theorem kraftPos_add_one_le {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    kraftPos μ k + 1 ≤ 2 ^ zetaBinaryCodeLength μ k := by
  have hreal : ((kraftPos μ k + 1 : ℕ) : ℝ) ≤ ((2 ^ zetaBinaryCodeLength μ k : ℕ) : ℝ) := by
    rw [kraftPos_add_one_eq_sum hμ k, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sum_zetaBinaryCodeLength_le_one hμ (k + 1)) (by positivity)
  exact_mod_cast hreal

private lemma msbBits_inj :
    ∀ {m x₁ x₂ : ℕ}, x₁ < 2 ^ m → x₂ < 2 ^ m → msbBits m x₁ = msbBits m x₂ → x₁ = x₂
  | 0, x₁, x₂, hx₁, hx₂, _ => by omega
  | m + 1, x₁, x₂, hx₁, hx₂, heq => by
    have hd₁ : x₁ / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hx₁)
    have hd₂ : x₂ / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hx₂)
    obtain ⟨hpref, hlast⟩ := List.append_inj heq (by simp [length_msbBits])
    have hq : x₁ / 2 = x₂ / 2 := msbBits_inj hd₁ hd₂ hpref
    have hr : decide (x₁ % 2 = 1) = decide (x₂ % 2 = 1) := by simpa using hlast
    have hmod : x₁ % 2 = x₂ % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x₁ with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one x₂ with h2 | h2 <;>
        simp_all
    omega

private lemma msbBits_prefix_add (m : ℕ) :
    ∀ (d x : ℕ), msbBits m (x / 2 ^ d) <+: msbBits (m + d) x
  | 0, x => by simp
  | d + 1, x => by
    have h1 : msbBits m ((x / 2) / 2 ^ d) <+: msbBits (m + d) (x / 2) :=
      msbBits_prefix_add m d (x / 2)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
    exact h1.trans ⟨[decide (x % 2 = 1)], rfl⟩

private lemma div_eq_of_msbBits_prefix {m₁ m₂ x₁ x₂ : ℕ} (hle : m₁ ≤ m₂)
    (hx₁ : x₁ < 2 ^ m₁) (hx₂ : x₂ < 2 ^ m₂) (hpref : msbBits m₁ x₁ <+: msbBits m₂ x₂) :
    x₁ = x₂ / 2 ^ (m₂ - m₁) := by
  have hp2 : msbBits m₁ (x₂ / 2 ^ (m₂ - m₁)) <+: msbBits m₂ x₂ := by
    simpa [Nat.add_sub_of_le hle] using msbBits_prefix_add m₁ (m₂ - m₁) x₂
  rcases hpref with ⟨t₁, ht₁⟩
  rcases hp2 with ⟨t₂, ht₂⟩
  have heq : msbBits m₁ x₁ = msbBits m₁ (x₂ / 2 ^ (m₂ - m₁)) :=
    (List.append_inj (ht₁.trans ht₂.symm) (by simp [length_msbBits])).1
  have hlt : x₂ / 2 ^ (m₂ - m₁) < 2 ^ m₁ := by
    refine Nat.div_lt_of_lt_mul ?_
    rwa [mul_comm, ← pow_add, Nat.add_sub_of_le hle]
  exact msbBits_inj hx₁ hlt heq

private lemma kraftPos_mul_le {μ : ℝ} (hμ : 0 ≤ μ) (k₁ : ℕ) :
    ∀ k₂ : ℕ, k₁ < k₂ →
      (kraftPos μ k₁ + 1) * 2 ^ (zetaBinaryCodeLength μ k₂ - zetaBinaryCodeLength μ k₁) ≤
        kraftPos μ k₂
  | 0, hk => absurd hk (Nat.not_lt_zero k₁)
  | k₂ + 1, hk => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | rfl
    · have hih := kraftPos_mul_le hμ k₁ k₂ hk'
      have h12 : zetaBinaryCodeLength μ k₁ ≤ zetaBinaryCodeLength μ k₂ :=
        zetaBinaryCodeLength_monotone hμ hk'.le
      have h23 : zetaBinaryCodeLength μ k₂ ≤ zetaBinaryCodeLength μ (k₂ + 1) :=
        zetaBinaryCodeLength_monotone hμ (Nat.le_succ k₂)
      have hexp :
          zetaBinaryCodeLength μ k₂ - zetaBinaryCodeLength μ k₁ +
              (zetaBinaryCodeLength μ (k₂ + 1) - zetaBinaryCodeLength μ k₂) =
            zetaBinaryCodeLength μ (k₂ + 1) - zetaBinaryCodeLength μ k₁ := by
        omega
      calc (kraftPos μ k₁ + 1) *
              2 ^ (zetaBinaryCodeLength μ (k₂ + 1) - zetaBinaryCodeLength μ k₁)
          = (kraftPos μ k₁ + 1) * 2 ^ (zetaBinaryCodeLength μ k₂ - zetaBinaryCodeLength μ k₁) *
              2 ^ (zetaBinaryCodeLength μ (k₂ + 1) - zetaBinaryCodeLength μ k₂) := by
            rw [mul_assoc, ← pow_add, hexp]
        _ ≤ kraftPos μ k₂ * 2 ^ (zetaBinaryCodeLength μ (k₂ + 1) - zetaBinaryCodeLength μ k₂) :=
            Nat.mul_le_mul_right _ hih
        _ ≤ (kraftPos μ k₂ + 1) *
              2 ^ (zetaBinaryCodeLength μ (k₂ + 1) - zetaBinaryCodeLength μ k₂) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = kraftPos μ (k₂ + 1) := rfl
    · rfl

private lemma kraftPos_lt_div {μ : ℝ} (hμ : 0 ≤ μ) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    kraftPos μ k₁ < kraftPos μ k₂ / 2 ^ (zetaBinaryCodeLength μ k₂ - zetaBinaryCodeLength μ k₁) :=
  (Nat.le_div_iff_mul_le (pow_pos zero_lt_two _)).mpr (kraftPos_mul_le hμ k₁ k₂ hk)

/-- **Universal Prefix-Free Binary Code on `ℕ`**: for every $\mu \ge 0$, `natZetaBinaryCode μ`
is an injective prefix-free binary code on all of `ℕ`. -/
theorem isPrefixFreeCode_natZetaBinaryCode {μ : ℝ} (hμ : 0 ≤ μ) :
    InformationTheory.IsPrefixFreeCode (natZetaBinaryCode μ) := by
  refine InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun k₁ k₂ hpref ↦ ?_
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hlen : zetaBinaryCodeLength μ k₁ ≤ zetaBinaryCodeLength μ k₂ :=
      zetaBinaryCodeLength_monotone hμ hlt.le
    have hdiv := div_eq_of_msbBits_prefix hlen (kraftPos_add_one_le hμ k₁)
      (kraftPos_add_one_le hμ k₂) hpref
    exact absurd hdiv (kraftPos_lt_div hμ hlt).ne
  · rfl
  · have hlen₁ : zetaBinaryCodeLength μ k₁ ≤ zetaBinaryCodeLength μ k₂ := by
      simpa [length_natZetaBinaryCode] using hpref.length_le
    have hlen₂ : zetaBinaryCodeLength μ k₂ ≤ zetaBinaryCodeLength μ k₁ :=
      zetaBinaryCodeLength_monotone hμ hgt.le
    have hlen_eq : zetaBinaryCodeLength μ k₁ = zetaBinaryCodeLength μ k₂ :=
      le_antisymm hlen₁ hlen₂
    have hdiv := div_eq_of_msbBits_prefix hlen₁ (kraftPos_add_one_le hμ k₁)
      (kraftPos_add_one_le hμ k₂) hpref
    have hlt' := kraftPos_lt_div hμ hgt
    rw [hlen_eq, Nat.sub_self, pow_zero, Nat.div_one] at hdiv hlt'
    exact absurd hdiv.symm hlt'.ne

/-- Restriction of `natZetaBinaryCode μ` to `Fin N` is an injective prefix-free binary code
for every $N \in \mathbb{N}$ and $\mu \ge 0$. -/
theorem isPrefixFreeCode_fin_natZetaBinaryCode {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    InformationTheory.IsPrefixFreeCode (fun k : Fin N ↦ natZetaBinaryCode μ (k : ℕ)) :=
  InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun _ _ hpref ↦
    Fin.ext ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
      (isPrefixFreeCode_natZetaBinaryCode hμ)) _ _ hpref)

end BinaryZetaCode

/-! ### 3. Concavity, Jensen's Inequality, and Threshold Shift for `commRateBound` -/

section CommunicationRate

/-- Upper bound envelope $f(x) \coloneqq x + \log(x + 1) + 4$ (`main.tex`, Theorem 1 Part iii,
line 159, and Remark 4, line 184). -/
def commRateBound (x : ℝ) : ℝ := x + Real.log (x + 1) + 4

/-- Definitional unfolding of `commRateBound`. -/
theorem commRateBound_def (x : ℝ) : commRateBound x = x + Real.log (x + 1) + 4 := by rfl

/-- `commRateBound` is continuous on $[0, \infty)$. -/
theorem continuousOn_commRateBound : ContinuousOn commRateBound (Ici (0 : ℝ)) :=
  (continuousOn_id.add ((continuousOn_id.add continuousOn_const).log fun x (hx : 0 ≤ x) ↦ by
    simp; linarith)).add continuousOn_const

/-- `commRateBound` is monotone on $[0, \infty)$. -/
theorem monotoneOn_commRateBound : MonotoneOn commRateBound (Ici (0 : ℝ)) :=
  fun x (hx : 0 ≤ x) _ _ hxy ↦ by
    rw [commRateBound_def, commRateBound_def]
    linarith [Real.log_le_log (by linarith : 0 < x + 1) (by linarith : x + 1 ≤ _ + 1)]

/-- `commRateBound` is concave on $[0, \infty)$ (`main.tex`, Section V Part iii, line 328). -/
theorem concaveOn_commRateBound : ConcaveOn ℝ (Ici (0 : ℝ)) commRateBound := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
  simp only [commRateBound_def, smul_eq_mul]
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr (by linarith : 0 < x + 1))
    (mem_Ioi.mpr (by linarith : 0 < y + 1)) ha hb hab
  have hcomb : a * (x + 1) + b * (y + 1) = a * x + b * y + 1 := by linear_combination hab
  simp only [smul_eq_mul, hcomb] at hlog
  linarith

private theorem integrable_commRateBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hX_int : Integrable X P) :
    Integrable (commRateBound ∘ X) P := by
  have hm : AEStronglyMeasurable (commRateBound ∘ X) P :=
    (hX_int.aestronglyMeasurable.add ((Real.measurable_log.comp_aemeasurable
      (hX_int.aemeasurable.add aemeasurable_const)).aestronglyMeasurable)).add
      aestronglyMeasurable_const
  refine ((hX_int.const_mul 2).fun_add (integrable_const 4)).mono' hm ?_
  filter_upwards [hX_nn] with ω hω
  simp only [Function.comp_apply, commRateBound_def, Real.norm_eq_abs]
  have h1 := Real.log_nonneg (by linarith : 1 ≤ X ω + 1)
  have h2 := (Real.log_le_log (by linarith) (Real.add_one_le_exp (X ω))).trans_eq
    (Real.log_exp (X ω))
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **Jensen's inequality for `commRateBound`**. -/
theorem integral_commRateBound_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hX_int : Integrable X P) :
    ∫ ω, commRateBound (X ω) ∂P ≤ commRateBound (∫ ω, X ω ∂P) :=
  concaveOn_commRateBound.le_map_integral continuousOn_commRateBound isClosed_Ici hX_nn hX_int
    (integrable_commRateBound hX_nn hX_int)

/-- **Threshold shift inequality for binary Zeta code rate**: for every $x \ge 0$,
$(x + 1 + e^{-1}) + \log(x + 2 + e^{-1}) + 1 + \log 2 \le x + \log(x + 1) + 4$. -/
theorem shift_one_add_exp_neg_one_le_commRateBound {x : ℝ} (hx : 0 ≤ x) :
    (x + (1 + Real.exp (-1))) + Real.log (x + (1 + Real.exp (-1)) + 1) + 1 + Real.log 2 ≤
      commRateBound x := by
  rw [commRateBound_def]
  set e : ℝ := Real.exp (-1)
  have he_pos : 0 < e := Real.exp_pos (-1)
  have hx1_pos : 0 < x + 1 := by linarith
  have hratio_pos : 0 < (x + 2 + e) / (x + 1) := by positivity
  have hratio_le : (x + 2 + e) / (x + 1) ≤ 2 + e := by
    rw [div_le_iff₀ hx1_pos]
    nlinarith
  have hlog1 :
      Real.log (x + (1 + e) + 1) = Real.log (x + 1) + Real.log ((x + 2 + e) / (x + 1)) := by
    have hadd : x + (1 + e) + 1 = (x + 1) * ((x + 2 + e) / (x + 1)) := by
      field_simp [hx1_pos.ne']
      ring
    rw [hadd, Real.log_mul hx1_pos.ne' hratio_pos.ne']
  have hlog2 : Real.log ((x + 2 + e) / (x + 1)) ≤ Real.log (2 + e) :=
    Real.log_le_log hratio_pos hratio_le
  have h1e2_pos : 0 < 1 + e / 2 := by positivity
  have hlog3 : Real.log (2 + e) ≤ Real.log 2 + e / 2 := by
    have h2e : 2 + e = 2 * (1 + e / 2) := by ring
    rw [h2e, Real.log_mul two_ne_zero h1e2_pos.ne']
    linarith [Real.log_le_sub_one_of_pos h1e2_pos]
  have he_lt : e < 37 / 100 := by
    have he_inv : e = (Real.exp 1)⁻¹ := by simp [e, Real.exp_neg]
    rw [he_inv, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog2_lt : Real.log 2 < 69315 / 100000 := by
    linarith [Real.log_two_lt_d9]
  linarith

end CommunicationRate

end Papers.arxiv_2406_08193
