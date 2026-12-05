module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.ClockDist
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Morris Clock Concentration, Negative Moments, Monte Carlo, and `ψ_c(n)` Asymptotics

Formalization of Lemma `lem:probN` (lower and upper Chernoff tail bounds for the Morris clock
waiting time `N`), Lemma `lem:expN` (negative fractional moment bound `𝔼[N^{-α}]`),
Lemma `lem:total_run` (`k`-round total sample concentration), the Appendix B base-2 Monte Carlo
Chebyshev guarantee for estimating `𝔼[log₂ N]`, and the `ψ_c(n)` asymptotic order analysis
(including the exact `c ≤ 4` sufficiency and `c = 9` counterexample) from Tomer Berg, Or
Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

* **Tail concentration (`lem:probN`)**: `prob_clockTime_lt`, `prob_clockTime_ge`,
  `prob_clockTime_gt`.
* **Negative fractional moments (`lem:expN`)**: `morrisV`, `expect_clockTime_neg_rpow`.
* **`k`-round total sample concentration (`lem:total_run`)**: `clockSumDist`,
  `prob_sum_clockTime_gt`.
* **Appendix B Monte Carlo bound**: `clockTime_sq_logb_le`, `clockTime_sq_logb_le_logb`,
  `clockIIDDist`, `monteCarlo_log_clockTime_chebyshev`.
* **`ψ_c(n)` asymptotics**: `psiCConst`, `psiC`, `psiC_isBigO_of_le_four`,
  `not_psiC_isBigO_nine`.
-/

public section

noncomputable section

open scoped ENNReal NNReal BigOperators

open Filter Asymptotics Topology

namespace Papers.arxiv_2406_06312

private theorem pmf_tsum_toReal_eq_one' {α : Type*} (p : PMF α) :
    ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => PMF.apply_ne_top p a), PMF.tsum_coe, ENNReal.toReal_one]

private theorem pmf_summable_toReal' {α : Type*} (p : PMF α) :
    Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem hasSum_mul_of_norm {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hfn : Summable fun i => ‖f i‖)
    (hg : HasSum g b) (hgn : Summable fun j => ‖g j‖) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hfn hgn)

/-! ### 1. Lemma `lem:probN`: Chernoff Concentration Bounds for the Morris Clock -/

section ClockConcentration

private theorem one_add_inv_pow_le_exp (m : ℕ) (hm : 1 ≤ m) :
    (1 + (1 : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : 1 + (1 : ℝ) / (m : ℝ) ≤ Real.exp ((1 : ℝ) / (m : ℝ)) := by
    linarith [Real.add_one_le_exp ((1 : ℝ) / (m : ℝ))]
  calc (1 + (1 : ℝ) / (m : ℝ)) ^ m
      ≤ (Real.exp ((1 : ℝ) / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = Real.exp ((m : ℝ) * ((1 : ℝ) / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']

/-- Lower tail bound of Lemma `lem:probN` (`EntropyPaper.tex`,
lines 364–392): for `1 ≤ ℓ ≤ M - 1` and `m ≤ 2^ℓ`,
`Pr(N < m) ≤ e · 2^{-(1/2)(M - ℓ - 1)^2}`. -/
theorem prob_clockTime_lt {M ℓ m : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓM : ℓ ≤ M - 1)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ ℓ) :
    ∑' k : ℕ, (if k < m then (clockTimeDist M k).toReal else 0) ≤
      Real.exp 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((M - ℓ - 1 : ℕ) : ℝ) ^ 2) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.not_lt_zero, ↓reduceIte, tsum_zero]; positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := -Real.log (1 + 1 / (m : ℝ))
  have hs_neg : s < 0 := by
    simp only [s, neg_lt_zero]
    exact Real.log_pos (by linarith [div_pos zero_lt_one hm_pos])
  have hexp_ns : Real.exp (-s) = 1 + 1 / (m : ℝ) := by
    rw [show -s = Real.log (1 + 1 / (m : ℝ)) by simp [s], Real.exp_log (by positivity)]
  have hM1 : 1 ≤ M := by omega
  have hmgf_cond : ∀ k ∈ Finset.Ico 1 M, (1 - (2 : ℝ) ^ (-(k : ℤ))) * Real.exp s < 1 := by
    intro k _
    have h1 : 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) :=
      sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    have h2 : 1 - (2 : ℝ) ^ (-(k : ℤ)) < 1 := by
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) by positivity]
    have h3 : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs_neg
    nlinarith [Real.exp_pos s]
  have hmgf := clockTimeDist_mgf hM1 hmgf_cond
  have hchernoff :
      ∑' k : ℕ, (if k < m then (clockTimeDist M k).toReal else 0) ≤
        Real.exp (-s * m) *
          (∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1)))) := by
    have hterm : ∀ k : ℕ,
        (if k < m then (clockTimeDist M k).toReal else 0) ≤
          Real.exp (-s * m) * (Real.exp (s * k) * (clockTimeDist M k).toReal) := by
      intro k
      split_ifs with hk
      · have hle : (1 : ℝ) ≤ Real.exp (-s * m) * Real.exp (s * k) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have hkm : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hk
          nlinarith
        calc (clockTimeDist M k).toReal
            = 1 * (clockTimeDist M k).toReal := (one_mul _).symm
          _ ≤ (Real.exp (-s * m) * Real.exp (s * k)) * (clockTimeDist M k).toReal :=
              mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
          _ = Real.exp (-s * m) * (Real.exp (s * k) * (clockTimeDist M k).toReal) := by ring
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    have hsum_lhs : Summable (fun k : ℕ => if k < m then (clockTimeDist M k).toReal else 0) :=
      (pmf_summable_toReal' _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    calc ∑' k : ℕ, (if k < m then (clockTimeDist M k).toReal else 0)
        ≤ ∑' k : ℕ, Real.exp (-s * m) * (Real.exp (s * k) * (clockTimeDist M k).toReal) :=
          hsum_lhs.tsum_le_tsum hterm (hmgf.summable.mul_left _)
      _ = Real.exp (-s * m) * ∑' k : ℕ, Real.exp (s * k) * (clockTimeDist M k).toReal :=
          tsum_mul_left
      _ = _ := by rw [hmgf.tsum_eq]
  have hpref : Real.exp (-s * m) ≤ Real.exp 1 := by
    rw [show Real.exp (-s * m) = (1 + 1 / (m : ℝ)) ^ m by
      rw [mul_comm, Real.exp_nat_mul, hexp_ns]]
    exact one_add_inv_pow_le_exp m hm1
  have hprod_le :
      ∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1))) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((M - ℓ - 1 : ℕ) : ℝ) ^ 2) := by
    have hfac_simp : ∀ k : ℕ,
        1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1) = 1 + (2 : ℝ) ^ k / (m : ℝ) := fun k => by
      rw [hexp_ns]; ring
    simp_rw [hfac_simp]
    have hsub_le :
        ∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k / (m : ℝ))) ≤
          ∏ k ∈ Finset.Ico (ℓ + 1) M, (1 / (2 : ℝ) ^ (k - ℓ)) := by
      have hsplit : Finset.Ico 1 M = Finset.Ico 1 (ℓ + 1) ∪ Finset.Ico (ℓ + 1) M := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 (ℓ + 1)) (Finset.Ico (ℓ + 1) M) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Ico] at hk1 hk2; omega
      rw [hsplit, Finset.prod_union hdisj]
      have hle1 : ∏ k ∈ Finset.Ico 1 (ℓ + 1), (1 / (1 + (2 : ℝ) ^ k / (m : ℝ))) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => by positivity) fun k _ =>
          div_le_one_of_le₀ (by linarith [div_nonneg (pow_nonneg zero_le_two k) hm_pos.le])
            (by positivity)
      have hle2 :
          ∏ k ∈ Finset.Ico (ℓ + 1) M, (1 / (1 + (2 : ℝ) ^ k / (m : ℝ))) ≤
            ∏ k ∈ Finset.Ico (ℓ + 1) M, (1 / (2 : ℝ) ^ (k - ℓ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hdiv : (2 : ℝ) ^ (k - ℓ) ≤ (2 : ℝ) ^ k / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]
          calc (2 : ℝ) ^ (k - ℓ) * (m : ℝ)
              ≤ (2 : ℝ) ^ (k - ℓ) * (2 : ℝ) ^ ℓ :=
                mul_le_mul_of_nonneg_left hm (by positivity)
            _ = (2 : ℝ) ^ ((k - ℓ) + ℓ) := (pow_add 2 _ _).symm
            _ = (2 : ℝ) ^ k := by rw [Nat.sub_add_cancel (by omega)]
        linarith
      calc (∏ k ∈ Finset.Ico 1 (ℓ + 1), (1 / (1 + (2 : ℝ) ^ k / (m : ℝ)))) *
              (∏ k ∈ Finset.Ico (ℓ + 1) M, (1 / (1 + (2 : ℝ) ^ k / (m : ℝ))))
          ≤ 1 * (∏ k ∈ Finset.Ico (ℓ + 1) M, (1 / (2 : ℝ) ^ (k - ℓ))) :=
            mul_le_mul hle1 hle2 (Finset.prod_nonneg fun _ _ => by positivity) zero_le_one
        _ = _ := one_mul _
    refine hsub_le.trans ?_
    set d := M - ℓ - 1
    have hreindex :
        ∏ k ∈ Finset.Ico (ℓ + 1) M, (1 / (2 : ℝ) ^ (k - ℓ)) =
          ((2 : ℝ) ^ (∑ j ∈ Finset.range d, (j + 1)))⁻¹ := by
      rw [show (∏ k ∈ Finset.Ico (ℓ + 1) M, (1 / (2 : ℝ) ^ (k - ℓ))) =
          (∏ k ∈ Finset.Ico (ℓ + 1) M, (2 : ℝ) ^ (k - ℓ))⁻¹ by
        simp [one_div, Finset.prod_inv_distrib]]
      congr 1; rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_bij (fun k _ => k - (ℓ + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + (ℓ + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; congr 1; omega
    rw [hreindex]
    have hsum_ge : (1 / 2 : ℝ) * (d : ℝ) ^ 2 ≤ ((∑ j ∈ Finset.range d, (j + 1) : ℕ) : ℝ) := by
      have hnat : 2 * ∑ j ∈ Finset.range d, (j + 1) = d * (d + 1) := by
        induction d with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have hreal : 2 * ((∑ j ∈ Finset.range d, (j + 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
        exact_mod_cast hnat
      nlinarith
    rw [show ((2 : ℝ) ^ (∑ j ∈ Finset.range d, (j + 1)))⁻¹ =
        (2 : ℝ) ^ (-((∑ j ∈ Finset.range d, (j + 1) : ℕ) : ℝ)) by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact hchernoff.trans (mul_le_mul hpref hprod_le
    (Finset.prod_nonneg fun k _ => by
      rw [show 1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1) = 1 + (2 : ℝ) ^ k / (m : ℝ) by
        rw [hexp_ns]; ring]; positivity)
    (Real.exp_pos 1).le)

/-- Upper tail bound of Lemma `lem:probN` (non-strict `N ≥ m` form used in Appendix C, line 935):
for `2 ≤ n`, `0 < c`, `0 ≤ α`, `α * (4 * n^c) ≤ m`, `Pr(N ≥ m) ≤ 5 e^{-α}`. -/
theorem prob_clockTime_ge {n m : ℕ} {c α : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (_hα : 0 ≤ α)
    (hm : α * (4 * (n : ℝ) ^ c) ≤ (m : ℝ)) :
    ∑' k : ℕ, (if m ≤ k then (clockTimeDist (clockStates n c) k).toReal else 0) ≤
      5 * Real.exp (-α) := by
  set M := clockStates n c
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  have hM1 : 1 ≤ M := by omega
  have h4nc_gt : (1 : ℝ) < 4 * (n : ℝ) ^ c := by
    have : (1 : ℝ) < (n : ℝ) ^ c :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) hc
    linarith
  have h1sub_pos : 0 < 1 - 1 / (4 * (n : ℝ) ^ c) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact h4nc_gt
  set s : ℝ := -Real.log (1 - 1 / (4 * (n : ℝ) ^ c))
  have hs_pos : 0 < s := by
    simp only [s, neg_pos]
    exact Real.log_neg h1sub_pos
      (by linarith [div_pos zero_lt_one (by positivity : 0 < 4 * (n : ℝ) ^ c)])
  have hexp_ns : Real.exp (-s) = 1 - 1 / (4 * (n : ℝ) ^ c) := by
    rw [show -s = Real.log (1 - 1 / (4 * (n : ℝ) ^ c)) by simp [s], Real.exp_log h1sub_pos]
  have hexp_s : Real.exp s = (1 - 1 / (4 * (n : ℝ) ^ c))⁻¹ := by
    rw [show s = -Real.log (1 - 1 / (4 * (n : ℝ) ^ c)) from rfl, Real.exp_neg,
      Real.exp_log h1sub_pos]
  have h2M_lt : (2 : ℝ) ^ M < 4 * (n : ℝ) ^ c := two_pow_clockStates_lt hn hc
  have hmgf_cond : ∀ k ∈ Finset.Ico 1 M, (1 - (2 : ℝ) ^ (-(k : ℤ))) * Real.exp s < 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hexp_s, mul_inv_lt_iff₀ h1sub_pos, one_mul, sub_lt_sub_iff_left, zpow_neg, zpow_natCast,
      inv_eq_one_div]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    exact (pow_le_pow_right₀ (by norm_num) hk.2.le).trans_lt h2M_lt
  have hmgf := clockTimeDist_mgf hM1 hmgf_cond
  have hchernoff :
      ∑' k : ℕ, (if m ≤ k then (clockTimeDist M k).toReal else 0) ≤
        Real.exp (-s * m) *
          (∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1)))) := by
    have hterm : ∀ k : ℕ,
        (if m ≤ k then (clockTimeDist M k).toReal else 0) ≤
          Real.exp (-s * m) * (Real.exp (s * k) * (clockTimeDist M k).toReal) := by
      intro k
      split_ifs with hk
      · have hle : (1 : ℝ) ≤ Real.exp (-s * m) * Real.exp (s * k) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          nlinarith
        calc (clockTimeDist M k).toReal
            = 1 * (clockTimeDist M k).toReal := (one_mul _).symm
          _ ≤ (Real.exp (-s * m) * Real.exp (s * k)) * (clockTimeDist M k).toReal :=
              mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
          _ = Real.exp (-s * m) * (Real.exp (s * k) * (clockTimeDist M k).toReal) := by ring
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    have hsum_lhs : Summable (fun k : ℕ => if m ≤ k then (clockTimeDist M k).toReal else 0) :=
      (pmf_summable_toReal' _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    calc ∑' k : ℕ, (if m ≤ k then (clockTimeDist M k).toReal else 0)
        ≤ ∑' k : ℕ, Real.exp (-s * m) * (Real.exp (s * k) * (clockTimeDist M k).toReal) :=
          hsum_lhs.tsum_le_tsum hterm (hmgf.summable.mul_left _)
      _ = Real.exp (-s * m) * ∑' k : ℕ, Real.exp (s * k) * (clockTimeDist M k).toReal :=
          tsum_mul_left
      _ = _ := by rw [hmgf.tsum_eq]
  have hpref : Real.exp (-s * m) ≤ Real.exp (-α) := by
    rw [show Real.exp (-s * m) = (1 - 1 / (4 * (n : ℝ) ^ c)) ^ m by
      rw [mul_comm, Real.exp_nat_mul, hexp_ns]]
    have h1 : 1 - 1 / (4 * (n : ℝ) ^ c) ≤ Real.exp (-(1 / (4 * (n : ℝ) ^ c))) := by
      linarith [Real.add_one_le_exp (-(1 / (4 * (n : ℝ) ^ c)))]
    calc (1 - 1 / (4 * (n : ℝ) ^ c)) ^ m
        ≤ (Real.exp (-(1 / (4 * (n : ℝ) ^ c)))) ^ m := pow_le_pow_left₀ h1sub_pos.le h1 m
      _ = Real.exp ((m : ℝ) * -(1 / (4 * (n : ℝ) ^ c))) := (Real.exp_nat_mul _ m).symm
      _ ≤ Real.exp (-α) := by
          rw [Real.exp_le_exp]
          have hdiv : α ≤ (m : ℝ) / (4 * (n : ℝ) ^ c) := (le_div_iff₀ (by positivity)).mpr hm
          linarith [show (m : ℝ) * -(1 / (4 * (n : ℝ) ^ c)) =
            -((m : ℝ) / (4 * (n : ℝ) ^ c)) by ring]
  have hprod_le :
      ∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1))) ≤ 4 := by
    have hfac_pos : ∀ k ∈ Finset.Ico 1 M, 0 < 1 - (2 : ℝ) ^ (-((M - k : ℕ) : ℤ)) := by
      intro k hk; rw [Finset.mem_Ico] at hk
      rw [sub_pos, zpow_neg, zpow_natCast, inv_lt_one_iff₀]
      right; exact one_lt_pow₀ one_lt_two (by omega)
    have hfac_ge : ∀ k ∈ Finset.Ico 1 M,
        1 - (2 : ℝ) ^ (-((M - k : ℕ) : ℤ)) ≤ 1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1) := by
      intro k hk; rw [Finset.mem_Ico] at hk
      rw [hexp_ns, show 1 + (2 : ℝ) ^ k * (1 - 1 / (4 * (n : ℝ) ^ c) - 1) =
        1 - (2 : ℝ) ^ k / (4 * (n : ℝ) ^ c) by ring]
      have hdiv : (2 : ℝ) ^ k / (4 * (n : ℝ) ^ c) ≤ (2 : ℝ) ^ (-((M - k : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul, ← pow_add, Nat.add_sub_cancel' hk.2.le]
        exact h2M_lt.le
      linarith
    have hstep1 :
        ∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1))) ≤
          ∏ k ∈ Finset.Ico 1 M, (1 / (1 - (2 : ℝ) ^ (-((M - k : ℕ) : ℤ)))) :=
      Finset.prod_le_prod₀
        (fun k hk => div_nonneg zero_le_one (lt_of_lt_of_le (hfac_pos k hk) (hfac_ge k hk)).le)
        (fun k hk => one_div_le_one_div_of_le (hfac_pos k hk) (hfac_ge k hk))
    refine hstep1.trans ?_
    have hqeq :
        ∏ k ∈ Finset.Ico 1 M, (1 / (1 - (2 : ℝ) ^ (-((M - k : ℕ) : ℤ)))) =
          (qProd (M - 1))⁻¹ := by
      rw [show (∏ k ∈ Finset.Ico 1 M, (1 / (1 - (2 : ℝ) ^ (-((M - k : ℕ) : ℤ))))) =
          (∏ k ∈ Finset.Ico 1 M, (1 - (2 : ℝ) ^ (-((M - k : ℕ) : ℤ))))⁻¹ by
        simp [one_div, Finset.prod_inv_distrib]]
      congr 1; rw [qProd_def]
      refine Finset.prod_bij (fun k _ => M - k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨M - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; congr 2; congr 1; omega
    rw [hqeq, inv_le_iff_one_le_mul₀ (qProd_pos (M - 1))]
    linarith [qProd_lower_bound (M - 1), (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ ((M - 1) + 1))]
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1))) := by
    refine Finset.prod_nonneg fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have h1 : (2 : ℝ) ^ k / (4 * (n : ℝ) ^ c) < 1 := by
      rw [div_lt_one (by positivity)]
      exact (pow_le_pow_right₀ (by norm_num) hk.2.le).trans_lt h2M_lt
    rw [hexp_ns, show 1 + (2 : ℝ) ^ k * (1 - 1 / (4 * (n : ℝ) ^ c) - 1) =
      1 - (2 : ℝ) ^ k / (4 * (n : ℝ) ^ c) by ring]
    exact div_nonneg zero_le_one (by linarith)
  have h4 : Real.exp (-s * m) *
      (∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1)))) ≤
      4 * Real.exp (-α) := by
    calc Real.exp (-s * m) *
            (∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (Real.exp (-s) - 1))))
        ≤ Real.exp (-α) * 4 := mul_le_mul hpref hprod_le hprod_nn (Real.exp_pos _).le
      _ = 4 * Real.exp (-α) := mul_comm _ _
  linarith [hchernoff, h4, Real.exp_pos (-α)]

/-- Strict upper tail bound of Lemma `lem:probN` (`EntropyPaper.tex`,
lines 369–372): `Pr(N > m) ≤ 5 e^{-α}` whenever `m ≥ α · 4 n^c`. -/
theorem prob_clockTime_gt {n m : ℕ} {c α : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (hα : 0 ≤ α)
    (hm : α * (4 * (n : ℝ) ^ c) ≤ (m : ℝ)) :
    ∑' k : ℕ, (if m < k then (clockTimeDist (clockStates n c) k).toReal else 0) ≤
      5 * Real.exp (-α) := by
  have hs1 : Summable (fun k : ℕ =>
      if m < k then (clockTimeDist (clockStates n c) k).toReal else 0) :=
    (pmf_summable_toReal' _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hs2 : Summable (fun k : ℕ =>
      if m ≤ k then (clockTimeDist (clockStates n c) k).toReal else 0) :=
    (pmf_summable_toReal' _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  refine (hs1.tsum_le_tsum (fun k => ?_) hs2).trans (prob_clockTime_ge hn hc hα hm)
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

end ClockConcentration

/-! ### 2. Lemma `lem:expN`: Negative Fractional Moment Bound -/

section NegMoments

/-- Exponent correction `v_n(α) = √(2 c α³ / log₂ n) + α / log₂ n` from Lemma `lem:expN`. -/
def morrisV (n : ℕ) (c α : ℝ) : ℝ :=
  Real.sqrt (2 * c * α ^ 3 / Real.logb 2 n) + α / Real.logb 2 n

theorem morrisV_def (n : ℕ) (c α : ℝ) :
    morrisV n c α = Real.sqrt (2 * c * α ^ 3 / Real.logb 2 n) + α / Real.logb 2 n := by rfl

private theorem logb_mul_exp_eq {n : ℕ} {c α : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (hα : 0 < α) :
    Real.logb 2 n * (-c * α + morrisV n c α) =
      -α * (c * Real.logb 2 n) + α * Real.sqrt (2 * α * (c * Real.logb 2 n)) + α := by
  have hlog : 0 < Real.logb 2 n := Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  rw [morrisV_def, mul_add, mul_add, mul_div_cancel₀ _ hlog.ne']
  have hsqrt : Real.logb 2 n * Real.sqrt (2 * c * α ^ 3 / Real.logb 2 n) =
      α * Real.sqrt (2 * α * (c * Real.logb 2 n)) := by
    have hL : Real.logb 2 n * Real.sqrt (2 * c * α ^ 3 / Real.logb 2 n) =
        Real.sqrt (Real.logb 2 n ^ 2 * (2 * c * α ^ 3 / Real.logb 2 n)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog.le]
    have hR : α * Real.sqrt (2 * α * (c * Real.logb 2 n)) =
        Real.sqrt (α ^ 2 * (2 * α * (c * Real.logb 2 n))) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le]
    rw [hL, hR]; congr 1; field_simp
  rw [hsqrt]; ring

private theorem exp_func_antitone {α u B : ℝ} (hα : 0 < α) (hu : α / 2 ≤ u) (huB : u ≤ B) :
    -α * B + α * Real.sqrt (2 * α * B) + α ≤ -α * u + α * Real.sqrt (2 * α * u) + α := by
  have h0 : 0 ≤ u := by linarith
  have hB0 : 0 ≤ B := by linarith
  suffices h : Real.sqrt (2 * α * B) - Real.sqrt (2 * α * u) ≤ B - u by nlinarith
  have hsq : Real.sqrt (2 * α * B) ^ 2 - Real.sqrt (2 * α * u) ^ 2 = 2 * α * (B - u) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hsum_pos : 2 * α ≤ Real.sqrt (2 * α * B) + Real.sqrt (2 * α * u) := by
    have h1 : α ≤ Real.sqrt (2 * α * u) := by
      have : α ^ 2 ≤ 2 * α * u := by nlinarith
      calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα.le).symm
        _ ≤ Real.sqrt (2 * α * u) := Real.sqrt_le_sqrt this
    have h2 : Real.sqrt (2 * α * u) ≤ Real.sqrt (2 * α * B) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hdiff_nn : 0 ≤ Real.sqrt (2 * α * B) - Real.sqrt (2 * α * u) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
  nlinarith [show (Real.sqrt (2 * α * B) - Real.sqrt (2 * α * u)) *
    (Real.sqrt (2 * α * B) + Real.sqrt (2 * α * u)) = 2 * α * (B - u) by linarith [hsq]]

/-- Lemma `lem:expN` (`EntropyPaper.tex`, lines 403–420):
for `2 ≤ n`, `1 < c`, `0 < α ≤ 1`, and `M = clockStates n c`,
`𝔼[N^{-α}] ≤ (e + 1) · n^{-c α + v_n(α)}`. -/
theorem expect_clockTime_neg_rpow {n : ℕ} {c α : ℝ} (hn : 2 ≤ n) (hc : 1 < c)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-α) * (clockTimeDist (clockStates n c) m).toReal) ∧
      ∑' m : ℕ, (m : ℝ) ^ (-α) * (clockTimeDist (clockStates n c) m).toReal ≤
        (Real.exp 1 + 1) * (n : ℝ) ^ (-c * α + morrisV n c α) := by
  set B := clockBits n c
  set M := clockStates n c
  have hMB : M = B + 1 := clockStates_def n c
  have hc0 : 0 < c := by linarith
  have hB_pos : 1 ≤ B := clockBits_pos hn hc0
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc0
  have hterm_le_one : ∀ m : ℕ,
      (m : ℝ) ^ (-α) * (clockTimeDist M m).toReal ≤ (clockTimeDist M m).toReal := by
    intro m
    rcases m with _ | m
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
    · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        (Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith))
  have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-α) * (clockTimeDist M m).toReal) :=
    (pmf_summable_toReal' _).of_nonneg_of_le
      (fun m => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) ENNReal.toReal_nonneg)
      hterm_le_one
  refine ⟨hsumm, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)
  set u : ℝ := c * Real.logb 2 n
  have hu_gt : 1 < u := by nlinarith
  have hu_le_B : u ≤ (B : ℝ) := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (le_two_pow_clockBits (n := n) (c := c))
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    exact hlog
  have hnrpow : (n : ℝ) ^ (-c * α + morrisV n c α) =
      (2 : ℝ) ^ (-α * u + α * Real.sqrt (2 * α * u) + α) := by
    have hbase : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n :=
      (Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos).symm
    conv_lhs => rw [hbase, ← Real.rpow_mul zero_le_two]
    rw [logb_mul_exp_eq hn hc0 hα0]
  set k : ℕ := Nat.ceil (Real.sqrt (2 * α * (B : ℝ)))
  by_cases hkB : k < B
  · set ℓ : ℕ := B - k
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓM : ℓ ≤ M - 1 := by omega
    have hMl1 : M - ℓ - 1 = k := by omega
    set m : ℕ := 2 ^ ℓ
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ ℓ := by simp [m]
    have hsplit : ∀ j : ℕ,
        (j : ℝ) ^ (-α) * (clockTimeDist M j).toReal ≤
          (if j < m then (clockTimeDist M j).toReal else 0) +
            ((2 : ℝ) ^ (-(ℓ : ℝ) * α)) * (clockTimeDist M j).toReal := by
      intro j
      by_cases hj : j < m
      · simp only [hj, ↓reduceIte]
        have hnn : 0 ≤ (2 : ℝ) ^ (-(ℓ : ℝ) * α) * (clockTimeDist M j).toReal := by positivity
        linarith [hterm_le_one j]
      · simp only [hj, ↓reduceIte, zero_add]
        have hjm : (2 : ℝ) ^ ℓ ≤ (j : ℝ) := by
          have : m ≤ j := Nat.le_of_not_lt hj; exact_mod_cast this
        have hrpow : (j : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(ℓ : ℝ) * α) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hjm (by linarith)).trans_eq ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf
        exact mul_le_mul_of_nonneg_right hrpow ENNReal.toReal_nonneg
    have hs_lt : Summable (fun j : ℕ => if j < m then (clockTimeDist M j).toReal else 0) :=
      (pmf_summable_toReal' _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    have hs_tail : Summable (fun j : ℕ => (2 : ℝ) ^ (-(ℓ : ℝ) * α) * (clockTimeDist M j).toReal) :=
      (pmf_summable_toReal' _).mul_left _
    have hbound1 :
        ∑' j : ℕ, (j : ℝ) ^ (-α) * (clockTimeDist M j).toReal ≤
          Real.exp 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) + (2 : ℝ) ^ (-(ℓ : ℝ) * α) := by
      calc ∑' j : ℕ, (j : ℝ) ^ (-α) * (clockTimeDist M j).toReal
          ≤ ∑' j : ℕ, ((if j < m then (clockTimeDist M j).toReal else 0) +
              (2 : ℝ) ^ (-(ℓ : ℝ) * α) * (clockTimeDist M j).toReal) :=
            hsumm.tsum_le_tsum hsplit (hs_lt.add hs_tail)
        _ = (∑' j : ℕ, if j < m then (clockTimeDist M j).toReal else 0) +
              (2 : ℝ) ^ (-(ℓ : ℝ) * α) * (∑' j : ℕ, (clockTimeDist M j).toReal) := by
            rw [hs_lt.tsum_add hs_tail, tsum_mul_left]
        _ ≤ Real.exp 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((M - ℓ - 1 : ℕ) : ℝ) ^ 2) +
              (2 : ℝ) ^ (-(ℓ : ℝ) * α) * 1 := by
            rw [pmf_tsum_toReal_eq_one']; gcongr; exact prob_clockTime_lt hℓ1 hℓM hm_le
        _ = Real.exp 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) + (2 : ℝ) ^ (-(ℓ : ℝ) * α) := by
            rw [hMl1, mul_one]
    have hk_ge : Real.sqrt (2 * α * (B : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < Real.sqrt (2 * α * (B : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hexp1 : -(1 / 2 : ℝ) * (k : ℝ) ^ 2 ≤ -α * u + α * Real.sqrt (2 * α * u) + α := by
      have hk2 : 2 * α * (B : ℝ) ≤ (k : ℝ) ^ 2 := by
        calc 2 * α * (B : ℝ) = Real.sqrt (2 * α * (B : ℝ)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_ge 2
      have hnn : 0 ≤ α * Real.sqrt (2 * α * u) + α := by positivity
      nlinarith
    have hexp2 : -(ℓ : ℝ) * α ≤ -α * u + α * Real.sqrt (2 * α * u) + α := by
      have hℓ_cast : (ℓ : ℝ) = (B : ℝ) - (k : ℝ) := Nat.cast_sub hkB.le
      have h1 : -(ℓ : ℝ) * α ≤ -α * (B : ℝ) + α * Real.sqrt (2 * α * (B : ℝ)) + α := by
        rw [hℓ_cast]; nlinarith
      exact h1.trans (exp_func_antitone hα0 (by linarith) hu_le_B)
    have hpow1 : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) ≤ (n : ℝ) ^ (-c * α + morrisV n c α) := by
      rw [hnrpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
    have hpow2 : (2 : ℝ) ^ (-(ℓ : ℝ) * α) ≤ (n : ℝ) ^ (-c * α + morrisV n c α) := by
      rw [hnrpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2
    calc ∑' j : ℕ, (j : ℝ) ^ (-α) * (clockTimeDist M j).toReal
        ≤ Real.exp 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ) ^ 2) + (2 : ℝ) ^ (-(ℓ : ℝ) * α) :=
          hbound1
      _ ≤ Real.exp 1 * (n : ℝ) ^ (-c * α + morrisV n c α) +
            (n : ℝ) ^ (-c * α + morrisV n c α) := by gcongr
      _ = (Real.exp 1 + 1) * (n : ℝ) ^ (-c * α + morrisV n c α) := by ring
  · have hBk : (B : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hkB)
    have hk_lt : (k : ℝ) < Real.sqrt (2 * α * (B : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hexp_nonneg : 0 ≤ -α * u + α * Real.sqrt (2 * α * u) + α := by
      have hB_exp : 0 ≤ -α * (B : ℝ) + α * Real.sqrt (2 * α * (B : ℝ)) + α := by nlinarith
      exact hB_exp.trans (exp_func_antitone hα0 (by linarith) hu_le_B)
    have hge1 : 1 ≤ (n : ℝ) ^ (-c * α + morrisV n c α) := by
      rw [hnrpow]; exact Real.one_le_rpow (by norm_num) hexp_nonneg
    have hlhs_le1 : ∑' m : ℕ, (m : ℝ) ^ (-α) * (clockTimeDist M m).toReal ≤ 1 := by
      calc ∑' m : ℕ, (m : ℝ) ^ (-α) * (clockTimeDist M m).toReal
          ≤ ∑' m : ℕ, (clockTimeDist M m).toReal :=
            hsumm.tsum_le_tsum hterm_le_one (pmf_summable_toReal' _)
        _ = 1 := pmf_tsum_toReal_eq_one' _
    have hexp1_gt : (1 : ℝ) ≤ Real.exp 1 + 1 := by linarith [Real.exp_pos 1]
    nlinarith

end NegMoments

/-! ### 3. Lemma `lem:total_run`: `k`-Round Total Sample Concentration -/

section TotalRun

/-- Distribution of the sum `∑_{i=1}^k N_i` of `k` independent Morris clock running times. -/
def clockSumDist (M : ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | k + 1 => (clockSumDist M k).bind fun a => (clockTimeDist M).map (a + ·)

@[simp]
theorem clockSumDist_zero (M : ℕ) : clockSumDist M 0 = PMF.pure 0 := by rfl

@[simp]
theorem clockSumDist_succ (M k : ℕ) :
    clockSumDist M (k + 1) = (clockSumDist M k).bind fun a => (clockTimeDist M).map (a + ·) := by
  rfl

private theorem prob_sum_clockTime_gt_union (M : ℕ) (m : ℝ) (k : ℕ) :
    ∑' s : ℕ, (if (k : ℝ) * m < (s : ℝ) then (clockSumDist M k s).toReal else 0) ≤
      (k : ℝ) * ∑' s : ℕ, (if m < (s : ℝ) then (clockTimeDist M s).toReal else 0) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, clockSumDist_zero]
    rw [tsum_eq_single 0 (fun s hs => by simp [PMF.pure_apply, hs])]
    simp
  | succ k ih =>
    have hle_enn :
        (∑' s : ℕ, if ((k + 1 : ℕ) : ℝ) * m < (s : ℝ) then clockSumDist M (k + 1) s else 0) ≤
          (∑' a : ℕ, if (k : ℝ) * m < (a : ℝ) then clockSumDist M k a else 0) +
          (∑' b : ℕ, if m < (b : ℝ) then clockTimeDist M b else 0) := by
      have hstep : ∀ s : ℕ,
          (if ((k + 1 : ℕ) : ℝ) * m < (s : ℝ) then clockSumDist M (k + 1) s else 0) =
            ∑' ab : ℕ × ℕ,
              if ((k + 1 : ℕ) : ℝ) * m < (s : ℝ) ∧ ab.1 + ab.2 = s
              then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0 := fun s => by
        rw [clockSumDist_succ, PMF.bind_apply, tsum_prod' (f := fun ab : ℕ × ℕ =>
          if ((k + 1 : ℕ) : ℝ) * m < (s : ℝ) ∧ ab.1 + ab.2 = s
          then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0)]
        by_cases hs : ((k + 1 : ℕ) : ℝ) * m < (s : ℝ)
        · simp only [hs, ↓reduceIte, true_and]
          refine tsum_congr fun a => ?_
          rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun b => ?_
          by_cases hab : a + b = s
          · simp [hab]
          · simp [hab, Ne.symm hab]
        · simp only [hs, ↓reduceIte, false_and, tsum_zero]
      simp_rw [hstep]
      rw [tsum_comm]
      have hinner : ∀ ab : ℕ × ℕ,
          (∑' s : ℕ, if ((k + 1 : ℕ) : ℝ) * m < (s : ℝ) ∧ ab.1 + ab.2 = s
            then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0) ≤
          (if (k : ℝ) * m < (ab.1 : ℝ) then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0) +
          (if m < (ab.2 : ℝ) then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0) := by
        intro ab
        rw [tsum_eq_single (ab.1 + ab.2) (fun s hs => by simp [Ne.symm hs])]
        by_cases h1 : ((k + 1 : ℕ) : ℝ) * m < ((ab.1 + ab.2 : ℕ) : ℝ)
        · simp only [h1, and_self, ↓reduceIte]
          by_cases h2 : (k : ℝ) * m < (ab.1 : ℝ)
          · simp only [h2, ↓reduceIte]; exact le_self_add
          · have h3 : m < (ab.2 : ℝ) := by
              have hcast : ((ab.1 + ab.2 : ℕ) : ℝ) = (ab.1 : ℝ) + (ab.2 : ℝ) := Nat.cast_add _ _
              have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              have h1' := h1; rw [hk1, hcast] at h1'; linarith
            simp only [h2, h3, ↓reduceIte, zero_add]; exact le_rfl
        · simp only [h1, false_and, ↓reduceIte]
          exact zero_le
      calc (∑' ab : ℕ × ℕ, ∑' s : ℕ,
              if ((k + 1 : ℕ) : ℝ) * m < (s : ℝ) ∧ ab.1 + ab.2 = s
              then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0)
          ≤ ∑' ab : ℕ × ℕ,
              ((if (k : ℝ) * m < (ab.1 : ℝ) then
                clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0) +
              (if m < (ab.2 : ℝ) then
                clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0)) :=
            tsum_le_tsum hinner
        _ = (∑' ab : ℕ × ℕ, if (k : ℝ) * m < (ab.1 : ℝ)
              then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0) +
            (∑' ab : ℕ × ℕ, if m < (ab.2 : ℝ)
              then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0) := tsum_add
        _ = (∑' a : ℕ, if (k : ℝ) * m < (a : ℝ) then clockSumDist M k a else 0) +
            (∑' b : ℕ, if m < (b : ℝ) then clockTimeDist M b else 0) := by
            congr 1
            · rw [tsum_prod' (f := fun ab : ℕ × ℕ => if (k : ℝ) * m < (ab.1 : ℝ)
                then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0)]
              refine tsum_congr fun a => ?_
              dsimp only; split_ifs
              · rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
              · simp
            · rw [tsum_prod' (f := fun ab : ℕ × ℕ => if m < (ab.2 : ℝ)
                then clockSumDist M k ab.1 * clockTimeDist M ab.2 else 0), tsum_comm]
              refine tsum_congr fun b => ?_
              dsimp only; split_ifs
              · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              · simp
    have hfin1 : (∑' a : ℕ, if (k : ℝ) * m < (a : ℝ) then clockSumDist M k a else 0) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∑' a : ℕ, clockSumDist M k a)
        (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top) ?_
      exact tsum_le_tsum fun a => by by_cases h : (k : ℝ) * m < (a : ℝ) <;> simp [h]
    have hfin2 : (∑' b : ℕ, if m < (b : ℝ) then clockTimeDist M b else 0) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∑' b : ℕ, clockTimeDist M b)
        (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top) ?_
      exact tsum_le_tsum fun b => by by_cases h : m < (b : ℝ) <;> simp [h]
    have hne_ite : ∀ (P : ℕ → Prop) [DecidablePred P] (q : PMF ℕ) (x : ℕ),
        (if P x then q x else 0) ≠ ∞ := fun P _ q x => by
      by_cases h : P x
      · simp [h, PMF.apply_ne_top]
      · simp [h]
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle_enn
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.tsum_toReal_eq (hne_ite _ _),
      ENNReal.tsum_toReal_eq (hne_ite _ _), ENNReal.tsum_toReal_eq (hne_ite _ _)] at htoReal
    have hsimp_ite : ∀ (P : ℕ → Prop) [DecidablePred P] (q : PMF ℕ),
        (∑' x : ℕ, (if P x then q x else 0).toReal) = ∑' x : ℕ, if P x then (q x).toReal else 0 :=
      fun _ _ _ => tsum_congr fun _ => by split_ifs <;> simp
    rw [hsimp_ite, hsimp_ite, hsimp_ite] at htoReal
    have hadd_mul : ((k + 1 : ℕ) : ℝ) * ∑' s : ℕ,
        (if m < (s : ℝ) then (clockTimeDist M s).toReal else 0) =
        (k : ℝ) * (∑' s : ℕ, if m < (s : ℝ) then (clockTimeDist M s).toReal else 0) +
        (∑' s : ℕ, if m < (s : ℝ) then (clockTimeDist M s).toReal else 0) := by
      push_cast; ring
    linarith

/-- Lemma `lem:total_run` (`EntropyPaper.tex`, lines 645–653):
for `2 ≤ n`, `1 < c`, `1 ≤ k`, `0 < δ`, and `m ≥ 4 n^c ln(5 k / δ)`,
`Pr(∑_{i=1}^k N_i > k · m) ≤ δ`. -/
theorem prob_sum_clockTime_gt {n k : ℕ} {c δ m : ℝ} (hn : 2 ≤ n) (hc : 1 < c)
    (hk : 1 ≤ k) (hδ : 0 < δ) (hm : 4 * (n : ℝ) ^ c * Real.log (5 * (k : ℝ) / δ) ≤ m) :
    ∑' s : ℕ, (if (k : ℝ) * m < (s : ℝ) then
        (clockSumDist (clockStates n c) k s).toReal else 0) ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · have hs : Summable (fun s : ℕ =>
        if (k : ℝ) * m < (s : ℝ) then (clockSumDist (clockStates n c) k s).toReal else 0) :=
      (pmf_summable_toReal' _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    calc ∑' s : ℕ, (if (k : ℝ) * m < (s : ℝ) then
            (clockSumDist (clockStates n c) k s).toReal else 0)
        ≤ ∑' s : ℕ, (clockSumDist (clockStates n c) k s).toReal :=
          hs.tsum_le_tsum (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
            (pmf_summable_toReal' _)
      _ = 1 := pmf_tsum_toReal_eq_one' _
      _ ≤ δ := hδ1
  · push Not at hδ1
    set α : ℝ := Real.log (5 * (k : ℝ) / δ)
    have hα_pos : 0 < α := Real.log_pos (by
      rw [one_lt_div hδ]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith)
    have hm_pos : 0 < m := lt_of_lt_of_le (mul_pos (by positivity) hα_pos) hm
    set mNat : ℕ := Nat.floor m
    have hm_bound : ∑' s : ℕ, (if m < (s : ℝ) then
        (clockTimeDist (clockStates n c) s).toReal else 0) ≤ 5 * Real.exp (-α) := by
      have hm_le : α * (4 * (n : ℝ) ^ c) ≤ ((mNat + 1 : ℕ) : ℝ) := by
        have := (Nat.lt_floor_add_one m).le
        push_cast at this ⊢; linarith
      have hge := prob_clockTime_ge hn (by linarith : 0 < c) hα_pos.le hm_le
      have htsum_eq :
          (∑' s : ℕ, if m < (s : ℝ) then (clockTimeDist (clockStates n c) s).toReal else 0) =
          (∑' s : ℕ, if mNat + 1 ≤ s then (clockTimeDist (clockStates n c) s).toReal else 0) := by
        refine tsum_congr fun s => ?_
        have hiff : m < (s : ℝ) ↔ mNat + 1 ≤ s := by
          constructor
          · intro h; have : mNat < s := (Nat.floor_lt hm_pos.le).mpr h; omega
          · intro h; have h1 : (mNat + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
            linarith [Nat.lt_floor_add_one m]
        by_cases h : m < (s : ℝ)
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      exact htsum_eq ▸ hge
    have hexp_eq : 5 * Real.exp (-α) = δ / (k : ℝ) := by
      rw [show -α = -Real.log (5 * (k : ℝ) / δ) from rfl, Real.exp_neg,
        Real.exp_log (by positivity)]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hexp_eq] at hm_bound
    calc ∑' s : ℕ, (if (k : ℝ) * m < (s : ℝ) then
            (clockSumDist (clockStates n c) k s).toReal else 0)
        ≤ (k : ℝ) * ∑' s : ℕ, (if m < (s : ℝ) then
            (clockTimeDist (clockStates n c) s).toReal else 0) :=
          prob_sum_clockTime_gt_union (clockStates n c) m k
      _ ≤ (k : ℝ) * (δ / (k : ℝ)) := mul_le_mul_of_nonneg_left hm_bound (Nat.cast_nonneg k)
      _ = δ := mul_div_cancel₀ δ (by positivity)

end TotalRun

/-! ### 4. Appendix B: Second Moment of `log₂ N` and Monte Carlo Chebyshev Guarantee -/

section MonteCarlo

/-- Second moment bound on `log₂ N` (Appendix B of
`EntropyPaper.tex`, lines 862–883).

Note on base-2 logarithm: line 874 of the paper uses the natural-log Taylor series
`ln N ≤ ln(𝔼[N]) + 1 + N / 𝔼[N]` and then writes `log²(2 𝔼[N])` in base 2 at line 878.
For exact base-2 logarithms, the concave tangent at `2 𝔼[N]` gives
`log₂ m ≤ log₂(2 𝔼[N]) + (m / (2 𝔼[N]) - 1) / ln 2 ≤ log₂(2 𝔼[N]) + m / 𝔼[N]` (since
`2 ln 2 > 1`), which directly recovers the exact paper bound `(M + 2)² + 1` with no base-`e`
slip. -/
theorem clockTime_sq_logb_le {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun m : ℕ => (Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal) ∧
      ∑' m : ℕ, (Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal ≤ ((M : ℝ) + 2) ^ 2 + 1 := by
  set μ : ℝ := clockTimeMean M
  have hμ_eq : μ = (2 : ℝ) ^ M - 2 := clockTimeMean_eq (by omega)
  have h2M_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ M := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM
  have hμ_pos : 0 < μ := by linarith
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hpt : ∀ m : ℕ,
      (Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal ≤
        ((Real.logb 2 (2 * μ)) ^ 2 + 2 * Real.logb 2 (2 * μ) * ((m : ℝ) / μ) +
          ((m : ℝ) / μ) ^ 2) * (clockTimeDist M m).toReal := by
    intro m
    rcases m with _ | m
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
    · refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_nn : 0 ≤ Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.succ_pos m)
      have hlog_le : Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤
          Real.logb 2 (2 * μ) + ((m + 1 : ℕ) : ℝ) / μ := by
        have h1 : Real.logb 2 ((m + 1 : ℕ) : ℝ) =
            Real.logb 2 (2 * μ) + Real.log (((m + 1 : ℕ) : ℝ) / (2 * μ)) / Real.log 2 := by
          rw [Real.logb, Real.logb, Real.log_div hm_pos.ne' (by positivity)]; field_simp; ring
        rw [h1]
        have h2 : Real.log (((m + 1 : ℕ) : ℝ) / (2 * μ)) ≤ ((m + 1 : ℕ) : ℝ) / (2 * μ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h3 : (((m + 1 : ℕ) : ℝ) / (2 * μ) - 1) / Real.log 2 ≤ ((m + 1 : ℕ) : ℝ) / μ := by
          rw [div_le_iff₀ hlog2_pos]
          have h4 : ((m + 1 : ℕ) : ℝ) / (2 * μ) ≤ ((m + 1 : ℕ) : ℝ) / μ * Real.log 2 := by
            have hdiv_eq : ((m + 1 : ℕ) : ℝ) / (2 * μ) = ((m + 1 : ℕ) : ℝ) / μ * (1 / 2) := by
              ring
            rw [hdiv_eq]
            exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hm_pos.le hμ_pos.le)
          linarith
        linarith [div_le_div_of_nonneg_right h2 hlog2_pos.le]
      have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
      linarith [show (Real.logb 2 (2 * μ) + ((m + 1 : ℕ) : ℝ) / μ) ^ 2 =
        (Real.logb 2 (2 * μ)) ^ 2 + 2 * Real.logb 2 (2 * μ) * (((m + 1 : ℕ) : ℝ) / μ) +
        (((m + 1 : ℕ) : ℝ) / μ) ^ 2 by ring]
  have ⟨hs2_raw, h2le⟩ := clockTimeSecondMoment_le hM
  have hs0 : Summable (fun m : ℕ => (Real.logb 2 (2 * μ)) ^ 2 * (clockTimeDist M m).toReal) :=
    (pmf_summable_toReal' _).mul_left _
  have hs1 : Summable (fun m : ℕ =>
      (2 * Real.logb 2 (2 * μ) / μ) * ((m : ℝ) * (clockTimeDist M m).toReal)) :=
    (clockTimeMean_hasSum (by omega)).summable.mul_left _
  have hs2 : Summable (fun m : ℕ => (1 / μ ^ 2) * ((m : ℝ) ^ 2 * (clockTimeDist M m).toReal)) :=
    hs2_raw.mul_left _
  have hdom : Summable (fun m : ℕ =>
      ((Real.logb 2 (2 * μ)) ^ 2 + 2 * Real.logb 2 (2 * μ) * ((m : ℝ) / μ) +
        ((m : ℝ) / μ) ^ 2) * (clockTimeDist M m).toReal) :=
    ((hs0.add hs1).add hs2).congr fun _ => by ring
  have hsumm : Summable (fun m : ℕ => (Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal) :=
    hdom.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) hpt
  refine ⟨hsumm, (hsumm.tsum_le_tsum hpt hdom).trans ?_⟩
  have hadd12 :
      (∑' m : ℕ, (((Real.logb 2 (2 * μ)) ^ 2 * (clockTimeDist M m).toReal +
          (2 * Real.logb 2 (2 * μ) / μ) * ((m : ℝ) * (clockTimeDist M m).toReal)) +
        (1 / μ ^ 2) * ((m : ℝ) ^ 2 * (clockTimeDist M m).toReal))) =
      (∑' m : ℕ, (Real.logb 2 (2 * μ)) ^ 2 * (clockTimeDist M m).toReal) +
      (∑' m : ℕ, (2 * Real.logb 2 (2 * μ) / μ) * ((m : ℝ) * (clockTimeDist M m).toReal)) +
      (∑' m : ℕ, (1 / μ ^ 2) * ((m : ℝ) ^ 2 * (clockTimeDist M m).toReal)) := by
    rw [(hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
  have hrw :
      ∑' m : ℕ, ((Real.logb 2 (2 * μ)) ^ 2 + 2 * Real.logb 2 (2 * μ) * ((m : ℝ) / μ) +
          ((m : ℝ) / μ) ^ 2) * (clockTimeDist M m).toReal =
        (Real.logb 2 (2 * μ)) ^ 2 * (∑' m : ℕ, (clockTimeDist M m).toReal) +
        (2 * Real.logb 2 (2 * μ) / μ) * (∑' m : ℕ, (m : ℝ) * (clockTimeDist M m).toReal) +
        (1 / μ ^ 2) * (∑' m : ℕ, (m : ℝ) ^ 2 * (clockTimeDist M m).toReal) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hadd12]
    exact tsum_congr fun _ => by ring
  rw [hrw, pmf_tsum_toReal_eq_one', ← clockTimeMean_def]
  have hlog2μ_le : Real.logb 2 (2 * μ) ≤ (M : ℝ) + 1 := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show 2 * μ ≤ (2 : ℝ) ^ (M + 1) by rw [pow_succ']; linarith)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_add, Nat.cast_one] at hlog
    exact hlog
  have hlog2μ_nn : 0 ≤ Real.logb 2 (2 * μ) := Real.logb_nonneg one_lt_two (by linarith)
  have hterm3 : (1 / μ ^ 2) * (∑' m : ℕ, (m : ℝ) ^ 2 * (clockTimeDist M m).toReal) ≤ 2 := by
    rw [one_div, inv_mul_le_iff₀ (sq_pos_of_pos hμ_pos)]; linarith
  rw [mul_one, div_mul_cancel₀ _ hμ_pos.ne']
  nlinarith

theorem clockTime_sq_logb_le_logb {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    ∑' m : ℕ, (Real.logb 2 m) ^ 2 * (clockTimeDist (clockStates n c) m).toReal ≤
      (c * Real.logb 2 n + 4) ^ 2 + 1 := by
  have h1 := (clockTime_sq_logb_le (clockStates_ge_two hn hc)).2
  have h2 := clockStates_le_logb_add_two hn hc
  have hM_nn : (0 : ℝ) ≤ (clockStates n c : ℝ) + 2 := by positivity
  nlinarith

/-- Distribution of `L` i.i.d. draws `(N_1, ..., N_L)` from `clockTimeDist M`, defined on
`Fin L → ℕ` by recursion on `L`. -/
def clockIIDDist (M : ℕ) : (L : ℕ) → PMF (Fin L → ℕ)
  | 0 => PMF.pure Fin.elim0
  | L + 1 =>
      (clockIIDDist M L).bind fun v =>
        (clockTimeDist M).map fun x => Fin.cons x v

private theorem clockIIDDist_sq_sum_centered {M : ℕ} (hM : 2 ≤ M) (L : ℕ) :
    HasSum (fun w : Fin L → ℕ =>
        (∑ j : Fin L, (Real.logb 2 (w j) - clockTimeLogMean M)) ^ 2 *
          (clockIIDDist M L w).toReal)
      ((L : ℝ) * ∑' m : ℕ, (Real.logb 2 m - clockTimeLogMean M) ^ 2 *
        (clockTimeDist M m).toReal) := by
  set μL : ℝ := clockTimeLogMean M
  have hlog_sum := clockTimeLogMean_summable (by omega : 1 ≤ M)
  have hsq_sum := (clockTime_sq_logb_le hM).1
  have hvar_sum : Summable (fun m : ℕ => (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal) :=
    ((hsq_sum.add (hlog_sum.mul_left (-2 * μL))).add
      ((pmf_summable_toReal' (clockTimeDist M)).mul_left (μL ^ 2))).congr fun _ => by ring
  have hmean_zero : HasSum (fun m : ℕ => (Real.logb 2 m - μL) * (clockTimeDist M m).toReal) 0 := by
    have h2 : HasSum (fun m : ℕ => μL * (clockTimeDist M m).toReal) μL := by
      have := (pmf_summable_toReal' (clockTimeDist M)).hasSum.mul_left μL
      rwa [pmf_tsum_toReal_eq_one', mul_one] at this
    have hsub := hlog_sum.hasSum.sub h2
    rw [← clockTimeLogMean_def, sub_self] at hsub
    exact hsub.congr_fun fun _ => by ring
  suffices hboth :
      HasSum (fun w : Fin L → ℕ =>
        (∑ j : Fin L, (Real.logb 2 (w j) - μL)) * (clockIIDDist M L w).toReal) 0 ∧
      HasSum (fun w : Fin L → ℕ =>
        (∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2 * (clockIIDDist M L w).toReal)
        ((L : ℝ) * ∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal) from hboth.2
  induction L with
  | zero =>
    constructor
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul]; exact hasSum_zero
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, Nat.cast_zero]; exact hasSum_zero
  | succ L ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpL : HasSum (fun v : Fin L → ℕ => (clockIIDDist M L v).toReal) 1 := by
      rw [← pmf_tsum_toReal_eq_one' (clockIIDDist M L)]; exact (pmf_summable_toReal' _).hasSum
    have hp1 : HasSum (fun x : ℕ => (clockTimeDist M x).toReal) 1 := by
      rw [← pmf_tsum_toReal_eq_one' (clockTimeDist M)]; exact (pmf_summable_toReal' _).hasSum
    let e : (Fin L → ℕ) × ℕ ≃ (Fin (L + 1) → ℕ) :=
      { toFun := fun vx => @Fin.cons L (fun _ => ℕ) vx.2 vx.1
        invFun := fun w => (Fin.tail w, w 0)
        left_inv := fun ⟨v, x⟩ => by ext <;> simp
        right_inv := fun w => Fin.cons_self_tail w }
    have hpmf_eq : ∀ vx : (Fin L → ℕ) × ℕ,
        (clockIIDDist M (L + 1) (e vx)).toReal =
          (clockIIDDist M L vx.1).toReal * (clockTimeDist M vx.2).toReal := by
      rintro ⟨v, x⟩
      rw [← ENNReal.toReal_mul]; congr 1
      simp only [clockIIDDist, PMF.bind_apply, PMF.map_apply, e, Equiv.coe_fn_mk]
      rw [tsum_eq_single v]
      · rw [tsum_eq_single x]
        · simp
        · intro y hy
          have hne : @Fin.cons L (fun _ => ℕ) x v ≠ @Fin.cons L (fun _ => ℕ) y v := fun h => by
            have h0 := congrArg (fun f : Fin (L + 1) → ℕ => f 0) h
            simp at h0
            exact hy h0.symm
          simp [hne]
      · intro u hu
        rw [mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro y
        have hne : (Fin.cons x v : Fin (L + 1) → ℕ) ≠ Fin.cons y u := fun h => by
          have ht := congrArg Fin.tail h
          simp at ht
          exact hu ht.symm
        simp [hne]
    have hnorm1 : Summable (fun v : Fin L → ℕ =>
        ‖(∑ j : Fin L, (Real.logb 2 (v j) - μL)) * (clockIIDDist M L v).toReal‖) := by
      refine (hpL.summable.add ih2.summable).of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 : |∑ j : Fin L, (Real.logb 2 (v j) - μL)| ≤
          1 + (∑ j : Fin L, (Real.logb 2 (v j) - μL)) ^ 2 := by
        nlinarith [sq_abs (∑ j : Fin L, (Real.logb 2 (v j) - μL)),
          sq_nonneg (|∑ j : Fin L, (Real.logb 2 (v j) - μL)| - 1)]
      nlinarith [ENNReal.toReal_nonneg (a := clockIIDDist M L v)]
    have hnorm2 : Summable (fun v : Fin L → ℕ =>
        ‖(∑ j : Fin L, (Real.logb 2 (v j) - μL)) ^ 2 * (clockIIDDist M L v).toReal‖) :=
      ih2.summable.congr fun _ =>
        (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).symm
    have hnorm_x : Summable (fun x : ℕ =>
        ‖(Real.logb 2 x - μL) * (clockTimeDist M x).toReal‖) := by
      refine (hp1.summable.add hvar_sum).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 : |Real.logb 2 x - μL| ≤ 1 + (Real.logb 2 x - μL) ^ 2 := by
        nlinarith [sq_abs (Real.logb 2 x - μL), sq_nonneg (|Real.logb 2 x - μL| - 1)]
      nlinarith [ENNReal.toReal_nonneg (a := clockTimeDist M x)]
    have hnorm_v : Summable (fun x : ℕ =>
        ‖(Real.logb 2 x - μL) ^ 2 * (clockTimeDist M x).toReal‖) :=
      hvar_sum.congr fun _ =>
        (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).symm
    have hnorm_pL : Summable (fun v : Fin L → ℕ => ‖(clockIIDDist M L v).toReal‖) :=
      hpL.summable.congr fun _ => (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm
    have hnorm_p1 : Summable (fun x : ℕ => ‖(clockTimeDist M x).toReal‖) :=
      hp1.summable.congr fun _ => (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm
    have hsum_cons : ∀ vx : (Fin L → ℕ) × ℕ,
        ∑ j : Fin (L + 1), (Real.logb 2 (e vx j) - μL) =
          (Real.logb 2 vx.2 - μL) + ∑ j : Fin L, (Real.logb 2 (vx.1 j) - μL) := by
      rintro ⟨v, x⟩; rw [Fin.sum_univ_succ]; simp [e]
    constructor
    · have hA := hasSum_mul_of_norm ih1 hnorm1 hp1 hnorm_p1
      have hB := hasSum_mul_of_norm hpL hnorm_pL hmean_zero hnorm_x
      have hAB := hA.add hB
      simp only [zero_mul, mul_zero, add_zero] at hAB
      refine (Equiv.hasSum_iff e).mp (hAB.congr_fun fun vx => ?_)
      dsimp only [Function.comp_apply]
      rw [hpmf_eq vx, hsum_cons vx]; ring
    · have hA := hasSum_mul_of_norm ih2 hnorm2 hp1 hnorm_p1
      have hB := (hasSum_mul_of_norm ih1 hnorm1 hmean_zero hnorm_x).mul_left 2
      have hC := hasSum_mul_of_norm hpL hnorm_pL hvar_sum.hasSum hnorm_v
      have hABC := (hA.add hB).add hC
      have hval : ((L : ℝ) * ∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal) * 1 +
          2 * (0 * 0) + 1 * (∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal) =
          ((L + 1 : ℕ) : ℝ) * ∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal := by
        push_cast; ring
      rw [hval] at hABC
      refine (Equiv.hasSum_iff e).mp (hABC.congr_fun fun vx => ?_)
      dsimp only [Function.comp_apply]
      rw [hpmf_eq vx, hsum_cons vx]; ring

/-- Appendix B Monte Carlo guarantee (`EntropyPaper.tex`,
lines 862–889): with `L ≥ ((c log₂ n + 4)² + 1) / (α² δ)` i.i.d. samples from the Morris clock,
the empirical average `(1/L) ∑_{j=1}^L log₂ N_j` approximates `𝔼[log₂ N]` within additive error
`α` with failure probability at most `δ`. -/
theorem monteCarlo_log_clockTime_chebyshev {n L : ℕ} {c α δ : ℝ} (hn : 2 ≤ n) (hc : 0 < c)
    (hL : 1 ≤ L) (hα : 0 < α) (hδ : 0 < δ)
    (hL_ge : ((c * Real.logb 2 n + 4) ^ 2 + 1) / (α ^ 2 * δ) ≤ (L : ℝ)) :
    ∑' w : Fin L → ℕ,
      (if α < |(1 / (L : ℝ)) * (∑ j : Fin L, Real.logb 2 (w j)) -
            clockTimeLogMean (clockStates n c)|
        then (clockIIDDist (clockStates n c) L w).toReal else 0) ≤ δ := by
  set M := clockStates n c
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  set μL : ℝ := clockTimeLogMean M
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hvar_le :
      ∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal ≤
        ∑' m : ℕ, (Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal := by
    have h1 := (clockTime_sq_logb_le hM2).1
    have h2 := (clockTimeLogMean_summable (by omega : 1 ≤ M)).mul_left (-2 * μL)
    have h3 := (pmf_summable_toReal' (clockTimeDist M)).mul_left (μL ^ 2)
    have hadd :
        (∑' m : ℕ, (((Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal +
            (-2 * μL) * (Real.logb 2 m * (clockTimeDist M m).toReal)) +
          μL ^ 2 * (clockTimeDist M m).toReal)) =
        (∑' m : ℕ, (Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal) +
        (∑' m : ℕ, (-2 * μL) * (Real.logb 2 m * (clockTimeDist M m).toReal)) +
        (∑' m : ℕ, μL ^ 2 * (clockTimeDist M m).toReal) := by
      rw [(h1.add h2).tsum_add h3, h1.tsum_add h2]
    have heq : ∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal =
        (∑' m : ℕ, (Real.logb 2 m) ^ 2 * (clockTimeDist M m).toReal) +
        (-2 * μL) * (∑' m : ℕ, Real.logb 2 m * (clockTimeDist M m).toReal) +
        μL ^ 2 * (∑' m : ℕ, (clockTimeDist M m).toReal) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← hadd]
      exact tsum_congr fun _ => by ring
    rw [heq, pmf_tsum_toReal_eq_one', ← clockTimeLogMean_def]
    linarith [sq_nonneg μL]
  have hsq_sum_L := clockIIDDist_sq_sum_centered hM2 L
  have hcheb :
      ∑' w : Fin L → ℕ,
        (if α < |(1 / (L : ℝ)) * (∑ j : Fin L, Real.logb 2 (w j)) - μL|
          then (clockIIDDist M L w).toReal else 0) ≤
      (1 / ((L : ℝ) ^ 2 * α ^ 2)) *
        ∑' w : Fin L → ℕ, (∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2 *
          (clockIIDDist M L w).toReal := by
    have hterm : ∀ w : Fin L → ℕ,
        (if α < |(1 / (L : ℝ)) * (∑ j : Fin L, Real.logb 2 (w j)) - μL|
          then (clockIIDDist M L w).toReal else 0) ≤
        (1 / ((L : ℝ) ^ 2 * α ^ 2)) *
          ((∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2 * (clockIIDDist M L w).toReal) := by
      intro w
      split_ifs with hw
      · have hdiff : (1 / (L : ℝ)) * (∑ j : Fin L, Real.logb 2 (w j)) - μL =
            (∑ j : Fin L, (Real.logb 2 (w j) - μL)) / (L : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; field_simp
        rw [hdiff, abs_div, abs_of_pos hL_pos, lt_div_iff₀ hL_pos] at hw
        have hsq : (α * (L : ℝ)) ^ 2 ≤ (∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2 := by
          calc (α * (L : ℝ)) ^ 2 ≤ |∑ j : Fin L, (Real.logb 2 (w j) - μL)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hw.le 2
            _ = (∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2 := sq_abs _
        have hge1 : 1 ≤ (1 / ((L : ℝ) ^ 2 * α ^ 2)) *
            (∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2 := by
          rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
          linarith [show (α * (L : ℝ)) ^ 2 = (L : ℝ) ^ 2 * α ^ 2 by ring]
        calc (clockIIDDist M L w).toReal
            = 1 * (clockIIDDist M L w).toReal := (one_mul _).symm
          _ ≤ ((1 / ((L : ℝ) ^ 2 * α ^ 2)) *
                (∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2) * (clockIIDDist M L w).toReal :=
              mul_le_mul_of_nonneg_right hge1 ENNReal.toReal_nonneg
          _ = _ := by ring
      · exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    have hs_lhs : Summable (fun w : Fin L → ℕ =>
        if α < |(1 / (L : ℝ)) * (∑ j : Fin L, Real.logb 2 (w j)) - μL|
        then (clockIIDDist M L w).toReal else 0) :=
      (pmf_summable_toReal' _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    calc ∑' w : Fin L → ℕ,
            (if α < |(1 / (L : ℝ)) * (∑ j : Fin L, Real.logb 2 (w j)) - μL|
              then (clockIIDDist M L w).toReal else 0)
        ≤ ∑' w : Fin L → ℕ, (1 / ((L : ℝ) ^ 2 * α ^ 2)) *
            ((∑ j : Fin L, (Real.logb 2 (w j) - μL)) ^ 2 * (clockIIDDist M L w).toReal) :=
          hs_lhs.tsum_le_tsum hterm (hsq_sum_L.summable.mul_left _)
      _ = _ := tsum_mul_left
  refine hcheb.trans ?_
  rw [hsq_sum_L.tsum_eq]
  have hvar_bound := hvar_le.trans (clockTime_sq_logb_le_logb hn hc)
  have hstep : (1 / ((L : ℝ) ^ 2 * α ^ 2)) *
      ((L : ℝ) * ∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal) ≤
      ((c * Real.logb 2 n + 4) ^ 2 + 1) / ((L : ℝ) * α ^ 2) := by
    rw [show (1 / ((L : ℝ) ^ 2 * α ^ 2)) *
        ((L : ℝ) * ∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal) =
        (∑' m : ℕ, (Real.logb 2 m - μL) ^ 2 * (clockTimeDist M m).toReal) / ((L : ℝ) * α ^ 2) by
      field_simp]
    exact div_le_div_of_nonneg_right hvar_bound (by positivity)
  refine hstep.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hL_ge' := (div_le_iff₀ (by positivity : 0 < α ^ 2 * δ)).mp hL_ge
  linarith

end MonteCarlo

/-! ### 5. Definition and Asymptotics of `ψ_c(n)` (Theorem `thm:upper_bound`) -/

section PsiCAsymptotics

/-- Universal constant `C = 2(e + 1) · 10^8` in `ψ_c(n)` (Theorem 1, line 96). -/
def psiCConst : ℝ :=
  2 * (Real.exp 1 + 1) * (10 : ℝ) ^ 8

theorem psiCConst_def : psiCConst = 2 * (Real.exp 1 + 1) * (10 : ℝ) ^ 8 := by rfl

/-- Additive finite-`n` bias term `ψ_c(n)` from Theorem 1 (lines 94–96). -/
def psiC (c : ℝ) (n : ℕ) : ℝ :=
  (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1) +
    min 1 (psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2))) +
    (n : ℝ) ^ (-c) * (100 * (c * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2)

theorem psiC_def (c : ℝ) (n : ℕ) :
    psiC c n =
      (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1) +
        min 1 (psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2))) +
        (n : ℝ) ^ (-c) * (100 * (c * Real.logb 2 n + 2) /
          (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2) := by rfl

private theorem rpow_morrisV_eq {n : ℕ} {c α : ℝ} (hn : 2 ≤ n) (_hc : 0 < c) (_hα : 0 < α) :
    (n : ℝ) ^ morrisV n c α =
      (2 : ℝ) ^ (Real.sqrt (2 * c * α ^ 3 * Real.logb 2 n) + α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  have hbase : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n :=
    (Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos).symm
  conv_lhs => rw [hbase, ← Real.rpow_mul zero_le_two]
  congr 1
  rw [morrisV_def, mul_add, mul_div_cancel₀ _ hlog_pos.ne']
  have hsq : Real.logb 2 n * Real.sqrt (2 * c * α ^ 3 / Real.logb 2 n) =
      Real.sqrt (2 * c * α ^ 3 * Real.logb 2 n) := by
    have hL : Real.logb 2 n * Real.sqrt (2 * c * α ^ 3 / Real.logb 2 n) =
        Real.sqrt (Real.logb 2 n ^ 2 * (2 * c * α ^ 3 / Real.logb 2 n)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog_pos.le]
    rw [hL]; congr 1; field_simp
  rw [hsq]

private theorem tendsto_logb_atTop :
    Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h.atTop_div_const (Real.log_pos one_lt_two)

private theorem tendsto_sqrt_logb_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (Real.logb 2 (n : ℝ))) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b => by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp tendsto_logb_atTop (max 0 b ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    calc b ≤ max 0 b := le_max_right _ _
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
      _ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt (hN n hn)

private theorem eventually_sqrt_mul_le_linear {A B : ℝ} (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, A * Real.sqrt (Real.logb 2 n) + 1 ≤ B * Real.logb 2 n := by
  filter_upwards [tendsto_sqrt_logb_atTop.eventually_ge_atTop (max 1 ((|A| + 1) / B)),
    eventually_ge_atTop 2] with n hgn hn2
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  set t := Real.sqrt (Real.logb 2 (n : ℝ))
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) hgn
  have h2 : (|A| + 1) / B ≤ t := le_trans (le_max_right _ _) hgn
  have h3 : |A| + 1 ≤ t * B := (div_le_iff₀ hB).mp h2
  have hsq : Real.logb 2 (n : ℝ) = t ^ 2 := (Real.sq_sqrt hlog_nn).symm
  rw [hsq]
  have hA : A ≤ |A| := le_abs_self A
  nlinarith

/-- For `1 < c ≤ 4`, `ψ_c(n) = O(2^{√(log₂ n)} · n^{-(c-1)/2})`, matching Theorem 1 (line 94).
The condition `c ≤ 4` is exact (see `not_psiC_isBigO_nine` below), because
`n^{v_n(1/2)} = 2^{√(c/4) √(log₂ n) + 1/2}`. -/
theorem psiC_isBigO_of_le_four {c : ℝ} (hc1 : 1 < c) (hc4 : c ≤ 4) :
    (fun n : ℕ => psiC c n) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(c - 1) / 2)) := by
  set g : ℕ → ℝ := fun n => (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(c - 1) / 2)
  have hc0 : 0 < c := by linarith
  have hT1 : (fun n : ℕ =>
      (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1)) =O[atTop] g := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.exp 1 + 1, ?_⟩
    filter_upwards [eventually_ge_atTop 2,
      eventually_sqrt_mul_le_linear (A := Real.sqrt (2 * c)) (B := (c - 1) / 2) (by linarith)]
      with n hn2 hlin
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_add hn_pos, rpow_morrisV_eq hn2 hc0 zero_lt_one]
    have hpow_split : (n : ℝ) ^ (-(c - 1)) =
        (n : ℝ) ^ (-(c - 1) / 2) * (n : ℝ) ^ (-(c - 1) / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hpow_split, show (n : ℝ) ^ (-(c - 1) / 2) * (n : ℝ) ^ (-(c - 1) / 2) *
        (2 : ℝ) ^ (Real.sqrt (2 * c * 1 ^ 3 * Real.logb 2 n) + 1) =
        ((n : ℝ) ^ (-(c - 1) / 2) *
          (2 : ℝ) ^ (Real.sqrt (2 * c * 1 ^ 3 * Real.logb 2 n) + 1)) *
        (n : ℝ) ^ (-(c - 1) / 2) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hbase : (n : ℝ) ^ (-(c - 1) / 2) = (2 : ℝ) ^ ((-(c - 1) / 2) * Real.logb 2 n) := by
      conv_lhs => rw [← Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos,
        ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [hbase, ← Real.rpow_add zero_lt_two]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hsq : Real.sqrt (2 * c * 1 ^ 3 * Real.logb 2 n) =
        Real.sqrt (2 * c) * Real.sqrt (Real.logb 2 n) := by
      rw [one_pow, mul_one, Real.sqrt_mul (by positivity)]
    rw [hsq]
    linarith [Real.sqrt_nonneg (Real.logb 2 (n : ℝ))]
  have hT2 : (fun n : ℕ =>
      min 1 (psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2)))) =O[atTop] g := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨psiCConst * (2 : ℝ) ^ (1 / 2 : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
    have hCpos : 0 < psiCConst := by rw [psiCConst_def]; positivity
    have hmin_nn : 0 ≤ min 1 (psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2))) :=
      le_min zero_le_one (by positivity)
    rw [Real.norm_of_nonneg hmin_nn, Real.norm_of_nonneg (by positivity)]
    refine (min_le_right _ _).trans ?_
    rw [Real.rpow_add hn_pos, rpow_morrisV_eq hn2 hc0 (by norm_num : (0 : ℝ) < 1 / 2),
      Real.rpow_add zero_lt_two]
    have hsq_le : Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * Real.logb 2 n) ≤
        Real.sqrt (Real.logb 2 n) := by
      refine Real.sqrt_le_sqrt ?_
      rw [show 2 * c * (1 / 2 : ℝ) ^ 3 = c / 4 by ring]; nlinarith
    have h2le : (2 : ℝ) ^ Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * Real.logb 2 n) ≤
        (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq_le
    calc psiCConst * ((n : ℝ) ^ (-(c - 1) / 2) *
            ((2 : ℝ) ^ Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * Real.logb 2 n) *
              (2 : ℝ) ^ (1 / 2 : ℝ)))
        = psiCConst * (2 : ℝ) ^ (1 / 2 : ℝ) *
            ((2 : ℝ) ^ Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * Real.logb 2 n) *
              (n : ℝ) ^ (-(c - 1) / 2)) := by ring
      _ ≤ psiCConst * (2 : ℝ) ^ (1 / 2 : ℝ) * g n := by dsimp only [g]; gcongr
  have hT3 : (fun n : ℕ => (n : ℝ) ^ (-c) *
      (100 * (c * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2)) =O[atTop] g := by
    have hlog_O := ((isLittleO_log_rpow_atTop (by linarith : 0 < (c + 1) / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
    rw [Asymptotics.isBigO_iff] at hlog_O ⊢
    obtain ⟨K, hK⟩ := hlog_O
    set Mconst : ℝ := c * max K 0 / Real.log 2 + 2
    have hMconst_pos : 0 < Mconst := by
      have : 0 ≤ max K 0 := le_max_right K 0
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      dsimp only [Mconst]; positivity
    refine ⟨400 * Mconst, ?_⟩
    filter_upwards [hK, eventually_ge_atTop 2] with n hKn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnc_le1 : (n : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    have hden : (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by linarith
      nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two hn_ge1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hlog_le : Real.log (n : ℝ) ≤ max K 0 * (n : ℝ) ^ ((c + 1) / 2) := by
      dsimp only [Function.comp_apply] at hKn
      rw [Real.norm_of_nonneg (Real.log_nonneg hn_ge1), Real.norm_of_nonneg (by positivity)] at hKn
      exact hKn.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ (max K 0 / Real.log 2) * (n : ℝ) ^ ((c + 1) / 2) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith [show (max K 0 / Real.log 2) * (n : ℝ) ^ ((c + 1) / 2) * Real.log 2 =
        max K 0 * (n : ℝ) ^ ((c + 1) / 2) by field_simp [(Real.log_pos one_lt_two).ne']]
    have hnrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((c + 1) / 2) :=
      Real.one_le_rpow hn_ge1 (by linarith)
    have hnum_le : 100 * (c * Real.logb 2 n + 2) ≤ 100 * Mconst * (n : ℝ) ^ ((c + 1) / 2) := by
      have h1 : c * Real.logb 2 n ≤ (c * max K 0 / Real.log 2) * (n : ℝ) ^ ((c + 1) / 2) := by
        have := mul_le_mul_of_nonneg_left hlogb_le hc0.le
        linarith [show c * (max K 0 / Real.log 2 * (n : ℝ) ^ ((c + 1) / 2)) =
          (c * max K 0 / Real.log 2) * (n : ℝ) ^ ((c + 1) / 2) by ring]
      dsimp only [Mconst]; linarith
    have hdiv_le : 100 * (c * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2 ≤
        400 * Mconst * (n : ℝ) ^ ((c + 1) / 2) := by
      rw [div_le_iff₀ (by linarith)]
      have hpos_rhs : 0 ≤ 100 * Mconst * (n : ℝ) ^ ((c + 1) / 2) := by positivity
      calc 100 * (c * Real.logb 2 n + 2)
          ≤ 100 * Mconst * (n : ℝ) ^ ((c + 1) / 2) := hnum_le
        _ = 400 * Mconst * (n : ℝ) ^ ((c + 1) / 2) * (1 / 4) := by ring
        _ ≤ 400 * Mconst * (n : ℝ) ^ ((c + 1) / 2) * (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2 :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) :=
      Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
    have hpow_comb : (n : ℝ) ^ (-c) * (n : ℝ) ^ ((c + 1) / 2) = (n : ℝ) ^ (-(c - 1) / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (n : ℝ) ^ (-c) *
            (100 * (c * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2)
        ≤ (n : ℝ) ^ (-c) * (400 * Mconst * (n : ℝ) ^ ((c + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 400 * Mconst * (n : ℝ) ^ (-(c - 1) / 2) := by rw [← hpow_comb]; ring
      _ ≤ 400 * Mconst * g n := by
          dsimp only [g]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2ge1)
            (by positivity)
  simpa only [psiC_def] using (hT1.add hT2).add hT3

/-- Exact erratum witness for Theorem 1 (line 94): the claimed bound
`ψ_c(n) = O(2^{√(log₂ n)} · n^{-(c-1)/2})` fails for `c = 9`, because the middle term satisfies
`n^{v_n(1/2)} = 2^{(3/2) √(log₂ n) + 1/2}`, exceeding `2^{√(log₂ n)}` by the unbounded factor
`2^{(1/2) √(log₂ n)} → ∞`. -/
theorem not_psiC_isBigO_nine :
    ¬ ((fun n : ℕ => psiC 9 n) =O[atTop]
        (fun n : ℕ => (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨K, hK⟩ := hO
  have hCpos : 0 < psiCConst := by rw [psiCConst_def]; positivity
  have hcond1 : ∀ᶠ n : ℕ in atTop,
      psiCConst * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2 + morrisV n 9 (1 / 2)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2,
      tendsto_logb_atTop.eventually_ge_atTop (Real.logb 2 psiCConst + 1),
      eventually_sqrt_mul_le_linear (A := (3 / 2 : ℝ)) (B := (3 : ℝ)) (by norm_num)]
      with n hn2 hlogC hlin
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_add hn_pos, rpow_morrisV_eq hn2 (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsq : Real.sqrt (2 * 9 * (1 / 2 : ℝ) ^ 3 * Real.logb 2 n) =
        (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) := by
      rw [show 2 * (9 : ℝ) * (1 / 2 : ℝ) ^ 3 = (3 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hbase : (n : ℝ) ^ (-(9 - 1 : ℝ) / 2) = (2 : ℝ) ^ (-4 * Real.logb 2 n) := by
      conv_lhs => rw [← Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos,
        ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hCbase : psiCConst = (2 : ℝ) ^ Real.logb 2 psiCConst :=
      (Real.rpow_logb zero_lt_two one_lt_two.ne' hCpos).symm
    conv_lhs => rw [hCbase, hbase]
    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hcond2 : ∀ᶠ n : ℕ in atTop,
      max K 0 < psiCConst * (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) + 1 / 2) := by
    filter_upwards [tendsto_sqrt_logb_atTop.eventually_ge_atTop
      (2 * Real.logb 2 ((max K 0 + 1) / psiCConst) + 2)] with n hn
    have harg_pos : 0 < (max K 0 + 1) / psiCConst := div_pos (by linarith [le_max_right K 0]) hCpos
    have hpow : (max K 0 + 1) / psiCConst <
        (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) + 1 / 2) := by
      rw [← Real.rpow_logb zero_lt_two one_lt_two.ne' harg_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    linarith [(div_lt_iff₀ hCpos).mp hpow]
  obtain ⟨n, ⟨hKn, hn2⟩, ⟨h1, h2⟩⟩ :=
    ((hK.and (eventually_ge_atTop 2)).and (hcond1.and hcond2)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmid_le : psiCConst * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2 + morrisV n 9 (1 / 2)) ≤ psiC 9 n := by
    rw [psiC_def, min_eq_right h1]
    have ht1 : 0 ≤ (Real.exp 1 + 1) * (n : ℝ) ^ (-(9 - 1 : ℝ) + morrisV n 9 1) := by positivity
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
    have ht3 : 0 ≤ (n : ℝ) ^ (-(9 : ℝ)) *
        (100 * (9 * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(9 : ℝ))) ^ 2) := by
      positivity
    have hsum : 0 ≤ (Real.exp 1 + 1) * (n : ℝ) ^ (-(9 - 1 : ℝ) + morrisV n 9 1) +
        (n : ℝ) ^ (-(9 : ℝ)) *
          (100 * (9 * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(9 : ℝ))) ^ 2) :=
      add_nonneg ht1 ht3
    linarith
  have hmid_eq : psiCConst * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2 + morrisV n 9 (1 / 2)) =
      (psiCConst * (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) + 1 / 2)) *
        ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2)) := by
    rw [Real.rpow_add hn_pos, rpow_morrisV_eq hn2 (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsq : Real.sqrt (2 * 9 * (1 / 2 : ℝ) ^ 3 * Real.logb 2 n) =
        (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) := by
      rw [show 2 * (9 : ℝ) * (1 / 2 : ℝ) ^ 3 = (3 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have h2split : (2 : ℝ) ^ ((3 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) + 1 / 2) =
        (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) + 1 / 2) *
        (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    rw [h2split]; ring
  have hpsi_nn : 0 ≤ psiC 9 n := le_trans (by positivity) hmid_le
  have hg_pos : 0 < (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2) := by
    positivity
  rw [Real.norm_of_nonneg hpsi_nn, Real.norm_of_nonneg hg_pos.le] at hKn
  have hlt : max K 0 * ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2)) <
      psiC 9 n := by
    calc max K 0 * ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2))
        < (psiCConst * (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) + 1 / 2)) *
            ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2)) :=
          mul_lt_mul_of_pos_right h2 hg_pos
      _ = psiCConst * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2 + morrisV n 9 (1 / 2)) := hmid_eq.symm
      _ ≤ psiC 9 n := hmid_le
  have hle_max : K * ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2)) ≤
      max K 0 * ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) hg_pos.le
  linarith

end PsiCAsymptotics

end Papers.arxiv_2406_06312

end
