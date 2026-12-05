module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Model
public import Papers.arxiv_2405_05793.SlowlyVaryingSequences

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Deterministic Onion-Layer Bounds and Generator Counting Inversion

This module establishes the deterministic analytic estimates underlying the strong law of large
numbers for the renewal covering process under standard Lean axioms. Given a positive integer
trajectory $(a_n)_{n \ge 1}$ whose values concentrate within $n^{3/4}$ of the reciprocal
parameter sum $\sum_{k=1}^n \lambda_k^{-1}$ where $\lambda_k = \prod_{j=1}^k (1 - 1/a_j)$:

1. We split $\sum_{k=1}^n \lambda_k^{-1}$ at an arbitrary threshold $N$ and prove sharp upper
   and lower Mean Value Theorem bounds for $\prod_{j=N+1}^k (1 - 1/a_j)^{-1}$ and
   $\sum_{k=N+1}^m (\log k)^\gamma$ when $a_j$ lies strictly above or below $c j \log j$.
2. We prove that no trajectory satisfying sublinear concentration around
   $\sum_{k=1}^n \lambda_k^{-1}$ can remain forever above $(1 + \varepsilon) n \log n$ or
   forever below $(1 - \varepsilon) n \log n$.
3. We prove the deterministic onion-layer upcrossing and downcrossing blocking estimates: once
   concentration and discrete Karamata bounds hold beyond $n_0$, entering below
   $(1 + u) n_1 \log n_1$ permanently blocks crossings above $(1 + 2u) m \log m$, and entering
   above $(1 - u) n_1 \log n_1$ permanently blocks crossings below $(1 - 2u) m \log m$.
4. We prove the asymptotic inversion showing that if $a_1 = 2$, $(a_k)_{k \ge 1}$ is strictly
   increasing, and $a_n / (n \log n) \to 1$, then the counting function of generators up to $n$
   is asymptotic to $n / \log n$.

## Main declarations

* `sum_inv_lamPrefix_split`: prefix-tail decomposition of $\sum_{k=1}^n \lambda_k^{-1}$ at $N$.
* `prod_inv_one_sub_inv_le_of_gt_mul_log`, `prod_inv_one_sub_inv_ge_of_lt_mul_log`,
  `sum_Icc_log_rpow_ge`: step-product and logarithmic power-sum bounds via the Mean Value Theorem.
* `not_forall_gt_one_add_mul_log_of_concentration`,
  `not_forall_lt_one_sub_mul_log_of_concentration`: deterministic impossibility of remaining
  forever above $(1 + \varepsilon) n \log n$ or below $(1 - \varepsilon) n \log n$.
* `exists_params_upcrossing_blocked`, `exists_params_downcrossing_blocked`: deterministic
  onion-layer blocking estimates preventing excursions across adjacent $(1 \pm k u) n \log n$
  layers.
* `tendsto_card_le_div_div_log_one`: asymptotic inversion for the generator counting function.

## Source correspondence

* `arXiv:2405.05793v1`, `\label{sec:law1}` (`main.tex`, lines 612–700):
  `sum_inv_lamPrefix_split`, `prod_inv_one_sub_inv_le_of_gt_mul_log`,
  `prod_inv_one_sub_inv_ge_of_lt_mul_log`, `sum_Icc_log_rpow_ge`,
  `not_forall_gt_one_add_mul_log_of_concentration`,
  `not_forall_lt_one_sub_mul_log_of_concentration`, `exists_params_upcrossing_blocked`, and
  `exists_params_downcrossing_blocked`.
* `arXiv:2405.05793v1`, `\label{sec:Intro}` (`main.tex`, line 138):
  `tendsto_card_le_div_div_log_one`.

## Formalization Notes

* In `main.tex`, equation `\label{eq:sumlambdameantilln}` (line 629) writes
  $\sum_{k=N}^n \prod_{j=N+1}^n (1 - 1/P_j)^{-1}$ with $k$ starting at $N$ (duplicating the
  $k = N$ term) and upper product index $n$ instead of $k$ (corrected on line 632 to $k$ and on
  line 687 to $k = n + 1$), and line 687 omits the exponent $-1$ on $(1 - 1/P_j)$. The formal
  identity `sum_inv_lamPrefix_split` states the exact decomposition over $k \in [N + 1, n]$ with
  inner product over $j \in [N + 1, k]$ of $(1 - 1/a_j)^{-1}$.
-/

public section

open Filter Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Prefix-Tail Decomposition and Mean Value Theorem Step Bounds -/

private lemma Icc_union_Icc_succ {N n : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    Finset.Icc 1 N ∪ Finset.Icc (N + 1) n = Finset.Icc 1 n ∧
      Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) n) :=
  ⟨by ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
   Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
     simp only [Finset.mem_Icc] at hk1 hk2; omega⟩

/-- Prefix-tail decomposition of the reciprocal parameter sum $\sum_{k=1}^n \lambda_k^{-1}$ at
an intermediate index $N \in [1, n]$. -/
theorem sum_inv_lamPrefix_split {a : ℕ → ℕ} (ha : ∀ j ≥ 1, 2 ≤ a j) {N n : ℕ}
    (hN1 : 1 ≤ N) (hNn : N ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹ =
      (∑ k ∈ Finset.Icc 1 N, ((lamPrefix k a : ℝ))⁻¹) +
        ((lamPrefix N a : ℝ))⁻¹ *
          ∑ k ∈ Finset.Icc (N + 1) n,
            ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ := by
  obtain ⟨hunion, hdisj⟩ := Icc_union_Icc_succ hN1 hNn
  rw [← hunion, Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hNk : N ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  obtain ⟨hu, hd⟩ := Icc_union_Icc_succ hN1 hNk
  rw [lamPrefix_coe_of_pos (fun j hj ↦ le_trans (by omega) (ha j (Finset.mem_Icc.mp hj).1)),
    lamPrefix_coe_of_pos (fun j hj ↦ le_trans (by omega) (ha j (Finset.mem_Icc.mp hj).1)),
    ← hu, Finset.prod_union hd, mul_inv, Finset.prod_inv_distrib]

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma sum_Icc_sub_pred (f : ℕ → ℝ) {N m : ℕ} (hNm : N ≤ m) :
    ∑ k ∈ Finset.Icc (N + 1) m, (f k - f (k - 1)) = f m - f N := by
  induction m, hNm using Nat.le_induction with
  | base => simp
  | succ m hNm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hNm), ih, Nat.add_sub_cancel]; ring

private lemma sum_Icc_succ_sub (f : ℕ → ℝ) {N m : ℕ} (hNm : N ≤ m) :
    ∑ k ∈ Finset.Icc (N + 1) m, (f (k + 1) - f k) = f (m + 1) - f (N + 1) := by
  induction m, hNm using Nat.le_induction with
  | base => simp
  | succ m hNm ih => rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hNm), ih]; ring

private lemma mvt_log_log_unit {a : ℝ} (ha : 3 ≤ a) :
    1 / ((a + 1) * Real.log (a + 1)) ≤ Real.log (Real.log (a + 1)) - Real.log (Real.log a) ∧
      Real.log (Real.log (a + 1)) - Real.log (Real.log a) ≤ 1 / (a * Real.log a) := by
  have hderiv : ∀ x ∈ Icc a (a + 1),
      HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t)) (x⁻¹ / Real.log x) x := fun x hx ↦ by
    have := ha.trans hx.1
    exact Real.hasDerivAt_log_log (by linarith) (by linarith) (by linarith)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.log (Real.log t))
    (fun t : ℝ ↦ t⁻¹ / Real.log t) (by linarith : a < a + 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
  rw [add_sub_cancel_left, div_one, inv_eq_one_div, div_div] at hslope
  have ha_pos : 0 < a := by linarith
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
  have hlogξ_pos : 0 < Real.log ξ := Real.log_pos (by linarith [hξ.1])
  rw [← hslope]
  exact ⟨one_div_le_one_div_of_le (mul_pos hξ_pos hlogξ_pos)
      (mul_le_mul hξ.2.le (Real.log_le_log hξ_pos hξ.2.le) hlogξ_pos.le (by linarith)),
    one_div_le_one_div_of_le (mul_pos ha_pos hloga_pos)
      (mul_le_mul hξ.1.le (Real.log_le_log ha_pos hξ.1.le) hloga_pos.le hξ_pos.le)⟩

/-- Upper step-product bound: if $N \ge 3$, $c \ge 1$, and $a_j > c j \log j$ for every
$j \in [N + 1, k]$, then
$$\prod_{j=N+1}^k \left(1 - \frac{1}{a_j}\right)^{-1} \le
  e^{2/N} \left(\frac{\log k}{\log N}\right)^{1/c}.$$ -/
theorem prod_inv_one_sub_inv_le_of_gt_mul_log {a : ℕ → ℕ} {N k : ℕ} {c : ℝ}
    (hN : 3 ≤ N) (hNk : N ≤ k) (hc : 1 ≤ c)
    (ha : ∀ j ∈ Finset.Icc (N + 1) k, c * (j : ℝ) * Real.log (j : ℝ) < (a j : ℝ)) :
    ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ ≤
      Real.exp (2 / (N : ℝ)) * (Real.log (k : ℝ) / Real.log (N : ℝ)) ^ (1 / c) := by
  have hc_pos : 0 < c := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hN)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    zero_lt_one.trans (one_lt_log_of_three_le (hN.trans hNk))
  have hstep : ∀ j ∈ Finset.Icc (N + 1) k,
      0 ≤ (1 - 1 / (a j : ℝ))⁻¹ ∧ (1 - 1 / (a j : ℝ))⁻¹ ≤
        Real.exp ((1 / c) * (Real.log (Real.log (j : ℝ)) -
          Real.log (Real.log ((j - 1 : ℕ) : ℝ))) + (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))) := by
    intro j hj
    have hj4 : 4 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj_real : (4 : ℝ) ≤ j := by exact_mod_cast hj4
    have hlogj : 1 < Real.log (j : ℝ) := one_lt_log_of_three_le (by omega)
    set u : ℝ := c * (j : ℝ) * Real.log (j : ℝ)
    have hcj : (j : ℝ) ≤ c * (j : ℝ) := le_mul_of_one_le_left (by linarith) hc
    have hu_gt_j : (j : ℝ) < u := by nlinarith
    have haj_gt : u < (a j : ℝ) := ha j hj
    have h1_sub_u_pos : 0 < 1 - 1 / u := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h1_sub_a_ge : 1 - 1 / u ≤ 1 - 1 / (a j : ℝ) := by
      linarith [one_div_le_one_div_of_le (by linarith : 0 < u) haj_gt.le]
    refine ⟨inv_nonneg.mpr (h1_sub_u_pos.le.trans h1_sub_a_ge), ?_⟩
    have hinv_le : (1 - 1 / (a j : ℝ))⁻¹ ≤ Real.exp (1 / (u - 1)) := by
      have h1 : (1 - 1 / (a j : ℝ))⁻¹ ≤ 1 + 1 / (u - 1) :=
        (inv_anti₀ h1_sub_u_pos h1_sub_a_ge).trans_eq
          (by field_simp [(by linarith : u ≠ 0), (by linarith : u - 1 ≠ 0)]; ring)
      exact h1.trans (by linarith [Real.add_one_le_exp (1 / (u - 1))])
    have hj1_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hrem : 1 / (u - 1) ≤ 1 / u + (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
      have hs1 : 1 / (u - 1) = 1 / u + 1 / (u * (u - 1)) := by
        field_simp [(by linarith : u ≠ 0), (by linarith : u - 1 ≠ 0)]; ring
      have hs2 : 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) = 1 / (((j - 1 : ℕ) : ℝ) * (j : ℝ)) := by
        rw [hj1_eq]
        field_simp [(by linarith : (j : ℝ) ≠ 0), (by linarith : (j : ℝ) - 1 ≠ 0)]; ring
      have hd : ((j - 1 : ℕ) : ℝ) * (j : ℝ) ≤ u * (u - 1) := by rw [hj1_eq]; nlinarith
      rw [hs1, hs2]
      have hj_prod_pos : 0 < ((j - 1 : ℕ) : ℝ) * (j : ℝ) := by
        rw [hj1_eq]; exact mul_pos (by linarith) (by linarith)
      linarith [one_div_le_one_div_of_le hj_prod_pos hd]
    have hmvt : 1 / u ≤ (1 / c) *
        (Real.log (Real.log (j : ℝ)) - Real.log (Real.log ((j - 1 : ℕ) : ℝ))) := by
      have h3 : (3 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by rw [hj1_eq]; linarith
      have hm := (mvt_log_log_unit h3).1
      have hadd : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [hj1_eq]; ring
      rw [hadd] at hm
      have hrw : 1 / u = (1 / c) * (1 / ((j : ℝ) * Real.log (j : ℝ))) := by
        dsimp [u]; field_simp [hc_pos.ne']
      rw [hrw]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    exact hinv_le.trans (Real.exp_le_exp.mpr (by linarith))
  have hprod_le : ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ ≤
      Real.exp (∑ j ∈ Finset.Icc (N + 1) k,
        ((1 / c) * (Real.log (Real.log (j : ℝ)) - Real.log (Real.log ((j - 1 : ℕ) : ℝ))) +
          (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)))) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j hj ↦ (hstep j hj).1) fun j hj ↦ (hstep j hj).2
  have hsum_eq : ∑ j ∈ Finset.Icc (N + 1) k,
      ((1 / c) * (Real.log (Real.log (j : ℝ)) - Real.log (Real.log ((j - 1 : ℕ) : ℝ))) +
        (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))) =
      (1 / c) * (Real.log (Real.log (k : ℝ)) - Real.log (Real.log (N : ℝ))) +
        (1 / (N : ℝ) - 1 / (k : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_sub_pred (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) hNk]
    congr 1
    have htel := sum_Icc_sub_pred (fun m : ℕ ↦ -(1 / (m : ℝ))) hNk
    linarith [show ∑ j ∈ Finset.Icc (N + 1) k, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
      ∑ j ∈ Finset.Icc (N + 1) k, (-(1 / (j : ℝ)) - -(1 / ((j - 1 : ℕ) : ℝ))) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsum_le : (1 / c) * (Real.log (Real.log (k : ℝ)) - Real.log (Real.log (N : ℝ))) +
      (1 / (N : ℝ) - 1 / (k : ℝ)) ≤
      2 / (N : ℝ) + Real.log (Real.log (k : ℝ) / Real.log (N : ℝ)) * (1 / c) := by
    rw [Real.log_div hlogk_pos.ne' hlogN_pos.ne', mul_comm _ (1 / c)]
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    have : 0 < 1 / (N : ℝ) := by positivity
    have : 2 / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
    linarith
  calc ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹
      ≤ Real.exp (2 / (N : ℝ) + Real.log (Real.log (k : ℝ) / Real.log (N : ℝ)) * (1 / c)) :=
        hprod_le.trans (Real.exp_le_exp.mpr (hsum_eq ▸ hsum_le))
    _ = Real.exp (2 / (N : ℝ)) * (Real.log (k : ℝ) / Real.log (N : ℝ)) ^ (1 / c) := by
        rw [Real.exp_add, ← Real.rpow_def_of_pos (div_pos hlogk_pos hlogN_pos)]

/-- Lower step-product bound: if $N \ge 2$, $c > 0$, and $2 \le a_j < c j \log j$ for every
$j \in [N + 1, k]$, then
$$\left(\frac{\log (k + 1)}{\log (N + 1)}\right)^{1/c} \le
  \prod_{j=N+1}^k \left(1 - \frac{1}{a_j}\right)^{-1}.$$ -/
theorem prod_inv_one_sub_inv_ge_of_lt_mul_log {a : ℕ → ℕ} {N k : ℕ} {c : ℝ}
    (hN : 2 ≤ N) (hNk : N ≤ k) (hc : 0 < c)
    (ha2 : ∀ j ∈ Finset.Icc (N + 1) k, 2 ≤ a j)
    (ha : ∀ j ∈ Finset.Icc (N + 1) k, (a j : ℝ) < c * (j : ℝ) * Real.log (j : ℝ)) :
    (Real.log (k + 1 : ℝ) / Real.log (N + 1 : ℝ)) ^ (1 / c) ≤
      ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (hN.trans hNk)
  have hlogN1_pos : 0 < Real.log (N + 1 : ℝ) := Real.log_pos (by linarith)
  have hlogk1_pos : 0 < Real.log (k + 1 : ℝ) := Real.log_pos (by linarith)
  have hstep : ∀ j ∈ Finset.Icc (N + 1) k,
      Real.exp ((1 / c) *
          (Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ)))) ≤
        (1 - 1 / (a j : ℝ))⁻¹ := by
    intro j hj
    have hj3 : (3 : ℝ) ≤ j := by
      exact_mod_cast (show 3 ≤ j by have := (Finset.mem_Icc.mp hj).1; omega)
    have haj2 : (2 : ℝ) ≤ a j := by exact_mod_cast ha2 j hj
    have haj_pos : (0 : ℝ) < a j := by linarith
    have h1_sub_pos : 0 < 1 - 1 / (a j : ℝ) := by rw [sub_pos, div_lt_one haj_pos]; linarith
    have hexp_inv : Real.exp (1 / (a j : ℝ)) ≤ (1 - 1 / (a j : ℝ))⁻¹ := by
      have h1 : 1 - 1 / (a j : ℝ) ≤ (Real.exp (1 / (a j : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / (a j : ℝ)))]
      simpa only [inv_inv] using inv_anti₀ h1_sub_pos h1
    have hm := (mvt_log_log_unit hj3).2
    rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hm
    have hmvt : (1 / c) * (Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ))) ≤
        1 / (a j : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
      rw [show (1 / c) * (1 / ((j : ℝ) * Real.log (j : ℝ))) =
          1 / (c * (j : ℝ) * Real.log (j : ℝ)) by field_simp [hc.ne']]
      exact one_div_le_one_div_of_le haj_pos (ha j hj).le
    exact (Real.exp_le_exp.mpr hmvt).trans hexp_inv
  have hprod_ge : Real.exp (∑ j ∈ Finset.Icc (N + 1) k,
      (1 / c) * (Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ)))) ≤
      ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hstep
  have hsum_eq : ∑ j ∈ Finset.Icc (N + 1) k,
      (1 / c) * (Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ))) =
      Real.log (Real.log (k + 1 : ℝ) / Real.log (N + 1 : ℝ)) * (1 / c) := by
    rw [← Finset.mul_sum, sum_Icc_succ_sub (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) hNk,
      Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      Real.log_div hlogk1_pos.ne' hlogN1_pos.ne', mul_comm]
  rw [Real.rpow_def_of_pos (div_pos hlogk1_pos hlogN1_pos), ← hsum_eq]
  exact hprod_ge

/-- Lower bound for sums of logarithmic powers via the Mean Value Theorem on
$x \mapsto x (\log x)^\gamma$: for $\gamma > 0$ and $3 \le N \le m$,
$$\left(1 + \frac{\gamma}{\log N}\right)^{-1}
  \left(m (\log m)^\gamma - N (\log N)^\gamma\right) \le
  \sum_{k=N+1}^m (\log k)^\gamma.$$ -/
theorem sum_Icc_log_rpow_ge {γ : ℝ} (hγ : 0 < γ) {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) :
    (1 + γ / Real.log (N : ℝ))⁻¹ *
      ((m : ℝ) * (Real.log (m : ℝ)) ^ γ - (N : ℝ) * (Real.log (N : ℝ)) ^ γ) ≤
      ∑ k ∈ Finset.Icc (N + 1) m, (Real.log (k : ℝ)) ^ γ := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hN)
  let g : ℝ → ℝ := fun x ↦ x * (Real.log x) ^ γ
  have hstep : ∀ k ∈ Finset.Icc (N + 1) m,
      g (k : ℝ) - g ((k - 1 : ℕ) : ℝ) ≤
        (1 + γ / Real.log (N : ℝ)) * (Real.log (k : ℝ)) ^ γ := by
    intro k hk
    have hkN : N + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have haN : (N : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k - 1)
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hba : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    have hderiv : ∀ x ∈ Icc ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt g ((Real.log x) ^ γ * (1 + γ / Real.log x)) x := fun x hx ↦ by
      have hx3 : 3 ≤ x := (hN3.trans haN).trans hx.1
      have hx_pos : 0 < x := by linarith
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hrpow_sub : (Real.log x) ^ (γ - 1) * Real.log x = (Real.log x) ^ γ := by
        rw [← Real.rpow_add_one hlogx_pos.ne', sub_add_cancel]
      have hd_rpow := (Real.hasDerivAt_log hx_pos.ne').rpow_const (p := γ) (Or.inl hlogx_pos.ne')
      refine ((hasDerivAt_id' x).mul hd_rpow).congr_deriv ?_
      field_simp [hx_pos.ne', hlogx_pos.ne']
      rw [← hrpow_sub]
      ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun x ↦ (Real.log x) ^ γ * (1 + γ / Real.log x)) (by linarith)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
    rw [hba, div_one] at hslope
    have hN_pos : (0 : ℝ) < N := by linarith
    have hlogξ_ge : Real.log (N : ℝ) ≤ Real.log ξ := Real.log_le_log hN_pos (haN.trans hξ.1.le)
    have hlogξ_pos : 0 < Real.log ξ := hlogN_pos.trans_le hlogξ_ge
    have hlogξ_le : Real.log ξ ≤ Real.log (k : ℝ) :=
      Real.log_le_log (hN_pos.trans_le (haN.trans hξ.1.le)) hξ.2.le
    rw [← hslope, mul_comm (1 + γ / Real.log (N : ℝ))]
    exact mul_le_mul (Real.rpow_le_rpow hlogξ_pos.le hlogξ_le hγ.le)
      (by linarith [div_le_div_of_nonneg_left hγ.le hlogN_pos hlogξ_ge])
      (by positivity) (Real.rpow_nonneg (hlogξ_pos.le.trans hlogξ_le) _)
  refine (inv_mul_le_iff₀ (by positivity)).mpr ?_
  rw [← sum_Icc_sub_pred (fun k : ℕ ↦ g (k : ℝ)) hNm, Finset.mul_sum]
  exact Finset.sum_le_sum hstep

private lemma sum_prod_le_of_gt_mul_log {a : ℕ → ℕ} {N m : ℕ} {c : ℝ}
    (hN : 3 ≤ N) (hNm : N ≤ m) (hc : 1 ≤ c)
    (ha : ∀ j ∈ Finset.Icc (N + 1) m, c * (j : ℝ) * Real.log (j : ℝ) < (a j : ℝ)) :
    ∑ k ∈ Finset.Icc (N + 1) m, ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ ≤
      ((m : ℝ) - (N : ℝ)) *
        (Real.exp (2 / (N : ℝ)) * (Real.log (m : ℝ) / Real.log (N : ℝ)) ^ (1 / c)) := by
  have hc_pos : 0 < c := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hN)
  have hterm : ∀ k ∈ Finset.Icc (N + 1) m,
      ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ ≤
        Real.exp (2 / (N : ℝ)) * (Real.log (m : ℝ) / Real.log (N : ℝ)) ^ (1 / c) := by
    intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hp := prod_inv_one_sub_inv_le_of_gt_mul_log hN (by omega) hc fun j hj ↦
      ha j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hkm⟩)
    have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le (by omega))
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hdiv_le : Real.log (k : ℝ) / Real.log (N : ℝ) ≤ Real.log (m : ℝ) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hk_pos (by exact_mod_cast hkm)) hlogN_pos.le
    exact hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_pos hlogk_pos hlogN_pos).le hdiv_le (by positivity))
      (Real.exp_pos _).le)
  have hcard := Finset.sum_le_card_nsmul (Finset.Icc (N + 1) m) _ _ hterm
  rw [Nat.card_Icc, Nat.add_sub_add_right, nsmul_eq_mul, Nat.cast_sub hNm] at hcard
  exact hcard

private lemma sum_prod_ge_of_lt_mul_log {a : ℕ → ℕ} {N m : ℕ} {c : ℝ}
    (hN : 3 ≤ N) (hNm : N ≤ m) (hc : 0 < c)
    (ha2 : ∀ j ∈ Finset.Icc (N + 1) m, 2 ≤ a j)
    (ha : ∀ j ∈ Finset.Icc (N + 1) m, (a j : ℝ) < c * (j : ℝ) * Real.log (j : ℝ)) :
    (1 / (Real.log (N + 1 : ℝ)) ^ (1 / c)) * ((1 + (1 / c) / Real.log (N : ℝ))⁻¹ *
      ((m : ℝ) * (Real.log (m : ℝ)) ^ (1 / c) - (N : ℝ) * (Real.log (N : ℝ)) ^ (1 / c))) ≤
      ∑ k ∈ Finset.Icc (N + 1) m, ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN1_pos : 0 < Real.log (N + 1 : ℝ) :=
    (zero_lt_one.trans (one_lt_log_of_three_le hN)).trans_le
      (Real.log_le_log hN_pos (by linarith))
  refine (mul_le_mul_of_nonneg_left (sum_Icc_log_rpow_ge (by positivity) hN hNm)
    (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  have hsub : Finset.Icc (N + 1) k ⊆ Finset.Icc (N + 1) m :=
    fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hkm⟩
  have hp := prod_inv_one_sub_inv_ge_of_lt_mul_log (by omega) (by omega) hc
    (fun j hj ↦ ha2 j (hsub hj)) (fun j hj ↦ ha j (hsub hj))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le (by omega))
  have hlog_le : Real.log (k : ℝ) ≤ Real.log (k + 1 : ℝ) := Real.log_le_log hk_pos (by linarith)
  refine (?_ : _ ≤ (Real.log (k + 1 : ℝ) / Real.log (N + 1 : ℝ)) ^ (1 / c)).trans hp
  rw [Real.div_rpow (hlogk_pos.le.trans hlog_le) hlogN1_pos.le, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hlogk_pos.le hlog_le (by positivity))
    (Real.rpow_pos_of_pos hlogN1_pos _).le

/-! ### 2. Impossibility of Staying Forever Outside $(1 \pm \varepsilon) n \log n$ -/

/-- No integer trajectory $(a_n)_{n \ge 1}$ with $a_j \ge 2$ and sublinear concentration
$|a_n - \sum_{k=1}^n \lambda_k^{-1}| \le n^{3/4}$ can remain strictly above
$(1 + \varepsilon) n \log n$ for all $n > N$. -/
theorem not_forall_gt_one_add_mul_log_of_concentration {a : ℕ → ℕ}
    (ha : ∀ j ≥ 1, 2 ≤ a j) {ε : ℝ} (hε : 0 < ε) {N n₀ : ℕ}
    (hconc : ∀ n > n₀,
      |(a n : ℝ) - ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹| ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (hgt : ∀ n > N, (1 + ε) * (n : ℝ) * Real.log (n : ℝ) < (a n : ℝ)) : False := by
  let M : ℕ := max 3 (max N n₀)
  have hM3 : 3 ≤ M := le_max_left _ _
  have hNM : N ≤ M := (le_max_left N n₀).trans (le_max_right 3 _)
  have hn₀M : n₀ ≤ M := (le_max_right N n₀).trans (le_max_right 3 _)
  have hlogM_pos : 0 < Real.log (M : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hM3)
  let γ : ℝ := 1 / (1 + ε)
  let A : ℝ := ∑ k ∈ Finset.Icc 1 M, ((lamPrefix k a : ℝ))⁻¹
  let B : ℝ := ((lamPrefix M a : ℝ))⁻¹ * Real.exp (2 / (M : ℝ)) / (Real.log (M : ℝ)) ^ γ
  have hlamM_pos : 0 < (lamPrefix M a : ℝ) :=
    lamPrefix_pos fun j hj ↦ ha j (Finset.mem_Icc.mp hj).1
  have hbound : ∀ n > M, 1 + ε ≤ A / ((n : ℝ) * Real.log (n : ℝ)) +
      B * (Real.log (n : ℝ)) ^ (-(ε / (1 + ε))) +
      (n : ℝ) ^ (-(1 / 4 : ℝ)) / Real.log (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      zero_lt_one.trans (one_lt_log_of_three_le (hM3.trans hn.le))
    have htail := (sum_prod_le_of_gt_mul_log hM3 hn.le (by linarith : 1 ≤ 1 + ε)
      fun j hj ↦ hgt j (by have := (Finset.mem_Icc.mp hj).1; omega)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self (n : ℝ) (by positivity)) (by positivity))
    have hsum_le : ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹ ≤
        A + B * ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) := by
      rw [sum_inv_lamPrefix_split ha (by omega) hn.le]
      have hmul := mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hlamM_pos.le)
      rw [Real.div_rpow hlogn_pos.le hlogM_pos.le] at hmul
      have hrw : ((lamPrefix M a : ℝ))⁻¹ *
          ((n : ℝ) * (Real.exp (2 / (M : ℝ)) *
            ((Real.log (n : ℝ)) ^ γ / (Real.log (M : ℝ)) ^ γ))) =
          B * ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) := by dsimp [B]; ring
      linarith
    have han_le : (1 + ε) * (n : ℝ) * Real.log (n : ℝ) ≤
        A + B * ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) + (n : ℝ) ^ (3 / 4 : ℝ) := by
      linarith [(abs_le.mp (hconc n (hn₀M.trans_lt hn))).2, hgt n (hNM.trans_lt hn)]
    have hdenom_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
    rw [← div_le_div_iff_of_pos_right hdenom_pos, add_div, add_div] at han_le
    have hlhs :
        (1 + ε) * (n : ℝ) * Real.log (n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) = 1 + ε := by
      field_simp [hn_pos.ne', hlogn_pos.ne']
    have hrhs1 : B * ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) / ((n : ℝ) * Real.log (n : ℝ)) =
        B * (Real.log (n : ℝ)) ^ (-(ε / (1 + ε))) := by
      rw [mul_div_assoc, mul_div_mul_left _ _ hn_pos.ne', ← Real.rpow_sub_one hlogn_pos.ne']
      congr 2; dsimp [γ]; field_simp [(by linarith : (1 + ε) ≠ 0)]; ring
    have hrhs2 : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) ^ (-(1 / 4 : ℝ)) / Real.log (n : ℝ) := by
      rw [← div_div, ← Real.rpow_sub_one hn_pos.ne']; norm_num
    rwa [hlhs, hrhs1, hrhs2] at han_le
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun n : ℕ ↦ A / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_atTop)
  have hlim2 : Tendsto (fun n : ℕ ↦ B * (Real.log (n : ℝ)) ^ (-(ε / (1 + ε)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (div_pos hε (by linarith))).comp hlog_atTop)
  have hlim3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).div_atTop hlog_atTop
  have hlim := (hlim1.add hlim2).add hlim3
  rw [add_zero, add_zero] at hlim
  linarith [ge_of_tendsto hlim (eventually_atTop.mpr ⟨M + 1, fun n hn ↦ hbound n hn⟩)]

/-- No integer trajectory $(a_n)_{n \ge 1}$ with $a_j \ge 2$ and sublinear concentration
$|a_n - \sum_{k=1}^n \lambda_k^{-1}| \le n^{3/4}$ can remain strictly below
$(1 - \varepsilon) n \log n$ for all $n > N$. -/
theorem not_forall_lt_one_sub_mul_log_of_concentration {a : ℕ → ℕ}
    (ha : ∀ j ≥ 1, 2 ≤ a j) {ε : ℝ} (hε : 0 < ε) {N n₀ : ℕ}
    (hconc : ∀ n > n₀,
      |(a n : ℝ) - ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹| ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (hlt : ∀ n > N, (a n : ℝ) < (1 - ε) * (n : ℝ) * Real.log (n : ℝ)) : False := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · let n : ℕ := max N 2 + 1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      zero_lt_one.trans (one_lt_log_of_three_le (Nat.succ_le_succ (le_max_right N 2)))
    have hnonpos : (1 - ε) * (n : ℝ) * Real.log (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn_pos.le)
        hlog_pos.le
    have ha_ge : (2 : ℝ) ≤ a n := by exact_mod_cast ha n (by omega)
    linarith [hlt n ((le_max_left N 2).trans_lt (Nat.lt_succ_self _))]
  · let M : ℕ := max 3 (max N n₀)
    have hM3 : 3 ≤ M := le_max_left _ _
    have hNM : N ≤ M := (le_max_left N n₀).trans (le_max_right 3 _)
    have hn₀M : n₀ ≤ M := (le_max_right N n₀).trans (le_max_right 3 _)
    have hc_pos : 0 < 1 - ε := by linarith
    let γ : ℝ := 1 / (1 - ε)
    have hγ_gt1 : 1 < γ := (one_lt_div hc_pos).mpr (by linarith)
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hlogM_pos : 0 < Real.log (M : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hM3)
    have hlogM1_pos : 0 < Real.log (M + 1 : ℝ) :=
      hlogM_pos.trans_le (Real.log_le_log hM_pos (by linarith))
    have hlamM_pos : 0 < (lamPrefix M a : ℝ) :=
      lamPrefix_pos fun j hj ↦ ha j (Finset.mem_Icc.mp hj).1
    let C₁ : ℝ := ((lamPrefix M a : ℝ))⁻¹ / (Real.log (M + 1 : ℝ)) ^ γ *
        (1 + γ / Real.log (M : ℝ))⁻¹
    have hC₁_pos : 0 < C₁ := by positivity
    let C₂ : ℝ := C₁ * ((M : ℝ) * (Real.log (M : ℝ)) ^ γ)
    have hbound : ∀ n > M, C₁ ≤ C₂ / ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) +
        (n : ℝ) ^ (-(1 / 4 : ℝ)) / (Real.log (n : ℝ)) ^ γ +
        (1 - ε) * (Real.log (n : ℝ)) ^ (-(γ - 1)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        zero_lt_one.trans (one_lt_log_of_three_le (hM3.trans hn.le))
      have hprefix_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 M, ((lamPrefix k a : ℝ))⁻¹ :=
        Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr
          (lamPrefix_pos fun j hj ↦ ha j (Finset.mem_Icc.mp hj).1).le
      have htail := mul_le_mul_of_nonneg_left (sum_prod_ge_of_lt_mul_log hM3 hn.le hc_pos
        (fun j hj ↦ ha j (by have := (Finset.mem_Icc.mp hj).1; omega))
        (fun j hj ↦ hlt j (by have := (Finset.mem_Icc.mp hj).1; omega)))
        (inv_nonneg.mpr hlamM_pos.le)
      have hrw : ((lamPrefix M a : ℝ))⁻¹ * ((1 / (Real.log (M + 1 : ℝ)) ^ γ) *
          ((1 + γ / Real.log (M : ℝ))⁻¹ *
            ((n : ℝ) * (Real.log (n : ℝ)) ^ γ - (M : ℝ) * (Real.log (M : ℝ)) ^ γ))) =
          C₁ * ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) - C₂ := by dsimp [C₁, C₂]; ring
      have hle_raw : C₁ * ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) ≤
          C₂ + (n : ℝ) ^ (3 / 4 : ℝ) + (1 - ε) * ((n : ℝ) * Real.log (n : ℝ)) := by
        linarith [sum_inv_lamPrefix_split ha (by omega) hn.le, hprefix_nonneg, htail, hrw,
          (abs_le.mp (hconc n (hn₀M.trans_lt hn))).1, hlt n (hNM.trans_lt hn)]
      have hdenom_pos : 0 < (n : ℝ) * (Real.log (n : ℝ)) ^ γ :=
        mul_pos hn_pos (Real.rpow_pos_of_pos hlogn_pos γ)
      rw [← div_le_div_iff_of_pos_right hdenom_pos, add_div, add_div,
        mul_div_cancel_right₀ C₁ hdenom_pos.ne'] at hle_raw
      have hrhs2 : (n : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) =
          (n : ℝ) ^ (-(1 / 4 : ℝ)) / (Real.log (n : ℝ)) ^ γ := by
        rw [← div_div, ← Real.rpow_sub_one hn_pos.ne']; norm_num
      have hrhs3 : (1 - ε) * ((n : ℝ) * Real.log (n : ℝ)) /
          ((n : ℝ) * (Real.log (n : ℝ)) ^ γ) =
          (1 - ε) * (Real.log (n : ℝ)) ^ (-(γ - 1)) := by
        rw [mul_div_assoc, mul_div_mul_left _ _ hn_pos.ne',
          ← Real.rpow_one_sub' hlogn_pos.le (by linarith : 1 - γ ≠ 0), neg_sub]
      rwa [hrhs2, hrhs3] at hle_raw
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_rpow_atTop : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ_pos).comp hlog_atTop
    have hlim1 : Tendsto (fun n : ℕ ↦ C₂ / ((n : ℝ) * (Real.log (n : ℝ)) ^ γ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_rpow_atTop)
    have hlim2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ)) / (Real.log (n : ℝ)) ^ γ)
        atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).div_atTop hlog_rpow_atTop
    have hlim3 : Tendsto (fun n : ℕ ↦ (1 - ε) * (Real.log (n : ℝ)) ^ (-(γ - 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).comp hlog_atTop)
    have hlim := (hlim1.add hlim2).add hlim3
    rw [add_zero, add_zero] at hlim
    linarith [ge_of_tendsto hlim (eventually_atTop.mpr ⟨M + 1, fun n hn ↦ hbound n hn⟩)]

/-! ### 3. Deterministic Onion-Layer Upcrossing and Downcrossing Blocking -/

private lemma rpow_three_quarters_le_mul_log {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk3 : 3 ≤ k)
    (hkδ : (1 / δ) ^ 4 ≤ (k : ℝ)) :
    (k : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (k : ℝ) * Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hfourth : δ⁻¹ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hkδ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / δ) 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hmul : (k : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hfourth
      (mul_nonneg hδ.le (Real.rpow_nonneg hk_pos.le (3 / 4 : ℝ)))
    have hlhs : δ * (k : ℝ) ^ (3 / 4 : ℝ) * δ⁻¹ = (k : ℝ) ^ (3 / 4 : ℝ) := by
      field_simp [hδ.ne']
    have hrhs : δ * (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = δ * (k : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hk_pos]; norm_num
    linarith
  exact hmul.trans (le_mul_of_one_le_right (mul_nonneg hδ.le hk_pos.le)
    (one_lt_log_of_three_le hk3).le)

private lemma upcrossing_coeff_le {u δ : ℝ} (hu : 0 < u) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hδu : 4 * (1 + u) * δ ≤ u / 2) :
    (1 + u + δ) / (1 - δ) ^ 2 + δ ≤ 1 + 2 * u := by
  have h1δ : 0 < 1 - δ := by linarith
  have hdiv : (1 + u + δ) / (1 - δ) ^ 2 ≤ 1 + 2 * u - δ := by
    rw [div_le_iff₀ (pow_pos h1δ 2)]
    have : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith
    have : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  linarith

private lemma downcrossing_coeff_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 4) :
    1 - 2 * u + u / 12 ≤ (1 - u - u / 12) / (1 + u / 12) ^ 4 := by
  set δ : ℝ := u / 12
  have hδ0 : 0 < δ := by positivity
  have hδ48 : δ < 1 / 48 := by dsimp [δ]; linarith
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 + δ) 4)]
  have hpow4 : (1 + δ) ^ 4 ≤ 1 + 5 * δ := by
    have : δ ^ 2 ≤ δ / 48 := by nlinarith
    have : δ ^ 3 ≤ δ / 48 := by nlinarith
    have : δ ^ 4 ≤ δ / 48 := by nlinarith
    nlinarith
  have hle := mul_le_mul_of_nonneg_left hpow4 (show 0 ≤ 1 - 2 * u + δ by dsimp [δ]; linarith)
  dsimp [δ] at hle ⊢
  nlinarith

/-- Deterministic onion-layer upcrossing blocking: for every $u > 0$, there exist
$\delta \in (0, 1/2)$ and $n_{\mathrm{thresh}} \ge 3$ such that whenever $(a_n)_{n \ge 1}$
satisfies $a_j \ge 2$, $|a_n - \sum_{k=1}^n \lambda_k^{-1}| \le n^{3/4}$, and
$(1 - \delta) n \lambda_n^{-1} \le \sum_{k=1}^n \lambda_k^{-1}$ for all $n > n_0 \ge
n_{\mathrm{thresh}}$, any index $n_1 > n_0$ with $a_{n_1} \le (1 + u) n_1 \log n_1$ forces
$a_m \le (1 + 2u) m \log m$ for every $m \ge n_1$. -/
theorem exists_params_upcrossing_blocked {u : ℝ} (hu : 0 < u) :
    ∃ (δ : ℝ) (n_thresh : ℕ), 0 < δ ∧ δ < 1 / 2 ∧ 3 ≤ n_thresh ∧
      ∀ {a : ℕ → ℕ}, (∀ j ≥ 1, 2 ≤ a j) →
      ∀ {n₀ : ℕ}, n_thresh ≤ n₀ →
      (∀ n > n₀, |(a n : ℝ) - ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹| ≤
        (n : ℝ) ^ (3 / 4 : ℝ)) →
      (∀ n > n₀, (1 - δ) * (n : ℝ) * ((lamPrefix n a : ℝ))⁻¹ ≤
        ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹) →
      ∀ {n₁ : ℕ}, n₀ < n₁ → (a n₁ : ℝ) ≤ (1 + u) * (n₁ : ℝ) * Real.log (n₁ : ℝ) →
      ∀ m ≥ n₁, (a m : ℝ) ≤ (1 + 2 * u) * (m : ℝ) * Real.log (m : ℝ) := by
  let δ : ℝ := min (1 / 4) (u / (8 * (1 + u)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_u : 4 * (1 + u) * δ ≤ u / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 4) (u / (8 * (1 + u))))
      (by positivity : 0 ≤ 4 * (1 + u))
    have hrw : 4 * (1 + u) * (u / (8 * (1 + u))) = u / 2 := by
      field_simp [(by linarith : (1 + u) ≠ 0)]; ring
    linarith
  let n_thresh : ℕ := max 3 (max ⌈2 / δ⌉₊ ⌈(1 / δ) ^ 4⌉₊)
  refine ⟨δ, n_thresh, hδ0, hδ_q.trans_lt (by norm_num), le_max_left _ _, ?_⟩
  intro a ha n₀ hn₀ hconc hkar n₁ hn₁ ha_n₁ m hm
  let S : Finset ℕ := (Finset.Icc n₁ m).filter
    fun k ↦ (a k : ℝ) ≤ (1 + u) * (k : ℝ) * Real.log (k : ℝ)
  have hn₁_mem : n₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ha_n₁⟩
  let N : ℕ := S.max' ⟨n₁, hn₁_mem⟩
  obtain ⟨hN_Icc, ha_N⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨n₁, hn₁_mem⟩)
  obtain ⟨hn₁N, hNm⟩ := Finset.mem_Icc.mp hN_Icc
  have hN_gt_n₀ : n₀ < N := hn₁.trans_le hn₁N
  have hN_th : n_thresh ≤ N := hn₀.trans hN_gt_n₀.le
  have hN3 : 3 ≤ N := (le_max_left 3 _).trans hN_th
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hN3)
  have hlogm_pos : 0 < Real.log (m : ℝ) :=
    zero_lt_one.trans (one_lt_log_of_three_le (hN3.trans hNm))
  have hlogNm : Real.log (N : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hNm)
  have hN_rpow : (N : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (N : ℝ) * Real.log (N : ℝ) :=
    rpow_three_quarters_le_mul_log hδ0 hN3 ((Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 3 _)).trans hN_th))
  have hm_rpow : (m : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (m : ℝ) * Real.log (m : ℝ) :=
    rpow_three_quarters_le_mul_log hδ0 (hN3.trans hNm) ((Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 3 _)).trans (hN_th.trans hNm)))
  have hSN_le : ∑ k ∈ Finset.Icc 1 N, ((lamPrefix k a : ℝ))⁻¹ ≤
      (1 + u + δ) * (N : ℝ) * Real.log (N : ℝ) := by
    linarith [(abs_le.mp (hconc N hN_gt_n₀)).1]
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hlamN_inv_le : ((lamPrefix N a : ℝ))⁻¹ ≤ ((1 + u + δ) / (1 - δ)) * Real.log (N : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' h1δ_pos]
    exact le_of_mul_le_mul_left (by
      calc (N : ℝ) * ((1 - δ) * ((lamPrefix N a : ℝ))⁻¹)
          = (1 - δ) * (N : ℝ) * ((lamPrefix N a : ℝ))⁻¹ := by ring
        _ ≤ (1 + u + δ) * (N : ℝ) * Real.log (N : ℝ) := (hkar N hN_gt_n₀).trans hSN_le
        _ = (N : ℝ) * ((1 + u + δ) * Real.log (N : ℝ)) := by ring) hN_pos
  have hexp_le : Real.exp (2 / (N : ℝ)) ≤ (1 - δ)⁻¹ := by
    have h2N : 2 / (N : ℝ) ≤ δ := by
      rw [div_le_iff₀ hN_pos]
      have hge : 2 / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast ((le_max_left _ _).trans (le_max_right 3 _)).trans hN_th)
      linarith [(div_le_iff₀ hδ0).mp hge]
    have h1 : 1 - δ ≤ (Real.exp (2 / (N : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(2 / (N : ℝ)))]
    simpa only [inv_inv] using inv_anti₀ h1δ_pos h1
  let γ : ℝ := 1 / (1 + u)
  have h1_sub_γ : 0 < 1 - γ := by dsimp [γ]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hlog_mix : Real.log (N : ℝ) * (Real.log (m : ℝ) / Real.log (N : ℝ)) ^ γ ≤
      Real.log (m : ℝ) := by
    rw [Real.div_rpow hlogm_pos.le hlogN_pos.le, mul_div_left_comm,
      ← Real.rpow_one_sub' hlogN_pos.le h1_sub_γ.ne', mul_comm]
    calc (Real.log (N : ℝ)) ^ (1 - γ) * (Real.log (m : ℝ)) ^ γ
        ≤ (Real.log (m : ℝ)) ^ (1 - γ) * (Real.log (m : ℝ)) ^ γ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hlogN_pos.le hlogNm h1_sub_γ.le)
            (Real.rpow_nonneg hlogm_pos.le γ)
      _ = Real.log (m : ℝ) := by rw [← Real.rpow_add hlogm_pos, sub_add_cancel, Real.rpow_one]
  have hgt_all : ∀ j ∈ Finset.Icc (N + 1) m,
      (1 + u) * (j : ℝ) * Real.log (j : ℝ) < (a j : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    by_contra! hle
    have := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjm⟩, hle⟩)
    omega
  let C : ℝ := (1 + u + δ) / (1 - δ) ^ 2
  have hC_ge : 1 + u + δ ≤ C := by
    dsimp [C]; rw [le_div_iff₀ (pow_pos h1δ_pos 2)]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith : (1 - δ) ^ 2 ≤ 1)
  have htail_le : ((lamPrefix N a : ℝ))⁻¹ *
      ∑ k ∈ Finset.Icc (N + 1) m, ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ ≤
      C * ((m : ℝ) - (N : ℝ)) * Real.log (m : ℝ) := by
    have hcard := sum_prod_le_of_gt_mul_log hN3 hNm (by linarith) hgt_all
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc (N + 1) m,
        ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun j hj ↦ by
        have haj : (2 : ℝ) ≤ a j := by
          exact_mod_cast ha j (by have := (Finset.mem_Icc.mp hj).1; omega)
        exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
    have hsub_nn : 0 ≤ (m : ℝ) - (N : ℝ) := sub_nonneg.mpr (by exact_mod_cast hNm)
    have hC_step : (1 + u + δ) / (1 - δ) * Real.exp (2 / (N : ℝ)) ≤ C := by
      have h1 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (1 + u + δ) / (1 - δ) by positivity)
      have hrw : (1 + u + δ) / (1 - δ) * (1 - δ)⁻¹ = C := by dsimp [C]; field_simp [h1δ_pos.ne']
      linarith
    calc ((lamPrefix N a : ℝ))⁻¹ *
          ∑ k ∈ Finset.Icc (N + 1) m, ∏ j ∈ Finset.Icc (N + 1) k, (1 - 1 / (a j : ℝ))⁻¹
        ≤ ((1 + u + δ) / (1 - δ) * Real.log (N : ℝ)) *
            (((m : ℝ) - (N : ℝ)) *
              (Real.exp (2 / (N : ℝ)) * (Real.log (m : ℝ) / Real.log (N : ℝ)) ^ γ)) :=
          mul_le_mul hlamN_inv_le hcard hsum_nn (by positivity)
      _ = ((1 + u + δ) / (1 - δ) * Real.exp (2 / (N : ℝ))) * ((m : ℝ) - (N : ℝ)) *
            (Real.log (N : ℝ) * (Real.log (m : ℝ) / Real.log (N : ℝ)) ^ γ) := by ring
      _ ≤ C * ((m : ℝ) - (N : ℝ)) * Real.log (m : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_step hsub_nn) hlog_mix
            (by positivity) (mul_nonneg (by positivity) hsub_nn)
  have hSm_le : ∑ k ∈ Finset.Icc 1 m, ((lamPrefix k a : ℝ))⁻¹ ≤
      C * (m : ℝ) * Real.log (m : ℝ) := by
    rw [sum_inv_lamPrefix_split ha (by omega) hNm]
    have hSN_le' :
        (1 + u + δ) * (N : ℝ) * Real.log (N : ℝ) ≤ C * (N : ℝ) * Real.log (m : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC_ge hN_pos.le) hlogNm hlogN_pos.le (by positivity)
    linarith
  have hconc_m := (abs_le.mp (hconc m (hN_gt_n₀.trans_le hNm))).2
  calc (a m : ℝ)
      ≤ C * (m : ℝ) * Real.log (m : ℝ) + δ * (m : ℝ) * Real.log (m : ℝ) := by linarith
    _ = (C + δ) * ((m : ℝ) * Real.log (m : ℝ)) := by ring
    _ ≤ (1 + 2 * u) * ((m : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (upcrossing_coeff_le hu hδ0 hδ_q hδ_u) (by positivity)
    _ = (1 + 2 * u) * (m : ℝ) * Real.log (m : ℝ) := by ring

private lemma downcrossing_tail_algebra {α L L₁ γ m m_log N : ℝ} (hL : 0 < L) (hL₁ : 0 < L₁) :
    (α * L) * ((1 / L₁ ^ γ) * ((1 + γ / L)⁻¹ * (m * m_log - N * L ^ γ))) =
      (α * (L / L₁) ^ γ * (1 + γ / L)⁻¹) *
        (m * (L ^ (1 - γ) * m_log) - N * L) := by
  have hsplit : L = L ^ γ * L ^ (1 - γ) := by
    rw [← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]
  rw [Real.div_rpow hL.le hL₁.le]
  calc (α * L) * ((1 / L₁ ^ γ) * ((1 + γ / L)⁻¹ * (m * m_log - N * L ^ γ)))
      = (α * (L ^ γ / L₁ ^ γ) * (1 + γ / L)⁻¹) *
          (L ^ (1 - γ) * (m * m_log - N * L ^ γ)) := by
          conv_lhs => enter [1, 2]; rw [hsplit]
          ring
    _ = (α * (L ^ γ / L₁ ^ γ) * (1 + γ / L)⁻¹) * (m * (L ^ (1 - γ) * m_log) - N * L) := by
          congr 1
          have hcancel : L ^ (1 - γ) * L ^ γ = L := by rw [mul_comm, ← hsplit]
          calc L ^ (1 - γ) * (m * m_log - N * L ^ γ)
              = m * (L ^ (1 - γ) * m_log) - N * (L ^ (1 - γ) * L ^ γ) := by ring
            _ = m * (L ^ (1 - γ) * m_log) - N * L := by rw [hcancel]

/-- Deterministic onion-layer downcrossing blocking: for every $u \in (0, 1/4)$, there exist
$\delta \in (0, 1/2)$ and $n_{\mathrm{thresh}} \ge 3$ such that whenever $(a_n)_{n \ge 1}$
satisfies $a_j \ge 2$, $|a_n - \sum_{k=1}^n \lambda_k^{-1}| \le n^{3/4}$, and
$\sum_{k=1}^n \lambda_k^{-1} \le (1 + \delta) n \lambda_n^{-1}$ for all $n > n_0 \ge
n_{\mathrm{thresh}}$, any index $n_1 > n_0$ with $(1 - u) n_1 \log n_1 \le a_{n_1}$ forces
$(1 - 2u) m \log m \le a_m$ for every $m \ge n_1$. -/
theorem exists_params_downcrossing_blocked {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 4) :
    ∃ (δ : ℝ) (n_thresh : ℕ), 0 < δ ∧ δ < 1 / 2 ∧ 3 ≤ n_thresh ∧
      ∀ {a : ℕ → ℕ}, (∀ j ≥ 1, 2 ≤ a j) →
      ∀ {n₀ : ℕ}, n_thresh ≤ n₀ →
      (∀ n > n₀, |(a n : ℝ) - ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹| ≤
        (n : ℝ) ^ (3 / 4 : ℝ)) →
      (∀ n > n₀, ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k a : ℝ))⁻¹ ≤
        (1 + δ) * (n : ℝ) * ((lamPrefix n a : ℝ))⁻¹) →
      ∀ {n₁ : ℕ}, n₀ < n₁ → (1 - u) * (n₁ : ℝ) * Real.log (n₁ : ℝ) ≤ (a n₁ : ℝ) →
      ∀ m ≥ n₁, (1 - 2 * u) * (m : ℝ) * Real.log (m : ℝ) ≤ (a m : ℝ) := by
  let δ : ℝ := u / 12
  have hδ0 : 0 < δ := by positivity
  have hδ_half : δ < 1 / 2 := by dsimp [δ]; linarith
  let n_thresh : ℕ := max 3 (max ⌈Real.exp (2 / δ)⌉₊ ⌈(1 / δ) ^ 4⌉₊)
  refine ⟨δ, n_thresh, hδ0, hδ_half, le_max_left _ _, ?_⟩
  intro a ha n₀ hn₀ hconc hkar n₁ hn₁ ha_n₁ m hm
  let S : Finset ℕ := (Finset.Icc n₁ m).filter
    fun k ↦ (1 - u) * (k : ℝ) * Real.log (k : ℝ) ≤ (a k : ℝ)
  have hn₁_mem : n₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ha_n₁⟩
  let N : ℕ := S.max' ⟨n₁, hn₁_mem⟩
  obtain ⟨hN_Icc, ha_N⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨n₁, hn₁_mem⟩)
  obtain ⟨hn₁N, hNm⟩ := Finset.mem_Icc.mp hN_Icc
  have hN_gt_n₀ : n₀ < N := hn₁.trans_le hn₁N
  have hN_th : n_thresh ≤ N := hn₀.trans hN_gt_n₀.le
  have hN3 : 3 ≤ N := (le_max_left 3 _).trans hN_th
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := one_lt_log_of_three_le hN3
  have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN_gt1
  have hlogm_pos : 0 < Real.log (m : ℝ) :=
    zero_lt_one.trans (one_lt_log_of_three_le (hN3.trans hNm))
  have hlogNm : Real.log (N : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hNm)
  have hN_rpow : (N : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (N : ℝ) * Real.log (N : ℝ) :=
    rpow_three_quarters_le_mul_log hδ0 hN3 ((Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 3 _)).trans hN_th))
  have hm_rpow : (m : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (m : ℝ) * Real.log (m : ℝ) :=
    rpow_three_quarters_le_mul_log hδ0 (hN3.trans hNm) ((Nat.le_ceil _).trans
      (by exact_mod_cast
        ((le_max_right _ _).trans (le_max_right 3 _)).trans (hN_th.trans hNm)))
  have h1uδ_pos : 0 < 1 - u - δ := by dsimp [δ]; linarith
  have hSN_ge : (1 - u - δ) * (N : ℝ) * Real.log (N : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, ((lamPrefix k a : ℝ))⁻¹ := by
    linarith [(abs_le.mp (hconc N hN_gt_n₀)).2]
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hlamN_inv_ge : ((1 - u - δ) / (1 + δ)) * Real.log (N : ℝ) ≤ ((lamPrefix N a : ℝ))⁻¹ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' h1δ_pos]
    exact le_of_mul_le_mul_left (by
      calc (N : ℝ) * ((1 - u - δ) * Real.log (N : ℝ))
          = (1 - u - δ) * (N : ℝ) * Real.log (N : ℝ) := by ring
        _ ≤ (1 + δ) * (N : ℝ) * ((lamPrefix N a : ℝ))⁻¹ := hSN_ge.trans (hkar N hN_gt_n₀)
        _ = (N : ℝ) * ((1 + δ) * ((lamPrefix N a : ℝ))⁻¹) := by ring) hN_pos
  have hc_pos : 0 < 1 - u := by linarith
  let γ : ℝ := 1 / (1 - u)
  have hγ_gt1 : 1 < γ := (one_lt_div hc_pos).mpr (by linarith)
  have hγ_lt2 : γ < 2 := by dsimp [γ]; rw [div_lt_iff₀ hc_pos]; linarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  have hlogN1_pos : 0 < Real.log (N + 1 : ℝ) :=
    hlogN_pos.trans_le (Real.log_le_log hN_pos (by linarith))
  have hlt_all : ∀ j ∈ Finset.Icc (N + 1) m,
      (a j : ℝ) < (1 - u) * (j : ℝ) * Real.log (j : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    by_contra! hge
    have := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjm⟩, hge⟩)
    omega
  have htail_ge := sum_prod_ge_of_lt_mul_log hN3 hNm hc_pos
    (fun j hj ↦ ha j (by have := (Finset.mem_Icc.mp hj).1; omega)) hlt_all
  let η : ℝ := ((1 - u - δ) / (1 + δ)) *
    (Real.log (N : ℝ) / Real.log (N + 1 : ℝ)) ^ γ * (1 + γ / Real.log (N : ℝ))⁻¹
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 - u - δ := by
    have hf1 : (1 - u - δ) / (1 + δ) ≤ 1 - u - δ := div_le_self h1uδ_pos.le (by linarith)
    have hf2 : (Real.log (N : ℝ) / Real.log (N + 1 : ℝ)) ^ γ ≤ 1 :=
      Real.rpow_le_one (div_pos hlogN_pos hlogN1_pos).le
        ((div_le_one hlogN1_pos).mpr (Real.log_le_log hN_pos (by linarith))) hγ_pos.le
    have hf3 : (1 + γ / Real.log (N : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [div_pos hγ_pos hlogN_pos])
    exact (mul_le_of_le_one_right (by positivity) hf3).trans
      ((mul_le_of_le_one_right (by positivity) hf2).trans hf1)
  have hlog_mix_ge : Real.log (m : ℝ) ≤
      (Real.log (N : ℝ)) ^ (1 - γ) * (Real.log (m : ℝ)) ^ γ := by
    have hmul := mul_le_mul_of_nonneg_right
      (Real.one_le_rpow ((one_le_div hlogN_pos).mpr hlogNm) (by linarith : 0 ≤ γ - 1))
      hlogm_pos.le
    rwa [one_mul, Real.div_rpow hlogm_pos.le hlogN_pos.le, div_mul_eq_mul_div,
      ← Real.rpow_add_one hlogm_pos.ne', sub_add_cancel, div_eq_mul_inv,
      ← Real.rpow_neg hlogN_pos.le, neg_sub, mul_comm] at hmul
  have hSm_ge : η * (m : ℝ) * Real.log (m : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 m, ((lamPrefix k a : ℝ))⁻¹ := by
    rw [sum_inv_lamPrefix_split ha (by omega) hNm]
    have hdiff_nn : 0 ≤ (m : ℝ) * (Real.log (m : ℝ)) ^ γ - (N : ℝ) * (Real.log (N : ℝ)) ^ γ :=
      sub_nonneg.mpr (mul_le_mul (by exact_mod_cast hNm)
        (Real.rpow_le_rpow hlogN_pos.le hlogNm hγ_pos.le) (by positivity) hm_pos.le)
    have hprod_tail := mul_le_mul hlamN_inv_ge htail_ge
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) hdiff_nn))
      (inv_nonneg.mpr (lamPrefix_pos fun j hj ↦ ha j (Finset.mem_Icc.mp hj).1).le)
    rw [downcrossing_tail_algebra (m_log := (Real.log (m : ℝ)) ^ γ) hlogN_pos hlogN1_pos]
      at hprod_tail
    have htail_lin : η * ((m : ℝ) * Real.log (m : ℝ) - (N : ℝ) * Real.log (N : ℝ)) ≤
        η * ((m : ℝ) * ((Real.log (N : ℝ)) ^ (1 - γ) * (Real.log (m : ℝ)) ^ γ) -
          (N : ℝ) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog_mix_ge hm_pos.le) _) hη_pos.le
    have hrem_nn : 0 ≤ ((1 - u - δ) - η) * ((N : ℝ) * Real.log (N : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hη_le) (by positivity)
    linarith [hSN_ge, hprod_tail, htail_lin, hrem_nn]
  have hexp_le_N : Real.exp (2 / δ) ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left _ _).trans (le_max_right 3 _)).trans hN_th)
  have h2δ_le_logN : 2 / δ ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le_N
  have hγ_div_logN : γ / Real.log (N : ℝ) ≤ δ :=
    (div_le_div_of_nonneg_right hγ_lt2.le hlogN_pos.le).trans
      ((div_le_iff₀ hlogN_pos).mpr (by linarith [(div_le_iff₀ hδ0).mp h2δ_le_logN]))
  have hinv_N_le_δ : 1 / (N : ℝ) ≤ δ := by
    have hpos : 0 < 1 / δ := by positivity
    have h2 : 2 / δ = 2 * (1 / δ) := by ring
    have h1 : 1 / δ ≤ (N : ℝ) := by linarith [Real.add_one_le_exp (2 / δ)]
    rw [div_le_iff₀ hN_pos]; linarith [(div_le_iff₀ hδ0).mp h1]
  have hlog_ratio_ge : ((1 + δ) ^ 2)⁻¹ ≤ (Real.log (N : ℝ) / Real.log (N + 1 : ℝ)) ^ γ := by
    have hlog_succ : Real.log (N + 1 : ℝ) ≤ (1 + δ) * Real.log (N : ℝ) := by
      have h1 : (N + 1 : ℝ) = (N : ℝ) * (1 + 1 / (N : ℝ)) := by field_simp [hN_pos.ne']
      have h2 : Real.log (1 + 1 / (N : ℝ)) ≤ 1 / (N : ℝ) := by
        simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (N : ℝ))
      rw [h1, Real.log_mul hN_pos.ne' (by positivity), one_add_mul]
      exact add_le_add_right (h2.trans (hinv_N_le_δ.trans
        (le_mul_of_one_le_right hδ0.le hlogN_gt1.le))) _
    have hratio_ge : (1 + δ)⁻¹ ≤ Real.log (N : ℝ) / Real.log (N + 1 : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ h1δ_pos hlogN1_pos]; linarith
    have hsq_le : (Real.log (N : ℝ) / Real.log (N + 1 : ℝ)) ^ (2 : ℝ) ≤
        (Real.log (N : ℝ) / Real.log (N + 1 : ℝ)) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hlogN_pos hlogN1_pos)
        ((div_le_one hlogN1_pos).mpr (Real.log_le_log hN_pos (by linarith))) hγ_lt2.le
    rw [Real.rpow_two] at hsq_le
    exact (inv_pow (1 + δ) 2 ▸ pow_le_pow_left₀ (by positivity) hratio_ge 2).trans hsq_le
  have hη_ge : 1 - 2 * u + δ ≤ η := by
    have hf3 : (1 + δ)⁻¹ ≤ (1 + γ / Real.log (N : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have h1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hlog_ratio_ge (show 0 ≤ (1 - u - δ) / (1 + δ) by positivity))
      hf3 (by positivity) (by positivity)
    have hrw : (1 - u - δ) / (1 + δ) * ((1 + δ) ^ 2)⁻¹ * (1 + δ)⁻¹ =
        (1 - u - δ) / (1 + δ) ^ 4 := by field_simp [h1δ_pos.ne']
    exact (downcrossing_coeff_le hu0 hu1).trans (hrw ▸ h1)
  have hconc_m := (abs_le.mp (hconc m (hN_gt_n₀.trans_le hNm))).1
  calc (1 - 2 * u) * (m : ℝ) * Real.log (m : ℝ)
      = ((1 - 2 * u + δ) - δ) * ((m : ℝ) * Real.log (m : ℝ)) := by ring
    _ ≤ (η - δ) * ((m : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = η * (m : ℝ) * Real.log (m : ℝ) - δ * (m : ℝ) * Real.log (m : ℝ) := by ring
    _ ≤ (a m : ℝ) := by linarith

/-! ### 4. Asymptotic Inversion for the Generator Counting Function -/

private lemma add_one_le_of_strictMono {a : ℕ → ℕ} (ha1 : a 1 = 2)
    (hmono : ∀ k ≥ 1, a k < a (k + 1)) : ∀ k ≥ 1, k + 1 ≤ a k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ k hk ih => have := hmono k hk; omega

private lemma le_of_strictMono_Ici {a : ℕ → ℕ} (hmono : ∀ k ≥ 1, a k < a (k + 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : a i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact ih.trans (hmono j (hi.trans hij)).le

/-- Asymptotic inversion for the generator counting function: if $a_1 = 2$, $(a_k)_{k \ge 1}$ is
strictly increasing, and $a_n / (n \log n) \to 1$ as $n \to \infty$, then
$$\lim_{n \to \infty} \frac{|\{k \in \{1, \dots, n\} : a_k \le n\}|}{n / \log n} = 1.$$ -/
theorem tendsto_card_le_div_div_log_one {a : ℕ → ℕ} (ha1 : a 1 = 2)
    (hmono : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun n : ℕ ↦ (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1)) :
    Tendsto
      (fun n : ℕ ↦ (((Finset.Icc 1 n).filter (fun k ↦ a k ≤ n)).card : ℝ) /
        ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  let cnt : ℕ → ℕ := fun n ↦ ((Finset.Icc 1 n).filter (fun k ↦ a k ≤ n)).card
  have ha_ge : ∀ k ≥ 1, k + 1 ≤ a k := add_one_le_of_strictMono ha1 hmono
  have hcnt_props : ∀ n ≥ 2, 1 ≤ cnt n ∧ a (cnt n) ≤ n ∧ n < a (cnt n + 1) := by
    intro n hn2
    let S : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ a k ≤ n)
    have h1_mem : 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
    let m : ℕ := S.max' ⟨1, h1_mem⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
    obtain ⟨hm_Icc, ham_le⟩ := Finset.mem_filter.mp hm_mem
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_Icc).1
    have hm_lt_n : m < n := by have := ha_ge m hm1; omega
    have hS_eq : S = Finset.Icc 1 m := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun hk ↦ ⟨hk.1.1, Finset.le_max' S k
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.1, hk.2⟩)⟩,
        fun hk ↦ ⟨⟨hk.1, by omega⟩, (le_of_strictMono_Ici hmono hk.1 hk.2).trans ham_le⟩⟩
    have hcard : cnt n = m := by change S.card = m; rw [hS_eq, Nat.card_Icc, Nat.add_sub_cancel]
    have hm_succ_gt : n < a (m + 1) := by
      by_contra! hle
      have := Finset.le_max' S (m + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
      omega
    rw [hcard]; exact ⟨hm1, ham_le, hm_succ_gt⟩
  have hcnt_atTop : Tendsto cnt atTop atTop := by
    rw [tendsto_atTop_atTop]; intro K
    refine ⟨max 2 (a (max 1 K)), fun n hn ↦ ?_⟩
    obtain ⟨_, _, hlt_succ⟩ := hcnt_props n ((le_max_left 2 _).trans hn)
    by_contra! hlt
    have := le_of_strictMono_Ici hmono (by omega : 1 ≤ cnt n + 1)
      (by omega : cnt n + 1 ≤ max 1 K)
    have haK : a (max 1 K) ≤ n := (le_max_right 2 _).trans hn
    omega
  have hlo : Tendsto (fun n : ℕ ↦ (a (cnt n) : ℝ) / ((cnt n : ℝ) * Real.log (cnt n : ℝ)))
      atTop (𝓝 1) := hlim.comp hcnt_atTop
  have hhi : Tendsto (fun n : ℕ ↦ (a (cnt n + 1) : ℝ) / ((cnt n : ℝ) * Real.log (cnt n : ℝ)))
      atTop (𝓝 1) := by
    have h1 := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have hr : Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hr
      refine hr.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      push_cast; field_simp [hm_pos.ne']
    have h3 : Tendsto (fun m : ℕ ↦ Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ))
        atTop (𝓝 1) := by
      have hup : Tendsto (fun m : ℕ ↦ 1 + Real.log 2 / Real.log (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      rw [add_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with m hm
        have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
        exact (one_le_div (Real.log_pos hm1)).mpr
          (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ m))
      · filter_upwards [eventually_ge_atTop 2] with m hm
        have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
        have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (m : ℝ) := by
          rw [← Real.log_mul two_ne_zero (by linarith)]
          exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ 2 * m))
        calc Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ)
            ≤ (Real.log 2 + Real.log (m : ℝ)) / Real.log (m : ℝ) :=
              div_le_div_of_nonneg_right hlog_le (Real.log_pos hm1).le
          _ = 1 + Real.log 2 / Real.log (m : ℝ) := by
              rw [add_div, div_self (Real.log_pos hm1).ne', add_comm]
    have hprod := ((h1.mul h2).mul h3).comp hcnt_atTop
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hcnt_atTop.eventually (eventually_ge_atTop 2)] with n hn
    have hcnt_pos : (0 : ℝ) < cnt n := by exact_mod_cast (by omega : 0 < cnt n)
    have hcnt1_pos : (0 : ℝ) < (cnt n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < cnt n + 1)
    have hlog_pos : 0 < Real.log (cnt n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < cnt n))
    have hlog1_pos : 0 < Real.log ((cnt n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < cnt n + 1))
    dsimp only [Function.comp_apply]
    field_simp [hcnt_pos.ne', hcnt1_pos.ne', hlog_pos.ne', hlog1_pos.ne']
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((cnt n : ℝ) * Real.log (cnt n : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hcnt_atTop.eventually (eventually_ge_atTop 2)]
        with n hn2 hcnt2
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hcnt_props n hn2).2.1)
        (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cnt n))))
    · filter_upwards [eventually_ge_atTop 2, hcnt_atTop.eventually (eventually_ge_atTop 2)]
        with n hn2 hcnt2
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hcnt_props n hn2).2.2.le)
        (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cnt n))))
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (cnt n : ℝ)) atTop (𝓝 1) := by
    have hlog_cnt_atTop : Tendsto (fun n : ℕ ↦ Real.log (cnt n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcnt_atTop)
    have hlog_r : Tendsto (fun n : ℕ ↦
        Real.log ((n : ℝ) / ((cnt n : ℝ) * Real.log (cnt n : ℝ)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    have hterm1 : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (cnt n : ℝ)) / Real.log (cnt n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog_cnt_atTop
    have hsum := (tendsto_const_nhds (x := (1 : ℝ)).add hterm1).add
      (hlog_r.div_atTop hlog_cnt_atTop)
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hcnt_atTop.eventually (eventually_ge_atTop 3)]
      with n hn2 hcnt3
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcnt_pos : (0 : ℝ) < cnt n := by exact_mod_cast (by omega : 0 < cnt n)
    have hlogcnt_pos : 0 < Real.log (cnt n : ℝ) :=
      zero_lt_one.trans (one_lt_log_of_three_le hcnt3)
    rw [Real.log_div hn_pos.ne' (mul_ne_zero hcnt_pos.ne' hlogcnt_pos.ne'),
      Real.log_mul hcnt_pos.ne' hlogcnt_pos.ne']
    field_simp [hlogcnt_pos.ne']; ring
  have hfinal := (hr.inv₀ one_ne_zero).mul hlog_ratio
  rw [inv_one, one_mul] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hcnt_atTop.eventually (eventually_ge_atTop 3)]
    with n hn3 hcnt3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcnt_pos : (0 : ℝ) < cnt n := by exact_mod_cast (by omega : 0 < cnt n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hn3)
  have hlogcnt_pos : 0 < Real.log (cnt n : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hcnt3)
  change ((n : ℝ) / ((cnt n : ℝ) * Real.log (cnt n : ℝ)))⁻¹ *
    (Real.log (n : ℝ) / Real.log (cnt n : ℝ)) = (cnt n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))
  field_simp [hn_pos.ne', hcnt_pos.ne', hlogn_pos.ne', hlogcnt_pos.ne']

end Papers.arxiv_2405_05793
