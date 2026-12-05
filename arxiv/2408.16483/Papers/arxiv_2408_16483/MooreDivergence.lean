module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Lassuyt, Emma Vancayseele, Wouter
   Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele, "A Novel Interpolation-Based
   Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary",
   arXiv:2408.16483, https://arxiv.org/abs/2408.16483, DOI:
   https://doi.org/10.1007/s00033-025-02499-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16483.MooreExpBaseCases

/-!
# Unconditional Divergence of Moore's Series for Exponentially Decreasing Length

This module completes the formalization of Section 3.3.2 (`\label{sec:moore_coefs_convergence}`,
`main.tex:236-269`) and the abstract's counterexample claim under standard Lean axioms:

1. **Geometric tail bounds & uniform-in-$N$ kernel quadratic envelopes** for $n \ge 35$
   ($N = 2 n - 1 \ge 69$).
2. **Strong induction for $n \ge 35$** (`mooreS_mooreRho_inductive`), seeded by the certified base
   cases `mooreS_mooreRho_base_cases` ($0 \le \ell \le 34$), showing that $S_n$ is monotonically
   increasing for $n \ge 3$ with $S_n \ge 3.4$ for all $n \ge 1$ and $\rho_n \in
   [\frac{1}{10} \frac{S_{n-1}}{2n-1}, \frac{19}{20} \frac{S_{n-1}}{2n-1}]$ for all $n \ge 35$.
3. **Asymptotic divergence theorems**:
   - `mooreExpTildeCoeff_pos` and `mooreExpTildeCoeff_mul_pi_exp_ge`:
     $\tilde{c}_\ell (\pi e)^{2\ell} \ge 3.4$ for every $\ell \ge 1$.
   - `not_tendsto_mooreExpTildeCoeff_mul_pow` (`main.tex:261`): $\tilde{c}_\ell (\pi e)^{2\ell}
     x^{2\ell} \not\to 0$ for every $|x| \ge 1$.
   - `tendsto_abs_mooreExpAlpha_atTop`, `not_tendsto_mooreExpAlpha_zero`, and
     `not_summable_mooreExpAlpha` (`main.tex:266`): $|\alpha_\ell(\xi)| \to \infty$ and
     $\sum_{\ell = 0}^\infty \alpha_\ell(\xi)$ diverges for every $k > 0$ and $\xi \ne 0$.
   - `moore_analytic_not_sufficient_for_convergence` (Abstract & Section 3.3.2): analyticity of
     $L(t)$ with $L(t) > 0$ and $|\dot{L}(t)| < 1$ on $[0, \infty)$ is insufficient for convergence
     of Moore's perturbation series.
-/

public section

namespace Papers.arxiv_2408_16483

open Real Set Filter Topology
open scoped BigOperators

/-! ### 1. Geometric Tail Bounds and Uniform-in-$N$ Kernel Quadratic Envelopes -/

private lemma tail_term_ratio_six {i : ℕ} (hi : 6 ≤ i) :
    ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ (2 * (i + 1)) / (((2 * (i + 1) + 1).factorial : ℕ) : ℝ) ≤
      (1 : ℝ) / 10 * ((i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) := by
  have hpi2 : Real.pi ^ 2 ≤ 10 := le_trans pi_sq_bounds.2 (by norm_num)
  have hfac : (2 * (i + 1) + 1).factorial = (2 * i + 3) * (2 * i + 2) * (2 * i + 1).factorial := by
    have h1 : 2 * (i + 1) + 1 = (2 * i + 2) + 1 := by omega
    have h2 : 2 * i + 2 = (2 * i + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
    ring
  have hpow : Real.pi ^ (2 * (i + 1)) = Real.pi ^ (2 * i) * Real.pi ^ 2 := by
    rw [← pow_add]; congr 1
  have hden_pos : (0 : ℝ) < (((2 * i + 1).factorial : ℕ) : ℝ) := by positivity
  have hiR : (6 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hstep :
      ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 ≤
        (1 : ℝ) / 10 * ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2) * (i : ℝ) ^ 2) := by
    push_cast
    nlinarith [sq_nonneg ((i : ℝ) - 6)]
  rw [hpow, hfac]
  push_cast
  have hpos23 : (0 : ℝ) < (2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2) := by nlinarith
  have hdiv :
      ((i : ℝ) + 1) ^ 2 * (Real.pi ^ (2 * i) * Real.pi ^ 2) /
          ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2) * (((2 * i + 1).factorial : ℕ) : ℝ)) =
        (((i : ℝ) + 1) ^ 2 * Real.pi ^ 2 / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2))) *
          (Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) := by
    field_simp [ne_of_gt hpos23, ne_of_gt hden_pos]
  rw [hdiv]
  have hrat :
      ((i : ℝ) + 1) ^ 2 * Real.pi ^ 2 / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2)) ≤
        (1 : ℝ) / 10 * (i : ℝ) ^ 2 := by
    rw [div_le_iff₀ hpos23]
    push_cast at hstep
    linarith
  have hnn : 0 ≤ Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ) := by positivity
  calc
    (((i : ℝ) + 1) ^ 2 * Real.pi ^ 2 / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2))) *
        (Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ))
      ≤ ((1 : ℝ) / 10 * (i : ℝ) ^ 2) *
          (Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hrat hnn
    _ = (1 : ℝ) / 10 * ((i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) := by
        ring

private lemma tail_term_ratio_seven {i : ℕ} (hi : 7 ≤ i) :
    ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ (2 * (i + 1)) / (((2 * (i + 1) + 1).factorial : ℕ) : ℝ) ≤
      (1 : ℝ) / 20 * ((i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) := by
  have hpi2 : Real.pi ^ 2 ≤ 10 := le_trans pi_sq_bounds.2 (by norm_num)
  have hfac : (2 * (i + 1) + 1).factorial = (2 * i + 3) * (2 * i + 2) * (2 * i + 1).factorial := by
    have h1 : 2 * (i + 1) + 1 = (2 * i + 2) + 1 := by omega
    have h2 : 2 * i + 2 = (2 * i + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
    ring
  have hpow : Real.pi ^ (2 * (i + 1)) = Real.pi ^ (2 * i) * Real.pi ^ 2 := by
    rw [← pow_add]; congr 1
  have hden_pos : (0 : ℝ) < (((2 * i + 1).factorial : ℕ) : ℝ) := by positivity
  have hiR : (7 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hstep :
      ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 ≤
        (1 : ℝ) / 20 * ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2) * (i : ℝ) ^ 2) := by
    push_cast
    nlinarith [sq_nonneg ((i : ℝ) - 7)]
  rw [hpow, hfac]
  push_cast
  have hpos23 : (0 : ℝ) < (2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2) := by nlinarith
  have hdiv :
      ((i : ℝ) + 1) ^ 2 * (Real.pi ^ (2 * i) * Real.pi ^ 2) /
          ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2) * (((2 * i + 1).factorial : ℕ) : ℝ)) =
        (((i : ℝ) + 1) ^ 2 * Real.pi ^ 2 / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2))) *
          (Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) := by
    field_simp [ne_of_gt hpos23, ne_of_gt hden_pos]
  rw [hdiv]
  have hrat :
      ((i : ℝ) + 1) ^ 2 * Real.pi ^ 2 / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2)) ≤
        (1 : ℝ) / 20 * (i : ℝ) ^ 2 := by
    rw [div_le_iff₀ hpos23]
    push_cast at hstep
    linarith
  have hnn : 0 ≤ Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ) := by positivity
  calc
    (((i : ℝ) + 1) ^ 2 * Real.pi ^ 2 / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 2))) *
        (Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ))
      ≤ ((1 : ℝ) / 20 * (i : ℝ) ^ 2) *
          (Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hrat hnn
    _ = (1 : ℝ) / 20 * ((i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) := by
        ring

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hgeom : (∑ k ∈ Finset.range m, r ^ k) * (1 - r) = 1 - r ^ m := by
    have h := geom_sum_mul r m
    linarith
  rw [le_div_iff₀ h1r, hgeom]
  have : 0 ≤ r ^ m := pow_nonneg hr0 m
  linarith

private lemma tail_sum_six_bound (n : ℕ) :
    16 * ∑ i ∈ Finset.Icc 6 n,
        (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ) ≤
      (96 : ℝ) / 1000 := by
  let u : ℕ → ℝ := fun i ↦ (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)
  have hbound : ∀ k : ℕ, u (6 + k) ≤ ((1 : ℝ) / 10) ^ k * u 6 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := tail_term_ratio_six (by omega : 6 ≤ 6 + k)
      change u (6 + k + 1) ≤ (1 : ℝ) / 10 * u (6 + k) at hstep
      have hmul : (1 : ℝ) / 10 * u (6 + k) ≤ (1 : ℝ) / 10 * (((1 : ℝ) / 10) ^ k * u 6) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      have hpow : (1 : ℝ) / 10 * (((1 : ℝ) / 10) ^ k * u 6) = ((1 : ℝ) / 10) ^ (k + 1) * u 6 := by
        rw [pow_succ]; ring
      exact le_trans hstep (by rw [← hpow]; exact hmul)
  have hsum_le : ∑ i ∈ Finset.Icc 6 n, u i ≤ (10 : ℝ) / 9 * u 6 := by
    have hIco : Finset.Icc 6 n = Finset.Ico 6 (n + 1) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    calc
      ∑ k ∈ Finset.range (n + 1 - 6), u (6 + k)
        ≤ ∑ k ∈ Finset.range (n + 1 - 6), ((1 : ℝ) / 10) ^ k * u 6 :=
          Finset.sum_le_sum fun k _ ↦ hbound k
      _ = (∑ k ∈ Finset.range (n + 1 - 6), ((1 : ℝ) / 10) ^ k) * u 6 := by
          rw [Finset.sum_mul]
      _ ≤ (1 / (1 - (1 : ℝ) / 10)) * u 6 :=
          mul_le_mul_of_nonneg_right (geom_sum_le_inv (by norm_num) (by norm_num) _)
            (by dsimp only [u]; positivity)
      _ = (10 : ℝ) / 9 * u 6 := by norm_num
  have hu6 : u 6 ≤ 36 * ((986961 : ℝ) / 100000) ^ 6 / ((13 : ℕ).factorial : ℝ) := by
    dsimp only [u]
    have hpi : Real.pi ^ (2 * 6) ≤ ((986961 : ℝ) / 100000) ^ 6 := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) pi_sq_bounds.2 6
    have hfac_pos : (0 : ℝ) < ((13 : ℕ).factorial : ℝ) := by positivity
    rw [show 2 * 6 + 1 = 13 by norm_num]
    gcongr
    norm_num
  have hnum : 16 * ((10 : ℝ) / 9 * (36 * ((986961 : ℝ) / 100000) ^ 6 / ((13 : ℕ).factorial : ℝ)))
      ≤ (96 : ℝ) / 1000 := by
    have hf13 : ((13 : ℕ).factorial : ℝ) = 6227020800 := by
      norm_cast
    rw [hf13]
    norm_num
  change 16 * ∑ i ∈ Finset.Icc 6 n, u i ≤ (96 : ℝ) / 1000
  have h1 : 16 * ∑ i ∈ Finset.Icc 6 n, u i ≤ 16 * ((10 : ℝ) / 9 * u 6) :=
    mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  have h2 : 16 * ((10 : ℝ) / 9 * u 6) ≤
      16 * ((10 : ℝ) / 9 * (36 * ((986961 : ℝ) / 100000) ^ 6 / ((13 : ℕ).factorial : ℝ))) := by
    linarith
  exact le_trans h1 (le_trans h2 hnum)

private lemma tail_sum_seven_bound (n : ℕ) :
    16 * ∑ i ∈ Finset.Icc 7 n,
        (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ) ≤
      (6 : ℝ) / 1000 := by
  let u : ℕ → ℝ := fun i ↦ (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)
  have hbound : ∀ k : ℕ, u (7 + k) ≤ ((1 : ℝ) / 20) ^ k * u 7 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := tail_term_ratio_seven (by omega : 7 ≤ 7 + k)
      change u (7 + k + 1) ≤ (1 : ℝ) / 20 * u (7 + k) at hstep
      have hmul : (1 : ℝ) / 20 * u (7 + k) ≤ (1 : ℝ) / 20 * (((1 : ℝ) / 20) ^ k * u 7) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      have hpow : (1 : ℝ) / 20 * (((1 : ℝ) / 20) ^ k * u 7) = ((1 : ℝ) / 20) ^ (k + 1) * u 7 := by
        rw [pow_succ]; ring
      exact le_trans hstep (by rw [← hpow]; exact hmul)
  have hsum_le : ∑ i ∈ Finset.Icc 7 n, u i ≤ (20 : ℝ) / 19 * u 7 := by
    have hIco : Finset.Icc 7 n = Finset.Ico 7 (n + 1) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    calc
      ∑ k ∈ Finset.range (n + 1 - 7), u (7 + k)
        ≤ ∑ k ∈ Finset.range (n + 1 - 7), ((1 : ℝ) / 20) ^ k * u 7 :=
          Finset.sum_le_sum fun k _ ↦ hbound k
      _ = (∑ k ∈ Finset.range (n + 1 - 7), ((1 : ℝ) / 20) ^ k) * u 7 := by
          rw [Finset.sum_mul]
      _ ≤ (1 / (1 - (1 : ℝ) / 20)) * u 7 :=
          mul_le_mul_of_nonneg_right (geom_sum_le_inv (by norm_num) (by norm_num) _)
            (by dsimp only [u]; positivity)
      _ = (20 : ℝ) / 19 * u 7 := by norm_num
  have hu7 : u 7 ≤ 49 * ((986961 : ℝ) / 100000) ^ 7 / ((15 : ℕ).factorial : ℝ) := by
    dsimp only [u]
    have hpi : Real.pi ^ (2 * 7) ≤ ((986961 : ℝ) / 100000) ^ 7 := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) pi_sq_bounds.2 7
    have hfac_pos : (0 : ℝ) < ((15 : ℕ).factorial : ℝ) := by positivity
    rw [show 2 * 7 + 1 = 15 by norm_num]
    gcongr
    norm_num
  have hnum : 16 * ((20 : ℝ) / 19 * (49 * ((986961 : ℝ) / 100000) ^ 7 / ((15 : ℕ).factorial : ℝ)))
      ≤ (6 : ℝ) / 1000 := by
    have hf15 : ((15 : ℕ).factorial : ℝ) = 1307674368000 := by
      norm_cast
    rw [hf15]
    norm_num
  change 16 * ∑ i ∈ Finset.Icc 7 n, u i ≤ (6 : ℝ) / 1000
  have h1 : 16 * ∑ i ∈ Finset.Icc 7 n, u i ≤ 16 * ((20 : ℝ) / 19 * u 7) :=
    mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  have h2 : 16 * ((20 : ℝ) / 19 * u 7) ≤
      16 * ((20 : ℝ) / 19 * (49 * ((986961 : ℝ) / 100000) ^ 7 / ((15 : ℕ).factorial : ℝ))) := by
    linarith
  exact le_trans h1 (le_trans h2 hnum)

private lemma cubic_taylor_mono {x y : ℝ} (hxy : x ≤ y) :
    x - x ^ 2 / 2 + x ^ 3 / 6 ≤ y - y ^ 2 / 2 + y ^ 3 / 6 := by
  have hdiff :
      (y - y ^ 2 / 2 + y ^ 3 / 6) - (x - x ^ 2 / 2 + x ^ 3 / 6) =
        (y - x) * (((y + x - 2) ^ 2 + (y - 1) ^ 2 + (x - 1) ^ 2 + 6) / 12) := by
    ring
  have hpos : 0 ≤ ((y + x - 2) ^ 2 + (y - 1) ^ 2 + (x - 1) ^ 2 + 6) / 12 := by positivity
  have hmul : 0 ≤ (y - x) * (((y + x - 2) ^ 2 + (y - 1) ^ 2 + (x - 1) ^ 2 + 6) / 12) :=
    mul_nonneg (by linarith) hpos
  linarith

private lemma kernel_quad_envelope {n i : ℕ} (hn : 35 ≤ n) (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    let N : ℝ := 2 * (n : ℝ) - 1
    let t : ℝ := 1 / N
    let a : ℝ := 2 * (i : ℝ) ^ 2
    let b : ℝ := 8 * (i : ℝ) ^ 3 / 3
    let c : ℝ := 5 * (i : ℝ) ^ 4
    let M : ℝ := a + b / 69 + c / 69 ^ 2
    a + (b - a ^ 2 / 2) * t - (a * b + b ^ 2 / (2 * 69)) * t ^ 2 ≤ N * (1 - mooreKernel n i) ∧
      N * (1 - mooreKernel n i) ≤ a + (b - a ^ 2 / 2) * t + (c - a * b + M ^ 3 / 6) * t ^ 2 := by
  intro N t a b c M
  have hN_ge : (69 : ℝ) ≤ N := by
    have : (35 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have ht_pos : 0 < t := one_div_pos.mpr hN_pos
  have ht_le : t ≤ 1 / 69 := by
    dsimp only [t]
    exact one_div_le_one_div_of_le (by norm_num) hN_ge
  have hi_le : (i : ℝ) ≤ 5 := by exact_mod_cast hi5
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hsharp := one_sub_mooreKernel_sharp hn hi1 hi5
  set xLo : ℝ := 2 * (i : ℝ) ^ 2 / N + 8 * (i : ℝ) ^ 3 / (3 * N ^ 2)
  set xHi : ℝ := xLo + 4 * (i : ℝ) ^ 4 / (N ^ 2 * (N - 2 * (i : ℝ)))
  have hxLo_eq : xLo = a * t + b * t ^ 2 := by
    simp only [xLo, a, b, t]
    field_simp [ne_of_gt hN_pos]
  set xPoly : ℝ := a * t + b * t ^ 2 + c * t ^ 3
  have hxHi_le : xHi ≤ xPoly := by
    have hN2i_ge : (59 : ℝ) / 69 * N ≤ N - 2 * (i : ℝ) := by nlinarith
    have hN2i_pos : 0 < N - 2 * (i : ℝ) := by linarith
    have hrem : 4 * (i : ℝ) ^ 4 / (N ^ 2 * (N - 2 * (i : ℝ))) ≤ c * t ^ 3 := by
      simp only [c, t]
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : 4 * N ≤ 5 * (N - 2 * (i : ℝ)) := by nlinarith
      have hi4 : 0 ≤ (i : ℝ) ^ 4 := by positivity
      have hN2 : 0 ≤ N ^ 2 := by positivity
      calc
        4 * (i : ℝ) ^ 4 * N ^ 3 = (4 * N) * ((i : ℝ) ^ 4 * N ^ 2) := by ring
        _ ≤ (5 * (N - 2 * (i : ℝ))) * ((i : ℝ) ^ 4 * N ^ 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 5 * (i : ℝ) ^ 4 * (N ^ 2 * (N - 2 * (i : ℝ))) := by ring
    dsimp only [xHi, xPoly]
    rw [hxLo_eq]
    linarith
  have hxPoly_le : xPoly ≤ M * t := by
    have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have h1 : b * t ^ 2 ≤ b / 69 * t := by
      have : t ^ 2 ≤ (1 / 69) * t := by nlinarith
      nlinarith
    have h2 : c * t ^ 3 ≤ c / 69 ^ 2 * t := by
      have : t ^ 2 ≤ 1 / 69 ^ 2 := by nlinarith
      have : t ^ 3 ≤ (1 / 69 ^ 2) * t := by nlinarith
      nlinarith
    dsimp only [xPoly, M]
    linarith
  have hxPoly_nn : 0 ≤ xPoly := by
    dsimp only [xPoly, a, b, c]; positivity
  have hNt : N * t = 1 := by
    dsimp only [t]
    exact mul_one_div_cancel (ne_of_gt hN_pos)
  constructor
  · have h1 : t * (a + (b - a ^ 2 / 2) * t - (a * b + b ^ 2 / (2 * 69)) * t ^ 2) ≤
        xLo - xLo ^ 2 / 2 := by
      rw [hxLo_eq]
      have hb2_nn : 0 ≤ b ^ 2 := sq_nonneg b
      have hsub :
          (a * t + b * t ^ 2 - (a * t + b * t ^ 2) ^ 2 / 2) -
              t * (a + (b - a ^ 2 / 2) * t - (a * b + b ^ 2 / (2 * 69)) * t ^ 2) =
            (b ^ 2 / 2) * t ^ 3 * (1 / 69 - t) := by
        ring
      have hnn : 0 ≤ (b ^ 2 / 2) * t ^ 3 * (1 / 69 - t) := by
        have : 0 ≤ 1 / 69 - t := by linarith
        positivity
      linarith
    have h2 := le_trans h1 hsharp.1
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hN_pos)
    calc
      a + (b - a ^ 2 / 2) * t - (a * b + b ^ 2 / (2 * 69)) * t ^ 2
        = (N * t) * (a + (b - a ^ 2 / 2) * t - (a * b + b ^ 2 / (2 * 69)) * t ^ 2) := by
          rw [hNt, one_mul]
      _ = N * (t * (a + (b - a ^ 2 / 2) * t - (a * b + b ^ 2 / (2 * 69)) * t ^ 2)) := by ring
      _ ≤ N * (1 - mooreKernel n i) := h3
  · have hmono := cubic_taylor_mono hxHi_le
    have hcube : xPoly ^ 3 / 6 ≤ (M ^ 3 / 6) * t ^ 3 := by
      have hpow : xPoly ^ 3 ≤ (M * t) ^ 3 := pow_le_pow_left₀ hxPoly_nn hxPoly_le 3
      rw [mul_pow] at hpow
      linarith
    have hsq : a ^ 2 * t ^ 2 + 2 * a * b * t ^ 3 ≤ xPoly ^ 2 := by
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
      have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
      have hdiff : xPoly ^ 2 - (a ^ 2 * t ^ 2 + 2 * a * b * t ^ 3) =
          (b ^ 2 + 2 * a * c) * t ^ 4 + 2 * b * c * t ^ 5 + c ^ 2 * t ^ 6 := by
        dsimp only [xPoly]; ring
      have hnn : 0 ≤ (b ^ 2 + 2 * a * c) * t ^ 4 + 2 * b * c * t ^ 5 + c ^ 2 * t ^ 6 := by
        positivity
      linarith
    have h1 : xPoly - xPoly ^ 2 / 2 + xPoly ^ 3 / 6 ≤
        t * (a + (b - a ^ 2 / 2) * t + (c - a * b + M ^ 3 / 6) * t ^ 2) := by
      have hlin : xPoly - (a ^ 2 * t ^ 2 + 2 * a * b * t ^ 3) / 2 + (M ^ 3 / 6) * t ^ 3 =
          t * (a + (b - a ^ 2 / 2) * t + (c - a * b + M ^ 3 / 6) * t ^ 2) := by
        dsimp only [xPoly]; ring
      linarith
    have h2 := le_trans hsharp.2 (le_trans hmono h1)
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hN_pos)
    calc
      N * (1 - mooreKernel n i)
        ≤ N * (t * (a + (b - a ^ 2 / 2) * t + (c - a * b + M ^ 3 / 6) * t ^ 2)) := h3
      _ = (N * t) * (a + (b - a ^ 2 / 2) * t + (c - a * b + M ^ 3 / 6) * t ^ 2) := by ring
      _ = a + (b - a ^ 2 / 2) * t + (c - a * b + M ^ 3 / 6) * t ^ 2 := by rw [hNt, one_mul]

private lemma pi_coeff_bounds_1_to_5 :
    ((1644933 : ℝ) / 10 ^ 6 ≤ Real.pi ^ (2 * 1) / ((2 * 1 + 1).factorial : ℝ) ∧
      Real.pi ^ (2 * 1) / ((2 * 1 + 1).factorial : ℝ) ≤ (1644935 : ℝ) / 10 ^ 6) ∧
    ((811741 : ℝ) / 10 ^ 6 ≤ Real.pi ^ (2 * 2) / ((2 * 2 + 1).factorial : ℝ) ∧
      Real.pi ^ (2 * 2) / ((2 * 2 + 1).factorial : ℝ) ≤ (811744 : ℝ) / 10 ^ 6) ∧
    ((190751 : ℝ) / 10 ^ 6 ≤ Real.pi ^ (2 * 3) / ((2 * 3 + 1).factorial : ℝ) ∧
      Real.pi ^ (2 * 3) / ((2 * 3 + 1).factorial : ℝ) ≤ (190753 : ℝ) / 10 ^ 6) ∧
    ((26147 : ℝ) / 10 ^ 6 ≤ Real.pi ^ (2 * 4) / ((2 * 4 + 1).factorial : ℝ) ∧
      Real.pi ^ (2 * 4) / ((2 * 4 + 1).factorial : ℝ) ≤ (26148 : ℝ) / 10 ^ 6) ∧
    ((2346 : ℝ) / 10 ^ 6 ≤ Real.pi ^ (2 * 5) / ((2 * 5 + 1).factorial : ℝ) ∧
      Real.pi ^ (2 * 5) / ((2 * 5 + 1).factorial : ℝ) ≤ (2347 : ℝ) / 10 ^ 6) := by
  have hpi := pi_sq_bounds
  have hp1 : (986960 : ℝ) / 100000 ≤ Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ (986961 : ℝ) / 100000 := hpi
  have hp2 : ((986960 : ℝ) / 100000) ^ 2 ≤ Real.pi ^ 4 ∧
      Real.pi ^ 4 ≤ ((986961 : ℝ) / 100000) ^ 2 := by
    have h4 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    rw [h4]
    exact ⟨pow_le_pow_left₀ (by norm_num) hp1.1 2, pow_le_pow_left₀ (by positivity) hp1.2 2⟩
  have hp3 : ((986960 : ℝ) / 100000) ^ 3 ≤ Real.pi ^ 6 ∧
      Real.pi ^ 6 ≤ ((986961 : ℝ) / 100000) ^ 3 := by
    have h6 : Real.pi ^ 6 = (Real.pi ^ 2) ^ 3 := by ring
    rw [h6]
    exact ⟨pow_le_pow_left₀ (by norm_num) hp1.1 3, pow_le_pow_left₀ (by positivity) hp1.2 3⟩
  have hp4 : ((986960 : ℝ) / 100000) ^ 4 ≤ Real.pi ^ 8 ∧
      Real.pi ^ 8 ≤ ((986961 : ℝ) / 100000) ^ 4 := by
    have h8 : Real.pi ^ 8 = (Real.pi ^ 2) ^ 4 := by ring
    rw [h8]
    exact ⟨pow_le_pow_left₀ (by norm_num) hp1.1 4, pow_le_pow_left₀ (by positivity) hp1.2 4⟩
  have hp5 : ((986960 : ℝ) / 100000) ^ 5 ≤ Real.pi ^ 10 ∧
      Real.pi ^ 10 ≤ ((986961 : ℝ) / 100000) ^ 5 := by
    have h10 : Real.pi ^ 10 = (Real.pi ^ 2) ^ 5 := by ring
    rw [h10]
    exact ⟨pow_le_pow_left₀ (by norm_num) hp1.1 5, pow_le_pow_left₀ (by positivity) hp1.2 5⟩
  have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_cast
  have hf5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_cast
  have hf7 : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_cast
  have hf9 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_cast
  have hf11 : ((11 : ℕ).factorial : ℝ) = 39916800 := by norm_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Nat.reduceMul, Nat.reduceAdd, hf3, hf5, hf7, hf9, hf11] <;>
    linarith

/-! ### 2. Inductive Step on $\rho_n$ and $S_n$ for $n \ge 35$ -/

private lemma kernel_quad_round {n i : ℕ} (hn : 35 ≤ n) (hi1 : 1 ≤ i) (hi5 : i ≤ 5)
    {a0 a1 L2 U2 : ℝ}
    (ha0 : a0 = 2 * (i : ℝ) ^ 2)
    (ha1 : a1 = 8 * (i : ℝ) ^ 3 / 3 - (2 * (i : ℝ) ^ 2) ^ 2 / 2)
    (hL : 2 * (i : ℝ) ^ 2 * (8 * (i : ℝ) ^ 3 / 3) + (8 * (i : ℝ) ^ 3 / 3) ^ 2 / (2 * 69) ≤ L2)
    (hU : 5 * (i : ℝ) ^ 4 - 2 * (i : ℝ) ^ 2 * (8 * (i : ℝ) ^ 3 / 3) +
      (2 * (i : ℝ) ^ 2 + 8 * (i : ℝ) ^ 3 / 3 / 69 + 5 * (i : ℝ) ^ 4 / 69 ^ 2) ^ 3 / 6 ≤ U2) :
    a0 + a1 * (1 / (2 * (n : ℝ) - 1)) - L2 * (1 / (2 * (n : ℝ) - 1)) ^ 2 ≤
      (2 * (n : ℝ) - 1) * (1 - mooreKernel n i) ∧
    (2 * (n : ℝ) - 1) * (1 - mooreKernel n i) ≤
      a0 + a1 * (1 / (2 * (n : ℝ) - 1)) + U2 * (1 / (2 * (n : ℝ) - 1)) ^ 2 := by
  have h := kernel_quad_envelope hn hi1 hi5
  have ht2 : 0 ≤ (1 / (2 * (n : ℝ) - 1)) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hL ht2
  have h2 := mul_le_mul_of_nonneg_right hU ht2
  rw [ha0, ha1]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma kernel_quad_1 {n : ℕ} (hn : 35 ≤ n) :
    2 + 2 / 3 * (1 / (2 * (n : ℝ) - 1)) - 6 * (1 / (2 * (n : ℝ) - 1)) ^ 2 ≤
      (2 * (n : ℝ) - 1) * (1 - mooreKernel n 1) ∧
    (2 * (n : ℝ) - 1) * (1 - mooreKernel n 1) ≤
      2 + 2 / 3 * (1 / (2 * (n : ℝ) - 1)) + 2 * (1 / (2 * (n : ℝ) - 1)) ^ 2 :=
  kernel_quad_round hn (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 5)
    (a0 := 2) (a1 := 2 / 3) (L2 := 6) (U2 := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma kernel_quad_2 {n : ℕ} (hn : 35 ≤ n) :
    8 - 32 / 3 * (1 / (2 * (n : ℝ) - 1)) - 174 * (1 / (2 * (n : ℝ) - 1)) ^ 2 ≤
      (2 * (n : ℝ) - 1) * (1 - mooreKernel n 2) ∧
    (2 * (n : ℝ) - 1) * (1 - mooreKernel n 2) ≤
      8 - 32 / 3 * (1 / (2 * (n : ℝ) - 1)) + 6 * (1 / (2 * (n : ℝ) - 1)) ^ 2 := by
  have h := kernel_quad_round hn (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 5)
    (a0 := 8) (a1 := -(32 / 3)) (L2 := 174) (U2 := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma kernel_quad_3 {n : ℕ} (hn : 35 ≤ n) :
    18 - 90 * (1 / (2 * (n : ℝ) - 1)) - 1334 * (1 / (2 * (n : ℝ) - 1)) ^ 2 ≤
      (2 * (n : ℝ) - 1) * (1 - mooreKernel n 3) ∧
    (2 * (n : ℝ) - 1) * (1 - mooreKernel n 3) ≤
      18 - 90 * (1 / (2 * (n : ℝ) - 1)) + 276 * (1 / (2 * (n : ℝ) - 1)) ^ 2 := by
  have h := kernel_quad_round hn (by norm_num : 1 ≤ 3) (by norm_num : 3 ≤ 5)
    (a0 := 18) (a1 := -90) (L2 := 1334) (U2 := 276)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma kernel_quad_4 {n : ℕ} (hn : 35 ≤ n) :
    32 - 1024 / 3 * (1 / (2 * (n : ℝ) - 1)) - 5673 * (1 / (2 * (n : ℝ) - 1)) ^ 2 ≤
      (2 * (n : ℝ) - 1) * (1 - mooreKernel n 4) ∧
    (2 * (n : ℝ) - 1) * (1 - mooreKernel n 4) ≤
      32 - 1024 / 3 * (1 / (2 * (n : ℝ) - 1)) + 2808 * (1 / (2 * (n : ℝ) - 1)) ^ 2 := by
  have h := kernel_quad_round hn (by norm_num : 1 ≤ 4) (by norm_num : 4 ≤ 5)
    (a0 := 32) (a1 := -(1024 / 3)) (L2 := 5673) (U2 := 2808)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma kernel_quad_5 {n : ℕ} (hn : 35 ≤ n) :
    50 - 2750 / 3 * (1 / (2 * (n : ℝ) - 1)) - 17472 * (1 / (2 * (n : ℝ) - 1)) ^ 2 ≤
      (2 * (n : ℝ) - 1) * (1 - mooreKernel n 5) ∧
    (2 * (n : ℝ) - 1) * (1 - mooreKernel n 5) ≤
      50 - 2750 / 3 * (1 / (2 * (n : ℝ) - 1)) + 14932 * (1 / (2 * (n : ℝ) - 1)) ^ 2 := by
  have h := kernel_quad_round hn (by norm_num : 1 ≤ 5) (by norm_num : 5 ≤ 5)
    (a0 := 50) (a1 := -(2750 / 3)) (L2 := 17472) (U2 := 14932)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma mooreRho_step_bounds {n : ℕ} (hn : 35 ≤ n)
    (hSpos : ∀ ℓ < n, 0 < mooreS ℓ)
    (hS2 : ∀ ℓ < n, mooreS ℓ ≤ 2 * mooreS (n - 1))
    (hSr : ∀ i, 1 ≤ i → i ≤ 5 →
      ((100 : ℝ) / 103) ^ (i - 1) * mooreS (n - 1) ≤ mooreS (n - i) ∧
        mooreS (n - i) ≤ mooreS (n - 1)) :
    (1 : ℝ) / 10 * mooreS (n - 1) / (2 * (n : ℝ) - 1) ≤ mooreRho n ∧
      mooreRho n ≤ (19 : ℝ) / 20 * mooreS (n - 1) / (2 * (n : ℝ) - 1) := by
  set N : ℝ := 2 * (n : ℝ) - 1
  set t : ℝ := 1 / N
  set S : ℝ := mooreS (n - 1)
  have hN_ge : (69 : ℝ) ≤ N := by
    have : (35 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have ht_pos : 0 < t := one_div_pos.mpr hN_pos
  have ht_le : t ≤ 1 / 69 := one_div_le_one_div_of_le (by norm_num) hN_ge
  have ht2_le : t ^ 2 ≤ 1 / 69 ^ 2 := by nlinarith
  have hS_pos : 0 < S := hSpos (n - 1) (by omega)
  let term : ℕ → ℝ := fun i ↦
    (1 - mooreKernel n i) *
      ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (n - i)
  have hrho : mooreRho n = ∑ i ∈ Finset.Icc 1 n, term i :=
    mooreRho_eq_kernel_sum (by omega)
  have hsplit5 :
      ∑ i ∈ Finset.Icc 1 n, term i =
        (term 1 + term 2 + term 3 + term 4 + term 5) + ∑ i ∈ Finset.Icc 6 n, term i := by
    have hdisj : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 n = Finset.Icc 1 5 ∪ Finset.Icc 6 n := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj]
    have h5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    rw [h5]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  have hsplit6 :
      ∑ i ∈ Finset.Icc 6 n, term i = term 6 + ∑ i ∈ Finset.Icc 7 n, term i := by
    have hdisj : Disjoint ({6} : Finset ℕ) (Finset.Icc 7 n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_singleton, Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 6 n = {6} ∪ Finset.Icc 7 n := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hterm6_nonneg : 0 ≤ term 6 := by
    dsimp only [term]
    have hK := (one_sub_mooreKernel_bounds_interior (by norm_num : 1 ≤ 6) (by omega : 6 ≤ n - 1)).1
    have hS6 : 0 ≤ mooreS (n - 6) := le_of_lt (hSpos (n - 6) (by omega))
    have hsign : (-1 : ℝ) ^ (6 : ℕ) = 1 := by norm_num
    rw [hsign, one_mul]
    positivity
  have htail_bound : ∀ k, 6 ≤ k → k ≤ n →
      |∑ i ∈ Finset.Icc k n, term i| ≤
        (16 * ∑ i ∈ Finset.Icc k n,
            (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) * S / N := by
    intro k hk hkn
    calc
      |∑ i ∈ Finset.Icc k n, term i|
        ≤ ∑ i ∈ Finset.Icc k n, |term i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Icc k n,
            (8 * (i : ℝ) ^ 2 / N) * (Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) *
              (2 * S) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
          have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
          have hK := abs_one_sub_mooreKernel_le (by omega : 8 ≤ n) hi1 hin
          have hSi_pos : 0 < mooreS (n - i) := hSpos (n - i) (by omega)
          have hSi_le : mooreS (n - i) ≤ 2 * S := hS2 (n - i) (by omega)
          dsimp only [term]
          rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ (2 * i)),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * i + 1).factorial : ℝ)),
            abs_of_pos hSi_pos]
          have h1 : |1 - mooreKernel n i| *
              (Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) ≤
              (8 * (i : ℝ) ^ 2 / N) * (Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
          exact mul_le_mul h1 hSi_le (le_of_lt hSi_pos) (by positivity)
      _ = (16 * ∑ i ∈ Finset.Icc k n,
            (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) * S / N := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have htail6 : |∑ i ∈ Finset.Icc 6 n, term i| ≤ (96 : ℝ) / 1000 * S / N := by
    have h1 := htail_bound 6 (by norm_num) (by omega)
    have h2 := tail_sum_six_bound n
    have h3 : (16 * ∑ i ∈ Finset.Icc 6 n,
        (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) * S / N ≤
        (96 : ℝ) / 1000 * S / N := by
      gcongr
    exact le_trans h1 h3
  have htail7 : |∑ i ∈ Finset.Icc 7 n, term i| ≤ (6 : ℝ) / 1000 * S / N := by
    have h1 := htail_bound 7 (by norm_num) (by omega)
    have h2 := tail_sum_seven_bound n
    have h3 : (16 * ∑ i ∈ Finset.Icc 7 n,
        (i : ℝ) ^ 2 * Real.pi ^ (2 * i) / (((2 * i + 1).factorial : ℕ) : ℝ)) * S / N ≤
        (6 : ℝ) / 1000 * S / N := by
      gcongr
    exact le_trans h1 h3
  -- Kernel quadratic bounds for i = 1..5
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hK1 := kernel_quad_1 hn
  have hK2 := kernel_quad_2 hn
  have hK3 := kernel_quad_3 hn
  have hK4 := kernel_quad_4 hn
  have hK5 := kernel_quad_5 hn
  have hK1_nn : 0 ≤ 2 + 2 / 3 * t - 6 * t ^ 2 := by linarith only [ht_pos, ht2_le]
  have hK2_nn : 0 ≤ 8 - 32 / 3 * t - 174 * t ^ 2 := by linarith only [ht_le, ht2_le]
  have hK3_nn : 0 ≤ 18 - 90 * t - 1334 * t ^ 2 := by linarith only [ht_le, ht2_le]
  have hK4_nn : 0 ≤ 32 - 1024 / 3 * t - 5673 * t ^ 2 := by linarith only [ht_le, ht2_le]
  have hK5_nn : 0 ≤ 50 - 2750 / 3 * t - 17472 * t ^ 2 := by linarith only [ht_le, ht2_le]
  have hK1_hi_nn : 0 ≤ 2 + 2 / 3 * t + 2 * t ^ 2 := by linarith only [ht_pos, ht2_nn]
  have hK2_hi_nn : 0 ≤ 8 - 32 / 3 * t + 6 * t ^ 2 := by linarith only [ht_le, ht2_nn]
  have hK3_hi_nn : 0 ≤ 18 - 90 * t + 276 * t ^ 2 := by linarith only [ht_le, ht2_nn]
  have hK4_hi_nn : 0 ≤ 32 - 1024 / 3 * t + 2808 * t ^ 2 := by linarith only [ht_le, ht2_nn]
  have hK5_hi_nn : 0 ≤ 50 - 2750 / 3 * t + 14932 * t ^ 2 := by linarith only [ht_le, ht2_nn]
  -- Ratios r_i = mooreS (n - i) / S
  have hr1 : mooreS (n - 1) / S = 1 := div_self (ne_of_gt hS_pos)
  have hr2 : (9708 : ℝ) / 10 ^ 4 ≤ mooreS (n - 2) / S ∧ mooreS (n - 2) / S ≤ 1 := by
    have h := hSr 2 (by norm_num) (by norm_num)
    constructor
    · rw [le_div_iff₀ hS_pos]; norm_num at h; linarith only [h.1, hS_pos]
    · rw [div_le_one hS_pos]; exact h.2
  have hr3 : (9425 : ℝ) / 10 ^ 4 ≤ mooreS (n - 3) / S ∧ mooreS (n - 3) / S ≤ 1 := by
    have h := hSr 3 (by norm_num) (by norm_num)
    constructor
    · rw [le_div_iff₀ hS_pos]; norm_num at h; linarith only [h.1, hS_pos]
    · rw [div_le_one hS_pos]; exact h.2
  have hr4 : (9151 : ℝ) / 10 ^ 4 ≤ mooreS (n - 4) / S ∧ mooreS (n - 4) / S ≤ 1 := by
    have h := hSr 4 (by norm_num) (by norm_num)
    constructor
    · rw [le_div_iff₀ hS_pos]; norm_num at h; linarith only [h.1, hS_pos]
    · rw [div_le_one hS_pos]; exact h.2
  have hr5 : (8884 : ℝ) / 10 ^ 4 ≤ mooreS (n - 5) / S ∧ mooreS (n - 5) / S ≤ 1 := by
    have h := hSr 5 (by norm_num) (by norm_num)
    constructor
    · rw [le_div_iff₀ hS_pos]; norm_num at h; linarith only [h.1, hS_pos]
    · rw [div_le_one hS_pos]; exact h.2
  rcases pi_coeff_bounds_1_to_5 with ⟨hc1, hc2, hc3, hc4, hc5⟩
  -- Scaled terms T_i = N * term i / S
  have hT_eq : ∀ i : ℕ,
      N * term i / S =
        (-1 : ℝ) ^ i *
          ((N * (1 - mooreKernel n i)) *
            ((Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * (mooreS (n - i) / S))) := by
    intro i
    dsimp only [term]
    ring
  have hT1_lo : -((2 + 2 / 3 * t + 2 * t ^ 2) * ((1644935 : ℝ) / 10 ^ 6)) ≤ N * term 1 / S := by
    rw [hT_eq 1, pow_one, hr1, mul_one, neg_one_mul]
    have hprod : N * (1 - mooreKernel n 1) * (Real.pi ^ (2 * 1) / ((2 * 1 + 1).factorial : ℝ)) ≤
        (2 + 2 / 3 * t + 2 * t ^ 2) * ((1644935 : ℝ) / 10 ^ 6) :=
      mul_le_mul hK1.2 hc1.2 (by positivity) hK1_hi_nn
    exact neg_le_neg hprod
  have hT1_hi : N * term 1 / S ≤ -((2 + 2 / 3 * t - 6 * t ^ 2) * ((1644933 : ℝ) / 10 ^ 6)) := by
    rw [hT_eq 1, pow_one, hr1, mul_one, neg_one_mul]
    have hprod : (2 + 2 / 3 * t - 6 * t ^ 2) * ((1644933 : ℝ) / 10 ^ 6) ≤
        N * (1 - mooreKernel n 1) * (Real.pi ^ (2 * 1) / ((2 * 1 + 1).factorial : ℝ)) :=
      mul_le_mul hK1.1 hc1.1 (by norm_num) (le_trans hK1_nn hK1.1)
    exact neg_le_neg hprod
  have hT2_lo : (8 - 32 / 3 * t - 174 * t ^ 2) * ((811741 : ℝ) / 10 ^ 6 * (9708 / 10 ^ 4)) ≤
      N * term 2 / S := by
    rw [hT_eq 2, show (-1 : ℝ) ^ (2 : ℕ) = 1 by norm_num, one_mul]
    have hcr : (811741 : ℝ) / 10 ^ 6 * (9708 / 10 ^ 4) ≤
        (Real.pi ^ (2 * 2) / ((2 * 2 + 1).factorial : ℝ)) * (mooreS (n - 2) / S) :=
      mul_le_mul hc2.1 hr2.1 (by norm_num) (by positivity)
    exact mul_le_mul hK2.1 hcr (by norm_num) (le_trans hK2_nn hK2.1)
  have hT2_hi : N * term 2 / S ≤ (8 - 32 / 3 * t + 6 * t ^ 2) * ((811744 : ℝ) / 10 ^ 6) := by
    rw [hT_eq 2, show (-1 : ℝ) ^ (2 : ℕ) = 1 by norm_num, one_mul]
    have hr2_nn : 0 ≤ mooreS (n - 2) / S :=
      div_nonneg (le_of_lt (hSpos _ (by omega))) (le_of_lt hS_pos)
    have hcr : (Real.pi ^ (2 * 2) / ((2 * 2 + 1).factorial : ℝ)) * (mooreS (n - 2) / S) ≤
        (811744 : ℝ) / 10 ^ 6 := by
      simpa [mul_one] using mul_le_mul hc2.2 hr2.2 hr2_nn (by norm_num)
    exact mul_le_mul hK2.2 hcr (mul_nonneg (by positivity) hr2_nn) hK2_hi_nn
  have hT3_lo : -((18 - 90 * t + 276 * t ^ 2) * ((190753 : ℝ) / 10 ^ 6)) ≤ N * term 3 / S := by
    rw [hT_eq 3, show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num, neg_one_mul]
    have hr3_nn : 0 ≤ mooreS (n - 3) / S :=
      div_nonneg (le_of_lt (hSpos _ (by omega))) (le_of_lt hS_pos)
    have hcr : (Real.pi ^ (2 * 3) / ((2 * 3 + 1).factorial : ℝ)) * (mooreS (n - 3) / S) ≤
        (190753 : ℝ) / 10 ^ 6 := by
      simpa [mul_one] using mul_le_mul hc3.2 hr3.2 hr3_nn (by norm_num)
    exact neg_le_neg (mul_le_mul hK3.2 hcr (mul_nonneg (by positivity) hr3_nn) hK3_hi_nn)
  have hT3_hi : N * term 3 / S ≤
      -((18 - 90 * t - 1334 * t ^ 2) * ((190751 : ℝ) / 10 ^ 6 * (9425 / 10 ^ 4))) := by
    rw [hT_eq 3, show (-1 : ℝ) ^ (3 : ℕ) = -1 by norm_num, neg_one_mul]
    have hcr : (190751 : ℝ) / 10 ^ 6 * (9425 / 10 ^ 4) ≤
        (Real.pi ^ (2 * 3) / ((2 * 3 + 1).factorial : ℝ)) * (mooreS (n - 3) / S) :=
      mul_le_mul hc3.1 hr3.1 (by norm_num) (by positivity)
    exact neg_le_neg (mul_le_mul hK3.1 hcr (by norm_num) (le_trans hK3_nn hK3.1))
  have hT4_lo :
      (32 - 1024 / 3 * t - 5673 * t ^ 2) * ((26147 : ℝ) / 10 ^ 6 * (9151 / 10 ^ 4)) ≤
        N * term 4 / S := by
    rw [hT_eq 4, show (-1 : ℝ) ^ (4 : ℕ) = 1 by norm_num, one_mul]
    have hcr : (26147 : ℝ) / 10 ^ 6 * (9151 / 10 ^ 4) ≤
        (Real.pi ^ (2 * 4) / ((2 * 4 + 1).factorial : ℝ)) * (mooreS (n - 4) / S) :=
      mul_le_mul hc4.1 hr4.1 (by norm_num) (by positivity)
    exact mul_le_mul hK4.1 hcr (by norm_num) (le_trans hK4_nn hK4.1)
  have hT4_hi : N * term 4 / S ≤ (32 - 1024 / 3 * t + 2808 * t ^ 2) * ((26148 : ℝ) / 10 ^ 6) := by
    rw [hT_eq 4, show (-1 : ℝ) ^ (4 : ℕ) = 1 by norm_num, one_mul]
    have hr4_nn : 0 ≤ mooreS (n - 4) / S :=
      div_nonneg (le_of_lt (hSpos _ (by omega))) (le_of_lt hS_pos)
    have hcr : (Real.pi ^ (2 * 4) / ((2 * 4 + 1).factorial : ℝ)) * (mooreS (n - 4) / S) ≤
        (26148 : ℝ) / 10 ^ 6 := by
      simpa [mul_one] using mul_le_mul hc4.2 hr4.2 hr4_nn (by norm_num)
    exact mul_le_mul hK4.2 hcr (mul_nonneg (by positivity) hr4_nn) hK4_hi_nn
  have hT5_lo : -((50 - 2750 / 3 * t + 14932 * t ^ 2) * ((2347 : ℝ) / 10 ^ 6)) ≤
      N * term 5 / S := by
    rw [hT_eq 5, show (-1 : ℝ) ^ (5 : ℕ) = -1 by norm_num, neg_one_mul]
    have hr5_nn : 0 ≤ mooreS (n - 5) / S :=
      div_nonneg (le_of_lt (hSpos _ (by omega))) (le_of_lt hS_pos)
    have hcr : (Real.pi ^ (2 * 5) / ((2 * 5 + 1).factorial : ℝ)) * (mooreS (n - 5) / S) ≤
        (2347 : ℝ) / 10 ^ 6 := by
      simpa [mul_one] using mul_le_mul hc5.2 hr5.2 hr5_nn (by norm_num)
    exact neg_le_neg (mul_le_mul hK5.2 hcr (mul_nonneg (by positivity) hr5_nn) hK5_hi_nn)
  have hT5_hi : N * term 5 / S ≤
      -((50 - 2750 / 3 * t - 17472 * t ^ 2) * ((2346 : ℝ) / 10 ^ 6 * (8884 / 10 ^ 4))) := by
    rw [hT_eq 5, show (-1 : ℝ) ^ (5 : ℕ) = -1 by norm_num, neg_one_mul]
    have hcr : (2346 : ℝ) / 10 ^ 6 * (8884 / 10 ^ 4) ≤
        (Real.pi ^ (2 * 5) / ((2 * 5 + 1).factorial : ℝ)) * (mooreS (n - 5) / S) :=
      mul_le_mul hc5.1 hr5.1 (by norm_num) (by positivity)
    exact neg_le_neg (mul_le_mul hK5.1 hcr (by norm_num) (le_trans hK5_nn hK5.1))
  have hrho_scaled :
      N * mooreRho n / S =
        (N * term 1 / S + N * term 2 / S + N * term 3 / S + N * term 4 / S + N * term 5 / S) +
          N * (∑ i ∈ Finset.Icc 6 n, term i) / S := by
    rw [hrho, hsplit5]
    ring
  have htail6_scaled :
      -(96 : ℝ) / 1000 ≤ N * (∑ i ∈ Finset.Icc 6 n, term i) / S ∧
        N * (∑ i ∈ Finset.Icc 6 n, term i) / S ≤ (96 : ℝ) / 1000 := by
    have habs := abs_le.mp htail6
    constructor
    · rw [le_div_iff₀ hS_pos]
      have h1 := mul_le_mul_of_nonneg_left habs.1 (le_of_lt hN_pos)
      have h2 : N * (-((96 : ℝ) / 1000 * S / N)) = -(96 : ℝ) / 1000 * S := by
        field_simp [ne_of_gt hN_pos]
      linarith only [h1, h2]
    · rw [div_le_iff₀ hS_pos]
      have h1 := mul_le_mul_of_nonneg_left habs.2 (le_of_lt hN_pos)
      have h2 : N * ((96 : ℝ) / 1000 * S / N) = (96 : ℝ) / 1000 * S := by
        field_simp [ne_of_gt hN_pos]
      linarith only [h1, h2]
  have htail7_scaled : -(6 : ℝ) / 1000 ≤ N * (∑ i ∈ Finset.Icc 6 n, term i) / S := by
    rw [hsplit6]
    have habs := (abs_le.mp htail7).1
    have h6_nn : 0 ≤ N * term 6 / S := by positivity
    have h7_lo : -(6 : ℝ) / 1000 ≤ N * (∑ i ∈ Finset.Icc 7 n, term i) / S := by
      rw [le_div_iff₀ hS_pos]
      have h1 := mul_le_mul_of_nonneg_left habs (le_of_lt hN_pos)
      have h2 : N * (-((6 : ℝ) / 1000 * S / N)) = -(6 : ℝ) / 1000 * S := by
        field_simp [ne_of_gt hN_pos]
      linarith only [h1, h2]
    have hadd : N * (term 6 + ∑ i ∈ Finset.Icc 7 n, term i) / S =
        N * term 6 / S + N * (∑ i ∈ Finset.Icc 7 n, term i) / S := by ring
    linarith only [h6_nn, h7_lo, hadd]
  have hscaled_lo : (1 : ℝ) / 10 ≤ N * mooreRho n / S := by
    have hcomb :
        (1 : ℝ) / 10 ≤
          -((2 + 2 / 3 * t + 2 * t ^ 2) * ((1644935 : ℝ) / 10 ^ 6)) +
          (8 - 32 / 3 * t - 174 * t ^ 2) * ((811741 : ℝ) / 10 ^ 6 * (9708 / 10 ^ 4)) +
          -((18 - 90 * t + 276 * t ^ 2) * ((190753 : ℝ) / 10 ^ 6)) +
          (32 - 1024 / 3 * t - 5673 * t ^ 2) * ((26147 : ℝ) / 10 ^ 6 * (9151 / 10 ^ 4)) +
          -((50 - 2750 / 3 * t + 14932 * t ^ 2) * ((2347 : ℝ) / 10 ^ 6)) - (6 : ℝ) / 1000 := by
      linarith only [ht_pos, ht_le, ht2_le, ht2_nn]
    linarith only [hrho_scaled, hT1_lo, hT2_lo, hT3_lo, hT4_lo, hT5_lo, htail7_scaled, hcomb]
  have hscaled_hi : N * mooreRho n / S ≤ (19 : ℝ) / 20 := by
    have hcomb :
        -((2 + 2 / 3 * t - 6 * t ^ 2) * ((1644933 : ℝ) / 10 ^ 6)) +
          (8 - 32 / 3 * t + 6 * t ^ 2) * ((811744 : ℝ) / 10 ^ 6) +
          -((18 - 90 * t - 1334 * t ^ 2) * ((190751 : ℝ) / 10 ^ 6 * (9425 / 10 ^ 4))) +
          (32 - 1024 / 3 * t + 2808 * t ^ 2) * ((26148 : ℝ) / 10 ^ 6) +
          -((50 - 2750 / 3 * t - 17472 * t ^ 2) * ((2346 : ℝ) / 10 ^ 6 * (8884 / 10 ^ 4))) +
          (96 : ℝ) / 1000 ≤ (19 : ℝ) / 20 := by
      linarith only [ht_pos, ht_le, ht2_le, ht2_nn]
    linarith only [hrho_scaled, hT1_hi, hT2_hi, hT3_hi, hT4_hi, hT5_hi, htail6_scaled.2, hcomb]
  constructor
  · rw [div_le_iff₀ hN_pos]
    rw [le_div_iff₀ hS_pos] at hscaled_lo
    linarith only [hscaled_lo]
  · rw [le_div_iff₀ hN_pos]
    rw [div_le_iff₀ hS_pos] at hscaled_hi
    linarith only [hscaled_hi]

private lemma pow_quarter_weighted_le {n : ℕ} (hn : 35 ≤ n) :
    (2 * (n : ℝ) - 1) * ((1 : ℝ) / 4) ^ (n - 5) ≤ (1 : ℝ) / 1000 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_sub : m + 1 - 5 = (m - 5) + 1 := by omega
    rw [hm_sub, pow_succ]
    have hcoef : 2 * ((m + 1 : ℕ) : ℝ) - 1 ≤ 2 * (2 * (m : ℝ) - 1) := by
      have : (35 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    have hpow_nn : 0 ≤ ((1 : ℝ) / 4) ^ (m - 5) := by positivity
    calc
      (2 * ((m + 1 : ℕ) : ℝ) - 1) * (((1 : ℝ) / 4) ^ (m - 5) * (1 / 4))
        ≤ (2 * (2 * (m : ℝ) - 1)) * (((1 : ℝ) / 4) ^ (m - 5) * (1 / 4)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (1 / 2) * ((2 * (m : ℝ) - 1) * ((1 : ℝ) / 4) ^ (m - 5)) := by ring
      _ ≤ (1 / 2) * ((1 : ℝ) / 1000) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ (1 : ℝ) / 1000 := by norm_num

private lemma sum_cscBeta_diff_le_one {n : ℕ} (hn : 7 ≤ n) :
    ∑ ℓ ∈ Finset.Icc 6 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) ≤ 1 := by
  have htelescope :
      ∑ ℓ ∈ Finset.Icc 6 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) =
        cscBeta (n - 6) - cscBeta 0 := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [show 7 - 1 = 6 by norm_num, Finset.Icc_self, Finset.sum_singleton,
        show 7 - 6 = 1 by norm_num, show 6 - 6 = 0 by norm_num]
    | succ m hm ih =>
      have hIcc : Finset.Icc 6 m = insert 6 (Finset.Icc 7 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h6_not : (6 : ℕ) ∉ Finset.Icc 7 m := by simp
      rw [show m + 1 - 1 = m by omega, hIcc, Finset.sum_insert h6_not]
      have hshift :
          ∑ ℓ ∈ Finset.Icc 7 m, (cscBeta (m + 1 - ℓ) - cscBeta (m - ℓ)) =
            ∑ ℓ ∈ Finset.Icc 6 (m - 1), (cscBeta (m - ℓ) - cscBeta (m - 1 - ℓ)) := by
        refine Finset.sum_nbij (fun ℓ ↦ ℓ - 1) ?_ ?_ ?_ ?_
        · intro ℓ hℓ
          simp only [Finset.mem_Icc] at hℓ ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          dsimp only at hab
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, ?_⟩
          dsimp only
          omega
        · intro ℓ hℓ
          simp only [Finset.mem_Icc] at hℓ
          have h1 : m + 1 - ℓ = m - (ℓ - 1) := by omega
          have h2 : m - ℓ = m - 1 - (ℓ - 1) := by omega
          rw [h1, h2]
      rw [hshift, ih]
      have hsub : m + 1 - 6 = m - 6 + 1 := by omega
      have hsub2 : m - 6 = m - 6 := rfl
      linarith
  rw [htelescope, cscBeta_zero]
  linarith [cscBeta_le_two (n - 6)]

/-- Strong induction for $n \ge 35$: $S_n$ is monotonically increasing with step ratio at most
$1.03$, stays at least $8.4$, and $\rho_n$ stays positive and bounded by
$\frac{19}{20} \frac{S_{n-1}}{2n - 1}$. -/
theorem mooreS_mooreRho_inductive (n : ℕ) (hn : 35 ≤ n) :
    mooreS (n - 1) ≤ mooreS n ∧
      mooreS n ≤ (103 : ℝ) / 100 * mooreS (n - 1) ∧
      (84 : ℝ) / 10 ≤ mooreS n ∧
      0 < mooreRho n ∧
      mooreRho n ≤ (19 : ℝ) / 20 * mooreS (n - 1) / (2 * (n : ℝ) - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases mooreS_mooreRho_base_cases with
      ⟨hSpos34, hS1_le, hS2_le, hSlow34, hSmono34, hSratio34, hS34_ge,
        hRho14, hRho5, hRho6_34⟩
    have hSmono_all : ∀ k, 4 ≤ k → k < n → mooreS (k - 1) ≤ mooreS k := by
      intro k hk4 hkn
      by_cases hk34 : k ≤ 34
      · exact hSmono34 k hk4 hk34
      · exact (ih k hkn (by omega)).1
    have hSratio_all : ∀ k, 30 ≤ k → k < n → mooreS k ≤ (103 : ℝ) / 100 * mooreS (k - 1) := by
      intro k hk30 hkn
      by_cases hk34 : k ≤ 34
      · exact hSratio34 k hk30 hk34
      · exact (ih k hkn (by omega)).2.1
    have hS_mono_le : ∀ a b, 3 ≤ a → a ≤ b → b < n → mooreS a ≤ mooreS b := by
      intro a b ha hab hbn
      induction b, hab using Nat.le_induction with
      | base => exact le_refl _
      | succ m hm ihb =>
        exact le_trans (ihb (by omega)) (hSmono_all (m + 1) (by omega) hbn)
    have hS_prev_ge : (84 : ℝ) / 10 ≤ mooreS (n - 1) :=
      le_trans hS34_ge (hS_mono_le 34 (n - 1) (by norm_num) (by omega) (by omega))
    have hSpos_lt : ∀ ℓ < n, 0 < mooreS ℓ := by
      intro ℓ hℓn
      by_cases hℓ34 : ℓ ≤ 34
      · exact hSpos34 ℓ hℓ34
      · linarith [(ih ℓ hℓn (by omega)).2.2.1]
    have hS2_lt : ∀ ℓ < n, mooreS ℓ ≤ 2 * mooreS (n - 1) := by
      intro ℓ hℓn
      by_cases h3 : 3 ≤ ℓ
      · have hle := hS_mono_le ℓ (n - 1) h3 (by omega) (by omega)
        linarith
      · interval_cases ℓ
        · rw [mooreS_zero]; linarith
        · linarith
        · linarith
    have hSr : ∀ i, 1 ≤ i → i ≤ 5 →
        ((100 : ℝ) / 103) ^ (i - 1) * mooreS (n - 1) ≤ mooreS (n - i) ∧
          mooreS (n - i) ≤ mooreS (n - 1) := by
      intro i hi1 hi5
      refine ⟨?_, hS_mono_le (n - i) (n - 1) (by omega) (by omega) (by omega)⟩
      have hstep : ∀ d, d ≤ 4 →
          ((100 : ℝ) / 103) ^ d * mooreS (n - 1) ≤ mooreS (n - 1 - d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ m ihm =>
          have hprev := ihm (by omega)
          have hrat := hSratio_all (n - 1 - m) (by omega) (by omega)
          have hsub : n - 1 - m - 1 = n - 1 - (m + 1) := by omega
          rw [hsub] at hrat
          rw [pow_succ]
          have h1 : ((100 : ℝ) / 103) * mooreS (n - 1 - m) ≤ mooreS (n - 1 - (m + 1)) := by
            linarith
          have h2 : ((100 : ℝ) / 103) ^ m * ((100 : ℝ) / 103) * mooreS (n - 1) =
              ((100 : ℝ) / 103) * (((100 : ℝ) / 103) ^ m * mooreS (n - 1)) := by ring
          rw [h2]
          exact le_trans (mul_le_mul_of_nonneg_left hprev (by norm_num)) h1
      have hsub : n - i = n - 1 - (i - 1) := by omega
      rw [hsub]
      exact hstep (i - 1) (by omega)
    have hrho_n := mooreRho_step_bounds hn hSpos_lt hS2_lt hSr
    set N : ℝ := 2 * (n : ℝ) - 1
    have hN_ge : (69 : ℝ) ≤ N := by
      have : (35 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simp only [N]; linarith
    have hN_pos : 0 < N := by linarith
    have hrho_pos : 0 < mooreRho n :=
      lt_of_lt_of_le (by positivity) hrho_n.1
    -- Analyze S_n - S_{n - 1} via mooreS_sub_prev
    have hdiff := mooreS_sub_prev (by omega : 1 ≤ n)
    have hbeta_diff_bounds : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n - 1 →
        0 < cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ) ∧
          cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ) ≤ 2 * ((1 : ℝ) / 4) ^ (n - 1 - ℓ) := by
      intro ℓ hℓ1 hℓn
      have hsub : n - ℓ = (n - 1 - ℓ) + 1 := by omega
      rw [hsub]
      by_cases hm : 0 < n - 1 - ℓ
      · exact cscBeta_succ_sub_bounds hm
      · have h0 : n - 1 - ℓ = 0 := by omega
        rw [h0, zero_add, cscBeta_zero, pow_zero, mul_one]
        exact ⟨by linarith [cscBeta_ge_three_halves (Nat.succ_pos 0)],
          by linarith [cscBeta_le_two 1]⟩
    have hbeta_n :
        0 < cscBeta n - cscBeta (n - 1) ∧
          cscBeta n - cscBeta (n - 1) ≤ 2 * ((1 : ℝ) / 4) ^ (n - 5) := by
      have h := cscBeta_succ_sub_bounds (by omega : 0 < n - 1)
      have hn_eq : (n - 1) + 1 = n := by omega
      rw [hn_eq] at h
      refine ⟨h.1, le_trans h.2 ?_⟩
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : n - 5 ≤ n - 1))
        (by norm_num)
    -- Split sum over Icc 1 (n - 1) into Icc 1 4, {5}, and Icc 6 (n - 1)
    have hsum_split :
        ∑ ℓ ∈ Finset.Icc 1 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ =
          (∑ ℓ ∈ Finset.Icc 1 4, (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ) +
            (cscBeta (n - 5) - cscBeta (n - 6)) * mooreRho 5 +
            (∑ ℓ ∈ Finset.Icc 6 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ) := by
      have h14_5n : Finset.Icc 1 (n - 1) = Finset.Icc 1 4 ∪ Finset.Icc 5 (n - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd1 : Disjoint (Finset.Icc 1 4) (Finset.Icc 5 (n - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have h5_6n : Finset.Icc 5 (n - 1) = {5} ∪ Finset.Icc 6 (n - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hd2 : Disjoint ({5} : Finset ℕ) (Finset.Icc 6 (n - 1)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2; simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
      rw [h14_5n, Finset.sum_union hd1, h5_6n, Finset.sum_union hd2, Finset.sum_singleton,
        show n - 1 - 5 = n - 6 by omega]
      ring
    -- Bound on prefix 1..4
    have hpref14 :
        |∑ ℓ ∈ Finset.Icc 1 4, (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ| ≤
          128 * ((1 : ℝ) / 4) ^ (n - 5) := by
      calc
        |∑ ℓ ∈ Finset.Icc 1 4, (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ|
          ≤ ∑ ℓ ∈ Finset.Icc 1 4, |(cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ℓ ∈ Finset.Icc 1 4, 32 * ((1 : ℝ) / 4) ^ (n - 5) := by
            refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
            have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
            have hℓ4 : ℓ ≤ 4 := (Finset.mem_Icc.mp hℓ).2
            have hb := hbeta_diff_bounds ℓ hℓ1 (by omega)
            have hr := hRho14 ℓ hℓ1 hℓ4
            rw [abs_mul, abs_of_pos hb.1]
            have hpow : ((1 : ℝ) / 4) ^ (n - 1 - ℓ) ≤ ((1 : ℝ) / 4) ^ (n - 5) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hb' : cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ) ≤ 2 * ((1 : ℝ) / 4) ^ (n - 5) := by
              linarith
            calc
              (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * |mooreRho ℓ|
                ≤ (2 * ((1 : ℝ) / 4) ^ (n - 5)) * 16 :=
                  mul_le_mul hb' hr (abs_nonneg _) (by positivity)
              _ = 32 * ((1 : ℝ) / 4) ^ (n - 5) := by ring
        _ = 128 * ((1 : ℝ) / 4) ^ (n - 5) := by
            rw [Finset.sum_const, show (Finset.Icc 1 4).card = 4 by decide, nsmul_eq_mul]
            norm_num; ring
    have hterm5_bounds :
        0 < (cscBeta (n - 5) - cscBeta (n - 6)) * mooreRho 5 ∧
          (cscBeta (n - 5) - cscBeta (n - 6)) * mooreRho 5 ≤ 4 * ((1 : ℝ) / 4) ^ (n - 5) := by
      have hb := hbeta_diff_bounds 5 (by norm_num) (by omega)
      rw [show n - 1 - 5 = n - 6 by omega] at hb
      refine ⟨mul_pos hb.1 hRho5.1, ?_⟩
      have hpow : ((1 : ℝ) / 4) ^ (n - 6) = 4 * ((1 : ℝ) / 4) ^ (n - 5) := by
        have hsub : n - 5 = (n - 6) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have h1 : (cscBeta (n - 5) - cscBeta (n - 6)) * mooreRho 5 ≤
          (2 * ((1 : ℝ) / 4) ^ (n - 6)) * ((5 : ℝ) / 10) :=
        mul_le_mul hb.2 hRho5.2 (le_of_lt hRho5.1) (by positivity)
      rw [hpow] at h1
      linarith
    have htail6_bounds :
        0 ≤ ∑ ℓ ∈ Finset.Icc 6 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ ∧
          ∑ ℓ ∈ Finset.Icc 6 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ ≤
            (15 : ℝ) / 1000 * mooreS (n - 1) := by
      have hrho_ℓ : ∀ ℓ ∈ Finset.Icc 6 (n - 1),
          0 < mooreRho ℓ ∧ mooreRho ℓ ≤ (15 : ℝ) / 1000 * mooreS (n - 1) := by
        intro ℓ hℓ
        have hℓ6 : 6 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have hℓn : ℓ ≤ n - 1 := (Finset.mem_Icc.mp hℓ).2
        by_cases hℓ34 : ℓ ≤ 34
        · have h := hRho6_34 ℓ hℓ6 hℓ34
          exact ⟨h.1, by linarith⟩
        · have h := ih ℓ (by omega) (by omega)
          have hS_le : mooreS (ℓ - 1) ≤ mooreS (n - 1) :=
            hS_mono_le (ℓ - 1) (n - 1) (by omega) (by omega) (by omega)
          have h2ℓ : (69 : ℝ) ≤ 2 * (ℓ : ℝ) - 1 := by
            have : (35 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 35 ≤ ℓ)
            linarith
          have hdiv : (19 : ℝ) / 20 * mooreS (ℓ - 1) / (2 * (ℓ : ℝ) - 1) ≤
              (19 : ℝ) / 20 * mooreS (n - 1) / 69 := by
            have h1 : (19 : ℝ) / 20 * mooreS (ℓ - 1) / (2 * (ℓ : ℝ) - 1) ≤
                (19 : ℝ) / 20 * mooreS (n - 1) / (2 * (ℓ : ℝ) - 1) := by
              gcongr
            have h2 : (19 : ℝ) / 20 * mooreS (n - 1) / (2 * (ℓ : ℝ) - 1) ≤
                (19 : ℝ) / 20 * mooreS (n - 1) / 69 :=
              div_le_div_of_nonneg_left (by linarith) (by norm_num) h2ℓ
            exact le_trans h1 h2
          exact ⟨h.2.2.2.1, le_trans h.2.2.2.2 (le_trans hdiv (by linarith))⟩
      constructor
      · refine Finset.sum_nonneg fun ℓ hℓ ↦ ?_
        have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
        have hℓn : ℓ ≤ n - 1 := (Finset.mem_Icc.mp hℓ).2
        exact le_of_lt (mul_pos (hbeta_diff_bounds ℓ hℓ1 hℓn).1 (hrho_ℓ ℓ hℓ).1)
      · calc
          ∑ ℓ ∈ Finset.Icc 6 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ
            ≤ ∑ ℓ ∈ Finset.Icc 6 (n - 1),
                (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * ((15 : ℝ) / 1000 * mooreS (n - 1)) := by
              refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
              have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
              have hℓn : ℓ ≤ n - 1 := (Finset.mem_Icc.mp hℓ).2
              exact mul_le_mul_of_nonneg_left (hrho_ℓ ℓ hℓ).2
                (le_of_lt (hbeta_diff_bounds ℓ hℓ1 hℓn).1)
          _ = (∑ ℓ ∈ Finset.Icc 6 (n - 1), (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ))) *
                ((15 : ℝ) / 1000 * mooreS (n - 1)) := by
              rw [Finset.sum_mul]
          _ ≤ 1 * ((15 : ℝ) / 1000 * mooreS (n - 1)) :=
              mul_le_mul_of_nonneg_right (sum_cscBeta_diff_le_one (by omega)) (by linarith)
          _ = (15 : ℝ) / 1000 * mooreS (n - 1) := one_mul _
    have hpow_le : ((1 : ℝ) / 4) ^ (n - 5) ≤ (1 : ℝ) / 1000 / N := by
      rw [le_div_iff₀ hN_pos, mul_comm]
      exact pow_quarter_weighted_le hn
    have hS_ge : mooreS (n - 1) ≤ mooreS n := by
      have h128 : 128 * ((1 : ℝ) / 4) ^ (n - 5) ≤ mooreRho n := by
        have h1 : 128 * ((1 : ℝ) / 4) ^ (n - 5) ≤ (128 : ℝ) / 1000 / N := by
          have hmul := mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 128)
          have heq : 128 * ((1 : ℝ) / 1000 / N) = (128 : ℝ) / 1000 / N := by ring
          linarith
        have h2 : (128 : ℝ) / 1000 / N ≤ (1 : ℝ) / 10 * mooreS (n - 1) / N := by
          gcongr; linarith
        exact le_trans h1 (le_trans h2 hrho_n.1)
      have hpref_lo := (abs_le.mp hpref14).1
      linarith
    have hS_le : mooreS n ≤ (103 : ℝ) / 100 * mooreS (n - 1) := by
      have h134 : 134 * ((1 : ℝ) / 4) ^ (n - 5) ≤ (1 : ℝ) / 1000 * mooreS (n - 1) := by
        have h1 : 134 * ((1 : ℝ) / 4) ^ (n - 5) ≤ 134 * ((1 : ℝ) / 1000 / N) :=
          mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        have h2 : 134 * ((1 : ℝ) / 1000 / N) ≤ 134 * ((1 : ℝ) / 1000 / 69) := by
          gcongr
        linarith
      have hrho_hi : mooreRho n ≤ (14 : ℝ) / 1000 * mooreS (n - 1) := by
        have h1 : (19 : ℝ) / 20 * mooreS (n - 1) / N ≤ (19 : ℝ) / 20 * mooreS (n - 1) / 69 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hN_ge
        exact le_trans hrho_n.2 (by linarith)
      have hpref_hi := (abs_le.mp hpref14).2
      linarith
    exact ⟨hS_ge, hS_le, le_trans hS_prev_ge hS_ge, hrho_pos, hrho_n.2⟩

/-! ### 3. Global Positivity and Lower Bounds on $\tilde{c}_\ell$ and $c_\ell$ -/

/-- Uniform positive lower bound $S_\ell \ge 3.4$ for every $\ell \ge 1$. -/
theorem mooreS_ge_lower {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (34 : ℝ) / 10 ≤ mooreS ℓ := by
  by_cases h34 : ℓ ≤ 34
  · exact mooreS_mooreRho_base_cases.2.2.2.1 ℓ hℓ h34
  · linarith [(mooreS_mooreRho_inductive ℓ (by omega)).2.2.1]

/-- Strict positivity $\tilde{c}_\ell > 0$ for every $\ell \ge 1$. -/
theorem mooreExpTildeCoeff_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < mooreExpTildeCoeff ℓ := by
  have hS := mooreS_ge_lower hℓ
  rw [mooreS_of_pos hℓ] at hS
  have hpow : 0 < (Real.pi * Real.exp 1) ^ (2 * ℓ) := by positivity
  nlinarith

/-- Uniform positive lower bound $\tilde{c}_\ell (\pi e)^{2\ell} \ge 3.4$ for every $\ell \ge 1$. -/
theorem mooreExpTildeCoeff_mul_pi_exp_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (34 : ℝ) / 10 ≤ mooreExpTildeCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) := by
  simpa [mooreS_of_pos hℓ] using mooreS_ge_lower hℓ

/-- Super-exponential lower bound on $|c_\ell|$ (`main.tex:242`): for every $\ell \ge 1$,
$$|c_\ell| \ge \frac{34}{10 (2 \ell - 1)} \left(\frac{2 \ell - 1}{\pi e}\right)^{2 \ell}.$$ -/
theorem mooreExpCoeff_abs_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (34 : ℝ) / 10 / (2 * (ℓ : ℝ) - 1) * ((2 * (ℓ : ℝ) - 1) / (Real.pi * Real.exp 1)) ^ (2 * ℓ) ≤
      |mooreExpCoeff ℓ| := by
  rw [mooreExpCoeff_eq_tilde_of_pos hℓ]
  have hbase_pos : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hpe_pos : (0 : ℝ) < Real.pi * Real.exp 1 := by positivity
  have hct_pos : 0 < mooreExpTildeCoeff ℓ := mooreExpTildeCoeff_pos hℓ
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos hbase_pos _), abs_of_pos hct_pos]
  have hge := mooreExpTildeCoeff_mul_pi_exp_ge hℓ
  have hpow_split : (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ) =
      (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) * (2 * (ℓ : ℝ) - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  have hpe_pow : (0 : ℝ) < (Real.pi * Real.exp 1) ^ (2 * ℓ) := pow_pos hpe_pos _
  have hlhs :
      (34 : ℝ) / 10 / (2 * (ℓ : ℝ) - 1) *
          ((2 * (ℓ : ℝ) - 1) / (Real.pi * Real.exp 1)) ^ (2 * ℓ) =
        (34 : ℝ) / 10 * (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) / (Real.pi * Real.exp 1) ^ (2 * ℓ) := by
    rw [div_pow, hpow_split]
    field_simp [ne_of_gt hbase_pos, ne_of_gt hpe_pow]
  rw [hlhs, div_le_iff₀ hpe_pow]
  have hmul : (34 : ℝ) / 10 * (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) ≤
      (mooreExpTildeCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ)) *
        (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 1) :=
    mul_le_mul_of_nonneg_right hge (by positivity)
  linarith

/-! ### 4. Unconditional Divergence of Moore's Series (`main.tex:261`, `266`, Abstract) -/

/-- Exact (unapproximated) non-convergence of $\tilde{c}_\ell (\pi e)^{2\ell} x^{2\ell}$ for
$|x| \ge 1$ (`main.tex:261`). -/
theorem not_tendsto_mooreExpTildeCoeff_mul_pow {x : ℝ} (hx : 1 ≤ |x|) :
    ¬ Tendsto (fun ℓ : ℕ ↦ mooreExpTildeCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) * x ^ (2 * ℓ))
      atTop (𝓝 0) := by
  intro htend
  have hx2 : 1 ≤ x ^ 2 := by
    have : 1 ≤ |x| ^ 2 := by nlinarith
    simpa [sq_abs] using this
  have hge : ∀ ℓ ≥ 1,
      (34 : ℝ) / 10 ≤ mooreExpTildeCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) * x ^ (2 * ℓ) := by
    intro ℓ hℓ
    have h1 := mooreExpTildeCoeff_mul_pi_exp_ge hℓ
    have h2 : 1 ≤ x ^ (2 * ℓ) := by
      rw [pow_mul]
      exact one_le_pow₀ hx2
    nlinarith
  have hle : (34 : ℝ) / 10 ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hge⟩)
  linarith

/-- For every $k > 0$ and $\xi \ne 0$, the integrated Moore series terms grow without bound:
$|\alpha_\ell(\xi)| \to +\infty$ as $\ell \to \infty$ (`main.tex:266`). -/
theorem tendsto_abs_mooreExpAlpha_atTop {k ξ : ℝ} (hk : 0 < k) (hξ : ξ ≠ 0) :
    Tendsto (fun ℓ : ℕ ↦ |mooreExpAlpha k ℓ ξ|) atTop atTop := by
  have hpe_pos : 0 < Real.pi * Real.exp 1 := by positivity
  set cξ : ℝ := min (1 - Real.exp (-k * |ξ|)) (Real.exp (k * |ξ|) - 1)
  have hcξ_pos : 0 < cξ := by
    have hkξ : 0 < k * |ξ| := mul_pos hk (abs_pos.mpr hξ)
    have h1 : Real.exp (-k * |ξ|) < 1 := by
      rw [neg_mul]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 1 < Real.exp (k * |ξ|) := Real.one_lt_exp_iff.mpr hkξ
    exact lt_min (by linarith) (by linarith)
  have hexp_ge : ∀ ℓ : ℕ, 1 ≤ ℓ → cξ ≤ |Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) - 1| := by
    intro ℓ hℓ
    have h2ℓ : (1 : ℝ) ≤ 2 * (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    rcases lt_or_gt_of_ne hξ with hξ_neg | hξ_pos
    · have habs : |ξ| = -ξ := abs_of_neg hξ_neg
      have harg : k * |ξ| ≤ (1 - 2 * (ℓ : ℝ)) * k * ξ := by
        rw [habs]
        have hkξ : 0 < k * (-ξ) := by nlinarith
        nlinarith
      have hexp : Real.exp (k * |ξ|) ≤ Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) :=
        Real.exp_le_exp.mpr harg
      have hgt1 : 1 < Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) :=
        lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (mul_pos hk (abs_pos.mpr hξ))) hexp
      rw [abs_of_pos (by linarith)]
      exact le_trans (min_le_right _ _) (by linarith)
    · have habs : |ξ| = ξ := abs_of_pos hξ_pos
      have harg : (1 - 2 * (ℓ : ℝ)) * k * ξ ≤ -k * |ξ| := by
        rw [habs]
        have hkξ : 0 < k * ξ := mul_pos hk hξ_pos
        nlinarith
      have hexp : Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) ≤ Real.exp (-k * |ξ|) :=
        Real.exp_le_exp.mpr harg
      have hlt1 : Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) < 1 := by
        have : Real.exp (-k * |ξ|) < 1 := by
          rw [neg_mul]
          exact Real.exp_lt_one_iff.mpr (by linarith [mul_pos hk (abs_pos.mpr hξ)])
        exact lt_of_le_of_lt hexp this
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_left _ _) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.pi * Real.exp 1 / k + 2)
  set C : ℝ := (34 : ℝ) / 10 * k * cξ / (Real.pi * Real.exp 1) ^ 2
  have hC_pos : 0 < C := by positivity
  have hlower : ∀ ℓ ≥ max N₀ 2, C * (2 : ℝ) ^ (2 * ℓ - 2) ≤ |mooreExpAlpha k ℓ ξ| := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓ2 : 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have hℓN : (N₀ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hℓ
    have hratio : 2 ≤ (2 * (ℓ : ℝ) - 1) * k / (Real.pi * Real.exp 1) := by
      rw [le_div_iff₀ hpe_pos]
      have h1 : Real.pi * Real.exp 1 / k + 2 < (ℓ : ℝ) := lt_of_lt_of_le hN₀ hℓN
      have h2 : Real.pi * Real.exp 1 + 2 * k < (ℓ : ℝ) * k := by
        have := (div_lt_iff₀ hk).mp (by linarith : Real.pi * Real.exp 1 / k < (ℓ : ℝ) - 2)
        linarith
      nlinarith
    rw [mooreExpAlpha_eq_tilde (ne_of_gt hk) hℓ1 ξ]
    have hbase_pos : (0 : ℝ) < 2 * (ℓ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      linarith
    have hct_pos : 0 < mooreExpTildeCoeff ℓ := mooreExpTildeCoeff_pos hℓ1
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hbase_pos _), abs_of_pos (pow_pos hk _), abs_of_pos hct_pos]
    have hct_ge := mooreExpTildeCoeff_mul_pi_exp_ge hℓ1
    have hpow_pe : (Real.pi * Real.exp 1) ^ (2 * ℓ) =
        (Real.pi * Real.exp 1) ^ (2 * ℓ - 2) * (Real.pi * Real.exp 1) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hpow_k : k ^ (2 * ℓ - 1) = k ^ (2 * ℓ - 2) * k := by
      rw [← pow_succ]; congr 1; omega
    have hpow2 : (2 : ℝ) ^ (2 * ℓ - 2) ≤
        ((2 * (ℓ : ℝ) - 1) * k / (Real.pi * Real.exp 1)) ^ (2 * ℓ - 2) :=
      pow_le_pow_left₀ (by norm_num) hratio (2 * ℓ - 2)
    have hpe2_pos : 0 < (Real.pi * Real.exp 1) ^ 2 := pow_pos hpe_pos 2
    have hpe_pow_pos : 0 < (Real.pi * Real.exp 1) ^ (2 * ℓ - 2) := pow_pos hpe_pos _
    have hcoef_ge : (34 : ℝ) / 10 / ((Real.pi * Real.exp 1) ^ (2 * ℓ - 2) *
        (Real.pi * Real.exp 1) ^ 2) ≤ mooreExpTildeCoeff ℓ := by
      rw [div_le_iff₀ (mul_pos hpe_pow_pos hpe2_pos), ← hpow_pe]
      exact hct_ge
    have hfac1 :
        C * (2 : ℝ) ^ (2 * ℓ - 2) ≤
          ((2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) * mooreExpTildeCoeff ℓ) * cξ := by
      have hid :
          (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) *
              ((34 : ℝ) / 10 / ((Real.pi * Real.exp 1) ^ (2 * ℓ - 2) *
                (Real.pi * Real.exp 1) ^ 2)) * cξ =
            C * ((2 * (ℓ : ℝ) - 1) * k / (Real.pi * Real.exp 1)) ^ (2 * ℓ - 2) := by
        rw [hpow_k, div_pow, mul_pow]
        dsimp only [C]
        field_simp [ne_of_gt hpe_pos, ne_of_gt hpe_pow_pos, ne_of_gt hpe2_pos]
        rw [← mul_pow]
      have hstep1 :
          C * (2 : ℝ) ^ (2 * ℓ - 2) ≤
            C * ((2 * (ℓ : ℝ) - 1) * k / (Real.pi * Real.exp 1)) ^ (2 * ℓ - 2) :=
        mul_le_mul_of_nonneg_left hpow2 (le_of_lt hC_pos)
      rw [← hid] at hstep1
      have hstep2 :
          (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) *
              ((34 : ℝ) / 10 / ((Real.pi * Real.exp 1) ^ (2 * ℓ - 2) *
                (Real.pi * Real.exp 1) ^ 2)) * cξ ≤
            (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) * mooreExpTildeCoeff ℓ * cξ := by
        have hnn : 0 ≤ (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_ge hnn) (le_of_lt hcξ_pos)
      exact le_trans hstep1 hstep2
    have hfac2 :
        (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) * mooreExpTildeCoeff ℓ * cξ ≤
          (2 * (ℓ : ℝ) - 1) ^ (2 * ℓ - 2) * k ^ (2 * ℓ - 1) * mooreExpTildeCoeff ℓ *
            |Real.exp ((1 - 2 * (ℓ : ℝ)) * k * ξ) - 1| :=
      mul_le_mul_of_nonneg_left (hexp_ge ℓ hℓ1) (by positivity)
    exact le_trans hfac1 hfac2
  have htend_lb : Tendsto (fun ℓ : ℕ ↦ C * (2 : ℝ) ^ (2 * ℓ - 2)) atTop atTop := by
    have hpow_tend : Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) ^ (2 * ℓ - 2)) atTop atTop := by
      refine (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp ?_
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b + 1, fun ℓ hℓ ↦ by omega⟩
    exact hpow_tend.const_mul_atTop hC_pos
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨max N₀ 2, hlower⟩) htend_lb

/-- For every $k > 0$ and $\xi \ne 0$, the term $\alpha_\ell(\xi)$ does not converge to $0$
(`main.tex:266`). -/
theorem not_tendsto_mooreExpAlpha_zero {k ξ : ℝ} (hk : 0 < k) (hξ : ξ ≠ 0) :
    ¬ Tendsto (fun ℓ : ℕ ↦ mooreExpAlpha k ℓ ξ) atTop (𝓝 0) := by
  intro htend
  have habs_zero : Tendsto (fun ℓ : ℕ ↦ |mooreExpAlpha k ℓ ξ|) atTop (𝓝 0) := by
    simpa [abs_zero] using htend.abs
  have habs_top := tendsto_abs_mooreExpAlpha_atTop hk hξ
  have hge1 : ∀ᶠ ℓ in atTop, (1 : ℝ) ≤ |mooreExpAlpha k ℓ ξ| :=
    habs_top.eventually (eventually_ge_atTop 1)
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto habs_zero hge1
  linarith

/-- For every $k > 0$ and $\xi \ne 0$, Moore's infinite series $\sum_{\ell = 0}^\infty
\alpha_\ell(\xi)$ diverges (`main.tex:266`, Eq. `\eqref{eq:R_alpha_series}`). -/
theorem not_summable_mooreExpAlpha {k ξ : ℝ} (hk : 0 < k) (hξ : ξ ≠ 0) :
    ¬ Summable (fun ℓ : ℕ ↦ mooreExpAlpha k ℓ ξ) :=
  fun hsum ↦ not_tendsto_mooreExpAlpha_zero hk hξ hsum.tendsto_atTop_zero

/-- Equivalent statement in terms of the integrated Moore perturbation coefficients
$\int_0^\xi \gamma_\ell(t)\,dt$ for $L(t) = e^{-k t}$ (`main.tex:264-266`). -/
theorem not_summable_integral_mooreGamma_expLength {k ξ : ℝ} (hk : 0 < k) (hξ : ξ ≠ 0) :
    ¬ Summable (fun ℓ : ℕ ↦ ∫ t in (0 : ℝ)..ξ, mooreGamma (expLength k) ℓ t) := by
  have heq : (fun ℓ : ℕ ↦ ∫ t in (0 : ℝ)..ξ, mooreGamma (expLength k) ℓ t) =
      fun ℓ : ℕ ↦ mooreExpAlpha k ℓ ξ := by
    ext ℓ
    exact integral_mooreGamma_expLength (ne_of_gt hk) ℓ ξ
  rw [heq]
  exact not_summable_mooreExpAlpha hk hξ

/-- Headline counterexample theorem (Abstract & Section 3.3.2, `main.tex:236-269`):
there exists a globally analytic, strictly positive boundary trajectory $L : \mathbb{R} \to
\mathbb{R}$ with subluminal speed $|\dot{L}(t)| < 1$ on $[0, \infty)$ for which Moore's
perturbation series $\sum_{\ell = 0}^\infty \int_0^\xi \gamma_\ell(t)\,dt$ diverges for every
$\xi \ne 0$. -/
theorem moore_analytic_not_sufficient_for_convergence :
    ∃ L : ℝ → ℝ,
      AnalyticOnNhd ℝ L Set.univ ∧
      (∀ t : ℝ, 0 < L t) ∧
      (∀ t : ℝ, 0 ≤ t → |deriv L t| < 1) ∧
      ∀ ξ : ℝ, ξ ≠ 0 → ¬ Summable (fun ℓ : ℕ ↦ ∫ t in (0 : ℝ)..ξ, mooreGamma L ℓ t) :=
  ⟨expLength (1 / 2),
    expLength_analyticOnNhd (1 / 2),
    expLength_pos (1 / 2),
    fun _ ht ↦ abs_deriv_expLength_lt_one (by norm_num) (by norm_num) ht,
    fun _ hξ ↦ not_summable_integral_mooreGamma_expLength (by norm_num) hξ⟩

end Papers.arxiv_2408_16483
