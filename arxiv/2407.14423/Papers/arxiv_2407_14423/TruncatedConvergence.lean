module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drabek, Stephen B Robinson, Shohreh
   Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
   Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423,
   https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel Drábek, Stephen B. Robinson, and
Shohreh Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423 (v1),
https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2407_14423/README.md.
-/

public import Papers.arxiv_2407_14423.BetaRecurrence
public import Papers.arxiv_2407_14423.ExactMultiplier
public import Papers.arxiv_2407_14423.StepFactorial

/-!
# Truncated-Multiplier VIM Coefficient Estimates and Uniform Convergence

Formalization of the step-decay inequality, uniform coefficient boundedness, step-factorial
comparison bounds, series convergence, and uniform convergence theorem for the truncated-multiplier
variational iteration scheme from Pavel Drábek, Stephen B. Robinson, and Shohreh Gholizadeh
Siahmazgi, *On the Convergence of the Variational Iteration Method for Klein-Gordon Problems with
Variable Coefficients II* (`arXiv:2407.14423v1`, Sections 1 & 4.2).

## Main declarations

* `Papers.arxiv_2407_14423.truncRecurrenceConst`,
  `Papers.arxiv_2407_14423.truncCoeffWindowMax`,
  `Papers.arxiv_2407_14423.abs_vimTruncCoeff_succ_le`,
  `Papers.arxiv_2407_14423.exists_const_abs_vimTruncCoeff_succ_le`: step-recurrence constant `C`,
  sliding window maximum over `r ∈ {2, ..., 2N + 2}`, and the decay estimate
  `|a_m^{n+1}| ≤ (C / ((m - N)(m - N - 1))) * max_{2 ≤ r ≤ 2N + 2} |a_{m - r}^n|` for `m > 2N + 2`.
* `Papers.arxiv_2407_14423.exists_bound_vimTruncCoeff_of_le`,
  `Papers.arxiv_2407_14423.exists_uniform_bound_vimTruncCoeff`: prefix boundedness for `m ≤ μ`
  and global uniform boundedness of `{|a_m^n| : n, m ∈ ℕ}`.
* `Papers.arxiv_2407_14423.abs_vimTruncCoeff_le_stepFactorial`,
  `Papers.arxiv_2407_14423.abs_vimTruncCoeff_le_rpow_div_stepFactorial`,
  `Papers.arxiv_2407_14423.summable_trunc_comparison`: step-factorial comparison bounds and
  convergence of the comparison series `∑_{m ≥ 2N + 2} C^{m / (2N + 2)} / (m - N)\tilde{!}`.
* `Papers.arxiv_2407_14423.tendstoUniformlyOn_vimTruncProfileIter`,
  `Papers.arxiv_2407_14423.tendstoUniformlyOn_vimTruncIter`: uniform convergence of `φ_n(r)` to
  `airyProfile r` on `[-R, R]` and of `u_n(r, t)` to `kleinGordonSol r t` on `[-R, R] × ℝ` for
  every `N ≥ 1` and `R > 0`.
* `Papers.arxiv_2407_14423.exists_counterexample_theorem2_zero`,
  `Papers.arxiv_2407_14423.stepFactorial_comp1_counterexample`,
  `Papers.arxiv_2407_14423.stepFactorial_comp2_ratio_counterexample`: sharp counterexamples
  at `N = 0` and for the step-factorial intermediate inequalities.

## Source correspondence

* `main.tex` (`arXiv:2407.14423v1`):
  - Section 4.2, Lemma 3 (`\label{inequality}`, ll. 476–495): `truncRecurrenceConst`,
    `truncCoeffWindowMax`, `abs_vimTruncCoeff_succ_le`,
    `exists_const_abs_vimTruncCoeff_succ_le`.
  - Section 4.2, Lemma 4 (ll. 497–503): `exists_bound_vimTruncCoeff_of_le`.
  - Section 4.2, Lemma 5 (ll. 505–511): `exists_uniform_bound_vimTruncCoeff`.
  - Section 4.2, Lemma 6 (`\label{comp1}`, ll. 521–540): `abs_vimTruncCoeff_le_stepFactorial`,
    `abs_vimTruncCoeff_le_rpow_div_stepFactorial`.
  - Section 4.2, Lemma 7 (`\label{comp2}`, ll. 543–565): `summable_trunc_comparison`.
  - Sections 1 & 4.2, Theorem 2 (`\label{convergence2}`, ll. 125–127, 567–572):
    `tendstoUniformlyOn_vimTruncProfileIter`, `tendstoUniformlyOn_vimTruncIter`,
    `exists_counterexample_theorem2_zero`.

## Formalization Notes

Formalization notes on `arXiv:2407.14423v1`:

* Theorem 2 (`\label{convergence2}`, l. 125) is stated for all `N ∈ ℕ`. When `N = 0` (under
  `0 ∈ ℕ`), `λ_0(r, s) = 0`, so every iterate remains `u_n(r, t) = exp(i t)` while
  `u(r, t) = exp(i t) φ(r)` has `φ''(0) = -1 ≠ 0` (`exists_counterexample_theorem2_zero`). The
  theorem holds for all `1 ≤ N` (`N ∈ ℕ⁺`).
* In Lemma 3 (`\label{inequality}`, ll. 486, 493), the displayed constant `1 + 2 k! ∑ ...` places
  `k!` outside the `k`-sum and writes leading `1` instead of `2` (bounding
  `|a_{m-2}^n + a_{m-3}^n| / (m(m - 1))`), and line 493 prints `(m - N)(m - N + 1)` in place of
  the lemma statement's `(m - N)(m - N - 1)`. Using `truncRecurrenceConst N` gives the exact
  stated inequality (`abs_vimTruncCoeff_succ_le`).
* In Lemma 6 (`\label{comp1}`, l. 524), replacing the `d`-fold quadratic pair product by
  `(m - N)\tilde{!}` introduces an extra factor `ρ - N ≤ N + 2` when `N < ρ ≤ 2N + 2`
  (`stepFactorial_comp1_counterexample`), absorbed into the constant `((N + 2) * B)` in
  `abs_vimTruncCoeff_le_stepFactorial`.
* In Lemma 7 (`\label{comp2}`, l. 560), the displayed ratio inequality fails for `N ≥ 1`
  (`stepFactorial_comp2_ratio_counterexample`), while the series itself converges via
  `summable_trunc_comparison`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_14423

private lemma prod_ge_one_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-! ### Step-recurrence constant, window maximum, and Lemma 3 -/

/-- Step-recurrence constant `C = 2 + 2 ∑_{k=3}^N ∑_{j=0}^k |α_{k,j}| k!` for truncation order
`N`. -/
def truncRecurrenceConst (N : ℕ) : ℝ :=
  2 + 2 * ∑ k ∈ Finset.Icc 3 N, ∑ j ∈ Finset.range (k + 1),
    |lagrangePolyCoeff k j| * (k.factorial : ℝ)

/-- Unfolding identity for `truncRecurrenceConst`. -/
theorem truncRecurrenceConst_def (N : ℕ) :
    truncRecurrenceConst N =
      2 + 2 * ∑ k ∈ Finset.Icc 3 N, ∑ j ∈ Finset.range (k + 1),
        |lagrangePolyCoeff k j| * (k.factorial : ℝ) := by rfl

/-- Lower bound `2 ≤ truncRecurrenceConst N` for every `N`. -/
theorem two_le_truncRecurrenceConst (N : ℕ) : 2 ≤ truncRecurrenceConst N := by
  rw [truncRecurrenceConst_def]
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 3 N, ∑ j ∈ Finset.range (k + 1),
      |lagrangePolyCoeff k j| * (k.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- Strict positivity `0 < truncRecurrenceConst N` for every `N`. -/
theorem truncRecurrenceConst_pos (N : ℕ) : 0 < truncRecurrenceConst N :=
  lt_of_lt_of_le (by norm_num) (two_le_truncRecurrenceConst N)

/-- Sliding window maximum `max { |a_{m - r}^n| : 2 ≤ r ≤ 2N + 2 }`. -/
def truncCoeffWindowMax (N n m : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc 2 (2 * N + 2)) (Finset.nonempty_Icc.mpr (by omega))
    fun r ↦ |vimTruncCoeff N n (m - r)|

/-- Unfolding identity for `truncCoeffWindowMax`. -/
theorem truncCoeffWindowMax_def (N n m : ℕ) :
    truncCoeffWindowMax N n m =
      Finset.sup' (Finset.Icc 2 (2 * N + 2)) (Finset.nonempty_Icc.mpr (by omega))
        fun r ↦ |vimTruncCoeff N n (m - r)| := by rfl

/-- Nonnegativity of `truncCoeffWindowMax N n m`. -/
theorem truncCoeffWindowMax_nonneg (N n m : ℕ) : 0 ≤ truncCoeffWindowMax N n m := by
  rw [truncCoeffWindowMax_def]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun r ↦ |vimTruncCoeff N n (m - r)|)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- Every shifted coefficient `|a_{m - r}^n|` with `2 ≤ r ≤ 2N + 2` is bounded by
`truncCoeffWindowMax N n m`. -/
theorem abs_vimTruncCoeff_sub_le_windowMax {N n m r : ℕ} (hr₁ : 2 ≤ r) (hr₂ : r ≤ 2 * N + 2) :
    |vimTruncCoeff N n (m - r)| ≤ truncCoeffWindowMax N n m := by
  rw [truncCoeffWindowMax_def]
  exact Finset.le_sup' (fun s ↦ |vimTruncCoeff N n (m - s)|) (Finset.mem_Icc.mpr ⟨hr₁, hr₂⟩)

/-- Upper bound for `truncCoeffWindowMax N n m` from a uniform bound on the window entries. -/
theorem truncCoeffWindowMax_le_of_forall {N n m : ℕ} {B : ℝ}
    (h : ∀ r ∈ Finset.Icc 2 (2 * N + 2), |vimTruncCoeff N n (m - r)| ≤ B) :
    truncCoeffWindowMax N n m ≤ B := by
  rw [truncCoeffWindowMax_def]
  exact Finset.sup'_le _ _ h

private lemma prod_Icc_ge_sub_N_mul {N m k j : ℕ}
    (hm : 2 * N + 2 < m) (hk₁ : 3 ≤ k) (hk₂ : k ≤ N) (hj : j ≤ k) :
    ((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ) ≤
      ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ) := by
  have hsplit1 :
      ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ) =
        (∏ i ∈ Finset.Icc (m - k - j + 2) (m - j - 1), (i : ℝ)) * ((m - j : ℕ) : ℝ) := by
    have heq : m - j = (m - j - 1) + 1 := by omega
    conv_lhs => rw [heq]
    rw [Finset.prod_Icc_succ_top (by omega), ← heq]
  have hsplit2 :
      ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j - 1), (i : ℝ) =
        (∏ i ∈ Finset.Icc (m - k - j + 2) (m - j - 2), (i : ℝ)) * ((m - j - 1 : ℕ) : ℝ) := by
    have heq : m - j - 1 = (m - j - 2) + 1 := by omega
    conv_lhs => rw [heq]
    rw [Finset.prod_Icc_succ_top (by omega), ← heq]
  have hhead_ge_one : (1 : ℝ) ≤ ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j - 2), (i : ℝ) := by
    refine prod_ge_one_of_forall _ _ fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact_mod_cast (by omega : 1 ≤ i)
  have h1 : ((m - N : ℕ) : ℝ) ≤ ((m - j : ℕ) : ℝ) := by exact_mod_cast (by omega : m - N ≤ m - j)
  have h2 : ((m - N - 1 : ℕ) : ℝ) ≤ ((m - j - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - N - 1 ≤ m - j - 1)
  rw [hsplit1, hsplit2]
  calc
    ((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ)
        ≤ ((m - j : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = 1 * ((m - j - 1 : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) := by ring
    _ ≤ (∏ i ∈ Finset.Icc (m - k - j + 2) (m - j - 2), (i : ℝ)) *
          ((m - j - 1 : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhead_ge_one (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)

/-- Step-decay recurrence inequality (Lemma 3): for `1 ≤ N`, `2N + 2 < m`,
and all `n`, `|a_m^{n+1}| ≤ (C / ((m - N)(m - N - 1))) * max_{2 ≤ r ≤ 2N + 2} |a_{m - r}^n|`. -/
theorem abs_vimTruncCoeff_succ_le {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (hm : 2 * N + 2 < m) (n : ℕ) :
    |vimTruncCoeff N (n + 1) m| ≤
      (truncRecurrenceConst N / (((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ))) *
        truncCoeffWindowMax N n m := by
  let M : ℝ := truncCoeffWindowMax N n m
  let D : ℝ := ((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ)
  have hM : 0 ≤ M := truncCoeffWindowMax_nonneg N n m
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hhead :
      |-((vimTruncCoeff N n (m - 2) + vimTruncCoeff N n (m - 3)) /
          ((m : ℝ) * ((m : ℝ) - 1)))| ≤ (2 / D) * M := by
    have hm_den_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      nlinarith
    have hD_le : D ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      dsimp only [D]
      have h1 : ((m - N : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - N ≤ m)
      have h2 : ((m - N - 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        have hnat : ((m - N - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m - N - 1 ≤ m - 1)
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        linarith
      exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have ha2 : |vimTruncCoeff N n (m - 2)| ≤ M :=
      abs_vimTruncCoeff_sub_le_windowMax le_rfl (by omega)
    have ha3 : |vimTruncCoeff N n (m - 3)| ≤ M :=
      abs_vimTruncCoeff_sub_le_windowMax (by omega) (by omega)
    rw [abs_neg, abs_div, abs_of_pos hm_den_pos]
    calc
      |vimTruncCoeff N n (m - 2) + vimTruncCoeff N n (m - 3)| / ((m : ℝ) * ((m : ℝ) - 1))
          ≤ (|vimTruncCoeff N n (m - 2)| + |vimTruncCoeff N n (m - 3)|) /
              ((m : ℝ) * ((m : ℝ) - 1)) :=
            div_le_div_of_nonneg_right (abs_add_le _ _) hm_den_pos.le
      _ ≤ (2 * M) / D :=
            div_le_div₀ (by positivity) (by linarith) hD_pos hD_le
      _ = (2 / D) * M := by ring
  have htail :
      |∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            (vimTruncCoeff N n (m - j - k + 1) +
              (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
                (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))) *
            ((k.factorial : ℝ) /
              ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ))| ≤
        (2 * ∑ k ∈ Finset.Icc 3 N, ∑ j ∈ Finset.range (k + 1),
          |lagrangePolyCoeff k j| * (k.factorial : ℝ)) / D * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx1 : m - j - k + 1 = m - (j + k - 1) := by omega
    have hidx2 : m - j - k - 1 = m - (j + k + 1) := by omega
    have hidx3 : m - j - k - 2 = m - (j + k + 2) := by omega
    have hb1 : |vimTruncCoeff N n (m - j - k + 1)| ≤ M := by
      rw [hidx1]
      exact abs_vimTruncCoeff_sub_le_windowMax (by omega) (by omega)
    have hb2 : |vimTruncCoeff N n (m - j - k - 1)| ≤ M := by
      rw [hidx2]
      exact abs_vimTruncCoeff_sub_le_windowMax (by omega) (by omega)
    have hb3 : |vimTruncCoeff N n (m - j - k - 2)| ≤ M := by
      rw [hidx3]
      exact abs_vimTruncCoeff_sub_le_windowMax (by omega) (by omega)
    have hsmall_den : (2 : ℝ) ≤ ((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ) := by
      have ha : (2 : ℝ) ≤ ((m - j - k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ m - j - k + 1)
      have hb : (1 : ℝ) ≤ ((m - j - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ m - j - k)
      nlinarith
    have hsmall_pos : (0 : ℝ) < ((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ) := by
      linarith
    have hbracket :
        |vimTruncCoeff N n (m - j - k + 1) +
          (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
            (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))| ≤ 2 * M := by
      have hdiv_le :
          |(vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
            (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))| ≤ M := by
        rw [abs_div, abs_of_pos hsmall_pos]
        calc
          |vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)| /
              (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))
              ≤ (|vimTruncCoeff N n (m - j - k - 1)| + |vimTruncCoeff N n (m - j - k - 2)|) /
                  (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right (abs_add_le _ _) hsmall_pos.le
          _ ≤ (2 * M) / 2 :=
                div_le_div₀ (by positivity) (by linarith) (by norm_num) hsmall_den
          _ = M := by ring
      calc
        |vimTruncCoeff N n (m - j - k + 1) +
            (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
              (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))|
            ≤ |vimTruncCoeff N n (m - j - k + 1)| +
                |(vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
                  (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))| :=
              abs_add_le _ _
        _ ≤ M + M := add_le_add hb1 hdiv_le
        _ = 2 * M := by ring
    have hprod_ge : D ≤ ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ) :=
      prod_Icc_ge_sub_N_mul hm hk.1 hk.2 (by omega)
    have hfac_div :
        (k.factorial : ℝ) / ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ) ≤
          (k.factorial : ℝ) / D :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD_pos hprod_ge
    have hfac_pos :
        (0 : ℝ) < (k.factorial : ℝ) / ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (lt_of_lt_of_le hD_pos hprod_ge)
    rw [abs_mul, abs_mul, abs_of_pos hfac_pos]
    calc
      |lagrangePolyCoeff k j| *
          |vimTruncCoeff N n (m - j - k + 1) +
            (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
              (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))| *
          ((k.factorial : ℝ) / ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ))
          ≤ |lagrangePolyCoeff k j| * (2 * M) * ((k.factorial : ℝ) / D) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbracket (abs_nonneg _)) hfac_div
              (by positivity) (by positivity)
      _ = 2 * (|lagrangePolyCoeff k j| * (k.factorial : ℝ)) / D * M := by ring
  rw [vimTruncCoeff_succ_of_gt hN hm n]
  calc
    |-((vimTruncCoeff N n (m - 2) + vimTruncCoeff N n (m - 3)) /
          ((m : ℝ) * ((m : ℝ) - 1))) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            (vimTruncCoeff N n (m - j - k + 1) +
              (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
                (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))) *
            ((k.factorial : ℝ) /
              ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ))|
        ≤ |-((vimTruncCoeff N n (m - 2) + vimTruncCoeff N n (m - 3)) /
              ((m : ℝ) * ((m : ℝ) - 1)))| +
          |∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
            ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
              (vimTruncCoeff N n (m - j - k + 1) +
                (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
                  (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))) *
              ((k.factorial : ℝ) /
                ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ))| :=
          abs_add_le _ _
    _ ≤ (2 / D) * M +
          (2 * ∑ k ∈ Finset.Icc 3 N, ∑ j ∈ Finset.range (k + 1),
            |lagrangePolyCoeff k j| * (k.factorial : ℝ)) / D * M :=
          add_le_add hhead htail
    _ = (truncRecurrenceConst N / D) * M := by
          rw [truncRecurrenceConst_def]
          ring

/-- Existential form of Lemma 3: for every `1 ≤ N`, there exists `C > 0`
such that `|a_m^{n+1}| ≤ (C / ((m - N)(m - N - 1))) * max_{2 ≤ r ≤ 2N + 2} |a_{m - r}^n|` for all
`m > 2N + 2` and `n : ℕ`. -/
theorem exists_const_abs_vimTruncCoeff_succ_le {N : ℕ} (hN : 1 ≤ N) :
    ∃ C > 0, ∀ {m : ℕ}, 2 * N + 2 < m → ∀ n : ℕ,
      |vimTruncCoeff N (n + 1) m| ≤
        (C / (((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ))) * truncCoeffWindowMax N n m :=
  ⟨truncRecurrenceConst N, truncRecurrenceConst_pos N, fun hm n ↦ abs_vimTruncCoeff_succ_le hN hm n⟩

/-! ### Uniform boundedness of the truncated iterate coefficients (Lemmas 4 and 5) -/

/-- Lemma 4: for any `1 ≤ N` and `μ : ℕ`, the family `{|a_m^n| : m ≤ μ, n ∈ ℕ}` is bounded. -/
theorem exists_bound_vimTruncCoeff_of_le {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) :
    ∃ B > 0, ∀ n m : ℕ, m ≤ μ → |vimTruncCoeff N n m| ≤ B := by
  let S : Finset (ℕ × ℕ) := Finset.range (μ / 2 + 1) ×ˢ Finset.range (μ + 1)
  have hS : S.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩⟩
  let B : ℝ := max 1 (S.sup' hS fun p ↦ |vimTruncCoeff N p.1 p.2|)
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n m hm ↦ ?_⟩
  rcases le_or_gt m (2 * n + 1) with hle | hgt
  · rw [vimTruncCoeff_eq_airyCoeff_of_le hN n hle]
    exact (abs_airyCoeff_le_one m).trans (le_max_left _ _)
  · have hmem : (n, m) ∈ S := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact (Finset.le_sup' (fun p : ℕ × ℕ ↦ |vimTruncCoeff N p.1 p.2|) hmem).trans
      (le_max_right _ _)

/-- Lemma 5: for any `1 ≤ N`, the double sequence `{|a_m^n| : n, m ∈ ℕ}` is uniformly bounded. -/
theorem exists_uniform_bound_vimTruncCoeff {N : ℕ} (hN : 1 ≤ N) :
    ∃ B > 0, ∀ n m : ℕ, |vimTruncCoeff N n m| ≤ B := by
  let C : ℝ := truncRecurrenceConst N
  let μ : ℕ := 2 * N + 2 + Nat.ceil C
  obtain ⟨B, hB_pos, hB_le⟩ := exists_bound_vimTruncCoeff_of_le hN μ
  refine ⟨B, hB_pos, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro m
    rcases le_or_gt m μ with hm | hm
    · exact hB_le 0 m hm
    · rw [vimTruncCoeff_zero_of_pos (by omega : 0 < m) N, abs_zero]
      exact hB_pos.le
  | succ n ih =>
    intro m
    rcases le_or_gt m μ with hm | hm
    · exact hB_le (n + 1) m hm
    · have hm_gt : 2 * N + 2 < m := by omega
      have hwin : truncCoeffWindowMax N n m ≤ B :=
        truncCoeffWindowMax_le_of_forall fun r _ ↦ ih (m - r)
      have hD_pos : (0 : ℝ) < ((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hC_le_D : C ≤ ((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ) := by
        have hceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
        have h1 : (Nat.ceil C : ℝ) ≤ ((m - N : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil C ≤ m - N)
        have h2 : (1 : ℝ) ≤ ((m - N - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ m - N - 1)
        nlinarith
      have hfrac : C / (((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ)) ≤ 1 :=
        (div_le_one hD_pos).mpr hC_le_D
      calc
        |vimTruncCoeff N (n + 1) m|
            ≤ (C / (((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ))) * truncCoeffWindowMax N n m :=
              abs_vimTruncCoeff_succ_le hN hm_gt n
        _ ≤ 1 * B := mul_le_mul hfrac hwin (truncCoeffWindowMax_nonneg N n m) zero_le_one
        _ = B := one_mul B

/-! ### Step-factorial comparison bounds and series convergence (Lemmas 6 and 7) -/

private def stepPairProd (N k m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k,
    (((m - j * (2 * N + 2) - N : ℕ) : ℝ) * ((m - j * (2 * N + 2) - N - 1 : ℕ) : ℝ))

private lemma stepPairProd_pos {N k m : ℕ} (hm : (2 * N + 2) * k + 1 ≤ m) :
    0 < stepPairProd N k m := by
  unfold stepPairProd
  refine Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h1 : (2 * N + 2) * (j + 1) ≤ (2 * N + 2) * k := Nat.mul_le_mul_left _ (by omega)
  have h2 : (2 * N + 2) * (j + 1) = j * (2 * N + 2) + (2 * N + 2) := by ring
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

private lemma abs_vimTruncCoeff_le_mul_div_stepPairProd {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (hB_all : ∀ n m : ℕ, |vimTruncCoeff N n m| ≤ B) (k : ℕ) :
    ∀ {m : ℕ}, (2 * N + 2) * k + 1 ≤ m → ∀ n : ℕ,
      |vimTruncCoeff N n m| ≤
        B * (truncRecurrenceConst N ^ k / stepPairProd N k m) := by
  let C : ℝ := truncRecurrenceConst N
  have hC_pos : 0 < C := truncRecurrenceConst_pos N
  induction k with
  | zero =>
    intro m _ n
    rw [pow_zero]
    simp only [stepPairProd, Finset.range_zero, Finset.prod_empty, div_one, mul_one]
    exact hB_all n m
  | succ k ih =>
    intro m hm n
    have hm_gt : 2 * N + 2 < m := by
      have h1 : 2 * N + 2 ≤ (2 * N + 2) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      omega
    cases n with
    | zero =>
      rw [vimTruncCoeff_zero_of_pos (by omega : 0 < m) N, abs_zero]
      exact mul_nonneg hB (div_nonneg (pow_nonneg hC_pos.le _) (stepPairProd_pos hm).le)
    | succ n =>
      let P_shift : ℝ := ∏ j ∈ Finset.range k,
        (((m - (j + 1) * (2 * N + 2) - N : ℕ) : ℝ) *
          ((m - (j + 1) * (2 * N + 2) - N - 1 : ℕ) : ℝ))
      have hP_pos : 0 < P_shift := by
        dsimp only [P_shift]
        refine Finset.prod_pos fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have h1 : (2 * N + 2) * (j + 2) ≤ (2 * N + 2) * (k + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (2 * N + 2) * (j + 2) = (j + 1) * (2 * N + 2) + (2 * N + 2) := by ring
        exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hwin : truncCoeffWindowMax N n m ≤ B * (C ^ k / P_shift) := by
        refine truncCoeffWindowMax_le_of_forall fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        have hm'_ge : (2 * N + 2) * k + 1 ≤ m - r := by
          have hmul : (2 * N + 2) * (k + 1) = (2 * N + 2) * k + (2 * N + 2) := by ring
          omega
        have hprod_le : P_shift ≤ stepPairProd N k (m - r) := by
          dsimp only [P_shift, stepPairProd]
          suffices hgen : ∀ l : ℕ,
              (∏ j ∈ Finset.range l,
                  (((m - (j + 1) * (2 * N + 2) - N : ℕ) : ℝ) *
                    ((m - (j + 1) * (2 * N + 2) - N - 1 : ℕ) : ℝ))) ≤
                ∏ j ∈ Finset.range l,
                  (((m - r - j * (2 * N + 2) - N : ℕ) : ℝ) *
                    ((m - r - j * (2 * N + 2) - N - 1 : ℕ) : ℝ)) from hgen k
          intro l
          induction l with
          | zero => simp
          | succ k0 ihk =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have hshift : (k0 + 1) * (2 * N + 2) = k0 * (2 * N + 2) + (2 * N + 2) := by ring
            have h1 : ((m - (k0 + 1) * (2 * N + 2) - N : ℕ) : ℝ) ≤
                ((m - r - k0 * (2 * N + 2) - N : ℕ) : ℝ) := by
              exact_mod_cast
                (by omega : m - (k0 + 1) * (2 * N + 2) - N ≤ m - r - k0 * (2 * N + 2) - N)
            have h2 : ((m - (k0 + 1) * (2 * N + 2) - N - 1 : ℕ) : ℝ) ≤
                ((m - r - k0 * (2 * N + 2) - N - 1 : ℕ) : ℝ) := by
              exact_mod_cast
                (by omega : m - (k0 + 1) * (2 * N + 2) - N - 1 ≤ m - r - k0 * (2 * N + 2) - N - 1)
            exact mul_le_mul ihk
              (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (by positivity) (by positivity)
        calc
          |vimTruncCoeff N n (m - r)|
              ≤ B * (C ^ k / stepPairProd N k (m - r)) := ih hm'_ge n
          _ ≤ B * (C ^ k / P_shift) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (pow_nonneg hC_pos.le _) hP_pos hprod_le) hB
      have hprod_split :
          stepPairProd N (k + 1) m =
            (((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ)) * P_shift := by
        rw [stepPairProd, Finset.prod_range_succ']
        simp only [Nat.zero_mul, Nat.sub_zero, P_shift]
        ring
      calc
        |vimTruncCoeff N (n + 1) m|
            ≤ (C / (((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ))) * truncCoeffWindowMax N n m :=
              abs_vimTruncCoeff_succ_le hN hm_gt n
        _ ≤ (C / (((m - N : ℕ) : ℝ) * ((m - N - 1 : ℕ) : ℝ))) * (B * (C ^ k / P_shift)) :=
              mul_le_mul_of_nonneg_left hwin (by positivity)
        _ = B * (C ^ (k + 1) / stepPairProd N (k + 1) m) := by
              rw [hprod_split, pow_succ]
              ring

/-- Lemma 6 (`\label{comp1}`, step-factorial form): if `1 ≤ N`, `|a_m^n| ≤ B` uniformly with
`0 ≤ B`, and `m = (2N + 2)d + ρ` with `1 ≤ d` and `1 ≤ ρ ≤ 2N + 2`, then
`|a_m^n| ≤ ((N + 2) * B) * C^d / (m - N)\tilde{!}`. -/
theorem abs_vimTruncCoeff_le_stepFactorial {N d ρ m : ℕ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hρ₁ : 1 ≤ ρ) (hρ₂ : ρ ≤ 2 * N + 2)
    (hm : m = (2 * N + 2) * d + ρ) {B : ℝ} (hB : 0 ≤ B)
    (hB_all : ∀ n k : ℕ, |vimTruncCoeff N n k| ≤ B) (n : ℕ) :
    |vimTruncCoeff N n m| ≤
      (((N + 2 : ℕ) : ℝ) * B) *
        (truncRecurrenceConst N ^ d / (stepFactorial N (m - N) : ℝ)) := by
  let C : ℝ := truncRecurrenceConst N
  have hC_pos : 0 < C := truncRecurrenceConst_pos N
  have h1d : 2 * N + 2 ≤ (2 * N + 2) * d := Nat.le_mul_of_pos_right _ hd
  have hm_ge : (2 * N + 2) * d + 1 ≤ m := by omega
  have hmN : 1 ≤ m - N := by omega
  have hprod_pos : 0 < stepPairProd N d m := stepPairProd_pos hm_ge
  have hsf_le := stepFactorial_sub_le_mul_prod hN hd hρ₁ hρ₂ hm
  have hsf_pos : (0 : ℝ) < (stepFactorial N (m - N) : ℝ) := cast_stepFactorial_pos hmN
  have hbase := abs_vimTruncCoeff_le_mul_div_stepPairProd hN hB hB_all d hm_ge n
  have hdiv :
      (1 : ℝ) / stepPairProd N d m ≤ ((N + 2 : ℕ) : ℝ) / (stepFactorial N (m - N) : ℝ) := by
    rw [div_le_div_iff₀ hprod_pos hsf_pos, one_mul]
    exact hsf_le
  calc
    |vimTruncCoeff N n m|
        ≤ B * (C ^ d / stepPairProd N d m) := hbase
    _ = (B * C ^ d) * ((1 : ℝ) / stepPairProd N d m) := by ring
    _ ≤ (B * C ^ d) * (((N + 2 : ℕ) : ℝ) / (stepFactorial N (m - N) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (mul_nonneg hB (pow_nonneg hC_pos.le d))
    _ = (((N + 2 : ℕ) : ℝ) * B) * (C ^ d / (stepFactorial N (m - N) : ℝ)) := by ring

/-- Lemma 6 (`\label{comp1}`, real-exponent comparison form): for every `m > 2N + 2` (`1 ≤ N`),
`|a_m^n| ≤ ((N + 2) * B) * C^{m / (2N + 2)} / (m - N)\tilde{!}`. -/
theorem abs_vimTruncCoeff_le_rpow_div_stepFactorial {N m : ℕ}
    (hN : 1 ≤ N) (hm : 2 * N + 2 < m) {B : ℝ} (hB : 0 ≤ B)
    (hB_all : ∀ n k : ℕ, |vimTruncCoeff N n k| ≤ B) (n : ℕ) :
    |vimTruncCoeff N n m| ≤
      (((N + 2 : ℕ) : ℝ) * B) *
        (truncRecurrenceConst N ^ ((m : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) /
          (stepFactorial N (m - N) : ℝ)) := by
  let S : ℕ := 2 * N + 2
  let d : ℕ := (m - 1) / S
  let ρ : ℕ := (m - 1) % S + 1
  have hm1 : 1 ≤ m := by omega
  have hdm : d * (2 * N + 2) + (m - 1) % S = m - 1 := Nat.div_add_mod' (m - 1) S
  have hcomm : (2 * N + 2) * d = d * (2 * N + 2) := Nat.mul_comm S d
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hρ₁ : 1 ≤ ρ := by omega
  have hρ₂ : ρ ≤ 2 * N + 2 := by
    have hmod := Nat.mod_lt (m - 1) (by omega : 0 < S)
    dsimp only [ρ, S] at hmod ⊢
    omega
  have hm_eq : m = (2 * N + 2) * d + ρ := by
    calc
      m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      _ = d * (2 * N + 2) + ρ := by
        rw [← hdm]
        dsimp only [ρ, S]
        ring
      _ = (2 * N + 2) * d + ρ := by rw [hcomm]
  let C : ℝ := truncRecurrenceConst N
  have hC1 : 1 ≤ C := le_trans (by norm_num) (two_le_truncRecurrenceConst N)
  have hd_le_rpow : C ^ d ≤ C ^ ((m : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast C d]
    refine Real.rpow_le_rpow_of_exponent_le hC1 ?_
    have hS_pos : (0 : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hS_pos]
    have hnat : d * (2 * N + 2) ≤ m := by omega
    exact_mod_cast hnat
  have hsf_pos : (0 : ℝ) < (stepFactorial N (m - N) : ℝ) := cast_stepFactorial_pos (by omega)
  calc
    |vimTruncCoeff N n m|
        ≤ (((N + 2 : ℕ) : ℝ) * B) * (C ^ d / (stepFactorial N (m - N) : ℝ)) :=
          abs_vimTruncCoeff_le_stepFactorial hN hd hρ₁ hρ₂ hm_eq hB hB_all n
    _ ≤ (((N + 2 : ℕ) : ℝ) * B) *
          (C ^ ((m : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) / (stepFactorial N (m - N) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hd_le_rpow hsf_pos.le) (by positivity)

/-- Lemma 7: convergence of the comparison series
`∑_{m ≥ 2N + 2} C^{m / (2N + 2)} / (m - N)\tilde{!}` for every `C > 0`. -/
theorem summable_trunc_comparison (N : ℕ) {C : ℝ} (hC : 0 < C) :
    Summable (fun k : ℕ ↦
      C ^ (((k + (2 * N + 2) : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) /
        (stepFactorial N (k + (2 * N + 2) - N) : ℝ)) :=
  summable_rpow_div_stepFactorial_of_pos N hC

/-! ### Uniform convergence of the truncated VIM iterates (Theorem 2) -/

private lemma summable_pow_div_half_factorial_trunc (c : ℝ) :
    Summable (fun k : ℕ ↦ c ^ k / ((k / 2).factorial : ℝ)) := by
  have he : Summable (fun k : ℕ ↦ c ^ (2 * k) / (((2 * k) / 2).factorial : ℝ)) := by
    refine (Real.summable_pow_div_factorial (c ^ 2)).congr fun k ↦ ?_
    have hdiv : 2 * k / 2 = k := by omega
    rw [hdiv, pow_mul]
  have ho : Summable (fun k : ℕ ↦ c ^ (2 * k + 1) / (((2 * k + 1) / 2).factorial : ℝ)) := by
    refine ((Real.summable_pow_div_factorial (c ^ 2)).mul_left c).congr fun k ↦ ?_
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv, pow_succ c (2 * k), pow_mul c 2 k]
    ring
  exact he.even_add_odd ho

private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Filter.Tendsto (fun K : ℕ ↦ ∑' k : ℕ, f (k + K)) Filter.atTop (nhds 0) := by
  have hpart : Filter.Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range K, f i)
      Filter.atTop (nhds (∑' i : ℕ, f i)) :=
    hf.hasSum_iff_tendsto_nat.mp hf.hasSum
  have heq : (fun K : ℕ ↦ ∑' k : ℕ, f (k + K)) =
      fun K : ℕ ↦ (∑' i : ℕ, f i) - ∑ i ∈ Finset.range K, f i := by
    ext K
    linarith [hf.sum_add_tsum_nat_add K]
  rw [heq]
  have hsub : Filter.Tendsto (fun K : ℕ ↦ (∑' i : ℕ, f i) - ∑ i ∈ Finset.range K, f i)
      Filter.atTop (nhds ((∑' i : ℕ, f i) - ∑' i : ℕ, f i)) :=
    tendsto_const_nhds.sub hpart
  simpa only [sub_self] using hsub

/-- Uniform convergence of the truncated spatial VIM iterates `φ_n(r)` to `airyProfile r` on
`[-R, R]` for every `1 ≤ N` and `0 < R` (spatial component of Theorem 2). -/
theorem tendstoUniformlyOn_vimTruncProfileIter {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (vimTruncProfileIter N) airyProfile Filter.atTop (Set.Icc (-R) R) := by
  obtain ⟨B, hB_pos, hB_all⟩ := exists_uniform_bound_vimTruncCoeff hN
  let C : ℝ := truncRecurrenceConst N
  have hC_pos : 0 < C := truncRecurrenceConst_pos N
  let M₀ : ℝ := ((N + 2 : ℕ) : ℝ) * B
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  let g₁ : ℕ → ℝ := fun k ↦
    M₀ * (C ^ (((k + (2 * N + 2) : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) * R ^ (k + (2 * N + 2)) /
      (stepFactorial N (k + (2 * N + 2) - N) : ℝ))
  let g₂ : ℕ → ℝ := fun m ↦ (2 * R) ^ m / ((m / 2).factorial : ℝ)
  have hg₁_sum : Summable g₁ :=
    (summable_rpow_mul_pow_div_stepFactorial_shift N hC_pos.le hR.le).mul_left M₀
  have hg₂_sum : Summable g₂ := summable_pow_div_half_factorial_trunc (2 * R)
  have ht₁ : Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℕ, g₁ (k + 2 * (n - (N + 1)) + 2))
      Filter.atTop (nhds 0) := by
    have hshift :
        (fun n : ℕ ↦ ∑' k : ℕ, g₁ (k + 2 * (n - (N + 1)) + 2)) =
          (fun K : ℕ ↦ ∑' k : ℕ, g₁ (k + K)) ∘ fun n : ℕ ↦ 2 * (n - (N + 1)) + 2 := by
      ext n
      simp only [Function.comp_def, Nat.add_assoc]
    rw [hshift]
    refine (tendsto_tsum_tail_zero hg₁_sum).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + (N + 1), fun n hn ↦ by omega⟩
  have ht₂ : Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℕ, g₂ (k + (2 * n + 2)))
      Filter.atTop (nhds 0) := by
    have hshift :
        (fun n : ℕ ↦ ∑' k : ℕ, g₂ (k + (2 * n + 2))) =
          (fun K : ℕ ↦ ∑' k : ℕ, g₂ (k + K)) ∘ fun n : ℕ ↦ 2 * n + 2 := rfl
    rw [hshift]
    refine (tendsto_tsum_tail_zero hg₂_sum).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun n hn ↦ by omega⟩
  have ht_tot : Filter.Tendsto
      (fun n : ℕ ↦ (∑' k : ℕ, g₁ (k + 2 * (n - (N + 1)) + 2)) +
        ∑' k : ℕ, g₂ (k + (2 * n + 2)))
      Filter.atTop (nhds 0) := by
    simpa using ht₁.add ht₂
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (ht_tot.eventually (gt_mem_nhds hε))
  rw [Filter.eventually_atTop]
  refine ⟨max (N + 1) K₀, fun n hn r hr ↦ ?_⟩
  have hn_N : N + 1 ≤ n := le_of_max_le_left hn
  have hn_K : K₀ ≤ n := le_of_max_le_right hn
  have hr_abs : |r| ≤ R := abs_le.mpr hr
  have hsum_vim : Summable (fun m : ℕ ↦ vimTruncCoeff N n m * r ^ m) :=
    (hasSum_vimTruncCoeff N n r).summable
  have hsum_airy : Summable (fun m : ℕ ↦ airyCoeff m * r ^ m) :=
    summable_airyCoeff_mul_pow r
  have hsplit_diff :
      vimTruncProfileIter N n r - airyProfile r =
        (∑' k : ℕ, vimTruncCoeff N n (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))) -
          ∑' k : ℕ, airyCoeff (k + (2 * n + 2)) * r ^ (k + (2 * n + 2)) := by
    rw [vimTruncProfileIter_eq_tsum N n r, airyProfile_def r,
      ← hsum_vim.sum_add_tsum_nat_add (2 * n + 2), ← hsum_airy.sum_add_tsum_nat_add (2 * n + 2)]
    have hpref :
        (∑ m ∈ Finset.range (2 * n + 2), vimTruncCoeff N n m * r ^ m) =
          ∑ m ∈ Finset.range (2 * n + 2), airyCoeff m * r ^ m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [vimTruncCoeff_eq_airyCoeff_of_le hN n (by omega)]
    rw [hpref]
    ring
  have hbound1 :
      |∑' k : ℕ, vimTruncCoeff N n (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))| ≤
        ∑' k : ℕ, g₁ (k + 2 * (n - (N + 1)) + 2) := by
    have hterm_le : ∀ k : ℕ,
        ‖vimTruncCoeff N n (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))‖ ≤
          g₁ (k + 2 * (n - (N + 1)) + 2) := by
      intro k
      have hm_eq : k + (2 * n + 2) = (k + 2 * (n - (N + 1)) + 2) + (2 * N + 2) := by omega
      have hm_gt : 2 * N + 2 < k + (2 * n + 2) := by omega
      have hrpow_nn : 0 ≤ C ^ (((k + (2 * n + 2) : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) :=
        Real.rpow_nonneg hC_pos.le _
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |vimTruncCoeff N n (k + (2 * n + 2))| * |r| ^ (k + (2 * n + 2))
            ≤ (M₀ * (C ^ (((k + (2 * n + 2) : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) /
                (stepFactorial N (k + (2 * n + 2) - N) : ℝ))) * R ^ (k + (2 * n + 2)) :=
              mul_le_mul (abs_vimTruncCoeff_le_rpow_div_stepFactorial hN hm_gt hB_pos.le hB_all n)
                (pow_le_pow_left₀ (abs_nonneg r) hr_abs _) (pow_nonneg (abs_nonneg r) _)
                (mul_nonneg hM₀ (div_nonneg hrpow_nn (Nat.cast_nonneg _)))
        _ = g₁ (k + 2 * (n - (N + 1)) + 2) := by
              dsimp only [g₁]
              rw [hm_eq]
              ring
    have hg₁_tail_sum : Summable (fun k : ℕ ↦ g₁ (k + 2 * (n - (N + 1)) + 2)) := by
      have h1 := (summable_nat_add_iff (2 * (n - (N + 1)) + 2)).mpr hg₁_sum
      refine h1.congr fun k ↦ ?_
      simp only [Nat.add_assoc]
    have hnorm_sum : Summable (fun k : ℕ ↦
        ‖vimTruncCoeff N n (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hg₁_tail_sum
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hterm_le hg₁_tail_sum)
  have hbound2 :
      |∑' k : ℕ, airyCoeff (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))| ≤
        ∑' k : ℕ, g₂ (k + (2 * n + 2)) := by
    have hterm_le : ∀ k : ℕ,
        ‖airyCoeff (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))‖ ≤ g₂ (k + (2 * n + 2)) := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |airyCoeff (k + (2 * n + 2))| * |r| ^ (k + (2 * n + 2))
            ≤ ((2 : ℝ) ^ (k + (2 * n + 2)) / (((k + (2 * n + 2)) / 2).factorial : ℝ)) *
                R ^ (k + (2 * n + 2)) :=
              mul_le_mul (abs_airyCoeff_le_pow_div_factorial _)
                (pow_le_pow_left₀ (abs_nonneg r) hr_abs _) (pow_nonneg (abs_nonneg r) _)
                (by positivity)
        _ = g₂ (k + (2 * n + 2)) := by
              dsimp only [g₂]
              rw [mul_pow]
              ring
    have hg₂_tail_sum : Summable (fun k : ℕ ↦ g₂ (k + (2 * n + 2))) :=
      (summable_nat_add_iff (2 * n + 2)).mpr hg₂_sum
    have hnorm_sum : Summable (fun k : ℕ ↦
        ‖airyCoeff (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hg₂_tail_sum
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hterm_le hg₂_tail_sum)
  rw [Real.dist_eq, abs_sub_comm, hsplit_diff]
  calc
    |(∑' k : ℕ, vimTruncCoeff N n (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))) -
        ∑' k : ℕ, airyCoeff (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))|
        ≤ |∑' k : ℕ, vimTruncCoeff N n (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))| +
            |∑' k : ℕ, airyCoeff (k + (2 * n + 2)) * r ^ (k + (2 * n + 2))| :=
          abs_sub _ _
    _ ≤ (∑' k : ℕ, g₁ (k + 2 * (n - (N + 1)) + 2)) + ∑' k : ℕ, g₂ (k + (2 * n + 2)) :=
          add_le_add hbound1 hbound2
    _ < ε := hK₀ n hn_K

/-- Theorem 2: for every `1 ≤ N` and `0 < R`, the truncated-multiplier
VIM iterates `u_n(r, t)` converge uniformly to `kleinGordonSol r t` on `[-R, R] × ℝ`. -/
theorem tendstoUniformlyOn_vimTruncIter {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ vimTruncIter N n p.1 p.2)
      (fun p : ℝ × ℝ ↦ kleinGordonSol p.1 p.2)
      Filter.atTop (Set.Icc (-R) R ×ˢ Set.univ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  have hprof := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_vimTruncProfileIter hN hR)
  intro ε hε
  filter_upwards [hprof ε hε] with n hn ⟨r, t⟩ hp
  have hdist : dist (kleinGordonSol r t) (vimTruncIter N n r t) =
      dist (airyProfile r) (vimTruncProfileIter N n r) := by
    rw [kleinGordonSol_def, vimTruncIter_eq_exp_mul_profile, Complex.dist_eq, Real.dist_eq,
      ← mul_sub, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hdist]
  exact hn r hp.1

/-! ### Counterexamples for `README.md#formalization-notes` -/

/-- Counterexample showing Theorem 2 fails at `N = 0`: `u_n(r, t) = exp(i t)` for all `n`, whereas
`kleinGordonSol r t` is not spatially constant on `[-1, 1] × ℝ`. -/
theorem exists_counterexample_theorem2_zero :
    (∀ (n : ℕ) (r t : ℝ), vimTruncIter 0 n r t = Complex.exp (Complex.I * (t : ℂ))) ∧
      ¬ TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ vimTruncIter 0 n p.1 p.2)
        (fun p : ℝ × ℝ ↦ kleinGordonSol p.1 p.2)
        Filter.atTop (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) := by
  refine ⟨vimTruncIter_zero_left, fun hconv ↦ ?_⟩
  have hconst_lim : ∀ r ∈ Set.Icc (-1 : ℝ) 1, airyProfile r = 1 := by
    intro r hr
    have huniq := hconv.tendsto_at (Set.mk_mem_prod hr (Set.mem_univ (0 : ℝ)))
    have hseq : (fun n : ℕ ↦ vimTruncIter 0 n r 0) = fun _ ↦ (1 : ℂ) := by
      ext n
      simp [vimTruncIter_zero_left]
    rw [hseq] at huniq
    have heq1 : kleinGordonSol r 0 = 1 := tendsto_nhds_unique huniq tendsto_const_nhds
    have hcast : (airyProfile r : ℂ) = (1 : ℂ) := by
      simpa [kleinGordonSol_def] using heq1
    exact Complex.ofReal_injective hcast
  have hev : airyProfile =ᶠ[nhds (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    exact hconst_lim r (Set.Ioo_subset_Icc_self hr)
  have hd2_zero : deriv (deriv airyProfile) 0 = 0 := by
    have hd1 : deriv airyProfile =ᶠ[nhds (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      refine (hev.deriv).trans ?_
      filter_upwards with x
      simp
    rw [hd1.deriv_eq]
    simp
  have hres := airyResidual_airyProfile 0
  rw [airyResidual_def, hd2_zero, airyProfile_zero] at hres
  norm_num at hres

/-- Concrete counterexample for the step-factorial pair-product inequality in Lemma 6: for `N =
1`, `d = 1`, `ρ = 4`, `m = 8`, `(8 - 1)\tilde{!} = 126 > 42`. -/
theorem stepFactorial_comp1_counterexample :
    stepFactorial 1 (8 - 1) = 126 ∧
      (8 - 1) * (8 - 1 - 1) = 42 ∧
      (8 - 1) * (8 - 1 - 1) < stepFactorial 1 (8 - 1) := by
  have h3 : stepFactorial 1 3 = 3 := stepFactorial_of_le (by omega)
  have h7 : stepFactorial 1 7 = 7 * 6 * stepFactorial 1 3 := stepFactorial_of_gt (by omega)
  rw [h3] at h7
  rw [show 8 - 1 = 7 by rfl]
  omega

/-- Concrete counterexample for the ratio inequality in the proof of Lemma 7:
for `N = 1` and `k = 6`, `(1 / 7\tilde{!}) / (1 / 6\tilde{!}) = 60 / 126 > 1 / 7`. -/
theorem stepFactorial_comp2_ratio_counterexample :
    stepFactorial 1 6 = 60 ∧
      stepFactorial 1 7 = 126 ∧
      (1 : ℝ) / (6 + 1 : ℝ) <
        ((1 : ℝ) / (stepFactorial 1 (6 + 1) : ℝ)) / ((1 : ℝ) / (stepFactorial 1 6 : ℝ)) := by
  have h2 : stepFactorial 1 2 = 2 := stepFactorial_of_le (by omega)
  have h3 : stepFactorial 1 3 = 3 := stepFactorial_of_le (by omega)
  have h6 : stepFactorial 1 6 = 6 * 5 * stepFactorial 1 2 := stepFactorial_of_gt (by omega)
  have h7 : stepFactorial 1 7 = 7 * 6 * stepFactorial 1 3 := stepFactorial_of_gt (by omega)
  rw [h2] at h6
  rw [h3] at h7
  refine ⟨by omega, by omega, ?_⟩
  rw [show 6 + 1 = 7 by rfl, h6, h7]
  norm_num

end Papers.arxiv_2407_14423

end
