module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_1$", arXiv:2401.05677v1, https://arxiv.org/abs/2401.05677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05677.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Basic Properties of the Discrete Appell Functions

Specializations, convergence analysis, difference and difference-differential equations, and
Humbert degeneration limits for the two discrete Appell functions $\mathcal{F}_1^{(1)}$ and
$\mathcal{F}_1^{(2)}$.

## Main declarations

- Specializations to `Hypergeometric.appellF1` and `Hypergeometric.kampeDeFeriet`:
  `discreteAppell1_zero_zero`, `discreteAppell1_one_zero`, `discreteAppell1_zero_one`,
  `discreteAppell1_one_one`, `discreteAppell2_zero`, `discreteAppell2_one`,
  `discreteAppell1_eq_k`, `discreteAppell1_eq_t`.
- Convergence counterexamples and sharp convergence theorems:
  `discreteAppell1_not_summable_counterexample`, `discreteAppell2_not_summable_counterexample`,
  `discreteAppell1_summable_of_nat`, `discreteAppell2_summable_of_nat`,
  `discreteAppell1_summable_of_neg_nat_a`, `discreteAppell1_summable_of_neg_nat_b`,
  `discreteAppell2_summable_of_neg_nat_a`, `discreteAppell1_summable_of_zero_zero`,
  `discreteAppell2_summable_of_zero`.
- Difference equations for $\mathcal{F}_1^{(1)}$: `thetaOp_falling`,
  `discreteAppell1_diffEq_one`, `discreteAppell1_diffEq_two`, `discreteAppell1_diffEq_three`.
- Difference-differential and differential equations for $\mathcal{F}_1^{(2)}$:
  `discreteAppell2_diffEq_one_literal_counterexample`,
  `discreteAppell2_diffEq_two_literal_counterexample`, `discreteAppell2_diffEq_one`,
  `discreteAppell2_diffEq_two`, `discreteAppell2_diffEq_three`.
- Degeneration limits to discrete Humbert functions: `tendsto_pow_mul_pochhammer_inv`,
  `tendsto_discreteAppell1_humbertPhi1`–`tendsto_discreteAppell1_humbertPhi3`,
  `tendsto_discreteAppell2_humbertPhi1`–`tendsto_discreteAppell2_humbertPhi3`.

## Source correspondence

Corresponds to Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function $F_1$*
(`arXiv:2401.05677v1`), `main.tex`:
- Section 3 (`main.tex:152–262`, `main.tex:407–421`): specializations (`main.tex:153–185`),
  convergence analysis (`main.tex:186–207`), eigenvalue identity (`main.tex:211–220`), difference
  equations (3.13) (`main.tex:236–237`), (3.14) (`main.tex:241–242`), and third difference
  equation (3.18) (`main.tex:258–260`), and Humbert degenerations (`main.tex:408–421`).
- Section 7 (`main.tex:763–801`): specializations (`main.tex:763–771`), Humbert degenerations
  (`main.tex:780–787`), and equations (7.6)–(7.8) (`main.tex:790–799`).
- Section 8 (`main.tex:1009–1017`): equal-step and equal-variable specializations.

## Formalization notes

See `Papers/arxiv_2401_05677/README.md` (`## Formalization Notes`):
- Convergence domain (`main.tex:186–207`, item 1): the non-terminating convergence claim for
  general $t_1, t_2 \in \mathbb{C}$ with $k_1, k_2 \ge 1$ is refuted by
  `discreteAppell1_not_summable_counterexample` and `discreteAppell2_not_summable_counterexample`,
  and sharply repaired in the terminating discrete and $k = 0$ regimes.
- Difference-differential equations (`main.tex:790–791`, item 3): the extraneous factor $k$ in
  eqs. (7.6) and (7.7) is refuted at $k = 2$ by `discreteAppell2_diffEq_one_literal_counterexample`
  and `discreteAppell2_diffEq_two_literal_counterexample`, and sharply repaired in
  `discreteAppell2_diffEq_one` and `discreteAppell2_diffEq_two`.
-/

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2401_05677

public section

/-! ### 1. Special cases of `\mathcal{F}_1^{(1)}` and `\mathcal{F}_1^{(2)}` -/

private lemma pochhammer_eq_eval (u : ℂ) (n : ℕ) :
    pochhammer u n = (ascPochhammer ℂ n).eval u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, ih, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]

/-- For `k₁ = 0, k₂ = 0`, `\mathcal{F}_1^{(1)}` reduces to the classical Appell function `F_1`. -/
theorem discreteAppell1_zero_zero (a b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ 0 0 x y = Hypergeometric.appellF1 a b₁ b₂ c x y := by
  rw [discreteAppell1_def, Hypergeometric.appellF1_eq_tsum_prod]
  congr 1; ext ⟨m, n⟩
  rw [discreteAppell1Term_def, Hypergeometric.appellF1Coeff_apply]
  simp only [mul_zero, pow_zero, pochhammer_eq_eval, ascPochhammer_zero,
    Polynomial.eval_one, mul_one]
  ring

/-- For `k₁ = 1, k₂ = 0`, `\mathcal{F}_1^{(1)}` coincides with a Kampé de Fériet function
at `(-x, y)`. -/
theorem discreteAppell1_one_zero (a b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ 1 0 x y =
      Hypergeometric.kampeDeFeriet ![a] ![b₁, -t₁] ![b₂] ![c] ![] ![] (-x) y := by
  rw [discreteAppell1_def, Hypergeometric.kampeDeFeriet_def]
  congr 1; ext ⟨m, n⟩
  rw [discreteAppell1Term_def, Hypergeometric.kampeDeFerietCoeff_def]
  simp only [mul_one, mul_zero, pow_zero, pochhammer_eq_eval, ascPochhammer_zero,
    Polynomial.eval_one, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, neg_pow x m, mul_one]
  ring

/-- For `k₁ = 0, k₂ = 1`, `\mathcal{F}_1^{(1)}` coincides with a Kampé de Fériet function
at `(x, -y)`. -/
theorem discreteAppell1_zero_one (a b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ 0 1 x y =
      Hypergeometric.kampeDeFeriet ![a] ![b₁] ![b₂, -t₂] ![c] ![] ![] x (-y) := by
  rw [discreteAppell1_def, Hypergeometric.kampeDeFeriet_def]
  congr 1; ext ⟨m, n⟩
  rw [discreteAppell1Term_def, Hypergeometric.kampeDeFerietCoeff_def]
  simp only [mul_one, mul_zero, pow_zero, pochhammer_eq_eval, ascPochhammer_zero,
    Polynomial.eval_one, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, neg_pow y n, mul_one]
  ring

/-- For `k₁ = 1, k₂ = 1`, `\mathcal{F}_1^{(1)}` coincides with a Kampé de Fériet function
at `(-x, -y)`. -/
theorem discreteAppell1_one_one (a b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ 1 1 x y =
      Hypergeometric.kampeDeFeriet ![a] ![b₁, -t₁] ![b₂, -t₂] ![c] ![] ![] (-x) (-y) := by
  rw [discreteAppell1_def, Hypergeometric.kampeDeFeriet_def]
  congr 1; ext ⟨m, n⟩
  rw [discreteAppell1Term_def, Hypergeometric.kampeDeFerietCoeff_def]
  simp only [mul_one, pochhammer_eq_eval, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, neg_pow x m, neg_pow y n, mul_one]
  ring

/-- For `k = 0`, `\mathcal{F}_1^{(2)}` reduces to the classical Appell function `F_1`. -/
theorem discreteAppell2_zero (a b₁ b₂ c t x y : ℂ) :
    discreteAppell2 a b₁ b₂ c t 0 x y = Hypergeometric.appellF1 a b₁ b₂ c x y := by
  rw [discreteAppell2_def, Hypergeometric.appellF1_eq_tsum_prod]
  congr 1; ext ⟨m, n⟩
  rw [discreteAppell2Term_def, Hypergeometric.appellF1Coeff_apply]
  simp only [mul_zero, pow_zero, pochhammer_eq_eval, ascPochhammer_zero,
    Polynomial.eval_one, mul_one]
  ring

/-- For `k = 1`, `\mathcal{F}_1^{(2)}` coincides with a Kampé de Fériet function
at `(-x, -y)`. -/
theorem discreteAppell2_one (a b₁ b₂ c t x y : ℂ) :
    discreteAppell2 a b₁ b₂ c t 1 x y =
      Hypergeometric.kampeDeFeriet ![a, -t] ![b₁] ![b₂] ![c] ![] ![] (-x) (-y) := by
  rw [discreteAppell2_def, Hypergeometric.kampeDeFeriet_def]
  congr 1; ext ⟨m, n⟩
  rw [discreteAppell2Term_def, Hypergeometric.kampeDeFerietCoeff_def]
  simp only [mul_one, pochhammer_eq_eval, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, pow_add, neg_pow x m, neg_pow y n, mul_one]
  ring

/-- Equal-step specialization `k₁ = k₂ = k` of `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_eq_k (a b₁ b₂ c t₁ t₂ : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ k k x y =
      ∑' p : ℕ × ℕ,
        pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) *
          pochhammer (-t₁) (p.1 * k) * pochhammer (-t₂) (p.2 * k) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by
  rw [discreteAppell1_def]
  congr 1; ext ⟨m, n⟩
  rw [discreteAppell1Term_def, add_mul, pow_add]; ring

/-- Equal-variable specialization `t₁ = t₂ = t` of `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_eq_t (a b₁ b₂ c t : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t t k₁ k₂ x y =
      ∑' p : ℕ × ℕ,
        pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-t) (p.1 * k₁) * pochhammer (-t) (p.2 * k₂) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 := by
  rw [discreteAppell1_def]
  congr 1; ext ⟨m, n⟩; rw [discreteAppell1Term_def]

/-! ### 2. Convergence counterexamples and sharp convergence theorems -/

private lemma two_pow_le_factorial {m : ℕ} (hm : 4 ≤ m) : 2 ^ m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 2 ^ k * 2 ≤ k.factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ k.factorial * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + 1) * k.factorial := Nat.mul_comm _ _

private lemma not_summable_of_slice_eq {f : ℕ × ℕ → ℂ}
    (h : ∀ m : ℕ, f (m, 0) = (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((1 / 2 : ℂ) ^ m)) :
    ¬ Summable f := by
  intro hf
  have hsub : Summable (fun m : ℕ => f (m, 0)) :=
    hf.comp_injective fun _ _ hmn => congrArg Prod.fst hmn
  have htend : Tendsto (fun m : ℕ => ‖f (m, 0)‖) atTop (nhds 0) :=
    (hsub.tendsto_atTop_zero).norm.trans (by simp)
  rcases ((htend.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 4)).exists with
    ⟨m, hlt, hm⟩
  have hge : (1 : ℝ) ≤ ‖f (m, 0)‖ := by
    rw [h m, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf, one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact_mod_cast two_pow_le_factorial hm
  linarith

/-- Counterexample refuting the literal convergence claim for `\mathcal{F}_1^{(1)}` when
`t₁, t₂ ∈ ℂ` are arbitrary and `k₁, k₂ ≥ 1`: at `a = b₁ = b₂ = c = 1`, `t₁ = t₂ = -1`,
`k₁ = k₂ = 1`, `x = y = 1/2` (satisfying `‖x‖ < 1`, `‖y‖ < 1`, and `NonNegPole c`), the
`(m, 0)`-th term has norm `m! / 2^m ≥ 1` for `m ≥ 4`, so the series is not summable. -/
theorem discreteAppell1_not_summable_counterexample :
    ¬ Summable (discreteAppell1Term 1 1 1 1 (-1) (-1) 1 1 (1 / 2) (1 / 2)) := by
  refine not_summable_of_slice_eq fun m => ?_
  rw [discreteAppell1Term_def]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [add_zero, mul_one, pow_zero, pochhammer_zero, neg_neg,
    pochhammer_one_left, Nat.factorial_zero, Nat.cast_one]
  field_simp [hfac]

/-- Counterexample refuting the literal convergence claim for `\mathcal{F}_1^{(2)}` when
`t ∈ ℂ` is arbitrary and `k ≥ 1`: at `a = b₁ = b₂ = c = 1`, `t = -1`, `k = 1`, `x = y = 1/2`
(satisfying `‖x‖ < 1`, `‖y‖ < 1`, and `NonNegPole c`), the series is not summable. -/
theorem discreteAppell2_not_summable_counterexample :
    ¬ Summable (discreteAppell2Term 1 1 1 1 (-1) 1 (1 / 2) (1 / 2)) := by
  refine not_summable_of_slice_eq fun m => ?_
  rw [discreteAppell2Term_def]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [add_zero, mul_one, pow_zero, pochhammer_zero, neg_neg,
    pochhammer_one_left, Nat.factorial_zero, Nat.cast_one]
  field_simp [hfac]

/-- In the terminating discrete regime `t₁ = N₁, t₂ = N₂ ∈ ℕ` with `k₁, k₂ ≥ 1`, the series
defining `\mathcal{F}_1^{(1)}` has finite support and is therefore summable for all `x, y ∈ ℂ`. -/
theorem discreteAppell1_summable_of_nat (a b₁ b₂ c : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    Summable (discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y) :=
  summable_of_ne_finset_zero (s := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)) fun _ hp =>
    discreteAppell1Term_eq_zero_of_not_mem_box a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y hp

/-- In the terminating discrete regime `t = N ∈ ℕ` with `k ≥ 1`, the series defining
`\mathcal{F}_1^{(2)}` has finite support and is therefore summable for all `x, y ∈ ℂ`. -/
theorem discreteAppell2_summable_of_nat (a b₁ b₂ c : ℂ) (N : ℕ)
    {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    Summable (discreteAppell2Term a b₁ b₂ c (N : ℂ) k x y) :=
  summable_of_ne_finset_zero (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1)) fun _ hp =>
    discreteAppell2Term_eq_zero_of_not_mem_box a b₁ b₂ c le_rfl hk x y hp

/-- When `a = -M` (`M : ℕ`), the series defining `\mathcal{F}_1^{(1)}` has finite support
and is summable for all complex parameters `b₁, b₂, c, t₁, t₂, x, y` and all `k₁, k₂ : ℕ`. -/
theorem discreteAppell1_summable_of_neg_nat_a (b₁ b₂ c t₁ t₂ : ℂ) (M k₁ k₂ : ℕ) (x y : ℂ) :
    Summable (discreteAppell1Term (-(M : ℂ)) b₁ b₂ c t₁ t₂ k₁ k₂ x y) := by
  refine summable_of_ne_finset_zero (s := Finset.range (M + 1) ×ˢ Finset.range (M + 1)) fun p hp =>
    ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  simp [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero (by omega : M < p.1 + p.2)]

/-- When `b₁ = -M₁` and `b₂ = -M₂` (`M₁, M₂ : ℕ`), the series defining `\mathcal{F}_1^{(1)}`
has finite support and is summable for all complex parameters `a, c, t₁, t₂, x, y` and
`k₁, k₂ : ℕ`. -/
theorem discreteAppell1_summable_of_neg_nat_b (a c t₁ t₂ : ℂ) (M₁ M₂ k₁ k₂ : ℕ) (x y : ℂ) :
    Summable (discreteAppell1Term a (-(M₁ : ℂ)) (-(M₂ : ℂ)) c t₁ t₂ k₁ k₂ x y) := by
  refine summable_of_ne_finset_zero (s := Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1))
    fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with h1 | h2
  · simp [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero (by omega : M₁ < p.1)]
  · simp [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero (by omega : M₂ < p.2)]

/-- When `a = -M` (`M : ℕ`), the series defining `\mathcal{F}_1^{(2)}` has finite support
and is summable for all complex parameters `b₁, b₂, c, t, x, y` and all `k : ℕ`. -/
theorem discreteAppell2_summable_of_neg_nat_a (b₁ b₂ c t : ℂ) (M k : ℕ) (x y : ℂ) :
    Summable (discreteAppell2Term (-(M : ℂ)) b₁ b₂ c t k x y) := by
  refine summable_of_ne_finset_zero (s := Finset.range (M + 1) ×ˢ Finset.range (M + 1)) fun p hp =>
    ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  simp [discreteAppell2Term_def, pochhammer_neg_nat_eq_zero (by omega : M < p.1 + p.2)]

private lemma norm_pochhammer_div_le (u : ℂ) {v : ℂ} (hv : NonNegPole v) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖pochhammer u n / pochhammer v n‖ ≤ C * r ^ n := by
  have hr0 : 0 < r := by linarith
  have hdiff : 0 < r - 1 := by linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (max ‖v‖ ((‖u‖ + r * ‖v‖) / (r - 1)))
  have hJv : ‖v‖ < (J : ℝ) := lt_of_le_of_lt (le_max_left _ _) hJ
  have hJmul : ‖u‖ + r * ‖v‖ < (r - 1) * (J : ℝ) := by
    have := (div_lt_iff₀ hdiff).mp (lt_of_le_of_lt (le_max_right _ _) hJ)
    linarith
  let C : ℝ := 1 + ∑ k ∈ Finset.range (J + 1), ‖pochhammer u k / pochhammer v k‖ / r ^ k
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range (J + 1), ‖pochhammer u k / pochhammer v k‖ / r ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    dsimp only [C]; linarith
  refine ⟨C, hCpos, fun n => ?_⟩
  have hmain : ∀ m : ℕ, ‖pochhammer u m‖ ≤ C * r ^ m * ‖pochhammer v m‖ := by
    intro m
    induction m with
    | zero =>
      simp only [pochhammer_zero, norm_one, pow_zero, mul_one]
      have : 0 ≤ ∑ k ∈ Finset.range (J + 1), ‖pochhammer u k / pochhammer v k‖ / r ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      dsimp only [C]; linarith
    | succ m ih =>
      by_cases hm : m + 1 ≤ J
      · have hle := Finset.single_le_sum
          (f := fun k => ‖pochhammer u k / pochhammer v k‖ / r ^ k)
          (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
        have hle' : ‖pochhammer u (m + 1) / pochhammer v (m + 1)‖ / r ^ (m + 1) ≤ C := by
          dsimp only [C]; linarith
        have hdiv : ‖pochhammer u (m + 1)‖ / ‖pochhammer v (m + 1)‖ ≤ C * r ^ (m + 1) := by
          rw [← norm_div]; exact (div_le_iff₀ (pow_pos hr0 _)).mp hle'
        exact (div_le_iff₀ (norm_pos_iff.mpr (pochhammer_ne_zero hv (m + 1)))).mp hdiv
      · have hJm : (J : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : J ≤ m)
        have hvm_low : (m : ℝ) - ‖v‖ ≤ ‖v + (m : ℂ)‖ := by
          have htri : ‖(m : ℂ)‖ ≤ ‖v + (m : ℂ)‖ + ‖v‖ := by
            calc ‖(m : ℂ)‖ = ‖(v + (m : ℂ)) - v‖ := by ring_nf
              _ ≤ ‖v + (m : ℂ)‖ + ‖v‖ := norm_sub_le _ _
          rw [Complex.norm_natCast] at htri; linarith
        have hum : ‖u + (m : ℂ)‖ ≤ ‖u‖ + (m : ℝ) := by
          calc ‖u + (m : ℂ)‖ ≤ ‖u‖ + ‖(m : ℂ)‖ := norm_add_le _ _
            _ = ‖u‖ + (m : ℝ) := by rw [Complex.norm_natCast]
        have hstep : ‖u + (m : ℂ)‖ ≤ r * ‖v + (m : ℂ)‖ := by nlinarith
        rw [pochhammer_succ_right, pochhammer_succ_right, norm_mul, norm_mul, pow_succ]
        calc ‖pochhammer u m‖ * ‖u + (m : ℂ)‖
            ≤ (C * r ^ m * ‖pochhammer v m‖) * (r * ‖v + (m : ℂ)‖) :=
              mul_le_mul ih hstep (norm_nonneg _) (by positivity)
          _ = C * (r ^ m * r) * (‖pochhammer v m‖ * ‖v + (m : ℂ)‖) := by ring
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (pochhammer_ne_zero hv n))).mpr (hmain n)

/-- Classical absolute convergence of `\mathcal{F}_1^{(1)}` in the `k₁ = k₂ = 0` regime (i.e.
the Appell function `F_1`): whenever `c ∉ -ℕ`, `‖x‖ < 1`, and `‖y‖ < 1`, the double series
is summable. -/
theorem discreteAppell1_summable_of_zero_zero (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c)
    (t₁ t₂ : ℂ) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (discreteAppell1Term a b₁ b₂ c t₁ t₂ 0 0 x y) := by
  let M : ℝ := max ‖x‖ ‖y‖
  have hM0 : 0 ≤ M := le_trans (norm_nonneg x) (le_max_left _ _)
  have hM1 : M < 1 := max_lt hx hy
  let r : ℝ := 1 + (1 - M) / 4
  have hr : 1 < r := by dsimp only [r]; linarith
  have hrM : r ^ 2 * M < 1 := by
    have hfac : (0 : ℝ) < 1 - M / 2 - M * (1 - M) / 16 := by nlinarith
    have hpos : (0 : ℝ) < (1 - M) * (1 - M / 2 - M * (1 - M) / 16) :=
      mul_pos (sub_pos.mpr hM1) hfac
    dsimp only [r]; linarith
  have hrx : r ^ 2 * ‖x‖ < 1 := by
    have : ‖x‖ ≤ M := le_max_left _ _; nlinarith
  have hry : r ^ 2 * ‖y‖ < 1 := by
    have : ‖y‖ ≤ M := le_max_right _ _; nlinarith
  have h1pole : NonNegPole 1 := nonNegPole_of_re_pos (by norm_num)
  obtain ⟨C₀, hC₀, hb₀⟩ := norm_pochhammer_div_le a hc hr
  obtain ⟨C₁, hC₁, hb₁⟩ := norm_pochhammer_div_le b₁ h1pole hr
  obtain ⟨C₂, hC₂, hb₂⟩ := norm_pochhammer_div_le b₂ h1pole hr
  have hdom : Summable (fun p : ℕ × ℕ =>
      (C₀ * C₁ * C₂) * ((r ^ 2 * ‖x‖) ^ p.1 * (r ^ 2 * ‖y‖) ^ p.2)) :=
    ((summable_geometric_of_lt_one (by positivity) hrx).mul_of_nonneg
      (summable_geometric_of_lt_one (by positivity) hry)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  refine Summable.of_norm_bounded hdom fun p => ?_
  have hterm :
      discreteAppell1Term a b₁ b₂ c t₁ t₂ 0 0 x y p =
        (pochhammer a (p.1 + p.2) / pochhammer c (p.1 + p.2)) *
          (pochhammer b₁ p.1 / pochhammer 1 p.1) *
          (pochhammer b₂ p.2 / pochhammer 1 p.2) * x ^ p.1 * y ^ p.2 := by
    rw [discreteAppell1Term_def]
    simp only [mul_zero, pow_zero, pochhammer_zero, pochhammer_one_left, mul_one]; ring
  rw [hterm, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hprod_le :
      ‖pochhammer a (p.1 + p.2) / pochhammer c (p.1 + p.2)‖ *
        ‖pochhammer b₁ p.1 / pochhammer 1 p.1‖ *
        ‖pochhammer b₂ p.2 / pochhammer 1 p.2‖ ≤
      (C₀ * r ^ (p.1 + p.2)) * (C₁ * r ^ p.1) * (C₂ * r ^ p.2) :=
    mul_le_mul (mul_le_mul (hb₀ (p.1 + p.2)) (hb₁ p.1) (norm_nonneg _) (by positivity))
      (hb₂ p.2) (norm_nonneg _) (by positivity)
  calc ‖pochhammer a (p.1 + p.2) / pochhammer c (p.1 + p.2)‖ *
        ‖pochhammer b₁ p.1 / pochhammer 1 p.1‖ *
        ‖pochhammer b₂ p.2 / pochhammer 1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2
      = (‖pochhammer a (p.1 + p.2) / pochhammer c (p.1 + p.2)‖ *
          ‖pochhammer b₁ p.1 / pochhammer 1 p.1‖ *
          ‖pochhammer b₂ p.2 / pochhammer 1 p.2‖) * (‖x‖ ^ p.1 * ‖y‖ ^ p.2) := by ring
    _ ≤ ((C₀ * r ^ (p.1 + p.2)) * (C₁ * r ^ p.1) * (C₂ * r ^ p.2)) *
          (‖x‖ ^ p.1 * ‖y‖ ^ p.2) := mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = (C₀ * C₁ * C₂) * ((r ^ 2 * ‖x‖) ^ p.1 * (r ^ 2 * ‖y‖) ^ p.2) := by
          rw [pow_add, mul_pow, mul_pow, pow_two, mul_pow, mul_pow]; ring

/-- In the classical regime `k = 0`, `\mathcal{F}_1^{(2)}` converges absolutely whenever
`c ∉ -ℕ`, `‖x‖ < 1`, and `‖y‖ < 1`. -/
theorem discreteAppell2_summable_of_zero (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c)
    (t : ℂ) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (discreteAppell2Term a b₁ b₂ c t 0 x y) := by
  have h := discreteAppell1_summable_of_zero_zero a b₁ b₂ hc t t hx hy
  refine h.congr fun p => ?_
  simp [discreteAppell1Term_def, discreteAppell2Term_def]

/-! ### 3. Difference equations for `\mathcal{F}_1^{(1)}` -/

private lemma nonNegPole_add_ne_zero {c : ℂ} (hc : NonNegPole c) (n : ℕ) :
    c + (n : ℂ) ≠ 0 :=
  fun h => nonNegPole_ne_neg_nat hc n (eq_neg_of_add_eq_zero_left h)

private lemma pochhammer_neg_mul_succ {N k : ℕ} (hle : k ≤ N) (m : ℕ) :
    pochhammer (-(N : ℂ)) ((m + 1) * k) =
      pochhammer (-(N : ℂ)) k * pochhammer (-((N - k : ℕ) : ℂ)) (m * k) := by
  have hm1 : (m + 1) * k = k + m * k := by ring
  have heq : -((N - k : ℕ) : ℂ) = -(N : ℂ) + (k : ℂ) := by rw [Nat.cast_sub hle]; ring
  rw [hm1, heq, pochhammer_add]

private lemma pochhammer_neg_mul_zero_of_ge {N k m : ℕ} (hle : k ≤ N) (hk : 0 < k) (hm : N ≤ m) :
    pochhammer (-(N : ℂ)) k * pochhammer (-((N - k : ℕ) : ℂ)) (m * k) = 0 := by
  rw [← pochhammer_neg_mul_succ hle m]
  have hgt : N < (m + 1) * k := by
    have : m + 1 ≤ (m + 1) * k := Nat.le_mul_of_pos_right _ hk
    omega
  exact pochhammer_neg_nat_eq_zero hgt

private lemma sum_box_eq_of_shift_fst (N₁ N₂ : ℕ) (f g : ℕ × ℕ → ℂ)
    (hf0 : ∀ n ∈ Finset.range (N₂ + 1), f (0, n) = 0)
    (hgN : ∀ n ∈ Finset.range (N₂ + 1), g (N₁, n) = 0)
    (hfg : ∀ m ∈ Finset.range N₁, ∀ n ∈ Finset.range (N₂ + 1), f (m + 1, n) = g (m, n)) :
    ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1), f p =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1), g p := by
  rw [Finset.sum_product, Finset.sum_product,
    Finset.sum_range_succ' _ N₁, Finset.sum_range_succ _ N₁,
    Finset.sum_eq_zero hf0, Finset.sum_eq_zero hgN, add_zero, add_zero]
  exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hfg m hm n hn

private lemma sum_box_eq_of_shift_snd (N₁ N₂ : ℕ) (f g : ℕ × ℕ → ℂ)
    (hf0 : ∀ m ∈ Finset.range (N₁ + 1), f (m, 0) = 0)
    (hgN : ∀ m ∈ Finset.range (N₁ + 1), g (m, N₂) = 0)
    (hfg : ∀ m ∈ Finset.range (N₁ + 1), ∀ n ∈ Finset.range N₂, f (m, n + 1) = g (m, n)) :
    ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1), f p =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1), g p := by
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_range_succ' _ N₂, Finset.sum_range_succ _ N₂,
    hf0 m hm, hgN m hm, add_zero, add_zero]
  exact Finset.sum_congr rfl fun n hn => hfg m hm n hn

private lemma sum_box_eq_of_cross_shift (N₁ N₂ : ℕ) (f g : ℕ × ℕ → ℂ)
    (hf0 : ∀ n ∈ Finset.range (N₂ + 1), f (0, n) = 0)
    (hfN : ∀ m ∈ Finset.range N₁, f (m + 1, N₂) = 0)
    (hg0 : ∀ m ∈ Finset.range N₁, g (m, 0) = 0)
    (hgN : ∀ n ∈ Finset.range (N₂ + 1), g (N₁, n) = 0)
    (hfg : ∀ m ∈ Finset.range N₁, ∀ n ∈ Finset.range N₂, f (m + 1, n) = g (m, n + 1)) :
    ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1), f p =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1), g p := by
  rw [Finset.sum_product, Finset.sum_product,
    Finset.sum_range_succ' _ N₁, Finset.sum_range_succ _ N₁,
    Finset.sum_eq_zero hf0, Finset.sum_eq_zero hgN, add_zero, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_range_succ _ N₂, Finset.sum_range_succ' _ N₂,
    hfN m hm, hg0 m hm, add_zero, add_zero]
  exact Finset.sum_congr rfl fun n hn => hfg m hm n hn

private lemma thetaOp_falling_nat (d : ℕ) (t : ℂ) :
    DiscreteDiff.discreteTheta (fun s => (-1 : ℂ) ^ d * pochhammer (-s) d) t =
      (d : ℂ) * ((-1 : ℂ) ^ d * pochhammer (-t) d) := by
  simpa only [pochhammer_eq_eval] using
    DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer d t

/-- Eigenvalue property of the discrete Euler operator `\Theta_t` on falling factorials
`(-1)^{nk} (-t)_{nk}`. -/
theorem thetaOp_falling (n k : ℕ) (t : ℂ) :
    DiscreteDiff.discreteTheta (fun s => (-1 : ℂ) ^ (n * k) * pochhammer (-s) (n * k)) t =
      (n * k : ℂ) * ((-1 : ℂ) ^ (n * k) * pochhammer (-t) (n * k)) := by
  simpa [Nat.cast_mul] using thetaOp_falling_nat (n * k) t

private lemma thetaOp_eq_finset_sum {α : Type*} (S : Finset α) (C : α → ℂ) (d : α → ℕ)
    (G : ℂ → ℂ) {N : ℕ}
    (hG : ∀ n ≤ N, G (n : ℂ) = ∑ p ∈ S, C p * ((-1 : ℂ) ^ (d p) * pochhammer (-(n : ℂ)) (d p))) :
    ∀ n ≤ N,
      DiscreteDiff.discreteTheta G (n : ℂ) =
        ∑ p ∈ S, ((d p : ℂ) * C p) * ((-1 : ℂ) ^ (d p) * pochhammer (-(n : ℂ)) (d p)) := by
  intro n hn
  cases n with
  | zero =>
    rw [DiscreteDiff.discreteTheta_apply]; simp only [Nat.cast_zero, zero_mul]; symm
    refine Finset.sum_eq_zero fun p _ => ?_
    cases hdp : d p with
    | zero => simp
    | succ m => simp [pochhammer_succ_left 0 m]
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℂ) - 1 = (m : ℂ) := by push_cast; ring
    rw [DiscreteDiff.discreteTheta_apply, hsub, hG (m + 1) hn, hG m (Nat.le_of_succ_le hn),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hf := thetaOp_falling_nat (d p) ((m + 1 : ℕ) : ℂ)
    rw [DiscreteDiff.discreteTheta_apply, hsub] at hf
    calc ((m + 1 : ℕ) : ℂ) *
          (C p * ((-1 : ℂ) ^ d p * pochhammer (-((m + 1 : ℕ) : ℂ)) (d p)) -
            C p * ((-1 : ℂ) ^ d p * pochhammer (-(m : ℂ)) (d p)))
        = C p * (((m + 1 : ℕ) : ℂ) *
            ((-1 : ℂ) ^ d p * pochhammer (-((m + 1 : ℕ) : ℂ)) (d p) -
              (-1 : ℂ) ^ d p * pochhammer (-(m : ℂ)) (d p))) := by ring
      _ = C p * ((d p : ℂ) * ((-1 : ℂ) ^ d p * pochhammer (-((m + 1 : ℕ) : ℂ)) (d p))) := by
            rw [hf]
      _ = (d p : ℂ) * C p * ((-1 : ℂ) ^ d p * pochhammer (-((m + 1 : ℕ) : ℂ)) (d p)) := by ring

private def MatchesDisc1 (S : Finset (ℕ × ℕ)) (k₁ k₂ N₁ N₂ : ℕ) (C : ℕ × ℕ → ℂ)
    (G : ℂ → ℂ → ℂ) : Prop :=
  ∀ n₁ ≤ N₁, ∀ n₂ ≤ N₂,
    G (n₁ : ℂ) (n₂ : ℂ) =
      ∑ p ∈ S,
        C p * ((-1 : ℂ) ^ (p.1 * k₁) * pochhammer (-(n₁ : ℂ)) (p.1 * k₁)) *
          ((-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(n₂ : ℂ)) (p.2 * k₂))

private noncomputable def appellCoeff (a b₁ b₂ c x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
    x ^ p.1 * y ^ p.2

private lemma matchesDisc1_discreteAppell1 (a b₁ b₂ c : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    MatchesDisc1 (Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)) k₁ k₂ N₁ N₂
      (appellCoeff a b₁ b₂ c x y)
      (fun t₁ t₂ => discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y) := by
  intro n₁ hn₁ n₂ hn₂
  dsimp only
  rw [discreteAppell1_eq_finset_sum a b₁ b₂ c hn₁ hn₂ hk₁ hk₂ x y]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [discreteAppell1Term_def, appellCoeff]; ring

private lemma matchesDisc1_thetaT1 {S : Finset (ℕ × ℕ)} {k₁ k₂ N₁ N₂ : ℕ} {C : ℕ × ℕ → ℂ}
    {G : ℂ → ℂ → ℂ} (hG : MatchesDisc1 S k₁ k₂ N₁ N₂ C G) :
    MatchesDisc1 S k₁ k₂ N₁ N₂ (fun p => ((p.1 * k₁ : ℕ) : ℂ) * C p) (thetaT1 G) := by
  intro n₁ hn₁ n₂ hn₂
  rw [thetaT1_apply, thetaOp_eq_finset_sum S
    (fun p => C p * ((-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(n₂ : ℂ)) (p.2 * k₂)))
    (fun p => p.1 * k₁) (fun s => G s (n₂ : ℂ))
    (fun m hm => by rw [hG m hm n₂ hn₂]; exact Finset.sum_congr rfl fun _ _ => by ring) n₁ hn₁]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma matchesDisc1_thetaT2 {S : Finset (ℕ × ℕ)} {k₁ k₂ N₁ N₂ : ℕ} {C : ℕ × ℕ → ℂ}
    {G : ℂ → ℂ → ℂ} (hG : MatchesDisc1 S k₁ k₂ N₁ N₂ C G) :
    MatchesDisc1 S k₁ k₂ N₁ N₂ (fun p => ((p.2 * k₂ : ℕ) : ℂ) * C p) (thetaT2 G) := by
  intro n₁ hn₁ n₂ hn₂
  rw [thetaT2_apply, thetaOp_eq_finset_sum S
    (fun p => C p * ((-1 : ℂ) ^ (p.1 * k₁) * pochhammer (-(n₁ : ℂ)) (p.1 * k₁)))
    (fun p => p.2 * k₂) (fun s => G (n₁ : ℂ) s) (fun m hm => hG n₁ hn₁ m hm) n₂ hn₂]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma matchesDisc1_opDisc1 {S : Finset (ℕ × ℕ)} {k₁ k₂ N₁ N₂ : ℕ} (hk₁ : 0 < k₁)
    (α : ℂ) {C : ℕ × ℕ → ℂ} {G : ℂ → ℂ → ℂ} (hG : MatchesDisc1 S k₁ k₂ N₁ N₂ C G) :
    MatchesDisc1 S k₁ k₂ N₁ N₂ (fun p => (α + (p.1 : ℂ)) * C p) (opDisc1 k₁ α G) := by
  have hk₁0 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₁)
  intro n₁ hn₁ n₂ hn₂
  rw [opDisc1_apply, hG n₁ hn₁ n₂ hn₂, matchesDisc1_thetaT1 hG n₁ hn₁ n₂ hn₂,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast; field_simp [hk₁0]

private lemma matchesDisc1_opDisc2 {S : Finset (ℕ × ℕ)} {k₁ k₂ N₁ N₂ : ℕ} (hk₂ : 0 < k₂)
    (α : ℂ) {C : ℕ × ℕ → ℂ} {G : ℂ → ℂ → ℂ} (hG : MatchesDisc1 S k₁ k₂ N₁ N₂ C G) :
    MatchesDisc1 S k₁ k₂ N₁ N₂ (fun p => (α + (p.2 : ℂ)) * C p) (opDisc2 k₂ α G) := by
  have hk₂0 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₂)
  intro n₁ hn₁ n₂ hn₂
  rw [opDisc2_apply, hG n₁ hn₁ n₂ hn₂, matchesDisc1_thetaT2 hG n₁ hn₁ n₂ hn₂,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast; field_simp [hk₂0]

private lemma matchesDisc1_opDisc12 {S : Finset (ℕ × ℕ)} {k₁ k₂ N₁ N₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (α : ℂ) {C : ℕ × ℕ → ℂ} {G : ℂ → ℂ → ℂ}
    (hG : MatchesDisc1 S k₁ k₂ N₁ N₂ C G) :
    MatchesDisc1 S k₁ k₂ N₁ N₂
      (fun p => (α + (p.1 : ℂ) + (p.2 : ℂ)) * C p) (opDisc12 k₁ k₂ α G) := by
  have hk₁0 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₁)
  have hk₂0 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₂)
  intro n₁ hn₁ n₂ hn₂
  rw [opDisc12_apply, hG n₁ hn₁ n₂ hn₂, matchesDisc1_thetaT1 hG n₁ hn₁ n₂ hn₂,
    matchesDisc1_thetaT2 hG n₁ hn₁ n₂ hn₂, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast; field_simp [hk₁0, hk₂0]

private lemma appellCoeff_shift_fst (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c) (x y : ℂ)
    (m n : ℕ) :
    ((m + 1 : ℕ) : ℂ) * (c + (m : ℂ) + (n : ℂ)) * appellCoeff a b₁ b₂ c x y (m + 1, n) =
      x * (a + (m : ℂ) + (n : ℂ)) * (b₁ + (m : ℂ)) * appellCoeff a b₁ b₂ c x y (m, n) := by
  rw [appellCoeff, appellCoeff]
  have hadd : m + 1 + n = (m + n) + 1 := by omega
  rw [hadd, pochhammer_succ_right a (m + n), pochhammer_succ_right c (m + n),
    pochhammer_succ_right b₁ m, Nat.factorial_succ, pow_succ]
  have hcmn : c + ((m : ℂ) + (n : ℂ)) ≠ 0 := by
    have := nonNegPole_add_ne_zero hc (m + n); push_cast at this; exact this
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hcfac : pochhammer c (m + n) ≠ 0 := pochhammer_ne_zero hc (m + n)
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hcmn, hm1, hcfac, hmf, hnf]; ring

private lemma appellCoeff_shift_snd (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c) (x y : ℂ)
    (m n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * (c + (m : ℂ) + (n : ℂ)) * appellCoeff a b₁ b₂ c x y (m, n + 1) =
      y * (a + (m : ℂ) + (n : ℂ)) * (b₂ + (n : ℂ)) * appellCoeff a b₁ b₂ c x y (m, n) := by
  rw [appellCoeff, appellCoeff]
  have hadd : m + (n + 1) = (m + n) + 1 := by omega
  rw [hadd, pochhammer_succ_right a (m + n), pochhammer_succ_right c (m + n),
    pochhammer_succ_right b₂ n, Nat.factorial_succ, pow_succ]
  have hcmn : c + ((m : ℂ) + (n : ℂ)) ≠ 0 := by
    have := nonNegPole_add_ne_zero hc (m + n); push_cast at this; exact this
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hcfac : pochhammer c (m + n) ≠ 0 := pochhammer_ne_zero hc (m + n)
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hcmn, hn1, hcfac, hmf, hnf]; ring

private lemma appellCoeff_cross (a b₁ b₂ c x y : ℂ) (m n : ℕ) :
    ((m + 1 : ℕ) : ℂ) * (b₂ + (n : ℂ)) * y * appellCoeff a b₁ b₂ c x y (m + 1, n) =
      ((n + 1 : ℕ) : ℂ) * (b₁ + (m : ℂ)) * x * appellCoeff a b₁ b₂ c x y (m, n + 1) := by
  rw [appellCoeff, appellCoeff]
  have hadd : m + 1 + n = m + (n + 1) := by omega
  rw [hadd, pochhammer_succ_right b₁ m, pochhammer_succ_right b₂ n,
    Nat.factorial_succ m, Nat.factorial_succ n, pow_succ x m, pow_succ y n]
  by_cases hcz : pochhammer c (m + (n + 1)) = 0
  · simp [hcz]
  · have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hcz, hm1, hn1, hmf, hnf]

/-- First difference equation satisfied by `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_diffEq_one (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    let G := fun t₁ t₂ => discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y
    thetaT1 (opDisc12 k₁ k₂ (c - 1) G) (N₁ : ℂ) (N₂ : ℂ) =
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x *
        rhoT1 k₁ (opDisc12 k₁ k₂ a (opDisc1 k₁ b₁ G)) (N₁ : ℂ) (N₂ : ℂ) := by
  intro G
  have hbase := matchesDisc1_discreteAppell1 a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y
  rw [(matchesDisc1_thetaT1 (matchesDisc1_opDisc12 hk₁ hk₂ (c - 1) hbase)) N₁ le_rfl N₂ le_rfl]
  by_cases hlt : N₁ < k₁
  · rw [pochhammer_neg_nat_eq_zero hlt]; simp only [mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    cases hp1 : p.1 with
    | zero => simp
    | succ m =>
      have : N₁ < (m + 1) * k₁ := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k₁ (Nat.succ_pos m))
      simp [pochhammer_neg_nat_eq_zero this]
  · have hle : k₁ ≤ N₁ := Nat.le_of_not_lt hlt
    have hsub : (N₁ : ℂ) - (k₁ : ℂ) = ((N₁ - k₁ : ℕ) : ℂ) := by rw [Nat.cast_sub hle]
    rw [rhoT1_apply, hsub,
      (matchesDisc1_opDisc12 hk₁ hk₂ a (matchesDisc1_opDisc1 hk₁ b₁ hbase))
        (N₁ - k₁) (Nat.sub_le N₁ k₁) N₂ le_rfl, Finset.mul_sum]
    refine sum_box_eq_of_shift_fst N₁ N₂ _ _ (fun _ _ => by simp) (fun n _ => ?_)
      (fun m _ n _ => ?_)
    · have h0 := pochhammer_neg_mul_zero_of_ge hle hk₁ le_rfl
      dsimp only; linear_combination h0 * ((k₁ : ℂ) * (-1 : ℂ) ^ k₁ * x *
        ((a + (N₁ : ℂ) + (n : ℂ)) * ((b₁ + (N₁ : ℂ)) * appellCoeff a b₁ b₂ c x y (N₁, n)) *
          (-1 : ℂ) ^ (N₁ * k₁) * ((-1 : ℂ) ^ (n * k₂) * pochhammer (-(N₂ : ℂ)) (n * k₂))))
    · dsimp only
      have hpow : (-1 : ℂ) ^ ((m + 1) * k₁) = (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) := by
        rw [add_mul, one_mul, pow_add, mul_comm]
      have hcmn : c - 1 + ((m + 1 : ℕ) : ℂ) + (n : ℂ) = c + (m : ℂ) + (n : ℂ) := by
        push_cast; ring
      rw [pochhammer_neg_mul_succ hle m, hpow, hcmn, Nat.cast_mul]
      have hsh := appellCoeff_shift_fst a b₁ b₂ hc x y m n
      linear_combination hsh * ((k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) *
        pochhammer (-(N₁ : ℂ)) k₁ * pochhammer (-((N₁ - k₁ : ℕ) : ℂ)) (m * k₁) *
        ((-1 : ℂ) ^ (n * k₂) * pochhammer (-(N₂ : ℂ)) (n * k₂)))

/-- Second difference equation satisfied by `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_diffEq_two (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    let G := fun t₁ t₂ => discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y
    thetaT2 (opDisc12 k₁ k₂ (c - 1) G) (N₁ : ℂ) (N₂ : ℂ) =
      (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * y *
        rhoT2 k₂ (opDisc12 k₁ k₂ a (opDisc2 k₂ b₂ G)) (N₁ : ℂ) (N₂ : ℂ) := by
  intro G
  have hbase := matchesDisc1_discreteAppell1 a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y
  rw [(matchesDisc1_thetaT2 (matchesDisc1_opDisc12 hk₁ hk₂ (c - 1) hbase)) N₁ le_rfl N₂ le_rfl]
  by_cases hlt : N₂ < k₂
  · rw [pochhammer_neg_nat_eq_zero hlt]; simp only [mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    cases hp2 : p.2 with
    | zero => simp
    | succ n =>
      have : N₂ < (n + 1) * k₂ := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k₂ (Nat.succ_pos n))
      simp [pochhammer_neg_nat_eq_zero this]
  · have hle : k₂ ≤ N₂ := Nat.le_of_not_lt hlt
    have hsub : (N₂ : ℂ) - (k₂ : ℂ) = ((N₂ - k₂ : ℕ) : ℂ) := by rw [Nat.cast_sub hle]
    rw [rhoT2_apply, hsub,
      (matchesDisc1_opDisc12 hk₁ hk₂ a (matchesDisc1_opDisc2 hk₂ b₂ hbase))
        N₁ le_rfl (N₂ - k₂) (Nat.sub_le N₂ k₂), Finset.mul_sum]
    refine sum_box_eq_of_shift_snd N₁ N₂ _ _ (fun _ _ => by simp) (fun m _ => ?_)
      (fun m _ n _ => ?_)
    · have h0 := pochhammer_neg_mul_zero_of_ge hle hk₂ le_rfl
      dsimp only; linear_combination h0 * ((k₂ : ℂ) * (-1 : ℂ) ^ k₂ * y *
        ((a + (m : ℂ) + (N₂ : ℂ)) * ((b₂ + (N₂ : ℂ)) * appellCoeff a b₁ b₂ c x y (m, N₂)) *
          ((-1 : ℂ) ^ (m * k₁) * pochhammer (-(N₁ : ℂ)) (m * k₁)) * (-1 : ℂ) ^ (N₂ * k₂)))
    · dsimp only
      have hpow : (-1 : ℂ) ^ ((n + 1) * k₂) = (-1 : ℂ) ^ k₂ * (-1 : ℂ) ^ (n * k₂) := by
        rw [add_mul, one_mul, pow_add, mul_comm]
      have hcmn : c - 1 + (m : ℂ) + ((n + 1 : ℕ) : ℂ) = c + (m : ℂ) + (n : ℂ) := by
        push_cast; ring
      rw [pochhammer_neg_mul_succ hle n, hpow, hcmn, Nat.cast_mul]
      have hsh := appellCoeff_shift_snd a b₁ b₂ hc x y m n
      linear_combination hsh * ((k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (-1 : ℂ) ^ (n * k₂) *
        pochhammer (-(N₂ : ℂ)) k₂ * pochhammer (-((N₂ - k₂ : ℕ) : ℂ)) (n * k₂) *
        ((-1 : ℂ) ^ (m * k₁) * pochhammer (-(N₁ : ℂ)) (m * k₁)))

/-- Third difference equation satisfied by `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_diffEq_three (a b₁ b₂ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    let G := fun t₁ t₂ => discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y
    (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * y *
        rhoT2 k₂ (thetaT1 (opDisc2 k₂ b₂ G)) (N₁ : ℂ) (N₂ : ℂ) -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x *
        rhoT1 k₁ (thetaT2 (opDisc1 k₁ b₁ G)) (N₁ : ℂ) (N₂ : ℂ) = 0 := by
  intro G
  have hbase := matchesDisc1_discreteAppell1 a b₁ b₂ c N₁ N₂ hk₁ hk₂ x y
  have h1m := matchesDisc1_thetaT1 (matchesDisc1_opDisc2 hk₂ b₂ hbase)
  have h2m := matchesDisc1_thetaT2 (matchesDisc1_opDisc1 hk₁ b₁ hbase)
  by_cases hlt1 : N₁ < k₁
  · rw [show (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * x *
        rhoT1 k₁ (thetaT2 (opDisc1 k₁ b₁ G)) (N₁ : ℂ) (N₂ : ℂ) = 0 by
      simp [pochhammer_neg_nat_eq_zero hlt1], sub_zero]
    by_cases hlt2 : N₂ < k₂
    · simp [pochhammer_neg_nat_eq_zero hlt2]
    · have hle2 : k₂ ≤ N₂ := Nat.le_of_not_lt hlt2
      have hsub2 : (N₂ : ℂ) - (k₂ : ℂ) = ((N₂ - k₂ : ℕ) : ℂ) := by rw [Nat.cast_sub hle2]
      rw [rhoT2_apply, hsub2, h1m N₁ le_rfl (N₂ - k₂) (Nat.sub_le N₂ k₂), Finset.mul_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      cases hp1 : p.1 with
      | zero => simp [hp1]
      | succ m =>
        have : N₁ < (m + 1) * k₁ := lt_of_lt_of_le hlt1 (Nat.le_mul_of_pos_left k₁ (Nat.succ_pos m))
        simp [hp1, pochhammer_neg_nat_eq_zero this]
  · by_cases hlt2 : N₂ < k₂
    · rw [show (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * pochhammer (-(N₂ : ℂ)) k₂ * y *
          rhoT2 k₂ (thetaT1 (opDisc2 k₂ b₂ G)) (N₁ : ℂ) (N₂ : ℂ) = 0 by
        simp [pochhammer_neg_nat_eq_zero hlt2], zero_sub, neg_eq_zero]
      have hle1 : k₁ ≤ N₁ := Nat.le_of_not_lt hlt1
      have hsub1 : (N₁ : ℂ) - (k₁ : ℂ) = ((N₁ - k₁ : ℕ) : ℂ) := by rw [Nat.cast_sub hle1]
      rw [rhoT1_apply, hsub1, h2m (N₁ - k₁) (Nat.sub_le N₁ k₁) N₂ le_rfl, Finset.mul_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      cases hp2 : p.2 with
      | zero => simp [hp2]
      | succ n =>
        have : N₂ < (n + 1) * k₂ := lt_of_lt_of_le hlt2 (Nat.le_mul_of_pos_left k₂ (Nat.succ_pos n))
        simp [hp2, pochhammer_neg_nat_eq_zero this]
    · have hle1 : k₁ ≤ N₁ := Nat.le_of_not_lt hlt1
      have hle2 : k₂ ≤ N₂ := Nat.le_of_not_lt hlt2
      rw [sub_eq_zero, rhoT2_apply, rhoT1_apply,
        show (N₂ : ℂ) - (k₂ : ℂ) = ((N₂ - k₂ : ℕ) : ℂ) from by rw [Nat.cast_sub hle2],
        show (N₁ : ℂ) - (k₁ : ℂ) = ((N₁ - k₁ : ℕ) : ℂ) from by rw [Nat.cast_sub hle1],
        h1m N₁ le_rfl (N₂ - k₂) (Nat.sub_le N₂ k₂),
        h2m (N₁ - k₁) (Nat.sub_le N₁ k₁) N₂ le_rfl, Finset.mul_sum, Finset.mul_sum]
      refine sum_box_eq_of_cross_shift N₁ N₂ _ _ (fun _ _ => by simp) (fun m _ => ?_)
        (fun _ _ => by simp) (fun n _ => ?_) (fun m _ n _ => ?_)
      · have h0 := pochhammer_neg_mul_zero_of_ge hle2 hk₂ le_rfl
        dsimp only; linear_combination h0 * ((k₂ : ℂ) * (-1 : ℂ) ^ k₂ * y *
          ((((m + 1) * k₁ : ℕ) : ℂ) * ((b₂ + (N₂ : ℂ)) * appellCoeff a b₁ b₂ c x y (m + 1, N₂)) *
            ((-1 : ℂ) ^ ((m + 1) * k₁) * pochhammer (-(N₁ : ℂ)) ((m + 1) * k₁)) *
            (-1 : ℂ) ^ (N₂ * k₂)))
      · have h0 := pochhammer_neg_mul_zero_of_ge hle1 hk₁ le_rfl
        dsimp only; linear_combination h0 * ((k₁ : ℂ) * (-1 : ℂ) ^ k₁ * x *
          (((n * k₂ : ℕ) : ℂ) * ((b₁ + (N₁ : ℂ)) * appellCoeff a b₁ b₂ c x y (N₁, n)) *
            (-1 : ℂ) ^ (N₁ * k₁) * ((-1 : ℂ) ^ (n * k₂) * pochhammer (-(N₂ : ℂ)) (n * k₂))))
      · dsimp only
        have hp1 : (-1 : ℂ) ^ ((m + 1) * k₁) = (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) := by
          rw [add_mul, one_mul, pow_add, mul_comm]
        have hp2 : (-1 : ℂ) ^ ((n + 1) * k₂) = (-1 : ℂ) ^ k₂ * (-1 : ℂ) ^ (n * k₂) := by
          rw [add_mul, one_mul, pow_add, mul_comm]
        rw [pochhammer_neg_mul_succ hle1 m, pochhammer_neg_mul_succ hle2 n, hp1, hp2,
          Nat.cast_mul, Nat.cast_mul]
        have hcr := appellCoeff_cross a b₁ b₂ c x y m n
        linear_combination hcr * ((k₁ : ℂ) * (k₂ : ℂ) *
          (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) * (-1 : ℂ) ^ k₂ * (-1 : ℂ) ^ (n * k₂) *
          pochhammer (-(N₁ : ℂ)) k₁ * pochhammer (-((N₁ - k₁ : ℕ) : ℂ)) (m * k₁) *
          pochhammer (-(N₂ : ℂ)) k₂ * pochhammer (-((N₂ - k₂ : ℕ) : ℂ)) (n * k₂))

/-! ### 4. Difference-differential equations for `\mathcal{F}_1^{(2)}` -/

private lemma thetaX_finset_sum (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) (x y : ℂ) :
    thetaX (fun u v => ∑ p ∈ S, C p * u ^ p.1 * v ^ p.2) x y =
      ∑ p ∈ S, (p.1 : ℂ) * C p * x ^ p.1 * y ^ p.2 := by
  rw [thetaX_apply]
  have hd : HasDerivAt (fun u => ∑ p ∈ S, C p * u ^ p.1 * y ^ p.2)
      (∑ p ∈ S, C p * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2) x :=
    HasDerivAt.fun_sum fun p _ => ((hasDerivAt_pow p.1 x).const_mul (C p)).mul_const (y ^ p.2)
  rw [hd.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases hp : p.1 with
  | zero => simp
  | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring

private lemma phiY_finset_sum (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) (x y : ℂ) :
    phiY (fun u v => ∑ p ∈ S, C p * u ^ p.1 * v ^ p.2) x y =
      ∑ p ∈ S, (p.2 : ℂ) * C p * x ^ p.1 * y ^ p.2 := by
  rw [phiY_apply]
  have hd : HasDerivAt (fun v => ∑ p ∈ S, C p * x ^ p.1 * v ^ p.2)
      (∑ p ∈ S, C p * x ^ p.1 * ((p.2 : ℂ) * y ^ (p.2 - 1))) y :=
    HasDerivAt.fun_sum fun p _ => (hasDerivAt_pow p.2 y).const_mul (C p * x ^ p.1)
  rw [hd.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases hp : p.2 with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring

private noncomputable def appellCoeff2 (a b₁ b₂ c : ℂ) (p : ℕ × ℕ) : ℂ :=
  pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ))

private lemma discreteAppell2_eq_poly (a b₁ b₂ c : ℂ) {N n k : ℕ} (hn : n ≤ N) (hk : 0 < k)
    (u v : ℂ) :
    discreteAppell2 a b₁ b₂ c (n : ℂ) k u v =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        appellCoeff2 a b₁ b₂ c p *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(n : ℂ)) ((p.1 + p.2) * k)) *
          u ^ p.1 * v ^ p.2 := by
  rw [discreteAppell2_eq_finset_sum a b₁ b₂ c hn hk u v]
  exact Finset.sum_congr rfl fun p _ => by rw [discreteAppell2Term_def, appellCoeff2]; ring

private lemma opDiscT_discreteAppell2_poly (a b₁ b₂ c α : ℂ) {N n k : ℕ}
    (hn : n ≤ N) (hk : 0 < k) (u v : ℂ) :
    opDiscT k α (fun s => discreteAppell2 a b₁ b₂ c s k u v) (n : ℂ) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (α + (p.1 : ℂ) + (p.2 : ℂ)) * appellCoeff2 a b₁ b₂ c p *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(n : ℂ)) ((p.1 + p.2) * k)) *
          u ^ p.1 * v ^ p.2 := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  let S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have htheta := thetaOp_eq_finset_sum S
    (fun p => appellCoeff2 a b₁ b₂ c p * u ^ p.1 * v ^ p.2)
    (fun p => (p.1 + p.2) * k) (fun s => discreteAppell2 a b₁ b₂ c s k u v)
    (fun m hm => by
      rw [discreteAppell2_eq_poly a b₁ b₂ c hm hk u v]
      exact Finset.sum_congr rfl fun _ _ => by ring) n hn
  rw [opDiscT_apply, discreteAppell2_eq_poly a b₁ b₂ c hn hk u v, htheta,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast; field_simp [hk0]; ring

private lemma appellCoeff2_shift_fst (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c) (m n : ℕ) :
    ((m + 1 : ℕ) : ℂ) * (c + (m : ℂ) + (n : ℂ)) * appellCoeff2 a b₁ b₂ c (m + 1, n) =
      (a + (m : ℂ) + (n : ℂ)) * (b₁ + (m : ℂ)) * appellCoeff2 a b₁ b₂ c (m, n) := by
  simpa [appellCoeff, appellCoeff2] using appellCoeff_shift_fst a b₁ b₂ hc 1 1 m n

private lemma appellCoeff2_shift_snd (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c) (m n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * (c + (m : ℂ) + (n : ℂ)) * appellCoeff2 a b₁ b₂ c (m, n + 1) =
      (a + (m : ℂ) + (n : ℂ)) * (b₂ + (n : ℂ)) * appellCoeff2 a b₁ b₂ c (m, n) := by
  simpa [appellCoeff, appellCoeff2] using appellCoeff_shift_snd a b₁ b₂ hc 1 1 m n

private lemma appellCoeff2_cross (a b₁ b₂ c : ℂ) (m n : ℕ) :
    ((m + 1 : ℕ) : ℂ) * (b₂ + (n : ℂ)) * appellCoeff2 a b₁ b₂ c (m + 1, n) =
      ((n + 1 : ℕ) : ℂ) * (b₁ + (m : ℂ)) * appellCoeff2 a b₁ b₂ c (m, n + 1) := by
  simpa [appellCoeff, appellCoeff2] using appellCoeff_cross a b₁ b₂ c 1 1 m n

/-- Sharp repaired first difference-differential equation satisfied by `\mathcal{F}_1^{(2)}`
(without the extraneous factor `k` present in the paper's literal equation). -/
theorem discreteAppell2_diffEq_one (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c)
    (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    let H := fun t x y => discreteAppell2 a b₁ b₂ c t k x y
    thetaX (fun u v => opDiscT k (c - 1) (fun s => H s u v) (N : ℂ)) x y -
      (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * x *
        opDiscT k a (fun s => opTheta b₁ (H s) x y) ((N : ℂ) - (k : ℂ)) = 0 := by
  intro H
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  let S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hfun : (fun u v => opDiscT k (c - 1) (fun s => H s u v) (N : ℂ)) =
      fun u v => ∑ p ∈ S,
        ((c - 1 + (p.1 : ℂ) + (p.2 : ℂ)) * appellCoeff2 a b₁ b₂ c p *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k))) *
          u ^ p.1 * v ^ p.2 := funext fun u => funext fun v =>
    opDiscT_discreteAppell2_poly a b₁ b₂ c (c - 1) le_rfl hk u v
  rw [hfun, thetaX_finset_sum]
  by_cases hlt : N < k
  · rw [pochhammer_neg_nat_eq_zero hlt]; simp only [mul_zero, zero_mul, sub_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    cases hp1 : p.1 with
    | zero => simp
    | succ m =>
      have : N < (m + 1 + p.2) * k := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k (by omega))
      simp [pochhammer_neg_nat_eq_zero this]
  · have hle : k ≤ N := Nat.le_of_not_lt hlt
    have hopTheta : ∀ n ≤ N, opTheta b₁ (H (n : ℂ)) x y =
        ∑ p ∈ S, ((b₁ + (p.1 : ℂ)) * appellCoeff2 a b₁ b₂ c p * x ^ p.1 * y ^ p.2) *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(n : ℂ)) ((p.1 + p.2) * k)) := by
      intro n hn
      have hHn : H (n : ℂ) = fun u v => ∑ p ∈ S,
          (appellCoeff2 a b₁ b₂ c p *
            ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(n : ℂ)) ((p.1 + p.2) * k))) *
            u ^ p.1 * v ^ p.2 := funext fun u => funext fun v =>
        discreteAppell2_eq_poly a b₁ b₂ c hn hk u v
      rw [opTheta_apply, hHn, thetaX_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hrhs_val : opDiscT k a (fun s => opTheta b₁ (H s) x y) ((N : ℂ) - (k : ℂ)) =
        ∑ p ∈ S, (a + (p.1 : ℂ) + (p.2 : ℂ)) * (b₁ + (p.1 : ℂ)) * appellCoeff2 a b₁ b₂ c p *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-((N - k : ℕ) : ℂ)) ((p.1 + p.2) * k)) *
          x ^ p.1 * y ^ p.2 := by
      rw [show (N : ℂ) - (k : ℂ) = ((N - k : ℕ) : ℂ) from by rw [Nat.cast_sub hle],
        opDiscT_apply, hopTheta (N - k) (Nat.sub_le N k),
        thetaOp_eq_finset_sum S _ (fun p => (p.1 + p.2) * k) _ hopTheta (N - k) (Nat.sub_le N k),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_; push_cast; field_simp [hk0]; ring
    rw [hrhs_val, Finset.mul_sum, sub_eq_zero]
    refine sum_box_eq_of_shift_fst N N _ _ (fun _ _ => by simp) (fun n _ => ?_) (fun m _ n _ => ?_)
    · have h0 := pochhammer_neg_mul_zero_of_ge hle hk (Nat.le_add_right N n)
      dsimp only; linear_combination h0 * ((-1 : ℂ) ^ k * x *
        ((a + (N : ℂ) + (n : ℂ)) * (b₁ + (N : ℂ)) * appellCoeff2 a b₁ b₂ c (N, n) *
          (-1 : ℂ) ^ ((N + n) * k) * x ^ N * y ^ n))
    · dsimp only
      have hidx : m + 1 + n = (m + n) + 1 := by omega
      have hpow : (-1 : ℂ) ^ (((m + n) + 1) * k) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) := by
        rw [add_mul, one_mul, pow_add, mul_comm]
      have hcmn : c - 1 + ((m + 1 : ℕ) : ℂ) + (n : ℂ) = c + (m : ℂ) + (n : ℂ) := by
        push_cast; ring
      rw [hidx, pochhammer_neg_mul_succ hle (m + n), hpow, hcmn, pow_succ x m]
      have hsh := appellCoeff2_shift_fst a b₁ b₂ hc m n
      linear_combination hsh * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) *
        pochhammer (-(N : ℂ)) k * pochhammer (-((N - k : ℕ) : ℂ)) ((m + n) * k) *
        x ^ m * x * y ^ n)

/-- Sharp repaired second difference-differential equation satisfied by `\mathcal{F}_1^{(2)}`
(without the extraneous factor `k` present in the paper's literal equation). -/
theorem discreteAppell2_diffEq_two (a b₁ b₂ : ℂ) {c : ℂ} (hc : NonNegPole c)
    (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    let H := fun t x y => discreteAppell2 a b₁ b₂ c t k x y
    phiY (fun u v => opDiscT k (c - 1) (fun s => H s u v) (N : ℂ)) x y -
      (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * y *
        opDiscT k a (fun s => opPhi b₂ (H s) x y) ((N : ℂ) - (k : ℂ)) = 0 := by
  intro H
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  let S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hfun : (fun u v => opDiscT k (c - 1) (fun s => H s u v) (N : ℂ)) =
      fun u v => ∑ p ∈ S,
        ((c - 1 + (p.1 : ℂ) + (p.2 : ℂ)) * appellCoeff2 a b₁ b₂ c p *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k))) *
          u ^ p.1 * v ^ p.2 := funext fun u => funext fun v =>
    opDiscT_discreteAppell2_poly a b₁ b₂ c (c - 1) le_rfl hk u v
  rw [hfun, phiY_finset_sum]
  by_cases hlt : N < k
  · rw [pochhammer_neg_nat_eq_zero hlt]; simp only [mul_zero, zero_mul, sub_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    cases hp2 : p.2 with
    | zero => simp
    | succ n =>
      have : N < (p.1 + (n + 1)) * k := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k (by omega))
      simp [pochhammer_neg_nat_eq_zero this]
  · have hle : k ≤ N := Nat.le_of_not_lt hlt
    have hopPhi : ∀ n ≤ N, opPhi b₂ (H (n : ℂ)) x y =
        ∑ p ∈ S, ((b₂ + (p.2 : ℂ)) * appellCoeff2 a b₁ b₂ c p * x ^ p.1 * y ^ p.2) *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(n : ℂ)) ((p.1 + p.2) * k)) := by
      intro n hn
      have hHn : H (n : ℂ) = fun u v => ∑ p ∈ S,
          (appellCoeff2 a b₁ b₂ c p *
            ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(n : ℂ)) ((p.1 + p.2) * k))) *
            u ^ p.1 * v ^ p.2 := funext fun u => funext fun v =>
        discreteAppell2_eq_poly a b₁ b₂ c hn hk u v
      rw [opPhi_apply, hHn, phiY_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hrhs_val : opDiscT k a (fun s => opPhi b₂ (H s) x y) ((N : ℂ) - (k : ℂ)) =
        ∑ p ∈ S, (a + (p.1 : ℂ) + (p.2 : ℂ)) * (b₂ + (p.2 : ℂ)) * appellCoeff2 a b₁ b₂ c p *
          ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-((N - k : ℕ) : ℂ)) ((p.1 + p.2) * k)) *
          x ^ p.1 * y ^ p.2 := by
      rw [show (N : ℂ) - (k : ℂ) = ((N - k : ℕ) : ℂ) from by rw [Nat.cast_sub hle],
        opDiscT_apply, hopPhi (N - k) (Nat.sub_le N k),
        thetaOp_eq_finset_sum S _ (fun p => (p.1 + p.2) * k) _ hopPhi (N - k) (Nat.sub_le N k),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_; push_cast; field_simp [hk0]; ring
    rw [hrhs_val, Finset.mul_sum, sub_eq_zero]
    refine sum_box_eq_of_shift_snd N N _ _ (fun _ _ => by simp) (fun m _ => ?_) (fun m _ n _ => ?_)
    · have h0 := pochhammer_neg_mul_zero_of_ge hle hk (Nat.le_add_left N m)
      dsimp only; linear_combination h0 * ((-1 : ℂ) ^ k * y *
        ((a + (m : ℂ) + (N : ℂ)) * (b₂ + (N : ℂ)) * appellCoeff2 a b₁ b₂ c (m, N) *
          (-1 : ℂ) ^ ((m + N) * k) * x ^ m * y ^ N))
    · dsimp only
      have hidx : m + (n + 1) = (m + n) + 1 := by omega
      have hpow : (-1 : ℂ) ^ (((m + n) + 1) * k) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) := by
        rw [add_mul, one_mul, pow_add, mul_comm]
      have hcmn : c - 1 + (m : ℂ) + ((n + 1 : ℕ) : ℂ) = c + (m : ℂ) + (n : ℂ) := by
        push_cast; ring
      rw [hidx, pochhammer_neg_mul_succ hle (m + n), hpow, hcmn, pow_succ y n]
      have hsh := appellCoeff2_shift_snd a b₁ b₂ hc m n
      linear_combination hsh * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ ((m + n) * k) *
        pochhammer (-(N : ℂ)) k * pochhammer (-((N - k : ℕ) : ℂ)) ((m + n) * k) *
        x ^ m * y ^ n * y)

/-- Counterexample refuting the extraneous factor `k` in the literal first difference-differential
equation for `\mathcal{F}_1^{(2)}`: at `a = b₁ = b₂ = c = 1`, `t = 2`, `k = 2`, `x = 1/2`,
`y = 0` (satisfying `‖x‖ < 1`, `‖y‖ < 1`, and `NonNegPole c`), the literal LHS evaluates to `-1`. -/
theorem discreteAppell2_diffEq_one_literal_counterexample :
    let H := fun t x y => discreteAppell2 1 1 1 1 t 2 x y
    thetaX (fun u v => opDiscT 2 (1 - 1) (fun s => H s u v) (2 : ℂ)) (1 / 2) 0 -
      (2 : ℂ) * (-1 : ℂ) ^ 2 * pochhammer (-(2 : ℂ)) 2 * (1 / 2) *
        opDiscT 2 1 (fun s => opTheta 1 (H s) (1 / 2) 0) ((2 : ℂ) - (2 : ℂ)) ≠ 0 := by
  intro H
  have h1pole : NonNegPole (1 : ℂ) := nonNegPole_of_re_pos (by norm_num)
  have hrep := discreteAppell2_diffEq_one 1 1 1 h1pole 2 (by decide : 0 < 2) (1 / 2) 0
  have hH0 : ∀ u : ℂ, H 0 u 0 = 1 := fun u => by
    dsimp only [H]; rw [← Nat.cast_zero, discreteAppell2_eq_finset_sum 1 1 1 1 le_rfl (by decide)]
    simp [discreteAppell2Term_def]
  have hop0 : opDiscT 2 1 (fun s => opTheta 1 (H s) (1 / 2) 0) ((2 : ℂ) - (2 : ℂ)) = 1 := by
    rw [sub_self, opDiscT_apply, DiscreteDiff.discreteTheta_apply, opTheta_apply, thetaX_apply,
      show (fun u => H 0 u 0) = fun _ => (1 : ℂ) from funext hH0, deriv_const]
    simp [hH0]
  have hpoch : pochhammer (-(2 : ℂ)) 2 = 2 := by
    rw [pochhammer_succ_right, pochhammer_one]; norm_num
  have hval : thetaX (fun u v => opDiscT 2 (1 - 1) (fun s => H s u v) (2 : ℂ)) (1 / 2) 0 = 1 := by
    have hrep' : thetaX (fun u v => opDiscT 2 (1 - 1) (fun s => H s u v) (2 : ℂ)) (1 / 2) 0 -
        (-1 : ℂ) ^ 2 * pochhammer (-(2 : ℂ)) 2 * (1 / 2) *
          opDiscT 2 1 (fun s => opTheta 1 (H s) (1 / 2) 0) ((2 : ℂ) - (2 : ℂ)) = 0 := by
      simpa only [Nat.cast_ofNat] using hrep
    rw [hop0, hpoch] at hrep'; linear_combination hrep'
  rw [hval, hop0, hpoch]; norm_num

/-- Counterexample refuting the extraneous factor `k` in the literal second difference-differential
equation for `\mathcal{F}_1^{(2)}`: at `a = b₁ = b₂ = c = 1`, `t = 2`, `k = 2`, `x = 0`,
`y = 1/2` (satisfying `‖x‖ < 1`, `‖y‖ < 1`, `NonNegPole c`), the literal LHS evaluates to `-1`. -/
theorem discreteAppell2_diffEq_two_literal_counterexample :
    let H := fun t x y => discreteAppell2 1 1 1 1 t 2 x y
    phiY (fun u v => opDiscT 2 (1 - 1) (fun s => H s u v) (2 : ℂ)) 0 (1 / 2) -
      (2 : ℂ) * (-1 : ℂ) ^ 2 * pochhammer (-(2 : ℂ)) 2 * (1 / 2) *
        opDiscT 2 1 (fun s => opPhi 1 (H s) 0 (1 / 2)) ((2 : ℂ) - (2 : ℂ)) ≠ 0 := by
  intro H
  have h1pole : NonNegPole (1 : ℂ) := nonNegPole_of_re_pos (by norm_num)
  have hrep := discreteAppell2_diffEq_two 1 1 1 h1pole 2 (by decide : 0 < 2) 0 (1 / 2)
  have hH0 : ∀ v : ℂ, H 0 0 v = 1 := fun v => by
    dsimp only [H]; rw [← Nat.cast_zero, discreteAppell2_eq_finset_sum 1 1 1 1 le_rfl (by decide)]
    simp [discreteAppell2Term_def]
  have hop0 : opDiscT 2 1 (fun s => opPhi 1 (H s) 0 (1 / 2)) ((2 : ℂ) - (2 : ℂ)) = 1 := by
    rw [sub_self, opDiscT_apply, DiscreteDiff.discreteTheta_apply, opPhi_apply, phiY_apply,
      show (fun v => H 0 0 v) = fun _ => (1 : ℂ) from funext hH0, deriv_const]
    simp [hH0]
  have hpoch : pochhammer (-(2 : ℂ)) 2 = 2 := by
    rw [pochhammer_succ_right, pochhammer_one]; norm_num
  have hval : phiY (fun u v => opDiscT 2 (1 - 1) (fun s => H s u v) (2 : ℂ)) 0 (1 / 2) = 1 := by
    have hrep' : phiY (fun u v => opDiscT 2 (1 - 1) (fun s => H s u v) (2 : ℂ)) 0 (1 / 2) -
        (-1 : ℂ) ^ 2 * pochhammer (-(2 : ℂ)) 2 * (1 / 2) *
          opDiscT 2 1 (fun s => opPhi 1 (H s) 0 (1 / 2)) ((2 : ℂ) - (2 : ℂ)) = 0 := by
      simpa only [Nat.cast_ofNat] using hrep
    rw [hop0, hpoch] at hrep'; linear_combination hrep'
  rw [hval, hop0, hpoch]; norm_num

/-- Third (purely differential) equation satisfied by `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_diffEq_three (a b₁ b₂ c : ℂ) (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    let H := fun t x y => discreteAppell2 a b₁ b₂ c t k x y
    y * thetaX (opPhi b₂ (H (N : ℂ))) x y - x * phiY (opTheta b₁ (H (N : ℂ))) x y = 0 := by
  intro H
  let S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hHN : H (N : ℂ) = fun u v => ∑ p ∈ S,
      (appellCoeff2 a b₁ b₂ c p *
        ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k))) *
        u ^ p.1 * v ^ p.2 := funext fun u => funext fun v =>
    discreteAppell2_eq_poly a b₁ b₂ c le_rfl hk u v
  have hopPhi : opPhi b₂ (H (N : ℂ)) = fun u v => ∑ p ∈ S,
      ((b₂ + (p.2 : ℂ)) * appellCoeff2 a b₁ b₂ c p *
        ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k))) *
        u ^ p.1 * v ^ p.2 := funext fun u => funext fun v => by
    rw [opPhi_apply, hHN, phiY_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hopTheta : opTheta b₁ (H (N : ℂ)) = fun u v => ∑ p ∈ S,
      ((b₁ + (p.1 : ℂ)) * appellCoeff2 a b₁ b₂ c p *
        ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k))) *
        u ^ p.1 * v ^ p.2 := funext fun u => funext fun v => by
    rw [opTheta_apply, hHN, thetaX_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hopPhi, hopTheta, thetaX_finset_sum, phiY_finset_sum,
    Finset.mul_sum, Finset.mul_sum, sub_eq_zero]
  refine sum_box_eq_of_cross_shift N N _ _ (fun _ _ => by simp) (fun m _ => ?_)
    (fun _ _ => by simp) (fun n _ => ?_) (fun m _ n _ => ?_)
  · have hgt : N < (m + 1 + N) * k := by
      have : N + 1 ≤ (m + 1 + N) * k := le_trans (by omega) (Nat.le_mul_of_pos_right _ hk); omega
    simp [pochhammer_neg_nat_eq_zero hgt]
  · cases n with
    | zero => simp
    | succ j =>
      have hgt : N < (N + (j + 1)) * k := by
        have : N + 1 ≤ (N + (j + 1)) * k := le_trans (by omega) (Nat.le_mul_of_pos_right _ hk)
        omega
      simp [pochhammer_neg_nat_eq_zero hgt]
  · dsimp only
    have hadd : m + 1 + n = m + (n + 1) := by omega
    rw [hadd, pow_succ x m, pow_succ y n]
    have hcr := appellCoeff2_cross a b₁ b₂ c m n
    linear_combination hcr * ((-1 : ℂ) ^ ((m + (n + 1)) * k) *
      pochhammer (-(N : ℂ)) ((m + (n + 1)) * k) * x ^ m * x * y ^ n * y)

/-! ### 5. Degeneration limits to discrete Humbert functions -/

private lemma tendsto_finset_prod_c {ι : Type*} (s : Finset ι)
    {l : Filter ℂ} {f : ι → ℂ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun ε => ∏ i ∈ s, f i ε) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_c {ι : Type*} (s : Finset ι)
    {l : Filter ℂ} {f : ι → ℂ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun ε => ∑ i ∈ s, f i ε) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Key Pochhammer limit `lim_{ε → 0, ε ≠ 0} ε^n (1/ε)_n = 1`. -/
theorem tendsto_pow_mul_pochhammer_inv (n : ℕ) :
    Tendsto (fun ε : ℂ => ε ^ n * pochhammer ε⁻¹ n) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hprod :
      Tendsto (fun ε : ℂ => ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε))
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hlim :
        Tendsto (fun ε : ℂ => ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε))
          (nhdsWithin 0 {0}ᶜ) (nhds (∏ j ∈ Finset.range n, (1 + (j : ℂ) * (0 : ℂ)))) := by
      refine tendsto_finset_prod_c _ fun j _ => ?_
      have hid : Tendsto (fun ε : ℂ => ε) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (nhds (0 : ℂ)) (nhds 0))
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
    simpa using hlim
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
  rw [pochhammer_eq_prod_range, show ε ^ n = ∏ _j ∈ Finset.range n, ε by simp [Finset.prod_const],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_; field_simp [hε0]

private lemma tsum_eq_box_disc1 (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (f : ℕ × ℕ → ℂ)
    (hf : ∀ p : ℕ × ℕ,
      pochhammer (-(N₁ : ℂ)) (p.1 * k₁) = 0 ∨ pochhammer (-(N₂ : ℂ)) (p.2 * k₂) = 0 → f p = 0) :
    ∑' p : ℕ × ℕ, f p = ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1), f p := by
  refine tsum_eq_sum fun p hp => hf p ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with h1 | h2
  · left; exact pochhammer_neg_nat_eq_zero
      (by have := Nat.le_mul_of_pos_right p.1 hk₁; omega)
  · right; exact pochhammer_neg_nat_eq_zero
      (by have := Nat.le_mul_of_pos_right p.2 hk₂; omega)

private lemma tsum_eq_box_disc2 (N : ℕ) {k : ℕ} (hk : 0 < k) (f : ℕ × ℕ → ℂ)
    (hf : ∀ p : ℕ × ℕ, pochhammer (-(N : ℂ)) ((p.1 + p.2) * k) = 0 → f p = 0) :
    ∑' p : ℕ × ℕ, f p = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), f p := by
  refine tsum_eq_sum fun p hp => hf p ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  exact pochhammer_neg_nat_eq_zero
    (by have := Nat.le_mul_of_pos_right (p.1 + p.2) hk; omega)

/-- Degeneration limit from `\mathcal{F}_1^{(1)}` to the first discrete Humbert function
`\phi_1^{(1)}`. -/
theorem tendsto_discreteAppell1_humbertPhi1 (a b₁ c : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ => discreteAppell1 a b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (ε * y))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (discreteHumbert1Phi1 a b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)) := by
  rw [discreteHumbert1Phi1_def,
    tsum_eq_box_disc1 N₁ N₂ hk₁ hk₂ _ fun _ h => by rcases h with h | h <;> simp [h]]
  have heq : (fun ε : ℂ => discreteAppell1 a b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (ε * y)) =
      fun ε : ℂ => ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2) * (ε ^ p.2 * pochhammer ε⁻¹ p.2) := funext fun ε => by
    rw [discreteAppell1_eq_finset_sum a b₁ ε⁻¹ c le_rfl le_rfl hk₁ hk₂ x (ε * y)]
    exact Finset.sum_congr rfl fun p _ => by rw [discreteAppell1Term_def, mul_pow]; ring
  rw [heq]
  exact tendsto_finset_sum_c _ fun p _ => by
    simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_pow_mul_pochhammer_inv p.2)

/-- Degeneration limit from `\mathcal{F}_1^{(1)}` to the second discrete Humbert function
`\phi_2^{(1)}`. -/
theorem tendsto_discreteAppell1_humbertPhi2 (b₁ b₂ c : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ => discreteAppell1 ε⁻¹ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (ε * x) (ε * y))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (discreteHumbert1Phi2 b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)) := by
  rw [discreteHumbert1Phi2_def,
    tsum_eq_box_disc1 N₁ N₂ hk₁ hk₂ _ fun _ h => by rcases h with h | h <;> simp [h]]
  have heq : (fun ε : ℂ => discreteAppell1 ε⁻¹ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (ε * x) (ε * y)) =
      fun ε : ℂ => ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (pochhammer b₁ p.1 * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2) * (ε ^ (p.1 + p.2) * pochhammer ε⁻¹ (p.1 + p.2)) := funext fun ε => by
    rw [discreteAppell1_eq_finset_sum ε⁻¹ b₁ b₂ c le_rfl le_rfl hk₁ hk₂ (ε * x) (ε * y)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [discreteAppell1Term_def, mul_pow, mul_pow, pow_add]; ring
  rw [heq]
  exact tendsto_finset_sum_c _ fun p _ => by
    simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_pow_mul_pochhammer_inv (p.1 + p.2))

/-- Degeneration limit from `\mathcal{F}_1^{(1)}` to the third discrete Humbert function
`\phi_3^{(1)}`. -/
theorem tendsto_discreteAppell1_humbertPhi3 (b₁ c : ℂ) (N₁ N₂ : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ => discreteAppell1 ε⁻¹ b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (ε * x) (ε ^ 2 * y))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (discreteHumbert1Phi3 b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)) := by
  rw [discreteHumbert1Phi3_def,
    tsum_eq_box_disc1 N₁ N₂ hk₁ hk₂ _ fun _ h => by rcases h with h | h <;> simp [h]]
  have heq :
      (fun ε : ℂ => discreteAppell1 ε⁻¹ b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (ε * x) (ε ^ 2 * y)) =
      fun ε : ℂ => ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (pochhammer b₁ p.1 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2) *
          ((ε ^ (p.1 + p.2) * pochhammer ε⁻¹ (p.1 + p.2)) *
            (ε ^ p.2 * pochhammer ε⁻¹ p.2)) := funext fun ε => by
    rw [discreteAppell1_eq_finset_sum ε⁻¹ b₁ ε⁻¹ c le_rfl le_rfl hk₁ hk₂ (ε * x) (ε ^ 2 * y)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [discreteAppell1Term_def, mul_pow, mul_pow, pow_add, pow_two, mul_pow]; ring
  rw [heq]
  exact tendsto_finset_sum_c _ fun p _ => by
    simpa only [mul_one] using tendsto_const_nhds.mul
      ((tendsto_pow_mul_pochhammer_inv (p.1 + p.2)).mul (tendsto_pow_mul_pochhammer_inv p.2))

/-- Degeneration limit from `\mathcal{F}_1^{(2)}` to the first discrete Humbert function
`\phi_1^{(2)}`. -/
theorem tendsto_discreteAppell2_humbertPhi1 (a b₁ c : ℂ) (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ => discreteAppell2 a b₁ ε⁻¹ c (N : ℂ) k x (ε * y))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (discreteHumbert2Phi1 a b₁ c (N : ℂ) k x y)) := by
  rw [discreteHumbert2Phi1_def, tsum_eq_box_disc2 N hk _ fun _ h => by simp [h]]
  have heq : (fun ε : ℂ => discreteAppell2 a b₁ ε⁻¹ c (N : ℂ) k x (ε * y)) =
      fun ε : ℂ => ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2) * (ε ^ p.2 * pochhammer ε⁻¹ p.2) := funext fun ε => by
    rw [discreteAppell2_eq_finset_sum a b₁ ε⁻¹ c le_rfl hk x (ε * y)]
    exact Finset.sum_congr rfl fun p _ => by rw [discreteAppell2Term_def, mul_pow]; ring
  rw [heq]
  exact tendsto_finset_sum_c _ fun p _ => by
    simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_pow_mul_pochhammer_inv p.2)

/-- Degeneration limit from `\mathcal{F}_1^{(2)}` to the second discrete Humbert function
`\phi_2^{(2)}`. -/
theorem tendsto_discreteAppell2_humbertPhi2 (b₁ b₂ c : ℂ) (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ => discreteAppell2 ε⁻¹ b₁ b₂ c (N : ℂ) k (ε * x) (ε * y))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (discreteHumbert2Phi2 b₁ b₂ c (N : ℂ) k x y)) := by
  rw [discreteHumbert2Phi2_def, tsum_eq_box_disc2 N hk _ fun _ h => by simp [h]]
  have heq : (fun ε : ℂ => discreteAppell2 ε⁻¹ b₁ b₂ c (N : ℂ) k (ε * x) (ε * y)) =
      fun ε : ℂ => ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (pochhammer b₁ p.1 * pochhammer b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2) * (ε ^ (p.1 + p.2) * pochhammer ε⁻¹ (p.1 + p.2)) := funext fun ε => by
    rw [discreteAppell2_eq_finset_sum ε⁻¹ b₁ b₂ c le_rfl hk (ε * x) (ε * y)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [discreteAppell2Term_def, mul_pow, mul_pow, pow_add]; ring
  rw [heq]
  exact tendsto_finset_sum_c _ fun p _ => by
    simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_pow_mul_pochhammer_inv (p.1 + p.2))

/-- Degeneration limit from `\mathcal{F}_1^{(2)}` to the third discrete Humbert function
`\phi_3^{(2)}`. -/
theorem tendsto_discreteAppell2_humbertPhi3 (b₁ c : ℂ) (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ => discreteAppell2 ε⁻¹ b₁ ε⁻¹ c (N : ℂ) k (ε * x) (ε ^ 2 * y))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (discreteHumbert2Phi3 b₁ c (N : ℂ) k x y)) := by
  rw [discreteHumbert2Phi3_def, tsum_eq_box_disc2 N hk _ fun _ h => by simp [h]]
  have heq :
      (fun ε : ℂ => discreteAppell2 ε⁻¹ b₁ ε⁻¹ c (N : ℂ) k (ε * x) (ε ^ 2 * y)) =
      fun ε : ℂ => ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (pochhammer b₁ p.1 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k) /
          (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2) *
          ((ε ^ (p.1 + p.2) * pochhammer ε⁻¹ (p.1 + p.2)) *
            (ε ^ p.2 * pochhammer ε⁻¹ p.2)) := funext fun ε => by
    rw [discreteAppell2_eq_finset_sum ε⁻¹ b₁ ε⁻¹ c le_rfl hk (ε * x) (ε ^ 2 * y)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [discreteAppell2Term_def, mul_pow, mul_pow, pow_add, pow_two, mul_pow]; ring
  rw [heq]
  exact tendsto_finset_sum_c _ fun p _ => by
    simpa only [mul_one] using tendsto_const_nhds.mul
      ((tendsto_pow_mul_pochhammer_inv (p.1 + p.2)).mul (tendsto_pow_mul_pochhammer_inv p.2))

end

end Papers.arxiv_2401_05677
