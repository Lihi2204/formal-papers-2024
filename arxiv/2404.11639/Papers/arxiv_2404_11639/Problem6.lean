module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 49th Annual
   United States of America Mathematical Olympiad", arXiv:2404.11639 (v1),
   https://arxiv.org/abs/2404.11639v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversal Pairing Lower Bound for Normalized Zero-Sum Nonincreasing Sequences

Let $n \ge 2$ be an integer, and let $x_1 \ge x_2 \ge \cdots \ge x_n$ and
$y_1 \ge y_2 \ge \cdots \ge y_n$ be real numbers satisfying
$$x_1 + x_2 + \cdots + x_n = y_1 + y_2 + \cdots + y_n = 0$$
and
$$x_1^2 + x_2^2 + \cdots + x_n^2 = y_1^2 + y_2^2 + \cdots + y_n^2 = 1.$$
This module proves under standard Lean axioms that
$$\sum_{i=1}^n \left(x_i y_i - x_i y_{n + 1 - i}\right) \ge \frac{2}{\sqrt{n - 1}},$$
following the permutation-moment and midpoint-variance argument over the symmetric group $S_n$.

For every permutation $\sigma \in S_n$, define the pairing functional
$f(\sigma) = \sum_{i=1}^n x_i y_{\sigma(i)}$. By the rearrangement inequality, $f(\sigma)$ is
maximized at the identity permutation $\sigma = 1$ and minimized at the order-reversing permutation
$\sigma(i) = n + 1 - i$. On the other hand, summing $f(\sigma)$ and $f(\sigma)^2$ over all
$\sigma \in S_n$ via the point and ordered-pair fiber cardinalities $(n - 1)!$ and $(n - 2)!$ yields
$\sum_{\sigma \in S_n} f(\sigma) = 0$ and $\sum_{\sigma \in S_n} f(\sigma)^2 = n (n - 2)!$. A
general spread inequality for zero-sum families bounded between their minimum and maximum then gives
$$f(1) - f(\mathrm{rev}) \ge 2 \sqrt{\frac{n (n - 2)!}{n!}} = \frac{2}{\sqrt{n - 1}}.$$
Finally, the canonical balanced vector $(1/\sqrt{2}, 0, \dots, 0, -1/\sqrt{2})$ witnesses joint
satisfiability of all hypotheses for every $n \ge 2$ and attains equality at $n = 2$.

## Main declarations

* `Papers.arxiv_2404_11639.permPairing`: the permutation pairing functional
  $f(\sigma) = \sum_{i : \mathrm{Fin}\ n} x_i y_{\sigma(i)}$, with `permPairing_def`,
  `permPairing_apply`, `permPairing_one`, `permPairing_revPerm`, `permPairing_revPerm_le`, and
  `permPairing_le_one`.
* `Papers.arxiv_2404_11639.two_mul_sqrt_div_le_sub_of_sum_Icc_eq_zero`,
  `Papers.arxiv_2404_11639.two_mul_sqrt_div_card_le_sub_of_sum_eq_zero`: the zero-sum spread
  inequality $a_{\max} - a_{\min} \ge 2 \sqrt{A / k}$ in both 1-indexed `Finset.Icc 1 k` form and
  `Fintype` form.
* `Papers.arxiv_2404_11639.sum_permPairing_eq_zero`,
  `Papers.arxiv_2404_11639.sum_erase_mul_eq_neg_one`,
  `Papers.arxiv_2404_11639.card_perm_filter_apply_eq`,
  `Papers.arxiv_2404_11639.sum_perm_sq_apply`,
  `Papers.arxiv_2404_11639.card_perm_filter_apply_pair_eq`,
  `Papers.arxiv_2404_11639.sum_perm_mul_apply`,
  `Papers.arxiv_2404_11639.sum_permPairing_sq`: first and second moments of $f(\sigma)$ over
  `Equiv.Perm (Fin n)` via point and pair fiber counts.
* `Papers.arxiv_2404_11639.two_div_sqrt_sub_one_le_sum_mul_sub_rev`,
  `Papers.arxiv_2404_11639.two_div_sqrt_sub_one_le_sum_Icc_mul_sub_rev`: the main inequality in
  both `Fin n → ℝ` form and 1-indexed `ℕ → ℝ` (`Finset.Icc 1 n`) form.
* `Papers.arxiv_2404_11639.canonicalBalancedVec`,
  `Papers.arxiv_2404_11639.canonicalBalancedVec_hypotheses`,
  `Papers.arxiv_2404_11639.sum_mul_sub_rev_canonicalBalancedVec`,
  `Papers.arxiv_2404_11639.sum_mul_sub_rev_canonicalBalancedVec_two_eq_bound`: joint non-vacuity
  witness for all $n \ge 2$ and sharpness witness at $n = 2$.

## Source correspondence

* Problem statement: `USAMO2020toMathMag.tex`, lines 207–210
  (`arXiv:2404.11639v1`, Problem 6) — `two_div_sqrt_sub_one_le_sum_mul_sub_rev`,
  `two_div_sqrt_sub_one_le_sum_Icc_mul_sub_rev`.
* Rearrangement extrema of $f(\sigma) = \sum_{i=1}^n x_i y_{\sigma(i)}$: lines 215–216 —
  `permPairing`, `permPairing_one`, `permPairing_revPerm`, `permPairing_revPerm_le`,
  `permPairing_le_one`.
* Zero-sum spread lemma and midpoint proof: lines 220–225 —
  `two_mul_sqrt_div_le_sub_of_sum_Icc_eq_zero`, `two_mul_sqrt_div_card_le_sub_of_sum_eq_zero`.
* First and second moments over $S_n$ and fiber counts: lines 226–240 —
  `sum_permPairing_eq_zero`, `sum_erase_mul_eq_neg_one`, `card_perm_filter_apply_eq`,
  `sum_perm_sq_apply`, `card_perm_filter_apply_pair_eq`, `sum_perm_mul_apply`,
  `sum_permPairing_sq`.
* Deduction of the main lower bound: lines 241–244 —
  `two_div_sqrt_sub_one_le_sum_mul_sub_rev`, `two_div_sqrt_sub_one_le_sum_Icc_mul_sub_rev`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_11639

/-! ### Permutation pairing functional and rearrangement extrema -/

/-- For vectors `x y : Fin n → ℝ` and a permutation `σ : Equiv.Perm (Fin n)`, the pairing sum
`permPairing x y σ` is `∑ i : Fin n, x i * y (σ i)`. -/
def permPairing {n : ℕ} (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, x i * y (σ i)

/-- Definitional unfolding of `permPairing` as a function on `Equiv.Perm (Fin n)`. -/
theorem permPairing_def {n : ℕ} (x y : Fin n → ℝ) :
    permPairing x y = fun σ ↦ ∑ i : Fin n, x i * y (σ i) := by
  rfl

@[simp, grind =]
theorem permPairing_apply {n : ℕ} (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    permPairing x y σ = ∑ i : Fin n, x i * y (σ i) := by
  rfl

/-- At the identity permutation `1`, `permPairing x y 1` is the aligned inner product
`∑ i : Fin n, x i * y i`. -/
theorem permPairing_one {n : ℕ} (x y : Fin n → ℝ) :
    permPairing x y 1 = ∑ i : Fin n, x i * y i := by
  simp

/-- At the order-reversing permutation `Fin.revPerm`, `permPairing x y Fin.revPerm` is the reversed
pairing `∑ i : Fin n, x i * y (Fin.rev i)`. -/
theorem permPairing_revPerm {n : ℕ} (x y : Fin n → ℝ) :
    permPairing x y Fin.revPerm = ∑ i : Fin n, x i * y (Fin.rev i) := by
  simp

/-- The difference between the identity pairing and the reversed pairing equals
`∑ i : Fin n, (x i * y i - x i * y (Fin.rev i))`. -/
theorem permPairing_one_sub_revPerm {n : ℕ} (x y : Fin n → ℝ) :
    permPairing x y 1 - permPairing x y Fin.revPerm =
      ∑ i : Fin n, (x i * y i - x i * y (Fin.rev i)) := by
  rw [permPairing_one, permPairing_revPerm, ← Finset.sum_sub_distrib]

/-- **Rearrangement upper bound**: for antitone vectors `x y : Fin n → ℝ` and any permutation
`σ : Equiv.Perm (Fin n)`, `permPairing x y σ ≤ permPairing x y 1`. -/
theorem permPairing_le_one {n : ℕ} {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (σ : Equiv.Perm (Fin n)) :
    permPairing x y σ ≤ permPairing x y 1 := by
  simpa only [permPairing_apply, Equiv.Perm.one_apply] using
    (hx.monovary hy).sum_mul_comp_perm_le_sum_mul (σ := σ)

/-- **Rearrangement lower bound**: for antitone vectors `x y : Fin n → ℝ` and any permutation
`σ : Equiv.Perm (Fin n)`, `permPairing x y Fin.revPerm ≤ permPairing x y σ`. -/
theorem permPairing_revPerm_le {n : ℕ} {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (σ : Equiv.Perm (Fin n)) :
    permPairing x y Fin.revPerm ≤ permPairing x y σ := by
  have hy_rev : Monotone (y ∘ Fin.revPerm) := by
    intro i j hij
    exact hy (Fin.rev_le_rev.mpr hij)
  have hanti : Antivary x (y ∘ Fin.revPerm) := hx.antivary hy_rev
  have hle := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ.trans Fin.revPerm)
  simpa only [permPairing_apply, Function.comp_apply, Equiv.coe_trans, Fin.revPerm_apply,
    Fin.rev_rev] using hle

/-! ### Midpoint variance and zero-sum spread inequality -/

/-- Midpoint expansion of centered squares over an arbitrary finite set `s`: when
`∑ i ∈ s, a i = 0`, shifting by any scalar `m` satisfies
`∑ i ∈ s, (a i - m) ^ 2 = (∑ i ∈ s, (a i) ^ 2) + (s.card : ℝ) * m ^ 2`. -/
private lemma sum_sub_const_sq_of_sum_eq_zero {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (hsum : ∑ i ∈ s, a i = 0) (m : ℝ) :
    ∑ i ∈ s, (a i - m) ^ 2 = (∑ i ∈ s, (a i) ^ 2) + (s.card : ℝ) * m ^ 2 := by
  have hexp : ∀ i : ι, (a i - m) ^ 2 = (a i) ^ 2 - 2 * m * a i + m ^ 2 := fun i ↦ by ring
  calc
    ∑ i ∈ s, (a i - m) ^ 2
        = ∑ i ∈ s, ((a i) ^ 2 - 2 * m * a i + m ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ hexp i
    _ = (∑ i ∈ s, (a i) ^ 2) - (∑ i ∈ s, 2 * m * a i) + ∑ _i ∈ s, m ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ i ∈ s, (a i) ^ 2) - 2 * m * (∑ i ∈ s, a i) + (s.card : ℝ) * m ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ i ∈ s, (a i) ^ 2) + (s.card : ℝ) * m ^ 2 := by
          rw [hsum]
          ring

/-- Pointwise midpoint bound: if `low ≤ x ≤ high`, then `(x - (high + low) / 2) ^ 2` is at most
`((high - low) / 2) ^ 2`. -/
private lemma sq_sub_midpoint_le {low x high : ℝ} (hlow : low ≤ x) (hhigh : x ≤ high) :
    (x - (high + low) / 2) ^ 2 ≤ ((high - low) / 2) ^ 2 := by
  have hdiff :
      ((high - low) / 2) ^ 2 - (x - (high + low) / 2) ^ 2 = (high - x) * (x - low) := by
    ring
  have hnonneg : 0 ≤ (high - x) * (x - low) :=
    mul_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr hlow)
  linarith

/-- General finite-set form of the zero-sum spread inequality: if `s` is nonempty, every `a i` for
`i ∈ s` lies in `[low, high]`, `∑ i ∈ s, a i = 0`, and `A = ∑ i ∈ s, (a i) ^ 2`, then
`2 * Real.sqrt (A / (s.card : ℝ)) ≤ high - low`. -/
private lemma two_mul_sqrt_div_card_finset_le_sub {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} {low high A : ℝ}
    (hbound : ∀ i ∈ s, low ≤ a i ∧ a i ≤ high)
    (hsum : ∑ i ∈ s, a i = 0)
    (hA : A = ∑ i ∈ s, (a i) ^ 2) :
    2 * Real.sqrt (A / (s.card : ℝ)) ≤ high - low := by
  let m : ℝ := (high + low) / 2
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  obtain ⟨i₀, hi₀⟩ := hs
  have hhl : low ≤ high := (hbound i₀ hi₀).1.trans (hbound i₀ hi₀).2
  have hA_le_shift : A ≤ ∑ i ∈ s, (a i - m) ^ 2 := by
    rw [hA, sum_sub_const_sq_of_sum_eq_zero s hsum m]
    have hm_nonneg : 0 ≤ (s.card : ℝ) * m ^ 2 := by positivity
    linarith
  have hshift_le : ∑ i ∈ s, (a i - m) ^ 2 ≤ (s.card : ℝ) * ((high - low) / 2) ^ 2 := by
    calc
      ∑ i ∈ s, (a i - m) ^ 2
          ≤ ∑ _i ∈ s, ((high - low) / 2) ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ sq_sub_midpoint_le (hbound i hi).1 (hbound i hi).2
      _ = (s.card : ℝ) * ((high - low) / 2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdiv_le : A / (s.card : ℝ) ≤ ((high - low) / 2) ^ 2 := by
    rw [div_le_iff₀ hcard_pos]
    linarith
  have hhalf_nonneg : 0 ≤ (high - low) / 2 := by linarith
  have hsqrt_le : Real.sqrt (A / (s.card : ℝ)) ≤ (high - low) / 2 := by
    calc
      Real.sqrt (A / (s.card : ℝ))
          ≤ Real.sqrt (((high - low) / 2) ^ 2) := Real.sqrt_le_sqrt hdiv_le
      _ = (high - low) / 2 := Real.sqrt_sq hhalf_nonneg
  have hupper : Real.sqrt (A / (s.card : ℝ)) ≤ high - m := by
    change Real.sqrt (A / (s.card : ℝ)) ≤ high - (high + low) / 2
    linarith
  have hlower : Real.sqrt (A / (s.card : ℝ)) ≤ m - low := by
    change Real.sqrt (A / (s.card : ℝ)) ≤ (high + low) / 2 - low
    linarith
  linarith

/-- **Zero-sum spread inequality (`Finset.Icc 1 k` form)**: if `1 ≤ k`, `a : ℕ → ℝ` satisfies
`a k ≤ a i ≤ a 1` for all `i ∈ Finset.Icc 1 k`, `∑ i ∈ Finset.Icc 1 k, a i = 0`, and
`A = ∑ i ∈ Finset.Icc 1 k, (a i) ^ 2`, then `2 * Real.sqrt (A / (k : ℝ)) ≤ a 1 - a k`. -/
theorem two_mul_sqrt_div_le_sub_of_sum_Icc_eq_zero {k : ℕ} (hk : 1 ≤ k) {a : ℕ → ℝ} {A : ℝ}
    (hbound : ∀ i ∈ Finset.Icc 1 k, a k ≤ a i ∧ a i ≤ a 1)
    (hsum : ∑ i ∈ Finset.Icc 1 k, a i = 0)
    (hA : A = ∑ i ∈ Finset.Icc 1 k, (a i) ^ 2) :
    2 * Real.sqrt (A / (k : ℝ)) ≤ a 1 - a k := by
  have hs : (Finset.Icc 1 k).Nonempty := Finset.nonempty_Icc.mpr hk
  have hcard : (Finset.Icc 1 k).card = k := by
    rw [Nat.card_Icc]
    omega
  simpa only [hcard] using
    two_mul_sqrt_div_card_finset_le_sub hs hbound hsum hA

/-- **Zero-sum spread inequality (`Fintype` form)**: for a nonempty finite index type `ι`, if
`a v ≤ a i ≤ a u` for every `i : ι`, `∑ i : ι, a i = 0`, and `A = ∑ i : ι, (a i) ^ 2`, then
`2 * Real.sqrt (A / (Fintype.card ι : ℝ)) ≤ a u - a v`. -/
theorem two_mul_sqrt_div_card_le_sub_of_sum_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} {u v : ι} {A : ℝ}
    (hbound : ∀ i : ι, a v ≤ a i ∧ a i ≤ a u)
    (hsum : ∑ i : ι, a i = 0)
    (hA : A = ∑ i : ι, (a i) ^ 2) :
    2 * Real.sqrt (A / (Fintype.card ι : ℝ)) ≤ a u - a v := by
  have hs : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  exact two_mul_sqrt_div_card_finset_le_sub hs (fun i _ ↦ hbound i) hsum hA

/-! ### Permutation moments and fiber counts in `Equiv.Perm (Fin n)` -/

/-- For any `y : Fin n → ℝ` and any two indices `i j : Fin n`, the sum of `y (σ i)` over all
permutations `σ : Equiv.Perm (Fin n)` equals the sum of `y (σ j)`. -/
private lemma sum_perm_apply_eq {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    (∑ σ : Equiv.Perm (Fin n), y (σ i)) = ∑ σ : Equiv.Perm (Fin n), y (σ j) := by
  refine Finset.sum_bij (fun σ _ ↦ σ * Equiv.swap i j) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro σ₁ _ σ₂ _ hmul
    exact mul_right_cancel hmul
  · intro τ _
    exact ⟨τ * Equiv.swap i j, Finset.mem_univ _, by simp [mul_assoc]⟩
  · intro σ _
    simp

/-- **First moment of `permPairing`**: if `∑ i : Fin n, x i = 0`, then the sum of
`permPairing x y σ` over all `σ : Equiv.Perm (Fin n)` is `0`. -/
theorem sum_permPairing_eq_zero {n : ℕ} {x : Fin n → ℝ} (hx_sum : ∑ i : Fin n, x i = 0)
    (y : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), permPairing x y σ = 0 := by
  rcases n with _ | m
  · simp [permPairing]
  · calc
      ∑ σ : Equiv.Perm (Fin (m + 1)), permPairing x y σ
          = ∑ i : Fin (m + 1), ∑ σ : Equiv.Perm (Fin (m + 1)), x i * y (σ i) := by
            simp_rw [permPairing_apply]
            exact Finset.sum_comm
      _ = ∑ i : Fin (m + 1), x i * ∑ σ : Equiv.Perm (Fin (m + 1)), y (σ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ i : Fin (m + 1), x i * ∑ σ : Equiv.Perm (Fin (m + 1)), y (σ 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sum_perm_apply_eq y i 0]
      _ = (∑ i : Fin (m + 1), x i) * ∑ σ : Equiv.Perm (Fin (m + 1)), y (σ 0) := by
            rw [← Finset.sum_mul]
      _ = 0 := by
            rw [hx_sum, zero_mul]

/-- Square-expansion identity splitting `(∑ i : Fin n, z i) ^ 2` into diagonal squares and ordered
off-diagonal products. -/
private lemma sq_sum_eq_sum_sq_add_sum_erase {n : ℕ} (z : Fin n → ℝ) :
    (∑ i : Fin n, z i) ^ 2 =
      (∑ i : Fin n, (z i) ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, z i * z j := by
  calc
    (∑ i : Fin n, z i) ^ 2
        = (∑ i : Fin n, z i) * ∑ j : Fin n, z j := sq _
    _ = ∑ i : Fin n, z i * ∑ j : Fin n, z j := Finset.sum_mul _ _ _
    _ = ∑ i : Fin n, ((z i) ^ 2 + ∑ j ∈ Finset.univ.erase i, z i * z j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    _ = (∑ i : Fin n, (z i) ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, z i * z j :=
          Finset.sum_add_distrib

/-- **Off-diagonal sum identity**: if `∑ i : Fin n, x i = 0` and `∑ i : Fin n, (x i) ^ 2 = 1`,
then `∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j = -1`. -/
theorem sum_erase_mul_eq_neg_one {n : ℕ} {x : Fin n → ℝ}
    (hx_sum : ∑ i : Fin n, x i = 0) (hx_sq : ∑ i : Fin n, (x i) ^ 2 = 1) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j = -1 := by
  have hexp := sq_sum_eq_sum_sq_add_sum_erase x
  rw [hx_sum, hx_sq] at hexp
  linarith

/-- Any two point-evaluation fibers `{σ : Equiv.Perm (Fin n) | σ i = i'}` and
`{σ : Equiv.Perm (Fin n) | σ i = j'}` have the same cardinality. -/
private lemma card_perm_filter_apply_eq_congr {n : ℕ} (i i' j' : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i').card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j').card := by
  refine Finset.card_bij (fun σ _ ↦ Equiv.swap i' j' * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left]
  · intro σ₁ _ σ₂ _ hmul
    exact mul_left_cancel hmul
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨Equiv.swap i' j' * τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hτ,
        Equiv.swap_apply_right]
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- **Point fiber count in `Equiv.Perm (Fin n)`**: for `1 ≤ n` and any `i i' : Fin n`, there are
exactly `(n - 1)!` permutations `σ` satisfying `σ i = i'`. -/
theorem card_perm_filter_apply_eq {n : ℕ} (hn : 1 ≤ n) (i i' : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i').card = Nat.factorial (n - 1) := by
  have hpart :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ j' : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j').card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hsum_const :
      (∑ j' : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j').card) =
        n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i').card := by
    calc
      (∑ j' : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j').card)
          = ∑ _j' : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i').card :=
            Finset.sum_congr rfl fun j' _ ↦ (card_perm_filter_apply_eq_congr i i' j').symm
      _ = n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i').card := by
            simp
  have huniv :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n * Nat.factorial (n - 1) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact (Nat.mul_factorial_pred (by omega)).symm
  have hmul :
      n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i').card =
        n * Nat.factorial (n - 1) := by
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Summing `(y (σ i)) ^ 2` over all permutations `σ : Equiv.Perm (Fin n)` yields
`(n - 1)! * ∑ i', (y i') ^ 2` when `1 ≤ n`. -/
theorem sum_perm_sq_apply {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (i : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), (y (σ i)) ^ 2 =
      (Nat.factorial (n - 1) : ℝ) * ∑ i' : Fin n, (y i') ^ 2 := by
  have hfib :=
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n))) (g := fun σ ↦ σ i)
      (fun _ _ ↦ Finset.mem_univ _) (fun σ ↦ (y (σ i)) ^ 2)).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  calc
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = i'), (y (σ i)) ^ 2)
        = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = i'), (y i') ^ 2 := by
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rw [(Finset.mem_filter.mp hσ).2]
    _ = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = i')).card : ℝ) * (y i') ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.factorial (n - 1) : ℝ) * (y i') ^ 2 := by
          rw [card_perm_filter_apply_eq hn i i']

/-- Explicit 2-transitivity witness on `Fin n`: for distinct pairs `i' ≠ j'` and `u ≠ v`, there is
a permutation `τ : Equiv.Perm (Fin n)` mapping `i' ↦ u` and `j' ↦ v`. -/
private lemma exists_perm_map_pair {n : ℕ} {i' j' u v : Fin n} (hij' : i' ≠ j') (huv : u ≠ v) :
    ∃ τ : Equiv.Perm (Fin n), τ i' = u ∧ τ j' = v := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i' u
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ j') v
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · have hτ₁_i' : τ₁ i' = u := Equiv.swap_apply_left i' u
    have hne : u ≠ τ₁ j' := by
      rw [← hτ₁_i']
      exact τ₁.injective.ne hij'
    rw [Equiv.Perm.mul_apply, hτ₁_i']
    exact Equiv.swap_apply_of_ne_of_ne hne huv
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (τ₁ j') v

/-- Any two ordered-pair fibers `{σ | σ i = i' ∧ σ j = j'}` and `{σ | σ i = u ∧ σ j = v}` with
`i' ≠ j'` and `u ≠ v` have the same cardinality. -/
private lemma card_perm_filter_apply_pair_eq_congr {n : ℕ} (i j : Fin n) {i' j' u v : Fin n}
    (hij' : i' ≠ j') (huv : u ≠ v) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i' ∧ σ j = j').card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = u ∧ σ j = v).card := by
  obtain ⟨τ, hτi, hτj⟩ := exists_perm_map_pair hij' huv
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ.1, hσ.2]
    exact ⟨hτi, hτj⟩
  · intro σ₁ _ σ₂ _ hmul
    exact mul_left_cancel hmul
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    refine ⟨τ⁻¹ * ρ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨τ.injective ?_, τ.injective ?_⟩
    · calc
        τ ((τ⁻¹ * ρ) i) = (τ * (τ⁻¹ * ρ)) i := (Equiv.Perm.mul_apply _ _ _).symm
        _ = ρ i := by simp
        _ = τ i' := hρ.1.trans hτi.symm
    · calc
        τ ((τ⁻¹ * ρ) j) = (τ * (τ⁻¹ * ρ)) j := (Equiv.Perm.mul_apply _ _ _).symm
        _ = ρ j := by simp
        _ = τ j' := hρ.2.trans hτj.symm

/-- **Ordered-pair fiber count in `Equiv.Perm (Fin n)`**: for `2 ≤ n` and distinct indices `i ≠ j`
and `i' ≠ j'` in `Fin n`, there are exactly `(n - 2)!` permutations `σ` satisfying `σ i = i'` and
`σ j = j'`. -/
theorem card_perm_filter_apply_pair_eq {n : ℕ} (hn : 2 ≤ n) {i j i' j' : Fin n}
    (hij : i ≠ j) (hij' : i' ≠ j') :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i' ∧ σ j = j').card =
      Nat.factorial (n - 2) := by
  let off : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (σ i, σ j) ∈ off := by
    intro σ _
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hij⟩
  have hpart :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ p ∈ off, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i, σ j) = p).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsum_const :
      (∑ p ∈ off, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i, σ j) = p).card) =
        off.card *
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i' ∧ σ j = j').card := by
    calc
      (∑ p ∈ off, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i, σ j) = p).card)
          = ∑ _p ∈ off,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i' ∧ σ j = j').card := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
            have hrewrite :
                (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i, σ j) = p) =
                  Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = p.1 ∧ σ j = p.2 := by
              ext σ
              simp [Prod.ext_iff]
            rw [hrewrite]
            exact (card_perm_filter_apply_pair_eq_congr i j hij' hp_ne).symm
      _ = off.card *
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i' ∧ σ j = j').card := by
            simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hoff_card : off.card = (m + 2) * (m + 1) := by
    simp only [off, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_eq_of_eq_add (by ring)
  have huniv :
      (Finset.univ : Finset (Equiv.Perm (Fin (m + 2)))).card =
        ((m + 2) * (m + 1)) * Nat.factorial m := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ,
      Nat.factorial_succ, mul_assoc]
  have hmul :
      ((m + 2) * (m + 1)) *
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦ σ i = i' ∧ σ j = j').card =
        ((m + 2) * (m + 1)) * Nat.factorial m := by
    calc
      ((m + 2) * (m + 1)) *
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦ σ i = i' ∧ σ j = j').card
          = off.card *
              (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦ σ i = i' ∧ σ j = j').card := by
            rw [hoff_card]
      _ = (Finset.univ : Finset (Equiv.Perm (Fin (m + 2)))).card := by
            rw [← hsum_const, ← hpart]
      _ = ((m + 2) * (m + 1)) * Nat.factorial m := huniv
  have hpos : 0 < (m + 2) * (m + 1) := by positivity
  have hres := Nat.eq_of_mul_eq_mul_left hpos hmul
  simpa using hres

/-- Rewriting a sum over `(Finset.univ : Finset (Fin n)).offDiag` as an iterated off-diagonal sum
over `u : Fin n` and `v ∈ Finset.univ.erase u`. -/
private lemma sum_offDiag_eq_sum_erase {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, g p.1 p.2) =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, g u v := by
  have hoff :
      (Finset.univ : Finset (Fin n)).offDiag =
        (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2 := by
    ext p
    simp [Finset.mem_offDiag]
  rw [hoff, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have herase :
      Finset.univ.erase u = (Finset.univ : Finset (Fin n)).filter fun v ↦ u ≠ v := by
    ext v
    simp [Finset.mem_erase, ne_comm]
  rw [herase, Finset.sum_filter]

/-- Summing `y (σ i) * y (σ j)` over all permutations `σ : Equiv.Perm (Fin n)` for `2 ≤ n` and
distinct indices `i ≠ j` yields `(n - 2)! * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, y u * y v`. -/
theorem sum_perm_mul_apply {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ σ : Equiv.Perm (Fin n), y (σ i) * y (σ j) =
      (Nat.factorial (n - 2) : ℝ) * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, y u * y v := by
  let off : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (σ i, σ j) ∈ off := by
    intro σ _
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hij⟩
  have hfib :=
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := off) (g := fun σ ↦ (σ i, σ j)) hmaps (fun σ ↦ y (σ i) * y (σ j))).symm
  rw [hfib, ← sum_offDiag_eq_sum_erase (fun u v ↦ y u * y v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hrewrite :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i, σ j) = p) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = p.1 ∧ σ j = p.2 := by
    ext σ
    simp [Prod.ext_iff]
  calc
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ (σ i, σ j) = p), y (σ i) * y (σ j))
        = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = p.1 ∧ σ j = p.2),
            y p.1 * y p.2 := by
          rw [hrewrite]
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rcases (Finset.mem_filter.mp hσ).2 with ⟨h₁, h₂⟩
          rw [h₁, h₂]
    _ = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = p.1 ∧ σ j = p.2)).card : ℝ) *
          (y p.1 * y p.2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.factorial (n - 2) : ℝ) * (y p.1 * y p.2) := by
          rw [card_perm_filter_apply_pair_eq hn hij hp_ne]

/-- **Second moment of `permPairing`**: for `2 ≤ n` and normalized zero-sum vectors
`x y : Fin n → ℝ`, the sum of `(permPairing x y σ) ^ 2` over `σ : Equiv.Perm (Fin n)` equals
`(n : ℝ) * (Nat.factorial (n - 2) : ℝ)`. -/
theorem sum_permPairing_sq {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ}
    (hx_sum : ∑ i : Fin n, x i = 0) (hy_sum : ∑ i : Fin n, y i = 0)
    (hx_sq : ∑ i : Fin n, (x i) ^ 2 = 1) (hy_sq : ∑ i : Fin n, (y i) ^ 2 = 1) :
    ∑ σ : Equiv.Perm (Fin n), (permPairing x y σ) ^ 2 =
      (n : ℝ) * (Nat.factorial (n - 2) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hx_off : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j = -1 :=
    sum_erase_mul_eq_neg_one hx_sum hx_sq
  have hy_off : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, y u * y v = -1 :=
    sum_erase_mul_eq_neg_one hy_sum hy_sq
  have hpoint_sq : ∀ σ : Equiv.Perm (Fin n),
      (permPairing x y σ) ^ 2 =
        (∑ i : Fin n, (x i) ^ 2 * (y (σ i)) ^ 2) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (x i * x j) * (y (σ i) * y (σ j)) := by
    intro σ
    rw [permPairing_apply, sq_sum_eq_sum_sq_add_sum_erase]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiag :
      (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, (x i) ^ 2 * (y (σ i)) ^ 2) =
        (Nat.factorial (n - 1) : ℝ) := by
    calc
      (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, (x i) ^ 2 * (y (σ i)) ^ 2)
          = ∑ i : Fin n, (x i) ^ 2 * ∑ σ : Equiv.Perm (Fin n), (y (σ i)) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, (x i) ^ 2 * ((Nat.factorial (n - 1) : ℝ) * 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sum_perm_sq_apply hn1 y i, hy_sq]
      _ = (∑ i : Fin n, (x i) ^ 2) * (Nat.factorial (n - 1) : ℝ) := by
            rw [← Finset.sum_mul, mul_one]
      _ = (Nat.factorial (n - 1) : ℝ) := by
            rw [hx_sq, one_mul]
  have hoff :
      (∑ σ : Equiv.Perm (Fin n),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (x i * x j) * (y (σ i) * y (σ j))) =
        (Nat.factorial (n - 2) : ℝ) := by
    calc
      (∑ σ : Equiv.Perm (Fin n),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (x i * x j) * (y (σ i) * y (σ j)))
          = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
              ∑ j ∈ Finset.univ.erase i, (x i * x j) * (y (σ i) * y (σ j)) :=
            Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x i * x j) * ∑ σ : Equiv.Perm (Fin n), y (σ i) * y (σ j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (x i * x j) * ((Nat.factorial (n - 2) : ℝ) * (-1)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            rw [sum_perm_mul_apply hn y hij, hy_off]
      _ = (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j) *
            ((Nat.factorial (n - 2) : ℝ) * (-1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (Nat.factorial (n - 2) : ℝ) := by
            rw [hx_off]
            ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfact_rel :
      (Nat.factorial ((m + 2) - 1) : ℝ) + (Nat.factorial ((m + 2) - 2) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * (Nat.factorial ((m + 2) - 2) : ℝ) := by
    have hsub1 : (m + 2) - 1 = m + 1 := by omega
    have hsub2 : (m + 2) - 2 = m := by omega
    rw [hsub1, hsub2, Nat.factorial_succ]
    push_cast
    ring
  calc
    ∑ σ : Equiv.Perm (Fin (m + 2)), (permPairing x y σ) ^ 2
        = (∑ σ : Equiv.Perm (Fin (m + 2)), ∑ i : Fin (m + 2), (x i) ^ 2 * (y (σ i)) ^ 2) +
            ∑ σ : Equiv.Perm (Fin (m + 2)),
              ∑ i : Fin (m + 2), ∑ j ∈ Finset.univ.erase i,
                (x i * x j) * (y (σ i) * y (σ j)) := by
          simp_rw [hpoint_sq]
          exact Finset.sum_add_distrib
    _ = (Nat.factorial ((m + 2) - 1) : ℝ) + (Nat.factorial ((m + 2) - 2) : ℝ) := by
          rw [hdiag, hoff]
    _ = ((m + 2 : ℕ) : ℝ) * (Nat.factorial ((m + 2) - 2) : ℝ) := hfact_rel

/-! ### Main inequality in `Fin n → ℝ` and 1-indexed `ℕ → ℝ` forms -/

/-- **Reversal pairing lower bound (`Fin n → ℝ` form)**: for `2 ≤ n` and antitone vectors
`x y : Fin n → ℝ` with zero sum and unit sum of squares,
`2 / Real.sqrt ((n : ℝ) - 1) ≤ ∑ i : Fin n, (x i * y i - x i * y (Fin.rev i))`. -/
theorem two_div_sqrt_sub_one_le_sum_mul_sub_rev {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ}
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hx_sum : ∑ i, x i = 0) (hy_sum : ∑ i, y i = 0)
    (hx_sq : ∑ i, (x i) ^ 2 = 1) (hy_sq : ∑ i, (y i) ^ 2 = 1) :
    2 / Real.sqrt ((n : ℝ) - 1) ≤ ∑ i : Fin n, (x i * y i - x i * y (Fin.rev i)) := by
  have hspread :=
    two_mul_sqrt_div_card_le_sub_of_sum_eq_zero
      (ι := Equiv.Perm (Fin n)) (a := permPairing x y)
      (u := (1 : Equiv.Perm (Fin n))) (v := Fin.revPerm)
      (A := (n : ℝ) * (Nat.factorial (n - 2) : ℝ))
      (fun σ ↦ ⟨permPairing_revPerm_le hx_anti hy_anti σ, permPairing_le_one hx_anti hy_anti σ⟩)
      (sum_permPairing_eq_zero hx_sum y)
      (sum_permPairing_sq hn hx_sum hy_sum hx_sq hy_sq).symm
  rw [permPairing_one_sub_revPerm, Fintype.card_perm, Fintype.card_fin] at hspread
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hratio :
      (((m + 2 : ℕ) : ℝ) * (Nat.factorial ((m + 2) - 2) : ℝ)) /
          (Nat.factorial (m + 2) : ℝ) =
        1 / (((m + 2 : ℕ) : ℝ) - 1) := by
    have hsub : (m + 2) - 2 = m := by omega
    have hden1 : (Nat.factorial (m + 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
    have hden2 : (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
      push_cast
      linarith
    rw [div_eq_div_iff hden1 hden2, hsub, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hsqrt_eq :
      2 * Real.sqrt ((((m + 2 : ℕ) : ℝ) * (Nat.factorial ((m + 2) - 2) : ℝ)) /
          (Nat.factorial (m + 2) : ℝ)) =
        2 / Real.sqrt (((m + 2 : ℕ) : ℝ) - 1) := by
    rw [hratio, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
  linarith

/-- Reindexing helper identifying `∑ i : Fin n, g (i.1 + 1)` with `∑ k ∈ Finset.Icc 1 n, g k`. -/
private lemma sum_fin_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (g : ℕ → α) :
    (∑ i : Fin n, g ((i : ℕ) + 1)) = ∑ k ∈ Finset.Icc 1 n, g k := by
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ hij
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · intro _ _
    rfl

/-- **Reversal pairing lower bound (1-indexed `Finset.Icc 1 n` form)**: for `2 ≤ n` and sequences
`x y : ℕ → ℝ` that are antitone on `Set.Icc 1 n` with
`∑ i ∈ Finset.Icc 1 n, x i = ∑ i ∈ Finset.Icc 1 n, y i = 0` and
`∑ i ∈ Finset.Icc 1 n, (x i) ^ 2 = ∑ i ∈ Finset.Icc 1 n, (y i) ^ 2 = 1`, we have
`2 / Real.sqrt ((n : ℝ) - 1) ≤ ∑ i ∈ Finset.Icc 1 n, (x i * y i - x i * y (n + 1 - i))`. -/
theorem two_div_sqrt_sub_one_le_sum_Icc_mul_sub_rev {n : ℕ} (hn : 2 ≤ n) {x y : ℕ → ℝ}
    (hx_anti : AntitoneOn x (Set.Icc 1 n)) (hy_anti : AntitoneOn y (Set.Icc 1 n))
    (hx_sum : ∑ i ∈ Finset.Icc 1 n, x i = 0) (hy_sum : ∑ i ∈ Finset.Icc 1 n, y i = 0)
    (hx_sq : ∑ i ∈ Finset.Icc 1 n, (x i) ^ 2 = 1) (hy_sq : ∑ i ∈ Finset.Icc 1 n, (y i) ^ 2 = 1) :
    2 / Real.sqrt ((n : ℝ) - 1) ≤ ∑ i ∈ Finset.Icc 1 n, (x i * y i - x i * y (n + 1 - i)) := by
  let x' : Fin n → ℝ := fun i ↦ x ((i : ℕ) + 1)
  let y' : Fin n → ℝ := fun i ↦ y ((i : ℕ) + 1)
  have hmem : ∀ i : Fin n, (i : ℕ) + 1 ∈ Set.Icc 1 n := by
    intro i
    simp only [Set.mem_Icc]
    omega
  have hx'_anti : Antitone x' := fun i j hij ↦
    hx_anti (hmem i) (hmem j) (Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hij) 1)
  have hy'_anti : Antitone y' := fun i j hij ↦
    hy_anti (hmem i) (hmem j) (Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hij) 1)
  have hx'_sum : ∑ i : Fin n, x' i = 0 := by
    dsimp [x']
    rw [sum_fin_succ_eq_sum_Icc, hx_sum]
  have hy'_sum : ∑ i : Fin n, y' i = 0 := by
    dsimp [y']
    rw [sum_fin_succ_eq_sum_Icc, hy_sum]
  have hx'_sq : ∑ i : Fin n, (x' i) ^ 2 = 1 := by
    dsimp [x']
    rw [sum_fin_succ_eq_sum_Icc (g := fun k ↦ (x k) ^ 2), hx_sq]
  have hy'_sq : ∑ i : Fin n, (y' i) ^ 2 = 1 := by
    dsimp [y']
    rw [sum_fin_succ_eq_sum_Icc (g := fun k ↦ (y k) ^ 2), hy_sq]
  have hmain :=
    two_div_sqrt_sub_one_le_sum_mul_sub_rev hn hx'_anti hy'_anti hx'_sum hy'_sum hx'_sq hy'_sq
  have hrev_idx : ∀ i : Fin n, ((Fin.rev i : ℕ) + 1) = n + 1 - ((i : ℕ) + 1) := by
    intro i
    rw [Fin.val_rev]
    omega
  have hsum_eq :
      (∑ i : Fin n, (x' i * y' i - x' i * y' (Fin.rev i))) =
        ∑ k ∈ Finset.Icc 1 n, (x k * y k - x k * y (n + 1 - k)) := by
    calc
      (∑ i : Fin n, (x' i * y' i - x' i * y' (Fin.rev i)))
          = ∑ i : Fin n,
              (x ((i : ℕ) + 1) * y ((i : ℕ) + 1) -
                x ((i : ℕ) + 1) * y (n + 1 - ((i : ℕ) + 1))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change x ((i : ℕ) + 1) * y ((i : ℕ) + 1) -
                x ((i : ℕ) + 1) * y ((Fin.rev i : ℕ) + 1) =
              x ((i : ℕ) + 1) * y ((i : ℕ) + 1) -
                x ((i : ℕ) + 1) * y (n + 1 - ((i : ℕ) + 1))
            rw [hrev_idx i]
      _ = ∑ k ∈ Finset.Icc 1 n, (x k * y k - x k * y (n + 1 - k)) :=
            sum_fin_succ_eq_sum_Icc n fun k ↦ x k * y k - x k * y (n + 1 - k)
  rwa [hsum_eq] at hmain

/-! ### Joint non-vacuity and sharpness witness -/

/-- The canonical balanced vector in `Fin n → ℝ`, sending index `0` to `(Real.sqrt 2)⁻¹`, index
`n - 1` (when distinct from `0`) to `-(Real.sqrt 2)⁻¹`, and all intermediate indices to `0`. For
every `2 ≤ n`, it simultaneously satisfies `Antitone`, zero sum, and unit sum of squares, and at
`n = 2` it attains equality in `two_div_sqrt_sub_one_le_sum_mul_sub_rev`. -/
noncomputable def canonicalBalancedVec (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then (Real.sqrt 2)⁻¹
  else if (i : ℕ) = n - 1 then -(Real.sqrt 2)⁻¹
  else 0

/-- Definitional unfolding of `canonicalBalancedVec`. -/
theorem canonicalBalancedVec_def (n : ℕ) :
    canonicalBalancedVec n = fun i : Fin n ↦
      if (i : ℕ) = 0 then (Real.sqrt 2)⁻¹
      else if (i : ℕ) = n - 1 then -(Real.sqrt 2)⁻¹
      else 0 := by
  rfl

@[simp, grind =]
theorem canonicalBalancedVec_apply (n : ℕ) (i : Fin n) :
    canonicalBalancedVec n i =
      if (i : ℕ) = 0 then (Real.sqrt 2)⁻¹
      else if (i : ℕ) = n - 1 then -(Real.sqrt 2)⁻¹
      else 0 := by
  rfl

/-- `canonicalBalancedVec n` is antitone for every `n : ℕ`. -/
theorem antitone_canonicalBalancedVec (n : ℕ) : Antitone (canonicalBalancedVec n) := by
  intro i j hij
  have hij_val : (i : ℕ) ≤ (j : ℕ) := Fin.le_iff_val_le_val.mp hij
  have hj_lt : (j : ℕ) < n := j.2
  have hpos : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  by_cases hj0 : (j : ℕ) = 0
  · have hi0 : (i : ℕ) = 0 := by omega
    simp [canonicalBalancedVec_apply, hi0, hj0]
  · by_cases hjn1 : (j : ℕ) = n - 1
    · have hn1 : n - 1 ≠ 0 := by omega
      simp only [canonicalBalancedVec_apply, hjn1, hn1, ↓reduceIte]
      split_ifs <;> linarith
    · have hin1 : (i : ℕ) ≠ n - 1 := by omega
      simp only [canonicalBalancedVec_apply, hj0, hjn1, hin1, ↓reduceIte]
      split_ifs <;> linarith

/-- Helper summing a function on `Fin n` (`2 ≤ n`) supported on the endpoints `0` and `n - 1`. -/
private lemma sum_fin_endpoints {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ)
    (hmid : ∀ i : Fin n, (i : ℕ) ≠ 0 → (i : ℕ) ≠ n - 1 → g i = 0) :
    (∑ i : Fin n, g i) = g ⟨0, by omega⟩ + g ⟨n - 1, by omega⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₁ ≠ i₀ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, g i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi₀ : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    refine hmid i (fun h0 ↦ hi₀ (Fin.ext h0)) (fun hn1 ↦ hi₁ (Fin.ext hn1))
  rw [hrest, add_zero]

/-- For every `2 ≤ n`, the coordinates of `canonicalBalancedVec n` sum to `0`. -/
theorem sum_canonicalBalancedVec {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, canonicalBalancedVec n i = 0 := by
  rw [sum_fin_endpoints hn (canonicalBalancedVec n)]
  · have hn1 : n - 1 ≠ 0 := by omega
    simp [canonicalBalancedVec_apply, hn1]
  · intro i hi0 hin1
    simp [canonicalBalancedVec_apply, hi0, hin1]

/-- For every `2 ≤ n`, the squared coordinates of `canonicalBalancedVec n` sum to `1`. -/
theorem sum_canonicalBalancedVec_sq {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, (canonicalBalancedVec n i) ^ 2 = 1 := by
  rw [sum_fin_endpoints hn (fun i ↦ (canonicalBalancedVec n i) ^ 2)]
  · have hn1 : n - 1 ≠ 0 := by omega
    simp only [canonicalBalancedVec_apply, ↓reduceIte, hn1, neg_sq]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · intro i hi0 hin1
    simp [canonicalBalancedVec_apply, hi0, hin1]

/-- **Joint intended-domain non-vacuity**: for every `2 ≤ n`, `canonicalBalancedVec n`
simultaneously satisfies `Antitone`, zero sum, and unit sum of squares. -/
theorem canonicalBalancedVec_hypotheses {n : ℕ} (hn : 2 ≤ n) :
    Antitone (canonicalBalancedVec n) ∧
      (∑ i : Fin n, canonicalBalancedVec n i = 0) ∧
      (∑ i : Fin n, (canonicalBalancedVec n i) ^ 2 = 1) :=
  ⟨antitone_canonicalBalancedVec n, sum_canonicalBalancedVec hn, sum_canonicalBalancedVec_sq hn⟩

/-- Evaluating the reversal-pairing objective at `x = y = canonicalBalancedVec n` gives `2` for
every `2 ≤ n`. -/
theorem sum_mul_sub_rev_canonicalBalancedVec {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n,
      (canonicalBalancedVec n i * canonicalBalancedVec n i -
        canonicalBalancedVec n i * canonicalBalancedVec n (Fin.rev i)) = 2 := by
  rw [sum_fin_endpoints hn]
  · have hn1 : n - 1 ≠ 0 := by omega
    have hrev0 : (Fin.rev (⟨0, by omega⟩ : Fin n) : ℕ) = n - 1 := by
      simp only [Fin.val_rev]
    have hrev1 : (Fin.rev (⟨n - 1, by omega⟩ : Fin n) : ℕ) = 0 := by
      simp only [Fin.val_rev]
      omega
    simp only [canonicalBalancedVec_apply, hrev0, hrev1, ↓reduceIte, hn1]
    have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  · intro i hi0 hin1
    have hzero : canonicalBalancedVec n i = 0 := by
      simp [canonicalBalancedVec_apply, hi0, hin1]
    rw [hzero, zero_mul, zero_mul, sub_self]

/-- **Sharpness at `n = 2`**: at `n = 2`, `x = y = canonicalBalancedVec 2` attains equality
`∑ i : Fin 2, (x i * x i - x i * x (Fin.rev i)) = 2 = 2 / Real.sqrt ((2 : ℝ) - 1)`. -/
theorem sum_mul_sub_rev_canonicalBalancedVec_two_eq_bound :
    ∑ i : Fin 2,
      (canonicalBalancedVec 2 i * canonicalBalancedVec 2 i -
        canonicalBalancedVec 2 i * canonicalBalancedVec 2 (Fin.rev i)) =
      2 ∧
    2 / Real.sqrt ((2 : ℝ) - 1) = 2 := by
  refine ⟨sum_mul_sub_rev_canonicalBalancedVec (by decide), ?_⟩
  norm_num

end Papers.arxiv_2404_11639
