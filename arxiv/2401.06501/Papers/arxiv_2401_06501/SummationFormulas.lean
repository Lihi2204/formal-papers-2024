module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Binomial
public import Papers.arxiv_2401_06501.Operators

import Mathlib.RingTheory.Binomial

/-!
# Finite and Infinite Summation Formulas for Discrete Appell Functions

Finite Chu-Vandermonde shift summation formulas and infinite binomial generating-function sums for
the first and second discrete Appell functions $\mathcal{F}_2^{(1)}$ and $\mathcal{F}_2^{(2)}$ of
Ravi Dwivedi and Vivek Sahai (`arXiv:2401.06501v1`), together with explicit divergence
counterexamples witnessing the necessity of the unit-disk hypothesis `‖z‖ < 1` on the infinite
generating series, formalized under standard Lean axioms.

## Main declarations

- **Finite and infinite summation formulas for `discreteAppellF2₁`**:
  `discreteAppellF2₁_sum_shift_b₁`, `discreteAppellF2₁_sum_shift_b₂`,
  `hasSum_discreteAppellF2₁_shift_a`, `tsum_discreteAppellF2₁_shift_a`,
  `hasSum_discreteAppellF2₁_shift_b₁`, `tsum_discreteAppellF2₁_shift_b₁`,
  `hasSum_discreteAppellF2₁_shift_b₂`, `tsum_discreteAppellF2₁_shift_b₂`.
- **Finite and infinite summation formulas for `discreteAppellF2₂`**:
  `discreteAppellF2₂_sum_shift_b₁`, `discreteAppellF2₂_sum_shift_b₂`,
  `hasSum_discreteAppellF2₂_shift_a`, `tsum_discreteAppellF2₂_shift_a`,
  `hasSum_discreteAppellF2₂_shift_b₁`, `tsum_discreteAppellF2₂_shift_b₁`,
  `hasSum_discreteAppellF2₂_shift_b₂`, `tsum_discreteAppellF2₂_shift_b₂`.
- **Divergence counterexamples outside `‖z‖ < 1`**:
  `not_summable_discreteAppellF2₁_shift_a_at_two`,
  `not_summable_discreteAppellF2₁_shift_b₁_at_two`,
  `not_summable_discreteAppellF2₁_shift_b₂_at_two`,
  `not_summable_discreteAppellF2₂_shift_a_at_two`,
  `not_summable_discreteAppellF2₂_shift_b₁_at_two`,
  `not_summable_discreteAppellF2₂_shift_b₂_at_two`.

## Source correspondence

- Section 4, `main.tex` lines 362–414 (Theorem 4.1, Eqs. (4.1)–(4.5)):
  `discreteAppellF2₁_sum_shift_b₁`, `discreteAppellF2₁_sum_shift_b₂`,
  `hasSum_discreteAppellF2₁_shift_a`, `tsum_discreteAppellF2₁_shift_a`,
  `hasSum_discreteAppellF2₁_shift_b₁`, `tsum_discreteAppellF2₁_shift_b₁`,
  `hasSum_discreteAppellF2₁_shift_b₂`, `tsum_discreteAppellF2₁_shift_b₂`,
  `not_summable_discreteAppellF2₁_shift_a_at_two`.
- Section 6.3, `main.tex` lines 719–736 (Theorem 6.2, Eqs. (6.17)–(6.20)):
  `discreteAppellF2₂_sum_shift_b₁`, `discreteAppellF2₂_sum_shift_b₂`,
  `hasSum_discreteAppellF2₂_shift_a`, `tsum_discreteAppellF2₂_shift_a`,
  `hasSum_discreteAppellF2₂_shift_b₁`, `tsum_discreteAppellF2₂_shift_b₁`,
  `hasSum_discreteAppellF2₂_shift_b₂`, `tsum_discreteAppellF2₂_shift_b₂`,
  `not_summable_discreteAppellF2₂_shift_a_at_two`.

## Notes

1. **Omitted convergence condition `|z| < 1` on infinite generating sums** (`main.tex` Section 4
   Theorem, lines 371–376, and Section 6.3 Theorem, lines 729–734): The six infinite summation
   formulas rely on the binomial expansion $(1 - z)^{-w} = \sum_{r = 0}^{\infty} \frac{(w)_r}{r!}
   z^r$ (`main.tex` line 408), which requires $|z| < 1$ when $w \notin -\mathbb{N}$, but $|z| < 1$
   is omitted from both theorem statements. At $a = b_1 = b_2 = c_1 = c_2 = 1$, $t_1 = t_2 = t = 0$,
   $k_1 = k_2 = k = 1$, $x = y = 0$ (satisfying $\mathrm{Re}(c_1) = \mathrm{Re}(c_2) = 1$ and
   $|x| + |y| = 0 < 1$), and $z = 2$, both $\mathcal{F}_2^{(1)}$ and $\mathcal{F}_2^{(2)}$ equal $1$
   for all $r \ge 0$, reducing all six series to the divergent geometric series $\sum_{r = 0}^\infty
   2^r$ (`not_summable_discreteAppellF2₁_shift_a_at_two`,
   `not_summable_discreteAppellF2₂_shift_a_at_two`, and their $b_1, b_2$ counterparts). Imposing
   `‖z‖ < 1` yields the exact `HasSum` and `tsum` identities.
2. **Typographical slips in displayed summation formulas**:
   - In Section 4 Eq. (4.2) (`main.tex` line 370), the right-hand side prints
     $\mathcal{F}_1^{(1)}$ instead of $\mathcal{F}_2^{(1)}$ (`discreteAppellF2₁_sum_shift_b₂`). Also
     in Eq. (4.6) (the proof of Eq. (4.1)), line 384 prints $(1 - b_1 + s)_{r - s}$ for
     $(1 - b_1 - r)_{r - s}$ (silently corrected on line 386), and line 411 prints $k$ for
     $k_1, k_2$.
   - In Section 6.3 (`main.tex` lines 724 and 726, Eq. (6.17)), the two finite sums for
     $\mathcal{F}_2^{(2)}(a, b_1, b_2; c_1, c_2; t, k, x, y)$ retain unbound copy-paste symbols
     $t_1, t_2$ from Section 4: line 724 prints $(-t_1)_{sk}$ and an extra argument
     $(..., t - sk, t_2, k, x, y)$, and line 726 prints $(-t_2)_{sk}$, instead of $(-t)_{sk}$ and
     $(..., t - sk, k, x, y)$ (`discreteAppellF2₂_sum_shift_b₁`, `discreteAppellF2₂_sum_shift_b₂`).
   - In Section 6.3 (`main.tex` line 734), the third infinite sum prints superscript
     $\mathcal{F}_2^{(1)}$ (with 9 arguments) on the right-hand side instead of
     $\mathcal{F}_2^{(2)}$ (`hasSum_discreteAppellF2₂_shift_b₂`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Internal Symmetry, Pochhammer, and Binomial Series Helpers -/

private lemma discreteAppellF2₁Term_symm (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      discreteAppellF2₁Term a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x (Equiv.prodComm ℕ ℕ p) := by
  simp only [discreteAppellF2₁Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm p.1 p.2]
  ring

private lemma discreteAppellF2₁_symm (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x := by
  rw [discreteAppellF2₁_def, discreteAppellF2₁_def]
  simp_rw [discreteAppellF2₁Term_symm a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq _

private lemma discreteAppellF2₂Term_symm (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p =
      discreteAppellF2₂Term a b₂ b₁ c₂ c₁ t k y x (Equiv.prodComm ℕ ℕ p) := by
  simp only [discreteAppellF2₂Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm p.1 p.2]
  ring

private lemma discreteAppellF2₂_symm (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      discreteAppellF2₂ a b₂ b₁ c₂ c₁ t k y x := by
  rw [discreteAppellF2₂_def, discreteAppellF2₂_def]
  simp_rw [discreteAppellF2₂Term_symm a b₁ b₂ c₁ c₂ t k x y]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq _

private lemma ascPochhammer_eval_add_one (x : ℂ) (m : ℕ) :
    (ascPochhammer ℂ m).eval (x + 1) =
      (ascPochhammer ℂ m).eval x + (m : ℂ) * (ascPochhammer ℂ (m - 1)).eval (x + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ_left, Nat.add_sub_cancel]
    push_cast
    ring

private lemma ascPochhammer_add_nat_eq_sum (b : ℂ) (r m : ℕ) :
    (ascPochhammer ℂ m).eval (b + r) =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) *
          (ascPochhammer ℂ (m - s)).eval (b + s) := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    have hb : b + ((r + 1 : ℕ) : ℂ) = (b + 1) + (r : ℂ) := by push_cast; ring
    rw [hb, ih (b + 1)]
    have hstep : ∀ s : ℕ,
        (r.choose s : ℂ) * (m.descFactorial s : ℂ) *
            (ascPochhammer ℂ (m - s)).eval ((b + 1) + s) =
          (r.choose s : ℂ) * (m.descFactorial s : ℂ) *
              (ascPochhammer ℂ (m - s)).eval (b + s) +
            (r.choose s : ℂ) * (m.descFactorial (s + 1) : ℂ) *
              (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ)) := fun s ↦ by
      have hbs : (b + 1) + (s : ℂ) = (b + s) + 1 := by ring
      have hbs' : (b + (s : ℂ)) + 1 = b + ((s + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hbs, ascPochhammer_eval_add_one, hbs', Nat.sub_sub, Nat.descFactorial_succ]
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ r, Finset.sum_range_succ _ r,
      Finset.sum_range_succ' _ (r + 1)]
    have hmid :
        (∑ s ∈ Finset.range r,
            (r.choose (s + 1) : ℂ) * (m.descFactorial (s + 1) : ℂ) *
              (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ))) +
          (∑ s ∈ Finset.range r,
            (r.choose s : ℂ) * (m.descFactorial (s + 1) : ℂ) *
              (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ))) =
        ∑ s ∈ Finset.range r,
          ((r + 1).choose (s + 1) : ℂ) * (m.descFactorial (s + 1) : ℂ) *
            (ascPochhammer ℂ (m - (s + 1))).eval (b + ((s + 1 : ℕ) : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.choose_succ_succ r s]
      push_cast
      ring
    rw [Finset.sum_range_succ _ r]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    linear_combination hmid

private lemma descFactorial_add_mul_factorial (s m' : ℕ) :
    (s + m').descFactorial s * m'.factorial = (s + m').factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_add, Nat.succ_descFactorial_succ, mul_assoc, ih, Nat.factorial_succ]

private lemma descFactorial_add_cast_ne_zero (s m' : ℕ) :
    (((s + m').descFactorial s : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast left_ne_zero_of_mul
    (descFactorial_add_mul_factorial s m' ▸ Nat.factorial_ne_zero (s + m'))

private lemma ascPochhammer_shift_comm (w : ℂ) (r k : ℕ) :
    (ascPochhammer ℂ r).eval w * (ascPochhammer ℂ k).eval (w + r) =
      (ascPochhammer ℂ k).eval w * (ascPochhammer ℂ r).eval (w + k) := by
  rw [← ascPochhammer_eval_add_nat w r k, Nat.add_comm r k, ascPochhammer_eval_add_nat w k r]

private lemma hasSum_ascPochhammer_div_factorial_mul_pow (w : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun r : ℕ ↦ (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) * z ^ r)
      ((1 - z) ^ (-w)) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hz
  have hsum := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero w).hasSum (y := z)
    (by simpa using hmem)
  rw [zero_add, one_div, ← Complex.cpow_neg] at hsum
  refine hsum.congr_fun fun r ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul]
  have hchoose : Ring.choose (w + (r : ℂ) - 1) r =
      (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) := by
    rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
    have hw : w + (r : ℂ) - 1 - (r : ℂ) + 1 = w := by ring
    rw [hw, Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul, inv_mul_eq_div]
  rw [hchoose]

private lemma hasSum_pochhammer_shift_mul (w : ℂ) (d : ℕ) (rest : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) * z ^ r *
          ((ascPochhammer ℂ d).eval (w + r) * rest))
      ((ascPochhammer ℂ d).eval w * rest * (1 - z) ^ (-(w + (d : ℂ)))) := by
  have hfun : ∀ r : ℕ,
      (ascPochhammer ℂ r).eval w / (r.factorial : ℂ) * z ^ r *
          ((ascPochhammer ℂ d).eval (w + r) * rest) =
        ((ascPochhammer ℂ d).eval w * rest) *
          ((ascPochhammer ℂ r).eval (w + (d : ℂ)) / (r.factorial : ℂ) * z ^ r) := fun r ↦ by
    simp only [div_eq_mul_inv]
    linear_combination (r.factorial : ℂ)⁻¹ * z ^ r * rest * ascPochhammer_shift_comm w r d
  simp_rw [hfun]
  exact (hasSum_ascPochhammer_div_factorial_mul_pow (w + (d : ℂ)) hz).mul_left
    ((ascPochhammer ℂ d).eval w * rest)

private lemma cpow_neg_add_two_mul_pow (a x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (m n : ℕ) :
    (1 - z) ^ (-(a + (m : ℂ) + (n : ℂ))) * x ^ m * y ^ n =
      (1 - z) ^ (-a) * (x / (1 - z)) ^ m * (y / (1 - z)) ^ n := by
  have hw : 1 - z ≠ 0 := fun h ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    subst hz1; simp at hz
  have hexp : -(a + (m : ℂ) + (n : ℂ)) = -a + (-(m : ℂ)) + (-(n : ℂ)) := by ring
  rw [hexp, Complex.cpow_add _ _ hw, Complex.cpow_add _ _ hw, Complex.cpow_neg (1 - z) (m : ℂ),
    Complex.cpow_neg (1 - z) (n : ℂ), Complex.cpow_natCast, Complex.cpow_natCast,
    div_pow, div_pow, div_eq_mul_inv (x ^ m), div_eq_mul_inv (y ^ n)]
  ring

private lemma cpow_neg_add_one_mul_pow (b x : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    (1 - z) ^ (-(b + (m : ℂ))) * x ^ m = (1 - z) ^ (-b) * (x / (1 - z)) ^ m := by
  simpa using cpow_neg_add_two_mul_pow b x 1 hz m 0

private lemma not_summable_pochhammer_one_mul_one {F : ℕ → ℂ} (hF : ∀ r : ℕ, F r = 1) :
    ¬ Summable (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r * F r) := by
  have hp1 : ∀ r : ℕ, (ascPochhammer ℂ r).eval (1 : ℂ) = (r.factorial : ℂ) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
  have heq : (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r * F r) =
      fun r : ℕ ↦ (2 : ℂ) ^ r := by
    ext r
    have hrf : ((r.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hF r, hp1 r, div_self hrf]
    ring
  rw [heq]
  intro h
  have htend : Filter.Tendsto (fun r : ℕ ↦ ‖(2 : ℂ) ^ r‖) Filter.cofinite (nhds 0) := by
    simpa only [Function.comp_def, norm_zero] using
      continuous_norm.continuousAt.tendsto.comp h.tendsto_cofinite_zero
  have hev : ∀ᶠ r : ℕ in Filter.cofinite, ‖(2 : ℂ) ^ r‖ < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  have hempty : {r : ℕ | ‖(2 : ℂ) ^ r‖ < 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun r hr ↦ by
      have hge : (1 : ℝ) ≤ ‖(2 : ℂ) ^ r‖ := by
        rw [norm_pow, Complex.norm_ofNat]
        exact one_le_pow₀ (by norm_num)
      exact not_lt_of_ge hge hr
  have hmem : {r : ℕ | ‖(2 : ℂ) ^ r‖ < 1} ∈ Filter.cofinite := hev
  rw [hempty] at hmem
  exact Filter.empty_notMem Filter.cofinite hmem

/-! ### Section 1: Finite and Infinite Summation Formulas for `discreteAppellF2₁` -/

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r` as a binomial sum
over `s ∈ {0, …, r}` of `ℱ₂⁽¹⁾` evaluated at `a + s`, `b₁ + s`, `c₁ + s`, and `t₁ - s k₁`. -/
theorem discreteAppellF2₁_sum_shift_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (r t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₁) *
              (ascPochhammer ℂ (s * k₁)).eval (-(t₁ : ℂ))) /
            (ascPochhammer ℂ s).eval c₁) * x ^ s *
          discreteAppellF2₁ (a + s) (b₁ + s) b₂ (c₁ + s) c₂
            ((t₁ : ℂ) - s * k₁) (t₂ : ℂ) k₁ k₂ x y := by
  rw [discreteAppellF2₁_eq_sum_range a (b₁ + r) b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y]
  let G (s m n : ℕ) : ℂ :=
    (r.choose s : ℂ) *
      (((ascPochhammer ℂ (m + n)).eval a *
          ((m.descFactorial s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b₁ + s)) *
          (ascPochhammer ℂ n).eval b₂ *
          ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
          ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
  have hexpand : ∀ m n : ℕ,
      discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) =
        ∑ s ∈ Finset.range (r + 1), G s m n := fun m n ↦ by
    rw [discreteAppellF2₁Term_def]
    simp only [G, ascPochhammer_add_nat_eq_sum b₁ r m, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexpand]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases ht : t₁ < s * k₁
  · rw [ascPochhammer_neg_natCast_mul_eq_zero hk₁ ht]
    simp only [mul_zero, zero_div, zero_mul]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    dsimp only [G]
    by_cases hms : m < s
    · simp [Nat.descFactorial_of_lt hms]
    · rw [ascPochhammer_neg_natCast_mul_eq_zero hk₁
        (lt_of_lt_of_le ht (Nat.mul_le_mul_right k₁ (Nat.le_of_not_lt hms)))]
      simp
  · have hle : s * k₁ ≤ t₁ := Nat.le_of_not_lt ht
    have hsubC : (t₁ : ℂ) - (s : ℂ) * (k₁ : ℂ) = ((t₁ - s * k₁ : ℕ) : ℂ) := by
      rw [← Nat.cast_mul, ← Nat.cast_sub hle]
    rw [hsubC, discreteAppellF2₁_eq_sum_box (a + s) (b₁ + s) b₂ (c₁ + s) c₂ (t₁ - s * k₁) t₂
      k₁ k₂ (t₁ - s) t₂ hk₁ hk₂ (Nat.sub_le_sub_left (Nat.le_mul_of_pos_right s hk₁) t₁)
      le_rfl x y]
    have hrange : t₁ + 1 = s + (t₁ - s + 1) := by
      have := le_trans (Nat.le_mul_of_pos_right s hk₁) hle; omega
    rw [hrange, Finset.sum_range_add]
    have hlow : ∑ m ∈ Finset.range s, ∑ n ∈ Finset.range (t₂ + 1), G s m n = 0 :=
      Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ by
        simp [G, Nat.descFactorial_of_lt (Finset.mem_range.mp hm)]
    rw [hlow, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [G]
    rw [discreteAppellF2₁Term_def]
    have hpoch_a : (ascPochhammer ℂ (s + m' + n)).eval a =
        (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ (m' + n)).eval (a + s) := by
      rw [Nat.add_assoc, ascPochhammer_eval_add_nat]
    have hpoch_t : (ascPochhammer ℂ ((s + m') * k₁)).eval (-(t₁ : ℂ)) =
        (ascPochhammer ℂ (s * k₁)).eval (-(t₁ : ℂ)) *
          (ascPochhammer ℂ (m' * k₁)).eval (-(((t₁ - s * k₁ : ℕ) : ℂ))) := by
      rw [add_mul, ascPochhammer_eval_add_nat]; congr 2; push_cast [Nat.cast_sub hle]; ring
    have hfact : (((s + m').factorial : ℕ) : ℂ) =
        (((s + m').descFactorial s : ℕ) : ℂ) * (m'.factorial : ℂ) := by
      exact_mod_cast (descFactorial_add_mul_factorial s m').symm
    have hpow1 : (-1 : ℂ) ^ ((s + m') * k₁) =
        (-1 : ℂ) ^ (s * k₁) * (-1 : ℂ) ^ (m' * k₁) := by rw [add_mul, pow_add]
    rw [Nat.add_sub_cancel_left, hpoch_a, ascPochhammer_eval_add_nat c₁ s m', hpoch_t, hfact,
      hpow1, pow_add x s m']
    set d : ℂ := ((s + m').descFactorial s : ℂ)
    have hd : d ≠ 0 := descFactorial_add_cast_ne_zero s m'
    simp only [div_eq_mul_inv, mul_inv]
    have hds : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
    linear_combination
      (r.choose s : ℂ) * (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ (m' + n)).eval (a + s) *
        (ascPochhammer ℂ m').eval (b₁ + s) * (ascPochhammer ℂ n).eval b₂ *
        (-1 : ℂ) ^ (s * k₁) * (-1 : ℂ) ^ (m' * k₁) *
        (ascPochhammer ℂ (s * k₁)).eval (-(t₁ : ℂ)) *
        (ascPochhammer ℂ (m' * k₁)).eval (-(((t₁ - s * k₁ : ℕ) : ℂ))) *
        (-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)) *
        ((ascPochhammer ℂ s).eval c₁)⁻¹ * ((ascPochhammer ℂ m').eval (c₁ + s))⁻¹ *
        ((ascPochhammer ℂ n).eval c₂)⁻¹ * (m'.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
        x ^ s * x ^ m' * y ^ n * hds

/-- Finite summation formula expanding `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r` as a binomial sum
over `s ∈ {0, …, r}` of `ℱ₂⁽¹⁾` evaluated at `a + s`, `b₂ + s`, `c₂ + s`, and `t₂ - s k₂`. -/
theorem discreteAppellF2₁_sum_shift_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (r t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k₂) *
              (ascPochhammer ℂ (s * k₂)).eval (-(t₂ : ℂ))) /
            (ascPochhammer ℂ s).eval c₂) * y ^ s *
          discreteAppellF2₁ (a + s) b₁ (b₂ + s) c₁ (c₂ + s)
            (t₁ : ℂ) ((t₂ : ℂ) - s * k₂) k₁ k₂ x y := by
  rw [discreteAppellF2₁_symm,
    discreteAppellF2₁_sum_shift_b₁ a b₂ b₁ c₂ c₁ r t₂ t₁ k₂ k₁ hk₂ hk₁ y x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteAppellF2₁_symm (a + s)]

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `a + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_a (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-a) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂
          (x / (1 - z)) (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_eq_sum_range _ b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ ?_
  let rest : ℂ :=
    ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hterm : ∀ r : ℕ,
      discreteAppellF2₁Term (a + r) b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) =
        (ascPochhammer ℂ (m + n)).eval (a + r) * rest := fun r ↦ by
    simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]; ring
  simp_rw [hterm]
  convert hasSum_pochhammer_shift_mul a (m + n) rest hz using 1
  simp only [discreteAppellF2₁Term_def, rest, Nat.cast_add, ← add_assoc, div_eq_mul_inv]
  symm
  linear_combination
    (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ))) *
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))⁻¹ *
      cpow_neg_add_two_mul_pow a x y hz m n

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `a + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_a (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ (a + r) b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y) =
      (1 - z) ^ (-a) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂
          (x / (1 - z)) (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_a a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y z hz).tsum_eq

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-b₁) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ (x / (1 - z)) y) := by
  simp_rw [discreteAppellF2₁_eq_sum_range a _ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ ?_
  let rest : ℂ :=
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hterm : ∀ r : ℕ,
      discreteAppellF2₁Term a (b₁ + r) b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y (m, n) =
        (ascPochhammer ℂ m).eval (b₁ + r) * rest := fun r ↦ by
    simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]; ring
  simp_rw [hterm]
  convert hasSum_pochhammer_shift_mul b₁ m rest hz using 1
  simp only [discreteAppellF2₁Term_def, rest, div_eq_mul_inv]
  symm
  linear_combination
    (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ))) *
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))⁻¹ * y ^ n *
      cpow_neg_add_one_mul_pow b₁ x hz m

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₁ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a (b₁ + r) b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y) =
      (1 - z) ^ (-b₁) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ (x / (1 - z)) y :=
  (hasSum_discreteAppellF2₁_shift_b₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y z hz).tsum_eq

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₁_shift_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-b₂) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x (y / (1 - z))) := by
  simp_rw [discreteAppellF2₁_symm a b₁ _ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂]
  exact hasSum_discreteAppellF2₁_shift_b₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ hk₂ hk₁ y x z hz

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽¹⁾` with shifted parameter `b₂ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₁_shift_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₁ a b₁ (b₂ + r) c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y) =
      (1 - z) ^ (-b₂) *
        discreteAppellF2₁ a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x (y / (1 - z)) :=
  (hasSum_discreteAppellF2₁_shift_b₂ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₁ hk₂ x y z hz).tsum_eq

/-! ### Section 2: Finite and Infinite Summation Formulas for `discreteAppellF2₂` -/

/-- Finite summation formula expanding `ℱ₂⁽²⁾` with shifted parameter `b₁ + r` as a binomial sum
over `s ∈ {0, …, r}` of `ℱ₂⁽²⁾` evaluated at `a + s`, `b₁ + s`, `c₁ + s`, and `t - s k`. -/
theorem discreteAppellF2₂_sum_shift_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (r t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteAppellF2₂ a (b₁ + r) b₂ c₁ c₂ (t : ℂ) k x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k) *
              (ascPochhammer ℂ (s * k)).eval (-(t : ℂ))) /
            (ascPochhammer ℂ s).eval c₁) * x ^ s *
          discreteAppellF2₂ (a + s) (b₁ + s) b₂ (c₁ + s) c₂
            ((t : ℂ) - s * k) k x y := by
  rw [discreteAppellF2₂_eq_sum_range a (b₁ + r) b₂ c₁ c₂ t k hk x y]
  let G (s m n : ℕ) : ℂ :=
    (r.choose s : ℂ) *
      (((ascPochhammer ℂ (m + n)).eval a *
          ((m.descFactorial s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b₁ + s)) *
          (ascPochhammer ℂ n).eval b₂ *
          ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
  have hexpand : ∀ m n : ℕ,
      discreteAppellF2₂Term a (b₁ + r) b₂ c₁ c₂ (t : ℂ) k x y (m, n) =
        ∑ s ∈ Finset.range (r + 1), G s m n := fun m n ↦ by
    rw [discreteAppellF2₂Term_def]
    simp only [G, ascPochhammer_add_nat_eq_sum b₁ r m, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexpand]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases ht : t < s * k
  · rw [ascPochhammer_neg_natCast_mul_eq_zero hk ht]
    simp only [mul_zero, zero_div, zero_mul]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    dsimp only [G]
    by_cases hms : m < s
    · simp [Nat.descFactorial_of_lt hms]
    · have hmn : s ≤ m + n := le_trans (Nat.le_of_not_lt hms) (Nat.le_add_right m n)
      rw [ascPochhammer_neg_natCast_mul_eq_zero hk
        (lt_of_lt_of_le ht (Nat.mul_le_mul_right k hmn))]
      simp
  · have hle : s * k ≤ t := Nat.le_of_not_lt ht
    have hsubC : (t : ℂ) - (s : ℂ) * (k : ℂ) = ((t - s * k : ℕ) : ℂ) := by
      rw [← Nat.cast_mul, ← Nat.cast_sub hle]
    rw [hsubC, discreteAppellF2₂_eq_sum_box (a + s) (b₁ + s) b₂ (c₁ + s) c₂ (t - s * k) k
      (t - s) t hk (Nat.sub_le_sub_left (Nat.le_mul_of_pos_right s hk) t)
      (Nat.sub_le t (s * k)) x y]
    have hrange : t + 1 = s + (t - s + 1) := by
      have := le_trans (Nat.le_mul_of_pos_right s hk) hle; omega
    nth_rw 1 [hrange]
    rw [Finset.sum_range_add]
    have hlow : ∑ m ∈ Finset.range s, ∑ n ∈ Finset.range (t + 1), G s m n = 0 :=
      Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ by
        simp [G, Nat.descFactorial_of_lt (Finset.mem_range.mp hm)]
    rw [hlow, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [G]
    rw [discreteAppellF2₂Term_def]
    have hpoch_a : (ascPochhammer ℂ (s + m' + n)).eval a =
        (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ (m' + n)).eval (a + s) := by
      rw [Nat.add_assoc, ascPochhammer_eval_add_nat]
    have hpoch_t : (ascPochhammer ℂ ((s + m' + n) * k)).eval (-(t : ℂ)) =
        (ascPochhammer ℂ (s * k)).eval (-(t : ℂ)) *
          (ascPochhammer ℂ ((m' + n) * k)).eval (-(((t - s * k : ℕ) : ℂ))) := by
      rw [Nat.add_assoc, add_mul, ascPochhammer_eval_add_nat]
      congr 2; push_cast [Nat.cast_sub hle]; ring
    have hfact : (((s + m').factorial : ℕ) : ℂ) =
        (((s + m').descFactorial s : ℕ) : ℂ) * (m'.factorial : ℂ) := by
      exact_mod_cast (descFactorial_add_mul_factorial s m').symm
    have hpow1 : (-1 : ℂ) ^ ((s + m' + n) * k) =
        (-1 : ℂ) ^ (s * k) * (-1 : ℂ) ^ ((m' + n) * k) := by
      rw [Nat.add_assoc, add_mul, pow_add]
    rw [Nat.add_sub_cancel_left, hpoch_a, ascPochhammer_eval_add_nat c₁ s m', hpoch_t, hfact,
      hpow1, pow_add x s m']
    set d : ℂ := ((s + m').descFactorial s : ℂ)
    have hd : d ≠ 0 := descFactorial_add_cast_ne_zero s m'
    simp only [div_eq_mul_inv, mul_inv]
    have hds : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
    linear_combination
      (r.choose s : ℂ) * (ascPochhammer ℂ s).eval a * (ascPochhammer ℂ (m' + n)).eval (a + s) *
        (ascPochhammer ℂ m').eval (b₁ + s) * (ascPochhammer ℂ n).eval b₂ *
        (-1 : ℂ) ^ (s * k) * (-1 : ℂ) ^ ((m' + n) * k) *
        (ascPochhammer ℂ (s * k)).eval (-(t : ℂ)) *
        (ascPochhammer ℂ ((m' + n) * k)).eval (-(((t - s * k : ℕ) : ℂ))) *
        ((ascPochhammer ℂ s).eval c₁)⁻¹ * ((ascPochhammer ℂ m').eval (c₁ + s))⁻¹ *
        ((ascPochhammer ℂ n).eval c₂)⁻¹ * (m'.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
        x ^ s * x ^ m' * y ^ n * hds

/-- Finite summation formula expanding `ℱ₂⁽²⁾` with shifted parameter `b₂ + r` as a binomial sum
over `s ∈ {0, …, r}` of `ℱ₂⁽²⁾` evaluated at `a + s`, `b₂ + s`, `c₂ + s`, and `t - s k`. -/
theorem discreteAppellF2₂_sum_shift_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (r t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteAppellF2₂ a b₁ (b₂ + r) c₁ c₂ (t : ℂ) k x y =
      ∑ s ∈ Finset.range (r + 1),
        (r.choose s : ℂ) *
          (((ascPochhammer ℂ s).eval a * (-1 : ℂ) ^ (s * k) *
              (ascPochhammer ℂ (s * k)).eval (-(t : ℂ))) /
            (ascPochhammer ℂ s).eval c₂) * y ^ s *
          discreteAppellF2₂ (a + s) b₁ (b₂ + s) c₁ (c₂ + s)
            ((t : ℂ) - s * k) k x y := by
  rw [discreteAppellF2₂_symm,
    discreteAppellF2₂_sum_shift_b₁ a b₂ b₁ c₂ c₁ r t k hk y x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [discreteAppellF2₂_symm (a + s)]

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽²⁾` with shifted parameter `a + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₂_shift_a (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₂ (a + r) b₁ b₂ c₁ c₂ (t : ℂ) k x y)
      ((1 - z) ^ (-a) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k (x / (1 - z)) (y / (1 - z))) := by
  simp_rw [discreteAppellF2₂_eq_sum_range _ b₁ b₂ c₁ c₂ t k hk, Finset.mul_sum]
  refine hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ ?_
  let rest : ℂ :=
    ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hterm : ∀ r : ℕ,
      discreteAppellF2₂Term (a + r) b₁ b₂ c₁ c₂ (t : ℂ) k x y (m, n) =
        (ascPochhammer ℂ (m + n)).eval (a + r) * rest := fun r ↦ by
    simp only [discreteAppellF2₂Term_def, rest, div_eq_mul_inv]; ring
  simp_rw [hterm]
  convert hasSum_pochhammer_shift_mul a (m + n) rest hz using 1
  simp only [discreteAppellF2₂Term_def, rest, Nat.cast_add, ← add_assoc, div_eq_mul_inv]
  symm
  linear_combination
    (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))) *
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))⁻¹ *
      cpow_neg_add_two_mul_pow a x y hz m n

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽²⁾` with shifted parameter `a + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₂_shift_a (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval a / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₂ (a + r) b₁ b₂ c₁ c₂ (t : ℂ) k x y) =
      (1 - z) ^ (-a) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k (x / (1 - z)) (y / (1 - z)) :=
  (hasSum_discreteAppellF2₂_shift_a a b₁ b₂ c₁ c₂ t k hk x y z hz).tsum_eq

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽²⁾` with shifted parameter `b₁ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₂_shift_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₂ a (b₁ + r) b₂ c₁ c₂ (t : ℂ) k x y)
      ((1 - z) ^ (-b₁) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k (x / (1 - z)) y) := by
  simp_rw [discreteAppellF2₂_eq_sum_range a _ b₂ c₁ c₂ t k hk, Finset.mul_sum]
  refine hasSum_sum fun m _ ↦ hasSum_sum fun n _ ↦ ?_
  let rest : ℂ :=
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n
  have hterm : ∀ r : ℕ,
      discreteAppellF2₂Term a (b₁ + r) b₂ c₁ c₂ (t : ℂ) k x y (m, n) =
        (ascPochhammer ℂ m).eval (b₁ + r) * rest := fun r ↦ by
    simp only [discreteAppellF2₂Term_def, rest, div_eq_mul_inv]; ring
  simp_rw [hterm]
  convert hasSum_pochhammer_shift_mul b₁ m rest hz using 1
  simp only [discreteAppellF2₂Term_def, rest, div_eq_mul_inv]
  symm
  linear_combination
    (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-(t : ℂ))) *
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))⁻¹ * y ^ n *
      cpow_neg_add_one_mul_pow b₁ x hz m

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽²⁾` with shifted parameter `b₁ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₂_shift_b₁ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₁ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₂ a (b₁ + r) b₂ c₁ c₂ (t : ℂ) k x y) =
      (1 - z) ^ (-b₁) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k (x / (1 - z)) y :=
  (hasSum_discreteAppellF2₂_shift_b₁ a b₁ b₂ c₁ c₂ t k hk x y z hz).tsum_eq

/-- Infinite generating-function `HasSum` identity for `ℱ₂⁽²⁾` with shifted parameter `b₂ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem hasSum_discreteAppellF2₂_shift_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y z : ℂ) (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₂ a b₁ (b₂ + r) c₁ c₂ (t : ℂ) k x y)
      ((1 - z) ^ (-b₂) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x (y / (1 - z))) := by
  simp_rw [discreteAppellF2₂_symm a b₁ _ c₁ c₂ (t : ℂ) k]
  exact hasSum_discreteAppellF2₂_shift_b₁ a b₂ b₁ c₂ c₁ t k hk y x z hz

/-- Infinite generating-function `tsum` identity for `ℱ₂⁽²⁾` with shifted parameter `b₂ + r`
inside the open unit disk `‖z‖ < 1`. -/
theorem tsum_discreteAppellF2₂_shift_b₂ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y z : ℂ) (hz : ‖z‖ < 1) :
    (∑' r : ℕ,
        (ascPochhammer ℂ r).eval b₂ / (r.factorial : ℂ) * z ^ r *
          discreteAppellF2₂ a b₁ (b₂ + r) c₁ c₂ (t : ℂ) k x y) =
      (1 - z) ^ (-b₂) *
        discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x (y / (1 - z)) :=
  (hasSum_discreteAppellF2₂_shift_b₂ a b₁ b₂ c₁ c₂ t k hk x y z hz).tsum_eq

/-! ### Section 3: Divergence Counterexamples Outside `‖z‖ < 1` -/

/-- At `a = b₁ = b₂ = c₁ = c₂ = 1`, `t₁ = t₂ = 0`, `k₁ = k₂ = 1`, `x = y = 0`, and `z = 2`,
the `a + r` generating series for `ℱ₂⁽¹⁾` diverges, showing that `‖z‖ < 1` cannot be omitted. -/
theorem not_summable_discreteAppellF2₁_shift_a_at_two :
    ¬ Summable (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r *
        discreteAppellF2₁ ((1 : ℂ) + r) 1 1 1 1 (0 : ℂ) (0 : ℂ) 1 1 0 0) :=
  not_summable_pochhammer_one_mul_one fun r ↦
    discreteAppellF2₁_zero_zero_xy ((1 : ℂ) + r) 1 1 1 1 0 0 1 1

/-- At `a = b₁ = b₂ = c₁ = c₂ = 1`, `t₁ = t₂ = 0`, `k₁ = k₂ = 1`, `x = y = 0`, and `z = 2`,
the `b₁ + r` generating series for `ℱ₂⁽¹⁾` diverges. -/
theorem not_summable_discreteAppellF2₁_shift_b₁_at_two :
    ¬ Summable (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r *
        discreteAppellF2₁ 1 ((1 : ℂ) + r) 1 1 1 (0 : ℂ) (0 : ℂ) 1 1 0 0) :=
  not_summable_pochhammer_one_mul_one fun r ↦
    discreteAppellF2₁_zero_zero_xy 1 ((1 : ℂ) + r) 1 1 1 0 0 1 1

/-- At `a = b₁ = b₂ = c₁ = c₂ = 1`, `t₁ = t₂ = 0`, `k₁ = k₂ = 1`, `x = y = 0`, and `z = 2`,
the `b₂ + r` generating series for `ℱ₂⁽¹⁾` diverges. -/
theorem not_summable_discreteAppellF2₁_shift_b₂_at_two :
    ¬ Summable (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r *
        discreteAppellF2₁ 1 1 ((1 : ℂ) + r) 1 1 (0 : ℂ) (0 : ℂ) 1 1 0 0) :=
  not_summable_pochhammer_one_mul_one fun r ↦
    discreteAppellF2₁_zero_zero_xy 1 1 ((1 : ℂ) + r) 1 1 0 0 1 1

/-- At `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 0`, `k = 1`, `x = y = 0`, and `z = 2`,
the `a + r` generating series for `ℱ₂⁽²⁾` diverges, showing that `‖z‖ < 1` cannot be omitted. -/
theorem not_summable_discreteAppellF2₂_shift_a_at_two :
    ¬ Summable (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r *
        discreteAppellF2₂ ((1 : ℂ) + r) 1 1 1 1 (0 : ℂ) 1 0 0) :=
  not_summable_pochhammer_one_mul_one fun r ↦
    discreteAppellF2₂_zero_zero_xy ((1 : ℂ) + r) 1 1 1 1 0 1

/-- At `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 0`, `k = 1`, `x = y = 0`, and `z = 2`,
the `b₁ + r` generating series for `ℱ₂⁽²⁾` diverges. -/
theorem not_summable_discreteAppellF2₂_shift_b₁_at_two :
    ¬ Summable (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r *
        discreteAppellF2₂ 1 ((1 : ℂ) + r) 1 1 1 (0 : ℂ) 1 0 0) :=
  not_summable_pochhammer_one_mul_one fun r ↦
    discreteAppellF2₂_zero_zero_xy 1 ((1 : ℂ) + r) 1 1 1 0 1

/-- At `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 0`, `k = 1`, `x = y = 0`, and `z = 2`,
the `b₂ + r` generating series for `ℱ₂⁽²⁾` diverges. -/
theorem not_summable_discreteAppellF2₂_shift_b₂_at_two :
    ¬ Summable (fun r : ℕ ↦
      (ascPochhammer ℂ r).eval (1 : ℂ) / (r.factorial : ℂ) * (2 : ℂ) ^ r *
        discreteAppellF2₂ 1 1 ((1 : ℂ) + r) 1 1 (0 : ℂ) 1 0 0) :=
  not_summable_pochhammer_one_mul_one fun r ↦
    discreteAppellF2₂_zero_zero_xy 1 1 ((1 : ℂ) + r) 1 1 0 1

end Papers.arxiv_2401_06501

end
