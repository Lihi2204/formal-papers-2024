module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_4$", arXiv:2402.18931, https://arxiv.org/abs/2402.18931v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18931.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Discrete Analogues $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ of Appell's $F_4$:
Parameter-Shift Recursion Relations

Formalizes the finite-sum parameter-shift recursion formulas for $\mathcal{F}_4^{(1)}$ and
$\mathcal{F}_4^{(2)}$ from Dwivedi and Sahai (`arXiv:2402.18931v2`), both in
`MvPowerSeries (Fin 2) ℂ` away from poles and for analytic terminating `discreteAppellF4₁` and
`discreteAppellF4₂`, together with compiling counterexamples for the source discrepancies.

## Main declarations

* `Papers.arxiv_2402_18931.discreteAppellF4₁Series_a_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_a_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_b_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_b_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_c₁_sub`.
* `Papers.arxiv_2402_18931.discreteAppellF4₁_a_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_a_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_b_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_b_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_c₁_sub`.
* `Papers.arxiv_2402_18931.discreteAppellF4₂Series_a_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_a_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_b_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_b_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_c₁_sub`.
* `Papers.arxiv_2402_18931.discreteAppellF4₂_a_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_a_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_b_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_b_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_c₁_sub`.
* `Papers.arxiv_2402_18931.discreteAppellF4₁_b_sub_one_unrepaired_ne`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_c₁_sub_one_with_y_sum_ne`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_c₁_sub_one_with_y_sum_ne`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_recursion_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_recursion_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_c₁_sub_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 5 (`lines 478–502`, ): `discreteAppellF4₁Series_a_add`,
    `discreteAppellF4₁Series_a_sub`, `discreteAppellF4₁Series_b_add`,
    `discreteAppellF4₁Series_b_sub`, `discreteAppellF4₁Series_c₁_sub`, and analytic terminating
    `discreteAppellF4₁_a_add`, `discreteAppellF4₁_a_sub`, `discreteAppellF4₁_b_add`,
    `discreteAppellF4₁_b_sub`, `discreteAppellF4₁_c₁_sub`.
  - Section 6.2 (`lines 755–777`): `discreteAppellF4₂Series_a_add`,
    `discreteAppellF4₂Series_a_sub`, `discreteAppellF4₂Series_b_add`,
    `discreteAppellF4₂Series_b_sub`, `discreteAppellF4₂Series_c₁_sub`, and analytic terminating
    `discreteAppellF4₂_a_add`, `discreteAppellF4₂_a_sub`, `discreteAppellF4₂_b_add`,
    `discreteAppellF4₂_b_sub`, `discreteAppellF4₂_c₁_sub`.

## Formalization Notes

* Section 5 (`line 496`) writes $(-1)^{k_1}$ instead of $(-1)^{k_2}$ in the $y$-sum prefactor of
  the $b - s$ recursion for $\mathcal{F}_4^{(1)}$; repaired in `discreteAppellF4₁Series_b_sub` /
  `discreteAppellF4₁_b_sub` and refuted by `discreteAppellF4₁_b_sub_one_unrepaired_ne`.
* Section 5 (`line 500`) and Section 6.2 (`line 776`) append a spurious $y$-sum to the $c_1 - s$
  recursions for $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$; repaired in
  `discreteAppellF4₁Series_c₁_sub` / `discreteAppellF4₁_c₁_sub` and
  `discreteAppellF4₂Series_c₁_sub` / `discreteAppellF4₂_c₁_sub`, and refuted inside Horn's domain
  by `discreteAppellF4₁_c₁_sub_one_with_y_sum_ne` and
  `discreteAppellF4₂_c₁_sub_one_with_y_sum_ne`.
* Section 6.2 (`line 771`) writes $t_1 - k, t_2$ instead of $t - k$ inside the $x$-sum of the
  $b - s$ recursion for $\mathcal{F}_4^{(2)}$; repaired in `discreteAppellF4₂Series_b_sub` /
  `discreteAppellF4₂_b_sub`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset Polynomial
open scoped Nat

/-! ### 1. Pochhammer, Generic Kernel, and Summation Helpers -/

private lemma ascPochhammer_succ_left_eval (p : ℕ) (u : ℂ) :
    (ascPochhammer ℂ (p + 1)).eval u = u * (ascPochhammer ℂ p).eval (u + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

private lemma ascPochhammer_eval_add_one_sub (a : ℂ) (p : ℕ) :
    (ascPochhammer ℂ p).eval (a + 1) - (ascPochhammer ℂ p).eval a =
      (p : ℂ) * (ascPochhammer ℂ (p - 1)).eval (a + 1) := by
  cases p with
  | zero => simp
  | succ q => rw [ascPochhammer_succ_eval, ascPochhammer_succ_left_eval]; push_cast; ring

private lemma neg_one_pow_ascPochhammer_shift_one (k p : ℕ) (t : ℂ) :
    (-1 : ℂ) ^ ((p + 1) * k) * (ascPochhammer ℂ ((p + 1) * k)).eval (-t) =
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) *
        ((-1 : ℂ) ^ (p * k) * (ascPochhammer ℂ (p * k)).eval (-(t - k))) := by
  rw [add_mul, one_mul, add_comm (p * k) k, pow_add, ← ascPochhammer_mul, eval_mul, eval_comp,
    eval_add, eval_X, eval_natCast, show -(t - (k : ℂ)) = -t + (k : ℂ) by ring]; ring

private lemma add_one_ne_zero_of_add_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0) :
    ∀ n : ℕ, (c + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
  have h := hc (n + 1); rwa [Nat.cast_add_one, add_comm (n : ℂ) 1, ← add_assoc] at h

private lemma c₁_sub_step_ne_zero {c₁ : ℂ} {r s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₁s : ∀ n : ℕ, c₁ - (s : ℂ) + (n : ℂ) ≠ 0)
    (hrs : r ≤ s) (n : ℕ) : (c₁ - r + 1) + (n : ℂ) ≠ 0 := by
  by_cases h : r = 1
  · subst h; simpa only [Nat.cast_one, sub_add_cancel] using hc₁ n
  · have h0 := hc₁s (s - r + 1 + n)
    rwa [show (c₁ - (s : ℂ)) + ((s - r + 1 + n : ℕ) : ℂ) = (c₁ - r + 1) + (n : ℂ) by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hrs]; ring] at h0

private noncomputable def f4GenCoeff (a b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b * P m n) /
    ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))

private lemma f4GenCoeff_def (a b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) (m n : ℕ) :
    f4GenCoeff a b c₁ c₂ P m n =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b * P m n) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ))) :=
  rfl

private lemma f4GenCoeff_swap (a b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) (m n : ℕ) :
    f4GenCoeff a b c₁ c₂ P m n = f4GenCoeff a b c₂ c₁ (fun i j ↦ P j i) n m := by
  simp only [f4GenCoeff_def, add_comm m n]; ring

private lemma f4GenCoeff_left_piece (a b : ℂ) {c₁ c₂ : ℂ} (P P₁ : ℕ → ℕ → ℂ) (α : ℂ) (m' n : ℕ)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hP : P (m' + 1) n = α * P₁ m' n) :
    ((m' : ℂ) + 1) * ((ascPochhammer ℂ (m' + n)).eval (a + 1) *
        (ascPochhammer ℂ (m' + 1 + n)).eval b * P (m' + 1) n) /
      ((ascPochhammer ℂ (m' + 1)).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (((m' + 1)! : ℂ) * (n ! : ℂ))) =
      (α * b / c₁) * f4GenCoeff (a + 1) (b + 1) (c₁ + 1) c₂ P₁ m' n := by
  have h0 : c₁ ≠ 0 := by simpa only [Nat.cast_zero, add_zero] using hc₁ 0
  have hc₂n := ascPochhammer_eval_ne_zero_of_add_ne_zero hc₂ n
  have hm := ascPochhammer_eval_ne_zero_of_add_ne_zero hc₁ (m' + 1)
  have hm1 := ascPochhammer_eval_ne_zero_of_add_ne_zero (add_one_ne_zero_of_add_ne_zero hc₁) m'
  have hf1 : ((m' + 1)! : ℂ) * (n ! : ℂ) ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr (m' + 1).factorial_ne_zero) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hf0 : (m' ! : ℂ) * (n ! : ℂ) ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr m'.factorial_ne_zero) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [f4GenCoeff_def, div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hm hc₂n) hf1)
    (mul_ne_zero h0 (mul_ne_zero (mul_ne_zero hm1 hc₂n) hf0)), hP, Nat.add_right_comm m' 1 n,
    ascPochhammer_succ_left_eval (m' + n) b, ascPochhammer_succ_left_eval m' c₁,
    Nat.factorial_succ m', Nat.cast_mul, Nat.cast_add_one]; ring

private lemma f4GenCoeff_a_add_one_step (a b : ℂ) {c₁ c₂ : ℂ} (P P₁ P₂ : ℕ → ℕ → ℂ)
    (α₁ α₂ : ℂ) (m n : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hP₁ : ∀ m' n, P (m' + 1) n = α₁ * P₁ m' n) (hP₂ : ∀ m n', P m (n' + 1) = α₂ * P₂ m n') :
    f4GenCoeff (a + 1) b c₁ c₂ P m n - f4GenCoeff a b c₁ c₂ P m n =
      (if 1 ≤ m then (α₁ * b / c₁) * f4GenCoeff (a + 1) (b + 1) (c₁ + 1) c₂ P₁ (m - 1) n
        else 0) +
      (if 1 ≤ n then (α₂ * b / c₂) * f4GenCoeff (a + 1) (b + 1) c₁ (c₂ + 1) P₂ m (n - 1)
        else 0) := by
  have hdiff : f4GenCoeff (a + 1) b c₁ c₂ P m n - f4GenCoeff a b c₁ c₂ P m n =
      ((m : ℂ) * ((ascPochhammer ℂ (m + n - 1)).eval (a + 1) * (ascPochhammer ℂ (m + n)).eval b *
          P m n) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))) +
      ((n : ℂ) * ((ascPochhammer ℂ (m + n - 1)).eval (a + 1) * (ascPochhammer ℂ (m + n)).eval b *
          P m n) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))) := by
    simp only [f4GenCoeff_def, ← sub_div]; rw [← add_div]; congr 1
    have hsub := ascPochhammer_eval_add_one_sub a (m + n); rw [Nat.cast_add] at hsub
    linear_combination (ascPochhammer ℂ (m + n)).eval b * P m n * hsub
  rw [hdiff]; congr 1
  · cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add_one]
      rw [show m' + 1 + n - 1 = m' + n by omega]
      exact f4GenCoeff_left_piece a b P P₁ α₁ m' n hc₁ hc₂ (hP₁ m' n)
  · cases n with
    | zero => simp
    | succ n' =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add_one]
      have hs := f4GenCoeff_left_piece a b (fun i j ↦ P j i) (fun i j ↦ P₂ j i) α₂ n' m hc₂ hc₁
        (hP₂ m n')
      rw [f4GenCoeff_swap (a + 1) (b + 1) (c₂ + 1) c₁] at hs
      rw [show m + (n' + 1) - 1 = n' + m by omega, show m + (n' + 1) = n' + 1 + m by omega,
        ← hs]; ring

private lemma f4GenCoeff_c₁_sub_one_step (a b : ℂ) {c₁ c₂ : ℂ} (P P₁ : ℕ → ℕ → ℂ) (α : ℂ)
    (m n : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hc₁s : c₁ - 1 ≠ 0) (hP₁ : ∀ m' n, P (m' + 1) n = α * P₁ m' n) :
    f4GenCoeff a b (c₁ - 1) c₂ P m n - f4GenCoeff a b c₁ c₂ P m n =
      if 1 ≤ m then (α * a * b / ((c₁ - 1) * c₁)) *
        f4GenCoeff (a + 1) (b + 1) (c₁ + 1) c₂ P₁ (m - 1) n else 0 := by
  cases m with
  | zero => simp [f4GenCoeff_def]
  | succ m' =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    have h0 : c₁ ≠ 0 := by simpa only [Nat.cast_zero, add_zero] using hc₁ 0
    have hm := ascPochhammer_eval_ne_zero_of_add_ne_zero hc₁ m'
    have hm1 := ascPochhammer_eval_ne_zero_of_add_ne_zero (add_one_ne_zero_of_add_ne_zero hc₁) m'
    let D : ℂ := (ascPochhammer ℂ n).eval c₂ * ((m' ! : ℂ) * (n ! : ℂ))
    have hD : D ≠ 0 := mul_ne_zero (ascPochhammer_eval_ne_zero_of_add_ne_zero hc₂ n)
      (mul_ne_zero (Nat.cast_ne_zero.mpr m'.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
    have hm1' : (m' : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m'
    have h1 : (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1) = (c₁ - 1) * (ascPochhammer ℂ m').eval c₁ :=
      by simpa only [sub_add_cancel] using ascPochhammer_succ_left_eval m' (c₁ - 1)
    have h3 : c₁ * (ascPochhammer ℂ m').eval (c₁ + 1) = (ascPochhammer ℂ m').eval c₁ * (c₁ + m') :=
      ascPochhammer_eval_succ m' c₁
    rw [f4GenCoeff_def, f4GenCoeff_def, f4GenCoeff_def, Nat.factorial_succ m', Nat.cast_mul,
      Nat.cast_add_one,
      show (ascPochhammer ℂ (m' + 1)).eval (c₁ - 1) * (ascPochhammer ℂ n).eval c₂ *
        ((((m' : ℂ) + 1) * (m' ! : ℂ)) * (n ! : ℂ)) =
        ((c₁ - 1) * (ascPochhammer ℂ m').eval c₁) * (((m' : ℂ) + 1) * D) by rw [h1]; ring,
      show (ascPochhammer ℂ (m' + 1)).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        ((((m' : ℂ) + 1) * (m' ! : ℂ)) * (n ! : ℂ)) =
        ((ascPochhammer ℂ m').eval c₁ * (c₁ + m')) * (((m' : ℂ) + 1) * D) by
        rw [ascPochhammer_succ_eval m' c₁]; ring,
      show (ascPochhammer ℂ m').eval (c₁ + 1) * (ascPochhammer ℂ n).eval c₂ *
        ((m' ! : ℂ) * (n ! : ℂ)) = (ascPochhammer ℂ m').eval (c₁ + 1) * D by ring,
      div_sub_div _ _ (mul_ne_zero (mul_ne_zero hc₁s hm) (mul_ne_zero hm1' hD))
        (mul_ne_zero (mul_ne_zero hm (hc₁ m')) (mul_ne_zero hm1' hD)), div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁s hm) (mul_ne_zero hm1' hD))
        (mul_ne_zero (mul_ne_zero hm (hc₁ m')) (mul_ne_zero hm1' hD)))
        (mul_ne_zero (mul_ne_zero hc₁s h0) (mul_ne_zero hm1 hD)),
      hP₁ m' n, Nat.add_right_comm m' 1 n, ascPochhammer_succ_left_eval (m' + n) a,
      ascPochhammer_succ_left_eval (m' + n) b]
    calc _ = ((m' : ℂ) + 1) * (a * (ascPochhammer ℂ (m' + n)).eval (a + 1) *
            (b * (ascPochhammer ℂ (m' + n)).eval (b + 1)) * (α * P₁ m' n)) * D *
            ((c₁ - 1) * (ascPochhammer ℂ m').eval c₁ * (((m' : ℂ) + 1) * D)) *
            (c₁ * (ascPochhammer ℂ m').eval (c₁ + 1)) := by ring
      _ = _ := by rw [h3]; ring

private noncomputable def f4GenSeries (a b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  fun nu ↦ f4GenCoeff a b c₁ c₂ P (nu 0) (nu 1)

private lemma coeff_f4GenSeries (a b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (f4GenSeries a b c₁ c₂ P) = f4GenCoeff a b c₁ c₂ P (nu 0) (nu 1) :=
  rfl

private lemma coeff_X_mul_eq (i : Fin 2) (f : MvPowerSeries (Fin 2) ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (MvPowerSeries.X i * f) =
      if 1 ≤ nu i then MvPowerSeries.coeff (nu - Finsupp.single i 1) f else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  congr 1
  exact propext ⟨fun h ↦ by simpa only [Finsupp.single_eq_same] using h i, fun h j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Finsupp.single_eq_same] using h
    · simp only [Finsupp.single_eq_of_ne hj, zero_le]⟩

private lemma sum_Icc_eq_of_step {M : Type*} [AddCommGroup M]
    (g step : ℕ → M) (s : ℕ) (hstep : ∀ r ∈ Finset.Icc 1 s, g r - g (r - 1) = step r) :
    g s = g 0 + ∑ r ∈ Finset.Icc 1 s, step r := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprev := ih fun r hr ↦ hstep r (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (Nat.le_succ s)⟩)
    have htop := hstep (s + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos s, le_rfl⟩)
    simp only [Nat.add_sub_cancel] at htop
    rw [hIcc, Finset.sum_insert (by simp : s + 1 ∉ Finset.Icc 1 s), ← htop, hprev]; abel

private lemma sum_Icc_sub_add_eq_sum_range {M : Type*} [AddCommMonoid M]
    (f : ℂ → M) (a : ℂ) (s : ℕ) :
    ∑ r ∈ Finset.Icc 1 s, f (a - s + r) = ∑ r ∈ Finset.range s, f (a - r) := by
  refine Finset.sum_bij (fun r _ ↦ s - r) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
  · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr; rw [Finset.mem_Icc] at hr; congr 1; rw [Nat.cast_sub hr.2]; ring

private lemma sub_shift_of_add_shift {M : Type*} [AddCommGroup M]
    (F Px Py : ℂ → M) (a : ℂ) (s : ℕ)
    (hadd : ∀ a' : ℂ, F (a' + s) =
      F a' + ∑ r ∈ Finset.Icc 1 s, Px (a' + r) + ∑ r ∈ Finset.Icc 1 s, Py (a' + r)) :
    F (a - s) = F a - ∑ r ∈ Finset.range s, Px (a - r) - ∑ r ∈ Finset.range s, Py (a - r) := by
  have h := hadd (a - s)
  rw [sub_add_cancel, sum_Icc_sub_add_eq_sum_range Px, sum_Icc_sub_add_eq_sum_range Py] at h
  rw [h]; abel

private lemma f4GenSeries_a_add (a b : ℂ) {c₁ c₂ : ℂ} (P P₁ P₂ : ℕ → ℕ → ℂ)
    (α₁ α₂ : ℂ) (s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hP₁ : ∀ m' n, P (m' + 1) n = α₁ * P₁ m' n) (hP₂ : ∀ m n', P m (n' + 1) = α₂ * P₂ m n') :
    f4GenSeries (a + s) b c₁ c₂ P =
      f4GenSeries a b c₁ c₂ P +
        MvPowerSeries.C (α₁ * b / c₁) * MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s, f4GenSeries (a + r) (b + 1) (c₁ + 1) c₂ P₁ +
        MvPowerSeries.C (α₂ * b / c₂) * MvPowerSeries.X 1 *
          ∑ r ∈ Finset.Icc 1 s, f4GenSeries (a + r) (b + 1) c₁ (c₂ + 1) P₂ := by
  have hstep : ∀ a' : ℂ, f4GenSeries (a' + 1) b c₁ c₂ P - f4GenSeries a' b c₁ c₂ P =
      MvPowerSeries.C (α₁ * b / c₁) * MvPowerSeries.X 0 *
        f4GenSeries (a' + 1) (b + 1) (c₁ + 1) c₂ P₁ +
      MvPowerSeries.C (α₂ * b / c₂) * MvPowerSeries.X 1 *
        f4GenSeries (a' + 1) (b + 1) c₁ (c₂ + 1) P₂ := by
    intro a'; ext nu
    rw [map_sub, map_add, coeff_f4GenSeries, coeff_f4GenSeries,
      mul_assoc (MvPowerSeries.C _), mul_assoc (MvPowerSeries.C _),
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, coeff_X_mul_eq, coeff_X_mul_eq]
    simp only [coeff_f4GenSeries, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero, mul_ite, mul_zero]
    exact f4GenCoeff_a_add_one_step a' b P P₁ P₂ α₁ α₂ (nu 0) (nu 1) hc₁ hc₂ hP₁ hP₂
  have htel := sum_Icc_eq_of_step (fun r ↦ f4GenSeries (a + r) b c₁ c₂ P)
    (fun r ↦ MvPowerSeries.C (α₁ * b / c₁) * MvPowerSeries.X 0 *
        f4GenSeries (a + r) (b + 1) (c₁ + 1) c₂ P₁ +
      MvPowerSeries.C (α₂ * b / c₂) * MvPowerSeries.X 1 *
        f4GenSeries (a + r) (b + 1) c₁ (c₂ + 1) P₂) s fun r hr ↦ by
    have har : a + ((r - 1 : ℕ) : ℂ) + 1 = a + (r : ℂ) := by
      rw [Nat.cast_sub (Finset.mem_Icc.mp hr).1, Nat.cast_one]; ring
    simpa only [har] using hstep (a + (r - 1 : ℕ))
  simp only [Nat.cast_zero, add_zero] at htel
  rw [htel, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_assoc]

private lemma f4GenSeries_a_sub (a b : ℂ) {c₁ c₂ : ℂ} (P P₁ P₂ : ℕ → ℕ → ℂ)
    (α₁ α₂ : ℂ) (s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hP₁ : ∀ m' n, P (m' + 1) n = α₁ * P₁ m' n) (hP₂ : ∀ m n', P m (n' + 1) = α₂ * P₂ m n') :
    f4GenSeries (a - s) b c₁ c₂ P =
      f4GenSeries a b c₁ c₂ P -
        MvPowerSeries.C (α₁ * b / c₁) * MvPowerSeries.X 0 *
          ∑ r ∈ Finset.range s, f4GenSeries (a - r) (b + 1) (c₁ + 1) c₂ P₁ -
        MvPowerSeries.C (α₂ * b / c₂) * MvPowerSeries.X 1 *
          ∑ r ∈ Finset.range s, f4GenSeries (a - r) (b + 1) c₁ (c₂ + 1) P₂ := by
  have h := sub_shift_of_add_shift (fun a' ↦ f4GenSeries a' b c₁ c₂ P)
    (fun a' ↦ MvPowerSeries.C (α₁ * b / c₁) * MvPowerSeries.X 0 *
      f4GenSeries a' (b + 1) (c₁ + 1) c₂ P₁)
    (fun a' ↦ MvPowerSeries.C (α₂ * b / c₂) * MvPowerSeries.X 1 *
      f4GenSeries a' (b + 1) c₁ (c₂ + 1) P₂) a s fun a' ↦ by
      rw [f4GenSeries_a_add a' b P P₁ P₂ α₁ α₂ s hc₁ hc₂ hP₁ hP₂, Finset.mul_sum, Finset.mul_sum]
  simpa only [← Finset.mul_sum] using h

private lemma f4GenSeries_c₁_sub (a b : ℂ) {c₁ c₂ : ℂ} (P P₁ : ℕ → ℕ → ℂ) (α : ℂ) (s : ℕ)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hcr : ∀ r ∈ Finset.Icc 1 s, c₁ - (r : ℂ) ≠ 0 ∧ c₁ - (r : ℂ) + 1 ≠ 0)
    (hc₁s : ∀ n : ℕ, c₁ - (s : ℂ) + (n : ℂ) ≠ 0)
    (hP₁ : ∀ m' n, P (m' + 1) n = α * P₁ m' n) :
    f4GenSeries a b (c₁ - s) c₂ P =
      f4GenSeries a b c₁ c₂ P +
        MvPowerSeries.C (α * a * b) * MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s,
            MvPowerSeries.C (((c₁ - r) * (c₁ - r + 1))⁻¹) *
              f4GenSeries (a + 1) (b + 1) (c₁ + 2 - r) c₂ P₁ := by
  have hstep1 : ∀ (c : ℂ), (∀ n : ℕ, c + (n : ℂ) ≠ 0) → c - 1 ≠ 0 →
      f4GenSeries a b (c - 1) c₂ P - f4GenSeries a b c c₂ P =
        MvPowerSeries.C (α * a * b / ((c - 1) * c)) * MvPowerSeries.X 0 *
          f4GenSeries (a + 1) (b + 1) (c + 1) c₂ P₁ := by
    intro c hc hcs; ext nu
    rw [map_sub, coeff_f4GenSeries, coeff_f4GenSeries, mul_assoc (MvPowerSeries.C _),
      MvPowerSeries.coeff_C_mul, coeff_X_mul_eq]
    simp only [coeff_f4GenSeries, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.sub_zero, mul_ite, mul_zero]
    exact f4GenCoeff_c₁_sub_one_step a b P P₁ α (nu 0) (nu 1) hc hc₂ hcs hP₁
  have htel := sum_Icc_eq_of_step (fun r ↦ f4GenSeries a b (c₁ - r) c₂ P)
    (fun r ↦ MvPowerSeries.C (α * a * b / ((c₁ - r) * (c₁ - r + 1))) * MvPowerSeries.X 0 *
      f4GenSeries (a + 1) (b + 1) (c₁ + 2 - r) c₂ P₁) s fun r hr ↦ by
    have hmem := Finset.mem_Icc.mp hr
    have hs := hstep1 (c₁ - r + 1) (c₁_sub_step_ne_zero hc₁ hc₁s hmem.2)
      (by simpa only [add_sub_cancel_right] using (hcr r hr).1)
    have hrsub : c₁ - ((r - 1 : ℕ) : ℂ) = c₁ - r + 1 := by
      rw [Nat.cast_sub hmem.1, Nat.cast_one]; ring
    simpa only [add_sub_cancel_right, hrsub, show c₁ - (r : ℂ) + 1 + 1 = c₁ + 2 - r by ring,
      show (c₁ - (r : ℂ) + 1 - 1) * (c₁ - r + 1) = (c₁ - r) * (c₁ - r + 1) by ring] using hs
  simp only [Nat.cast_zero, sub_zero] at htel
  rw [htel, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [div_eq_mul_inv, map_mul]; ring

/-! ### 2. `F₄⁽¹⁾` Formal Power Series Parameter-Shift Recursions -/

private noncomputable def f4₁W (t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))

private lemma f4₁W_def (t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    f4₁W t₁ t₂ k₁ k₂ m n =
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) :=
  rfl

private lemma f4₁_coeff_eq_gen (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      f4GenCoeff a b c₁ c₂ (f4₁W t₁ t₂ k₁ k₂) m n := by
  simp only [discreteAppellF4₁Coeff_def, f4GenCoeff_def, f4₁W_def]; ring

private lemma f4₁Series_eq_gen (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ = f4GenSeries a b c₁ c₂ (f4₁W t₁ t₂ k₁ k₂) := by
  ext nu; rw [coeff_discreteAppellF4₁Series, coeff_f4GenSeries, f4₁_coeff_eq_gen]

private lemma f4₁W_shift_left (t₁ t₂ : ℂ) (k₁ k₂ m' n : ℕ) :
    f4₁W t₁ t₂ k₁ k₂ (m' + 1) n =
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁)) * f4₁W (t₁ - k₁) t₂ k₁ k₂ m' n := by
  simp only [f4₁W_def, neg_one_pow_ascPochhammer_shift_one k₁ m' t₁]; ring

private lemma f4₁W_shift_right (t₁ t₂ : ℂ) (k₁ k₂ m n' : ℕ) :
    f4₁W t₁ t₂ k₁ k₂ m (n' + 1) =
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂)) * f4₁W t₁ (t₂ - k₂) k₁ k₂ m n' := by
  simp only [f4₁W_def, neg_one_pow_ascPochhammer_shift_one k₂ n' t₂]; ring

/-- Formal power-series `a + s` recursion for `F₄⁽¹⁾`. -/
theorem discreteAppellF4₁Series_a_add (a b : ℂ) {c₁ c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₁Series (a + s) b c₁ c₂ t₁ t₂ k₁ k₂ =
      discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ +
        MvPowerSeries.C ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁Series (a + r) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ +
        MvPowerSeries.C ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁Series (a + r) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ := by
  simpa only [f4₁Series_eq_gen, mul_assoc] using
    f4GenSeries_a_add a b (f4₁W t₁ t₂ k₁ k₂) (f4₁W (t₁ - k₁) t₂ k₁ k₂) (f4₁W t₁ (t₂ - k₂) k₁ k₂)
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁))
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂)) s hc₁ hc₂
      (f4₁W_shift_left t₁ t₂ k₁ k₂) (f4₁W_shift_right t₁ t₂ k₁ k₂)

/-- Formal power-series `a - s` recursion for `F₄⁽¹⁾`. -/
theorem discreteAppellF4₁Series_a_sub (a b : ℂ) {c₁ c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₁Series (a - s) b c₁ c₂ t₁ t₂ k₁ k₂ =
      discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ -
        MvPowerSeries.C ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁Series (a - r) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ -
        MvPowerSeries.C ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁Series (a - r) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ := by
  simpa only [f4₁Series_eq_gen, mul_assoc] using
    f4GenSeries_a_sub a b (f4₁W t₁ t₂ k₁ k₂) (f4₁W (t₁ - k₁) t₂ k₁ k₂) (f4₁W t₁ (t₂ - k₂) k₁ k₂)
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁))
      ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂)) s hc₁ hc₂
      (f4₁W_shift_left t₁ t₂ k₁ k₂) (f4₁W_shift_right t₁ t₂ k₁ k₂)

/-- Formal power-series `b + s` recursion for `F₄⁽¹⁾`. -/
theorem discreteAppellF4₁Series_b_add (a b : ℂ) {c₁ c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₁Series a (b + s) c₁ c₂ t₁ t₂ k₁ k₂ =
      discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ +
        MvPowerSeries.C ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁Series (a + 1) (b + r) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ +
        MvPowerSeries.C ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * a / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁Series (a + 1) (b + r) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ := by
  rw [discreteAppellF4₁Series_symm a (b + s),
    discreteAppellF4₁Series_a_add b a t₁ t₂ k₁ k₂ s hc₁ hc₂, discreteAppellF4₁Series_symm b a]
  simp_rw [discreteAppellF4₁Series_symm _ (a + 1)]

/-- Formal power-series `b - s` recursion for `F₄⁽¹⁾` using `(-1)^k₂` in the `y`-sum. -/
theorem discreteAppellF4₁Series_b_sub (a b : ℂ) {c₁ c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₁Series a (b - s) c₁ c₂ t₁ t₂ k₁ k₂ =
      discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ -
        MvPowerSeries.C ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁Series (a + 1) (b - r) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ -
        MvPowerSeries.C ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * a / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁Series (a + 1) (b - r) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ := by
  rw [discreteAppellF4₁Series_symm a (b - s),
    discreteAppellF4₁Series_a_sub b a t₁ t₂ k₁ k₂ s hc₁ hc₂, discreteAppellF4₁Series_symm b a]
  simp_rw [discreteAppellF4₁Series_symm _ (a + 1)]

/-- Formal power-series `c₁ - s` recursion for `F₄⁽¹⁾` (without a `y`-sum). -/
theorem discreteAppellF4₁Series_c₁_sub (a b : ℂ) {c₁ c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hcr : ∀ r ∈ Finset.Icc 1 s, c₁ - (r : ℂ) ≠ 0 ∧ c₁ - (r : ℂ) + 1 ≠ 0)
    (hc₁s : ∀ n : ℕ, c₁ - (s : ℂ) + (n : ℂ) ≠ 0) :
    discreteAppellF4₁Series a b (c₁ - s) c₂ t₁ t₂ k₁ k₂ =
      discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ +
        MvPowerSeries.C ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * b) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s,
            MvPowerSeries.C (((c₁ - r) * (c₁ - r + 1))⁻¹) *
              discreteAppellF4₁Series (a + 1) (b + 1) (c₁ + 2 - r) c₂ (t₁ - k₁) t₂ k₁ k₂ := by
  simpa only [f4₁Series_eq_gen, mul_assoc] using
    f4GenSeries_c₁_sub a b (f4₁W t₁ t₂ k₁ k₂) (f4₁W (t₁ - k₁) t₂ k₁ k₂)
      ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁)) s hc₁ hc₂ hcr hc₁s
      (f4₁W_shift_left t₁ t₂ k₁ k₂)

/-! ### 3. `F₄⁽²⁾` Formal Power Series Parameter-Shift Recursions -/

private noncomputable def f4₂W (t : ℂ) (k m n : ℕ) : ℂ :=
  (-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)

private lemma f4₂W_def (t : ℂ) (k m n : ℕ) :
    f4₂W t k m n = (-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t) :=
  rfl

private lemma f4₂_coeff_eq_gen (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n = f4GenCoeff a b c₁ c₂ (f4₂W t k) m n :=
  rfl

private lemma f4₂Series_eq_gen (a b c₁ c₂ t : ℂ) (k : ℕ) :
    discreteAppellF4₂Series a b c₁ c₂ t k = f4GenSeries a b c₁ c₂ (f4₂W t k) := by
  ext nu; rw [coeff_discreteAppellF4₂Series, coeff_f4GenSeries, f4₂_coeff_eq_gen]

private lemma f4₂W_shift_left (t : ℂ) (k m' n : ℕ) :
    f4₂W t k (m' + 1) n =
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) * f4₂W (t - k) k m' n := by
  simp only [f4₂W_def, Nat.add_right_comm m' 1 n, neg_one_pow_ascPochhammer_shift_one]

private lemma f4₂W_shift_right (t : ℂ) (k m n' : ℕ) :
    f4₂W t k m (n' + 1) =
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) * f4₂W (t - k) k m n' := by
  simp only [f4₂W_def, ← add_assoc m n' 1, neg_one_pow_ascPochhammer_shift_one]

/-- Formal power-series `a + s` recursion for `F₄⁽²⁾`. -/
theorem discreteAppellF4₂Series_a_add (a b : ℂ) {c₁ c₂ : ℂ} (t : ℂ)
    (k s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₂Series (a + s) b c₁ c₂ t k =
      discreteAppellF4₂Series a b c₁ c₂ t k +
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂Series (a + r) (b + 1) (c₁ + 1) c₂ (t - k) k +
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂Series (a + r) (b + 1) c₁ (c₂ + 1) (t - k) k := by
  simpa only [f4₂Series_eq_gen, mul_assoc] using
    f4GenSeries_a_add a b (f4₂W t k) (f4₂W (t - k) k) (f4₂W (t - k) k)
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t))
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) s hc₁ hc₂
      (f4₂W_shift_left t k) (f4₂W_shift_right t k)

/-- Formal power-series `a - s` recursion for `F₄⁽²⁾`. -/
theorem discreteAppellF4₂Series_a_sub (a b : ℂ) {c₁ c₂ : ℂ} (t : ℂ)
    (k s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₂Series (a - s) b c₁ c₂ t k =
      discreteAppellF4₂Series a b c₁ c₂ t k -
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂Series (a - r) (b + 1) (c₁ + 1) c₂ (t - k) k -
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂Series (a - r) (b + 1) c₁ (c₂ + 1) (t - k) k := by
  simpa only [f4₂Series_eq_gen, mul_assoc] using
    f4GenSeries_a_sub a b (f4₂W t k) (f4₂W (t - k) k) (f4₂W (t - k) k)
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t))
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) s hc₁ hc₂
      (f4₂W_shift_left t k) (f4₂W_shift_right t k)

/-- Formal power-series `b + s` recursion for `F₄⁽²⁾`. -/
theorem discreteAppellF4₂Series_b_add (a b : ℂ) {c₁ c₂ : ℂ} (t : ℂ)
    (k s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₂Series a (b + s) c₁ c₂ t k =
      discreteAppellF4₂Series a b c₁ c₂ t k +
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂Series (a + 1) (b + r) (c₁ + 1) c₂ (t - k) k +
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂Series (a + 1) (b + r) c₁ (c₂ + 1) (t - k) k := by
  rw [discreteAppellF4₂Series_symm a (b + s),
    discreteAppellF4₂Series_a_add b a t k s hc₁ hc₂, discreteAppellF4₂Series_symm b a]
  simp_rw [discreteAppellF4₂Series_symm _ (a + 1)]

/-- Formal power-series `b - s` recursion for `F₄⁽²⁾` with parameter shift `t - k`. -/
theorem discreteAppellF4₂Series_b_sub (a b : ℂ) {c₁ c₂ : ℂ} (t : ℂ)
    (k s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    discreteAppellF4₂Series a (b - s) c₁ c₂ t k =
      discreteAppellF4₂Series a b c₁ c₂ t k -
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a / c₁) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂Series (a + 1) (b - r) (c₁ + 1) c₂ (t - k) k -
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a / c₂) *
          MvPowerSeries.X 1 *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂Series (a + 1) (b - r) c₁ (c₂ + 1) (t - k) k := by
  rw [discreteAppellF4₂Series_symm a (b - s),
    discreteAppellF4₂Series_a_sub b a t k s hc₁ hc₂, discreteAppellF4₂Series_symm b a]
  simp_rw [discreteAppellF4₂Series_symm _ (a + 1)]

/-- Formal power-series `c₁ - s` recursion for `F₄⁽²⁾` (without a `y`-sum). -/
theorem discreteAppellF4₂Series_c₁_sub (a b : ℂ) {c₁ c₂ : ℂ} (t : ℂ)
    (k s : ℕ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hcr : ∀ r ∈ Finset.Icc 1 s, c₁ - (r : ℂ) ≠ 0 ∧ c₁ - (r : ℂ) + 1 ≠ 0)
    (hc₁s : ∀ n : ℕ, c₁ - (s : ℂ) + (n : ℂ) ≠ 0) :
    discreteAppellF4₂Series a b (c₁ - s) c₂ t k =
      discreteAppellF4₂Series a b c₁ c₂ t k +
        MvPowerSeries.C ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a * b) *
          MvPowerSeries.X 0 *
          ∑ r ∈ Finset.Icc 1 s,
            MvPowerSeries.C (((c₁ - r) * (c₁ - r + 1))⁻¹) *
              discreteAppellF4₂Series (a + 1) (b + 1) (c₁ + 2 - r) c₂ (t - k) k := by
  simpa only [f4₂Series_eq_gen, mul_assoc] using
    f4GenSeries_c₁_sub a b (f4₂W t k) (f4₂W (t - k) k)
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) s hc₁ hc₂ hcr hc₁s (f4₂W_shift_left t k)

/-! ### 4. Polynomial Evaluation Bridge and Analytic Terminating Recursions -/

private noncomputable def bivPolyEval (M N : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) : ℂ :=
  ∑ m ∈ range M, ∑ n ∈ range N,
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) f * x ^ m * y ^ n

private lemma bivPolyEval_def (M N : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivPolyEval M N f x y = ∑ m ∈ range M, ∑ n ∈ range N,
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) f * x ^ m * y ^ n := rfl

private lemma bivIdx_fst (m n : ℕ) :
    (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n : Fin 2 →₀ ℕ) 0 = m := by simp

private lemma bivIdx_snd (m n : ℕ) :
    (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n : Fin 2 →₀ ℕ) 1 = n := by simp

private lemma bivIdx_sub_fst (m n : ℕ) :
    (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n) - Finsupp.single 0 1 =
      Finsupp.single 0 (m - 1) + Finsupp.single 1 n := by ext i; fin_cases i <;> simp

private lemma bivIdx_sub_snd (m n : ℕ) :
    (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n) - Finsupp.single 1 1 =
      Finsupp.single 0 m + Finsupp.single 1 (n - 1) := by ext i; fin_cases i <;> simp

private lemma bivPolyEval_add (M N : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivPolyEval M N (f + g) x y = bivPolyEval M N f x y + bivPolyEval M N g x y := by
  simp only [bivPolyEval_def, map_add, add_mul, Finset.sum_add_distrib]

private lemma bivPolyEval_C_mul (M N : ℕ) (α : ℂ) (f : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivPolyEval M N (MvPowerSeries.C α * f) x y = α * bivPolyEval M N f x y := by
  simp only [bivPolyEval_def, MvPowerSeries.coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bivPolyEval_sum {ι : Type*} (M N : ℕ) (s : Finset ι)
    (f : ι → MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivPolyEval M N (∑ r ∈ s, f r) x y = ∑ r ∈ s, bivPolyEval M N (f r) x y := by
  simp only [bivPolyEval_def, map_sum]; simp_rw [Finset.sum_mul, Finset.sum_comm (s := range N)]
  exact Finset.sum_comm

private lemma bivPolyEval_mono {M N M' N' : ℕ} (hM : M ≤ M') (hN : N ≤ N')
    {f : MvPowerSeries (Fin 2) ℂ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n →
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) f = 0) (x y : ℂ) :
    bivPolyEval M' N' f x y = bivPolyEval M N f x y := by
  simp only [bivPolyEval_def]
  rw [← Finset.sum_subset (range_mono hM) fun m _ hm ↦ ?_]
  · refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_subset (range_mono hN) fun n _ hn ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hn; simp [hsupp m n (Or.inr hn)]
  · rw [Finset.mem_range, not_lt] at hm
    exact Finset.sum_eq_zero fun n _ ↦ by simp [hsupp m n (Or.inl hm)]

private lemma bivPolyEval_X_zero_mul {M N M' N' : ℕ} (hM : M + 1 ≤ M') (hN : N ≤ N')
    {f : MvPowerSeries (Fin 2) ℂ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n →
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) f = 0) (x y : ℂ) :
    bivPolyEval M' N' (MvPowerSeries.X 0 * f) x y = x * bivPolyEval M N f x y := by
  have hsub : ∀ m n, M + 1 ≤ m ∨ N ≤ n → MvPowerSeries.coeff
      (Finsupp.single 0 m + Finsupp.single 1 n) (MvPowerSeries.X 0 * f) = 0 := by
    intro m n hmn; rw [coeff_X_mul_eq, bivIdx_fst]
    split_ifs with hm1
    · rw [bivIdx_sub_fst]; exact hsupp (m - 1) n (hmn.imp (fun hm ↦ by omega) id)
    · rfl
  rw [bivPolyEval_mono hM hN hsub x y, bivPolyEval_def, bivPolyEval_def,
    Finset.sum_range_succ', Finset.mul_sum]
  have hzero : ∑ n ∈ range N, MvPowerSeries.coeff (Finsupp.single 0 0 + Finsupp.single 1 n)
      (MvPowerSeries.X 0 * f) * x ^ 0 * y ^ n = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [coeff_X_mul_eq, bivIdx_fst]; simp
  rw [hzero, add_zero]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_X_mul_eq, bivIdx_fst]
  split_ifs with hle
  · rw [bivIdx_sub_fst, Nat.add_sub_cancel, pow_succ']; ring
  · omega

private lemma bivPolyEval_X_one_mul {M N M' N' : ℕ} (hM : M ≤ M') (hN : N + 1 ≤ N')
    {f : MvPowerSeries (Fin 2) ℂ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n →
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) f = 0) (x y : ℂ) :
    bivPolyEval M' N' (MvPowerSeries.X 1 * f) x y = y * bivPolyEval M N f x y := by
  have hsub : ∀ m n, M ≤ m ∨ N + 1 ≤ n → MvPowerSeries.coeff
      (Finsupp.single 0 m + Finsupp.single 1 n) (MvPowerSeries.X 1 * f) = 0 := by
    intro m n hmn; rw [coeff_X_mul_eq, bivIdx_snd]
    split_ifs with hn1
    · rw [bivIdx_sub_snd]; exact hsupp m (n - 1) (hmn.imp id (fun hn ↦ by omega))
    · rfl
  rw [bivPolyEval_mono hM hN hsub x y, bivPolyEval_def, bivPolyEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have hzero : MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 0)
      (MvPowerSeries.X 1 * f) * x ^ m * y ^ 0 = 0 := by rw [coeff_X_mul_eq, bivIdx_snd]; simp
  rw [hzero, add_zero]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_X_mul_eq, bivIdx_snd]
  split_ifs with hle
  · rw [bivIdx_sub_snd, Nat.add_sub_cancel, pow_succ']; ring
  · omega

private noncomputable def f4GenEval (a b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) (x y : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, f4GenCoeff a b c₁ c₂ P mn.1 mn.2 * x ^ mn.1 * y ^ mn.2

private lemma f4GenEval_def (a b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) (x y : ℂ) :
    f4GenEval a b c₁ c₂ P x y =
      ∑' mn : ℕ × ℕ, f4GenCoeff a b c₁ c₂ P mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 :=
  rfl

private lemma f4₁_eq_genEval (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y = f4GenEval a b c₁ c₂ (f4₁W t₁ t₂ k₁ k₂) x y := by
  simp only [discreteAppellF4₁_def, f4GenEval_def]
  exact tsum_congr fun ⟨m, n⟩ ↦ by rw [f4₁_coeff_eq_gen]

private lemma f4₂_eq_genEval (a b c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y = f4GenEval a b c₁ c₂ (f4₂W t k) x y := by
  simp only [discreteAppellF4₂_def, f4GenEval_def]
  exact tsum_congr fun ⟨m, n⟩ ↦ by rw [f4₂_coeff_eq_gen]

private lemma bivPolyEval_f4Gen {M N : ℕ} {a b c₁ c₂ : ℂ} {P : ℕ → ℕ → ℂ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → f4GenCoeff a b c₁ c₂ P m n = 0) (x y : ℂ) :
    bivPolyEval M N (f4GenSeries a b c₁ c₂ P) x y = f4GenEval a b c₁ c₂ P x y := by
  rw [f4GenEval_def, tsum_eq_sum (s := range M ×ˢ range N), Finset.sum_product, bivPolyEval_def]
  · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [coeff_f4GenSeries, bivIdx_fst, bivIdx_snd]
  · rintro ⟨m, n⟩ hmn
    rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hmn
    rw [hsupp m n hmn, zero_mul, zero_mul]

private lemma f4GenEval_a_add (s M N : ℕ) (a b c₁ c₂ : ℂ) (P P₁ P₂ : ℕ → ℕ → ℂ)
    (α₁ α₂ x y : ℂ) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hP₁ : ∀ m' n, P (m' + 1) n = α₁ * P₁ m' n) (hP₂ : ∀ m n', P m (n' + 1) = α₂ * P₂ m n')
    (hL : ∀ m n, M + 1 ≤ m ∨ N + 1 ≤ n → f4GenCoeff (a + s) b c₁ c₂ P m n = 0)
    (h0 : ∀ m n, M + 1 ≤ m ∨ N + 1 ≤ n → f4GenCoeff a b c₁ c₂ P m n = 0)
    (h1 : ∀ r ∈ Finset.Icc 1 s, ∀ m n, M ≤ m ∨ N ≤ n →
      f4GenCoeff (a + r) (b + 1) (c₁ + 1) c₂ P₁ m n = 0)
    (h2 : ∀ r ∈ Finset.Icc 1 s, ∀ m n, M ≤ m ∨ N ≤ n →
      f4GenCoeff (a + r) (b + 1) c₁ (c₂ + 1) P₂ m n = 0) :
    f4GenEval (a + s) b c₁ c₂ P x y =
      f4GenEval a b c₁ c₂ P x y +
        (α₁ * b * x / c₁) * ∑ r ∈ Finset.Icc 1 s, f4GenEval (a + r) (b + 1) (c₁ + 1) c₂ P₁ x y +
        (α₂ * b * y / c₂) * ∑ r ∈ Finset.Icc 1 s, f4GenEval (a + r) (b + 1) c₁ (c₂ + 1) P₂ x y := by
  have hev := congrArg (fun f ↦ bivPolyEval (M + 1) (N + 1) f x y)
    (f4GenSeries_a_add a b P P₁ P₂ α₁ α₂ s hc₁ hc₂ hP₁ hP₂)
  have hs1 : ∑ r ∈ Finset.Icc 1 s,
      bivPolyEval M N (f4GenSeries (a + r) (b + 1) (c₁ + 1) c₂ P₁) x y =
      ∑ r ∈ Finset.Icc 1 s, f4GenEval (a + r) (b + 1) (c₁ + 1) c₂ P₁ x y :=
    Finset.sum_congr rfl fun r hr ↦ bivPolyEval_f4Gen (h1 r hr) x y
  have hs2 : ∑ r ∈ Finset.Icc 1 s,
      bivPolyEval M N (f4GenSeries (a + r) (b + 1) c₁ (c₂ + 1) P₂) x y =
      ∑ r ∈ Finset.Icc 1 s, f4GenEval (a + r) (b + 1) c₁ (c₂ + 1) P₂ x y :=
    Finset.sum_congr rfl fun r hr ↦ bivPolyEval_f4Gen (h2 r hr) x y
  rw [bivPolyEval_add, bivPolyEval_add, bivPolyEval_f4Gen hL x y, bivPolyEval_f4Gen h0 x y,
    mul_assoc (MvPowerSeries.C _), mul_assoc (MvPowerSeries.C _), bivPolyEval_C_mul,
    bivPolyEval_C_mul, bivPolyEval_X_zero_mul le_rfl (Nat.le_succ N) (fun m n hmn ↦ by
      rw [map_sum]; exact Finset.sum_eq_zero fun r hr ↦ by
        rw [coeff_f4GenSeries, bivIdx_fst, bivIdx_snd, h1 r hr m n hmn]),
    bivPolyEval_X_one_mul (Nat.le_succ M) le_rfl (fun m n hmn ↦ by
      rw [map_sum]; exact Finset.sum_eq_zero fun r hr ↦ by
        rw [coeff_f4GenSeries, bivIdx_fst, bivIdx_snd, h2 r hr m n hmn]),
    bivPolyEval_sum, bivPolyEval_sum, hs1, hs2] at hev
  rw [hev]; ring

private lemma f4GenEval_c₁_sub (s M N : ℕ) (a b c₁ c₂ : ℂ) (P P₁ : ℕ → ℕ → ℂ) (α x y : ℂ)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hcr : ∀ r ∈ Finset.Icc 1 s, c₁ - (r : ℂ) ≠ 0 ∧ c₁ - (r : ℂ) + 1 ≠ 0)
    (hc₁s : ∀ n : ℕ, c₁ - (s : ℂ) + (n : ℂ) ≠ 0)
    (hP₁ : ∀ m' n, P (m' + 1) n = α * P₁ m' n)
    (hL : ∀ m n, M + 1 ≤ m ∨ N + 1 ≤ n → f4GenCoeff a b (c₁ - s) c₂ P m n = 0)
    (h0 : ∀ m n, M + 1 ≤ m ∨ N + 1 ≤ n → f4GenCoeff a b c₁ c₂ P m n = 0)
    (h1 : ∀ r ∈ Finset.Icc 1 s, ∀ m n, M ≤ m ∨ N ≤ n →
      f4GenCoeff (a + 1) (b + 1) (c₁ + 2 - r) c₂ P₁ m n = 0) :
    f4GenEval a b (c₁ - s) c₂ P x y =
      f4GenEval a b c₁ c₂ P x y +
        α * a * b * x * ∑ r ∈ Finset.Icc 1 s,
          f4GenEval (a + 1) (b + 1) (c₁ + 2 - r) c₂ P₁ x y / ((c₁ - r) * (c₁ - r + 1)) := by
  have hev := congrArg (fun f ↦ bivPolyEval (M + 1) (N + 1) f x y)
    (f4GenSeries_c₁_sub a b P P₁ α s hc₁ hc₂ hcr hc₁s hP₁)
  have hs : ∑ r ∈ Finset.Icc 1 s, bivPolyEval M N
      (MvPowerSeries.C (((c₁ - r) * (c₁ - r + 1))⁻¹) *
        f4GenSeries (a + 1) (b + 1) (c₁ + 2 - r) c₂ P₁) x y =
      ∑ r ∈ Finset.Icc 1 s,
        f4GenEval (a + 1) (b + 1) (c₁ + 2 - r) c₂ P₁ x y / ((c₁ - r) * (c₁ - r + 1)) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [bivPolyEval_C_mul, bivPolyEval_f4Gen (h1 r hr) x y, div_eq_inv_mul]
  rw [bivPolyEval_add, bivPolyEval_f4Gen hL x y, bivPolyEval_f4Gen h0 x y,
    mul_assoc (MvPowerSeries.C _), bivPolyEval_C_mul,
    bivPolyEval_X_zero_mul le_rfl (Nat.le_succ N) (fun m n hmn ↦ by
      rw [map_sum]; exact Finset.sum_eq_zero fun r hr ↦ by
        rw [MvPowerSeries.coeff_C_mul, coeff_f4GenSeries, bivIdx_fst, bivIdx_snd,
          h1 r hr m n hmn, mul_zero]),
    bivPolyEval_sum, hs] at hev
  rw [hev]; ring

private lemma f4GenCoeff_supp_a {M L : ℕ} {a : ℂ} (ha : a = -(L : ℂ)) (hL : L + 1 ≤ M)
    (b c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) :
    ∀ m n, M ≤ m ∨ M ≤ n → f4GenCoeff a b c₁ c₂ P m n = 0 := fun m n h ↦ by
  rw [f4GenCoeff_def, ha, ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_mul,
    zero_div]

private lemma f4GenCoeff_supp_b {M L : ℕ} {b : ℂ} (hb : b = -(L : ℂ)) (hL : L + 1 ≤ M)
    (a c₁ c₂ : ℂ) (P : ℕ → ℕ → ℂ) :
    ∀ m n, M ≤ m ∨ M ≤ n → f4GenCoeff a b c₁ c₂ P m n = 0 := fun m n h ↦ by
  rw [f4GenCoeff_def, hb, ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero, zero_mul,
    zero_div]

private lemma f4₁_supp_t {M N k₁ k₂ T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    {t₁ t₂ : ℂ} (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ))
    (hT₁ : T₁ + 1 ≤ M) (hT₂ : T₂ + 1 ≤ N) (a b c₁ c₂ : ℂ) :
    ∀ m n, M ≤ m ∨ N ≤ n → f4GenCoeff a b c₁ c₂ (f4₁W t₁ t₂ k₁ k₂) m n = 0 :=
  fun _ _ h ↦ (f4₁_coeff_eq_gen _ _ _ _ _ _ _ _ _ _).symm.trans (h.elim
    (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ hk₁ ht₁ (hT₁.trans hm))
    (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ (hT₂.trans hn)))

private lemma f4₂_supp_t {M k T : ℕ} (hk : k ≠ 0) {t : ℂ} (ht : t = (T : ℂ)) (hT : T + 1 ≤ M)
    (a b c₁ c₂ : ℂ) :
    ∀ m n, M ≤ m ∨ M ≤ n → f4GenCoeff a b c₁ c₂ (f4₂W t k) m n = 0 :=
  fun _ _ _ ↦ (f4₂_coeff_eq_gen _ _ _ _ _ _ _ _).symm.trans
    (discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le _ _ _ _ hk ht (by omega))

/-- Analytic terminating `a + s` recursion for `F₄⁽¹⁾`. -/
theorem discreteAppellF4₁_a_add (a b : ℂ) {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
        ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ) ∧ (s ≠ 0 → k₁ ≤ T₁ ∧ k₂ ≤ T₂)) ∨
      (∃ L : ℕ, s ≤ L ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₁ (a + s) b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁ (a + r) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁ (a + r) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  simp only [f4₁_eq_genEval]
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂, hle⟩ | ⟨L, hsL, ha⟩ | ⟨L, hL1, hb⟩
  · obtain ⟨hk₁T, hk₂T⟩ := hle hs0
    simpa only [mul_assoc] using f4GenEval_a_add s (T₁ + 1) (T₂ + 1) a b c₁ c₂ _ _ _ _ _ x y
      hc₁ hc₂ (f4₁W_shift_left t₁ t₂ k₁ k₂) (f4₁W_shift_right t₁ t₂ k₁ k₂)
      (f4₁_supp_t hk₁ hk₂ ht₁ ht₂ (by omega) (by omega) _ _ _ _)
      (f4₁_supp_t hk₁ hk₂ ht₁ ht₂ (by omega) (by omega) _ _ _ _)
      (fun _ _ ↦ f4₁_supp_t hk₁ hk₂ (by rw [ht₁, Nat.cast_sub hk₁T]) ht₂ (by omega) le_rfl _ _ _ _)
      (fun _ _ ↦ f4₁_supp_t hk₁ hk₂ ht₁ (by rw [ht₂, Nat.cast_sub hk₂T]) le_rfl (by omega) _ _ _ _)
  · simpa only [mul_assoc] using f4GenEval_a_add s (L + 1) (L + 1) a b c₁ c₂ _ _ _ _ _ x y
      hc₁ hc₂ (f4₁W_shift_left t₁ t₂ k₁ k₂) (f4₁W_shift_right t₁ t₂ k₁ k₂)
      (f4GenCoeff_supp_a (by rw [ha, Nat.cast_sub hsL]; ring) (by omega) _ _ _ _)
      (f4GenCoeff_supp_a ha (by omega) _ _ _ _)
      (fun r hr ↦ f4GenCoeff_supp_a
        (by rw [ha, Nat.cast_sub ((Finset.mem_Icc.mp hr).2.trans hsL)]; ring) (by omega) _ _ _ _)
      (fun r hr ↦ f4GenCoeff_supp_a
        (by rw [ha, Nat.cast_sub ((Finset.mem_Icc.mp hr).2.trans hsL)]; ring) (by omega) _ _ _ _)
  · have h1L := hL1 hs0
    simpa only [mul_assoc] using f4GenEval_a_add s (L + 1) (L + 1) a b c₁ c₂ _ _ _ _ _ x y
      hc₁ hc₂ (f4₁W_shift_left t₁ t₂ k₁ k₂) (f4₁W_shift_right t₁ t₂ k₁ k₂)
      (f4GenCoeff_supp_b hb (by omega) _ _ _ _) (f4GenCoeff_supp_b hb (by omega) _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_b (by rw [hb, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_b (by rw [hb, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)

/-- Analytic terminating `a - s` recursion for `F₄⁽¹⁾`. -/
theorem discreteAppellF4₁_a_sub (a b : ℂ) {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
        ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ) ∧ (s ≠ 0 → k₁ ≤ T₁ ∧ k₂ ≤ T₂)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₁ (a - s) b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * b * x / c₁) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁ (a - r) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * b * y / c₂) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁ (a - r) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  have hterm' : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
        ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ) ∧ (s ≠ 0 → k₁ ≤ T₁ ∧ k₂ ≤ T₂)) ∨
      (∃ L : ℕ, s ≤ L ∧ a - s = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ)) :=
    hterm.imp_right (Or.imp_left fun ⟨L, ha⟩ ↦ ⟨L + s, by omega, by rw [ha, Nat.cast_add]; ring⟩)
  have hadd := discreteAppellF4₁_a_add (a - s) b hc₁ hc₂ hterm' x y
  rw [sub_add_cancel,
    sum_Icc_sub_add_eq_sum_range (fun u ↦ discreteAppellF4₁ u (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂
      k₁ k₂ x y),
    sum_Icc_sub_add_eq_sum_range (fun u ↦ discreteAppellF4₁ u (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂)
      k₁ k₂ x y)] at hadd
  linear_combination -hadd

/-- Analytic terminating `b + s` recursion for `F₄⁽¹⁾`. -/
theorem discreteAppellF4₁_b_add (a b : ℂ) {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
        ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ) ∧ (s ≠ 0 → k₁ ≤ T₁ ∧ k₂ ≤ T₂)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, s ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₁ a (b + s) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁ (a + 1) (b + r) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y +
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * a * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁ (a + 1) (b + r) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  rw [discreteAppellF4₁_symm a (b + s),
    discreteAppellF4₁_a_add b a hc₁ hc₂ (hterm.imp_right Or.symm) x y, discreteAppellF4₁_symm b a]
  simp_rw [discreteAppellF4₁_symm _ (a + 1)]

/-- Analytic terminating `b - s` recursion for `F₄⁽¹⁾` using `(-1)^k₂` in the `y`-sum. -/
theorem discreteAppellF4₁_b_sub (a b : ℂ) {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
        ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ) ∧ (s ≠ 0 → k₁ ≤ T₁ ∧ k₂ ≤ T₂)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₁ a (b - s) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * x / c₁) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁ (a + 1) (b - r) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y -
        ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * a * y / c₂) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₁ (a + 1) (b - r) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  rw [discreteAppellF4₁_symm a (b - s),
    discreteAppellF4₁_a_sub b a hc₁ hc₂ (hterm.imp_right Or.symm) x y, discreteAppellF4₁_symm b a]
  simp_rw [discreteAppellF4₁_symm _ (a + 1)]

/-- Analytic terminating `c₁ - s` recursion for `F₄⁽¹⁾` (without a `y`-sum). -/
theorem discreteAppellF4₁_c₁_sub (a b : ℂ) {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hcr : ∀ r ∈ Finset.Icc 1 s, c₁ - (r : ℂ) ≠ 0 ∧ c₁ - (r : ℂ) + 1 ≠ 0)
    (hc₁s : ∀ n : ℕ, c₁ - (s : ℂ) + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
        ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ) ∧ (s ≠ 0 → k₁ ≤ T₁)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₁ a b (c₁ - s) c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y +
        (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * a * b * x *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₁ (a + 1) (b + 1) (c₁ + 2 - r) c₂ (t₁ - k₁) t₂ k₁ k₂ x y /
              ((c₁ - r) * (c₁ - r + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  simp only [f4₁_eq_genEval]
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂, hle⟩ | ⟨L, hL1, ha⟩ | ⟨L, hL1, hb⟩
  · have hk₁T := hle hs0
    simpa only [mul_assoc] using f4GenEval_c₁_sub s (T₁ + 1) (T₂ + 1) a b c₁ c₂ _ _ _ x y
      hc₁ hc₂ hcr hc₁s (f4₁W_shift_left t₁ t₂ k₁ k₂)
      (f4₁_supp_t hk₁ hk₂ ht₁ ht₂ (by omega) (by omega) _ _ _ _)
      (f4₁_supp_t hk₁ hk₂ ht₁ ht₂ (by omega) (by omega) _ _ _ _)
      (fun _ _ ↦ f4₁_supp_t hk₁ hk₂ (by rw [ht₁, Nat.cast_sub hk₁T]) ht₂ (by omega) le_rfl _ _ _ _)
  · have h1L := hL1 hs0
    simpa only [mul_assoc] using f4GenEval_c₁_sub s (L + 1) (L + 1) a b c₁ c₂ _ _ _ x y
      hc₁ hc₂ hcr hc₁s (f4₁W_shift_left t₁ t₂ k₁ k₂)
      (f4GenCoeff_supp_a ha (by omega) _ _ _ _) (f4GenCoeff_supp_a ha (by omega) _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_a (by rw [ha, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)
  · have h1L := hL1 hs0
    simpa only [mul_assoc] using f4GenEval_c₁_sub s (L + 1) (L + 1) a b c₁ c₂ _ _ _ x y
      hc₁ hc₂ hcr hc₁s (f4₁W_shift_left t₁ t₂ k₁ k₂)
      (f4GenCoeff_supp_b hb (by omega) _ _ _ _) (f4GenCoeff_supp_b hb (by omega) _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_b (by rw [hb, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)

/-- Analytic terminating `a + s` recursion for `F₄⁽²⁾`. -/
theorem discreteAppellF4₂_a_add (a b : ℂ) {c₁ c₂ t : ℂ} {k s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ) ∧ (s ≠ 0 → k ≤ T)) ∨
      (∃ L : ℕ, s ≤ L ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₂ (a + s) b c₁ c₂ t k x y =
      discreteAppellF4₂ a b c₁ c₂ t k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂ (a + r) (b + 1) (c₁ + 1) c₂ (t - k) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂ (a + r) (b + 1) c₁ (c₂ + 1) (t - k) k x y := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  simp only [f4₂_eq_genEval]
  rcases hterm with ⟨hk, T, ht, hle⟩ | ⟨L, hsL, ha⟩ | ⟨L, hL1, hb⟩
  · have hkT := hle hs0
    simpa only [mul_assoc] using f4GenEval_a_add s (T + 1) (T + 1) a b c₁ c₂ _ _ _ _ _ x y
      hc₁ hc₂ (f4₂W_shift_left t k) (f4₂W_shift_right t k)
      (f4₂_supp_t hk ht (by omega) _ _ _ _) (f4₂_supp_t hk ht (by omega) _ _ _ _)
      (fun _ _ ↦ f4₂_supp_t hk (by rw [ht, Nat.cast_sub hkT]) (by omega) _ _ _ _)
      (fun _ _ ↦ f4₂_supp_t hk (by rw [ht, Nat.cast_sub hkT]) (by omega) _ _ _ _)
  · simpa only [mul_assoc] using f4GenEval_a_add s (L + 1) (L + 1) a b c₁ c₂ _ _ _ _ _ x y
      hc₁ hc₂ (f4₂W_shift_left t k) (f4₂W_shift_right t k)
      (f4GenCoeff_supp_a (by rw [ha, Nat.cast_sub hsL]; ring) (by omega) _ _ _ _)
      (f4GenCoeff_supp_a ha (by omega) _ _ _ _)
      (fun r hr ↦ f4GenCoeff_supp_a
        (by rw [ha, Nat.cast_sub ((Finset.mem_Icc.mp hr).2.trans hsL)]; ring) (by omega) _ _ _ _)
      (fun r hr ↦ f4GenCoeff_supp_a
        (by rw [ha, Nat.cast_sub ((Finset.mem_Icc.mp hr).2.trans hsL)]; ring) (by omega) _ _ _ _)
  · have h1L := hL1 hs0
    simpa only [mul_assoc] using f4GenEval_a_add s (L + 1) (L + 1) a b c₁ c₂ _ _ _ _ _ x y
      hc₁ hc₂ (f4₂W_shift_left t k) (f4₂W_shift_right t k)
      (f4GenCoeff_supp_b hb (by omega) _ _ _ _) (f4GenCoeff_supp_b hb (by omega) _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_b (by rw [hb, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_b (by rw [hb, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)

/-- Analytic terminating `a - s` recursion for `F₄⁽²⁾`. -/
theorem discreteAppellF4₂_a_sub (a b : ℂ) {c₁ c₂ t : ℂ} {k s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ) ∧ (s ≠ 0 → k ≤ T)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₂ (a - s) b c₁ c₂ t k x y =
      discreteAppellF4₂ a b c₁ c₂ t k x y -
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b * x / c₁) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂ (a - r) (b + 1) (c₁ + 1) c₂ (t - k) k x y -
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * b * y / c₂) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂ (a - r) (b + 1) c₁ (c₂ + 1) (t - k) k x y := by
  have hterm' : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ) ∧ (s ≠ 0 → k ≤ T)) ∨
      (∃ L : ℕ, s ≤ L ∧ a - s = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ)) :=
    hterm.imp_right (Or.imp_left fun ⟨L, ha⟩ ↦ ⟨L + s, by omega, by rw [ha, Nat.cast_add]; ring⟩)
  have hadd := discreteAppellF4₂_a_add (a - s) b hc₁ hc₂ hterm' x y
  rw [sub_add_cancel,
    sum_Icc_sub_add_eq_sum_range (fun u ↦ discreteAppellF4₂ u (b + 1) (c₁ + 1) c₂ (t - k) k x y),
    sum_Icc_sub_add_eq_sum_range (fun u ↦ discreteAppellF4₂ u (b + 1) c₁ (c₂ + 1) (t - k) k x y)]
    at hadd
  linear_combination -hadd

/-- Analytic terminating `b + s` recursion for `F₄⁽²⁾`. -/
theorem discreteAppellF4₂_b_add (a b : ℂ) {c₁ c₂ t : ℂ} {k s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ) ∧ (s ≠ 0 → k ≤ T)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, s ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₂ a (b + s) c₁ c₂ t k x y =
      discreteAppellF4₂ a b c₁ c₂ t k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a * x / c₁) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂ (a + 1) (b + r) (c₁ + 1) c₂ (t - k) k x y +
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a * y / c₂) *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂ (a + 1) (b + r) c₁ (c₂ + 1) (t - k) k x y := by
  rw [discreteAppellF4₂_symm a (b + s),
    discreteAppellF4₂_a_add b a hc₁ hc₂ (hterm.imp_right Or.symm) x y, discreteAppellF4₂_symm b a]
  simp_rw [discreteAppellF4₂_symm _ (a + 1)]

/-- Analytic terminating `b - s` recursion for `F₄⁽²⁾` with parameter shift `t - k`. -/
theorem discreteAppellF4₂_b_sub (a b : ℂ) {c₁ c₂ t : ℂ} {k s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ) ∧ (s ≠ 0 → k ≤ T)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₂ a (b - s) c₁ c₂ t k x y =
      discreteAppellF4₂ a b c₁ c₂ t k x y -
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a * x / c₁) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂ (a + 1) (b - r) (c₁ + 1) c₂ (t - k) k x y -
        ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a * y / c₂) *
          ∑ r ∈ Finset.range s,
            discreteAppellF4₂ (a + 1) (b - r) c₁ (c₂ + 1) (t - k) k x y := by
  rw [discreteAppellF4₂_symm a (b - s),
    discreteAppellF4₂_a_sub b a hc₁ hc₂ (hterm.imp_right Or.symm) x y, discreteAppellF4₂_symm b a]
  simp_rw [discreteAppellF4₂_symm _ (a + 1)]

/-- Analytic terminating `c₁ - s` recursion for `F₄⁽²⁾` (without a `y`-sum). -/
theorem discreteAppellF4₂_c₁_sub (a b : ℂ) {c₁ c₂ t : ℂ} {k s : ℕ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hcr : ∀ r ∈ Finset.Icc 1 s, c₁ - (r : ℂ) ≠ 0 ∧ c₁ - (r : ℂ) + 1 ≠ 0)
    (hc₁s : ∀ n : ℕ, c₁ - (s : ℂ) + (n : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ) ∧ (s ≠ 0 → k ≤ T)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ a = -(L : ℂ)) ∨
      (∃ L : ℕ, (s ≠ 0 → 1 ≤ L) ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteAppellF4₂ a b (c₁ - s) c₂ t k x y =
      discreteAppellF4₂ a b c₁ c₂ t k x y +
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * a * b * x *
          ∑ r ∈ Finset.Icc 1 s,
            discreteAppellF4₂ (a + 1) (b + 1) (c₁ + 2 - r) c₂ (t - k) k x y /
              ((c₁ - r) * (c₁ - r + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  simp only [f4₂_eq_genEval]
  rcases hterm with ⟨hk, T, ht, hle⟩ | ⟨L, hL1, ha⟩ | ⟨L, hL1, hb⟩
  · have hkT := hle hs0
    simpa only [mul_assoc] using f4GenEval_c₁_sub s (T + 1) (T + 1) a b c₁ c₂ _ _ _ x y
      hc₁ hc₂ hcr hc₁s (f4₂W_shift_left t k)
      (f4₂_supp_t hk ht (by omega) _ _ _ _) (f4₂_supp_t hk ht (by omega) _ _ _ _)
      (fun _ _ ↦ f4₂_supp_t hk (by rw [ht, Nat.cast_sub hkT]) (by omega) _ _ _ _)
  · have h1L := hL1 hs0
    simpa only [mul_assoc] using f4GenEval_c₁_sub s (L + 1) (L + 1) a b c₁ c₂ _ _ _ x y
      hc₁ hc₂ hcr hc₁s (f4₂W_shift_left t k)
      (f4GenCoeff_supp_a ha (by omega) _ _ _ _) (f4GenCoeff_supp_a ha (by omega) _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_a (by rw [ha, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)
  · have h1L := hL1 hs0
    simpa only [mul_assoc] using f4GenEval_c₁_sub s (L + 1) (L + 1) a b c₁ c₂ _ _ _ x y
      hc₁ hc₂ hcr hc₁s (f4₂W_shift_left t k)
      (f4GenCoeff_supp_b hb (by omega) _ _ _ _) (f4GenCoeff_supp_b hb (by omega) _ _ _ _)
      (fun _ _ ↦ f4GenCoeff_supp_b (by rw [hb, Nat.cast_sub h1L, Nat.cast_one]; ring) (by omega)
        _ _ _ _)

/-! ### 5. Compiling Erratum Counterexamples -/

private lemma appellF4_three_three_three_one_ne_zero :
    appellF4 3 3 3 1 0 (1 / 10) ≠ 0 := by
  have hc₁ : ∀ n : ℕ, (3 : ℂ).re ≠ -(n : ℝ) := fun n ↦ by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc₂ : ∀ n : ℕ, (1 : ℂ).re ≠ -(n : ℝ) := fun n ↦ by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hxy : Real.sqrt ‖(0 : ℂ)‖ + Real.sqrt ‖(1 / 10 : ℂ)‖ < 1 := by
    rw [norm_zero, Real.sqrt_zero, zero_add, Real.sqrt_lt' one_pos]; norm_num
  have hs := summable_appellF4_of_re_ne_neg_nat 3 3 hc₁ hc₂ hxy
  have hnonneg : ∀ mn : ℕ × ℕ,
      0 ≤ (appellF4Coeff 3 3 3 1 mn.1 mn.2 * (0 : ℂ) ^ mn.1 * (1 / 10 : ℂ) ^ mn.2).re := by
    rintro ⟨m, n⟩
    cases m with
    | zero =>
      have h3 : (ascPochhammer ℂ n).eval (3 : ℂ) = (((3 : ℕ).ascFactorial n : ℕ) : ℂ) := by
        simpa only [Nat.cast_ofNat] using ascPochhammer_nat_eq_natCast_ascFactorial ℂ 3 n
      have h1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (((1 : ℕ).ascFactorial n : ℕ) : ℂ) := by
        simpa only [Nat.cast_one] using ascPochhammer_nat_eq_natCast_ascFactorial ℂ 1 n
      have hterm : appellF4Coeff 3 3 3 1 0 n * (0 : ℂ) ^ 0 * (1 / 10 : ℂ) ^ n =
          ((((3 : ℕ).ascFactorial n : ℝ) * ((3 : ℕ).ascFactorial n : ℝ)) /
            (((1 : ℕ).ascFactorial n : ℝ) * (n ! : ℝ)) * (1 / 10 : ℝ) ^ n : ℝ) := by
        simp only [appellF4Coeff_def, zero_add, ascPochhammer_zero, eval_one,
          Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one, h3, h1]
        push_cast; ring
      rw [hterm, Complex.ofReal_re]; positivity
    | succ m' => simp [zero_pow (Nat.succ_ne_zero m')]
  have hge : 1 ≤ (appellF4 3 3 3 1 0 (1 / 10)).re := by
    rw [appellF4_def, Complex.re_tsum hs]
    have hre : Summable (fun mn : ℕ × ℕ ↦
        (appellF4Coeff 3 3 3 1 mn.1 mn.2 * (0 : ℂ) ^ mn.1 * (1 / 10 : ℂ) ^ mn.2).re) :=
      Complex.reCLM.summable hs
    have h00 : (appellF4Coeff 3 3 3 1 0 0 * (0 : ℂ) ^ 0 * (1 / 10 : ℂ) ^ 0).re = 1 := by simp
    exact h00 ▸ hre.le_tsum (0, 0) fun mn _ ↦ hnonneg mn
  intro hzero; rw [hzero, Complex.zero_re] at hge; linarith

/-- Counterexample refuting the `(-1)^k₁` prefactor in the `y`-sum of the `b - s` recursion for
`F₄⁽¹⁾` at `k₁ = 0, k₂ = 1, s = 1, a = b = c₁ = c₂ = t₁ = t₂ = 1, x = 0, y = 1 / 10`. -/
theorem discreteAppellF4₁_b_sub_one_unrepaired_ne :
    discreteAppellF4₁ 1 (1 - (1 : ℕ)) 1 1 1 1 0 1 0 (1 / 10) ≠
      discreteAppellF4₁ 1 1 1 1 1 1 0 1 0 (1 / 10) -
        ((-1 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (-1) * 1 * 0 / 1) *
          ∑ r ∈ Finset.range 1,
            discreteAppellF4₁ (1 + 1) (1 - r) (1 + 1) 1 (1 - (0 : ℕ)) 1 0 1 0 (1 / 10) -
        ((-1 : ℂ) ^ 0 * (ascPochhammer ℂ 1).eval (-1) * 1 * (1 / 10) / 1) *
          ∑ r ∈ Finset.range 1,
            discreteAppellF4₁ (1 + 1) (1 - r) 1 (1 + 1) 1 (1 - (1 : ℕ)) 0 1 0 (1 / 10) := by
  have hL : discreteAppellF4₁ 1 (1 - (1 : ℕ)) 1 1 1 1 0 1 0 (1 / 10) = 1 := by
    rw [discreteAppellF4₁_eq_sum_of_b_neg_natCast 1 1 1 1 1 (L := 0) (by norm_num) 0 (1 / 10)]; simp
  have hM : discreteAppellF4₁ 1 1 1 1 1 1 0 1 0 (1 / 10) = (11 / 10 : ℂ) := by
    rw [discreteAppellF4₁_def, tsum_eq_sum (s := range 1 ×ˢ range 2)]
    · rw [Finset.sum_product]
      simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, pow_zero, pow_one, mul_one,
        mul_zero, discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_one, eval_one,
        eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
      norm_num
    · rintro ⟨m, n⟩ hmn
      rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hmn
      rcases hmn with hm | hn
      · simp [zero_pow (by omega : m ≠ 0)]
      · rw [discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le 1 1 1 1 1 (T₂ := 1)
          (by decide) (by norm_num) hn, zero_mul, zero_mul]
  have hR : discreteAppellF4₁ 2 1 1 2 1 0 0 1 0 (1 / 10) = 1 := by
    rw [discreteAppellF4₁_def, tsum_eq_sum (s := range 1 ×ˢ range 1)]
    · simp
    · rintro ⟨m, n⟩ hmn
      rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hmn
      rcases hmn with hm | hn
      · simp [zero_pow (by omega : m ≠ 0)]
      · rw [discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le 2 1 1 2 1 (T₂ := 0)
          (by decide) (by norm_num) hn, zero_mul, zero_mul]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, sub_zero,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, pow_zero, mul_zero, zero_div,
    sub_zero, hL, hM]
  norm_num [hR]

/-- Counterexample refuting a spurious `y`-sum in the `c₁ - s` recursion for `F₄⁽¹⁾` inside
Horn's domain at `x = 0, y = 1 / 10, s = 1, a = b = c₁ = 2, c₂ = 1, k₁ = k₂ = 0`. -/
theorem discreteAppellF4₁_c₁_sub_one_with_y_sum_ne (t₁ t₂ : ℂ) :
    discreteAppellF4₁ 2 2 (2 - (1 : ℕ)) 1 t₁ t₂ 0 0 0 (1 / 10) ≠
      discreteAppellF4₁ 2 2 2 1 t₁ t₂ 0 0 0 (1 / 10) +
        (-1 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (-t₁) * 2 * 2 * 0 *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₁ (2 + 1) (2 + 1) (2 + 2 - r) 1
              (t₁ - (0 : ℕ)) t₂ 0 0 0 (1 / 10) / ((2 - r) * (2 - r + 1)) +
        (-1 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (-t₂) * 2 * 2 * (1 / 10) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₁ (2 + 1) (2 + 1) (2 + 2 - r) 1
              t₁ (t₂ - (0 : ℕ)) 0 0 0 (1 / 10) / ((2 - r) * (2 - r + 1)) := by
  have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  simp only [hIcc, sum_singleton, Nat.cast_one, Nat.cast_zero, sub_zero, pow_zero,
    ascPochhammer_zero, eval_one, mul_zero, zero_mul, add_zero, one_mul,
    discreteAppellF4₁_zero_zero_eq_appellF4]
  have heq : appellF4 2 2 (2 - 1) 1 0 (1 / 10) = appellF4 2 2 2 1 0 (1 / 10) := by
    rw [appellF4_zero_left_eq_ordinaryHypergeometric,
      appellF4_zero_left_eq_ordinaryHypergeometric]
  have h3 : appellF4 (2 + 1) (2 + 1) (2 + 2 - 1) 1 0 (1 / 10) ≠ 0 := by
    simpa only [show (2 + 1 : ℂ) = 3 by norm_num, show (2 + 2 - 1 : ℂ) = 3 by norm_num] using
      appellF4_three_three_three_one_ne_zero
  intro h; rw [heq] at h
  have hmul : ((2 * 2 * (1 / 10 : ℂ)) / ((2 - 1) * (2 - 1 + 1))) *
      appellF4 (2 + 1) (2 + 1) (2 + 2 - 1) 1 0 (1 / 10) = 0 := by
    linear_combination -h
  rw [show (2 * 2 * (1 / 10 : ℂ)) / ((2 - 1) * (2 - 1 + 1)) = 1 / 5 by norm_num] at hmul
  exact h3 ((mul_eq_zero.mp hmul).resolve_left (by norm_num))

/-- Counterexample refuting a spurious `y`-sum in the `c₁ - s` recursion for `F₄⁽²⁾` inside
Horn's domain at `x = 0, y = 1 / 10, s = 1, a = b = c₁ = 2, c₂ = 1, k = 0`. -/
theorem discreteAppellF4₂_c₁_sub_one_with_y_sum_ne (t : ℂ) :
    discreteAppellF4₂ 2 2 (2 - (1 : ℕ)) 1 t 0 0 (1 / 10) ≠
      discreteAppellF4₂ 2 2 2 1 t 0 0 (1 / 10) +
        (-1 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (-t) * 2 * 2 * 0 *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₂ (2 + 1) (2 + 1) (2 + 2 - r) 1
              (t - (0 : ℕ)) 0 0 (1 / 10) / ((2 - r) * (2 - r + 1)) +
        (-1 : ℂ) ^ 0 * (ascPochhammer ℂ 0).eval (-t) * 2 * 2 * (1 / 10) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₂ (2 + 1) (2 + 1) (2 + 2 - r) 1
              (t - (0 : ℕ)) 0 0 (1 / 10) / ((2 - r) * (2 - r + 1)) := by
  simp only [discreteAppellF4₂_zero_eq_appellF4]
  simpa only [discreteAppellF4₁_zero_zero_eq_appellF4] using
    discreteAppellF4₁_c₁_sub_one_with_y_sum_ne t t


/-! ### 6. Positive Non-Vacuity Evaluation Witnesses -/

private lemma natCast_pos_add_ne_zero {c : ℕ} (hc : 0 < c) (n : ℕ) :
    (c : ℂ) + (n : ℂ) ≠ 0 := by
  exact_mod_cast (by omega : c + n ≠ 0)

/-- Non-vacuity witness showing the analytic `a + s` recursion for `F₄⁽¹⁾` is inhabited inside
Horn's domain with nontrivial evaluation at
`(a, b, c₁, c₂, t₁, t₂, k₁, k₂, s, x, y) = (2, 3, 3, 2, 2, 2, 1, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₁_recursion_witness :
    discreteAppellF4₁ (2 + (1 : ℕ)) 3 3 2 2 2 1 1 (1 / 9) (1 / 9) =
      discreteAppellF4₁ 2 3 3 2 2 2 1 1 (1 / 9) (1 / 9) +
        ((-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-2) * 3 * (1 / 9) / 3) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₁ (2 + r) (3 + 1) (3 + 1) 2 (2 - (1 : ℕ)) 2 1 1 (1 / 9) (1 / 9) +
        ((-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-2) * 3 * (1 / 9) / 2) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₁ (2 + r) (3 + 1) 3 (2 + 1) 2 (2 - (1 : ℕ)) 1 1 (1 / 9) (1 / 9) ∧
      discreteAppellF4₁ (2 + (1 : ℕ)) 3 3 2 2 2 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₁_a_add 2 3 (c₁ := 3) (c₂ := 2) (t₁ := 2) (t₂ := 2)
    (k₁ := 1) (k₂ := 1) (s := 1)
    (natCast_pos_add_ne_zero (by decide)) (natCast_pos_add_ne_zero (by decide))
    (Or.inl ⟨one_ne_zero, one_ne_zero, 2, 2, by norm_num, by norm_num, fun _ ↦ by decide⟩)
    (1 / 9) (1 / 9), ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_t_natCast (T₁ := 2) (T₂ := 2) (k₁ := 1) (k₂ := 1)
    (2 + (1 : ℕ)) 3 3 2 one_ne_zero one_ne_zero (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_succ_right, eval_one, eval_X,
    eval_mul, eval_add, eval_natCast, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
  norm_num

/-- Non-vacuity witness showing the analytic `a + s` recursion for `F₄⁽²⁾` is inhabited inside
Horn's domain with nontrivial evaluation at
`(a, b, c₁, c₂, t, k, s, x, y) = (2, 3, 3, 2, 2, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₂_recursion_witness :
    discreteAppellF4₂ (2 + (1 : ℕ)) 3 3 2 2 1 (1 / 9) (1 / 9) =
      discreteAppellF4₂ 2 3 3 2 2 1 (1 / 9) (1 / 9) +
        ((-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-2) * 3 * (1 / 9) / 3) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₂ (2 + r) (3 + 1) (3 + 1) 2 (2 - (1 : ℕ)) 1 (1 / 9) (1 / 9) +
        ((-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-2) * 3 * (1 / 9) / 2) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₂ (2 + r) (3 + 1) 3 (2 + 1) (2 - (1 : ℕ)) 1 (1 / 9) (1 / 9) ∧
      discreteAppellF4₂ (2 + (1 : ℕ)) 3 3 2 2 1 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₂_a_add 2 3 (c₁ := 3) (c₂ := 2) (t := 2) (k := 1) (s := 1)
    (natCast_pos_add_ne_zero (by decide)) (natCast_pos_add_ne_zero (by decide))
    (Or.inl ⟨one_ne_zero, 2, by norm_num, fun _ ↦ by decide⟩) (1 / 9) (1 / 9), ?_⟩
  rw [discreteAppellF4₂_eq_sum_of_t_natCast (T := 2) (k := 1) (2 + (1 : ℕ)) 3 3 2
    one_ne_zero (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₂Coeff_def, ascPochhammer_zero, ascPochhammer_succ_right, eval_one, eval_X,
    eval_mul, eval_add, eval_natCast, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
  norm_num

/-- Non-vacuity witness showing the `c₁ - s` recursion for `F₄⁽¹⁾` (including shifted non-pole
guards) is jointly inhabited inside Horn's domain with nontrivial evaluation at
`(a, b, c₁, c₂, t₁, t₂, k₁, k₂, s, x, y) = (2, 3, 3, 2, 2, 2, 1, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₁_c₁_sub_witness :
    discreteAppellF4₁ 2 3 (3 - (1 : ℕ)) 2 2 2 1 1 (1 / 9) (1 / 9) =
      discreteAppellF4₁ 2 3 3 2 2 2 1 1 (1 / 9) (1 / 9) +
        (-1 : ℂ) ^ 1 * (ascPochhammer ℂ 1).eval (-2) * 2 * 3 * (1 / 9) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1,
            discreteAppellF4₁ (2 + 1) (3 + 1) (3 + 2 - r) 2 (2 - (1 : ℕ)) 2 1 1 (1 / 9) (1 / 9) /
              ((3 - r) * (3 - r + 1)) ∧
      discreteAppellF4₁ 2 3 (3 - (1 : ℕ)) 2 2 2 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  have hc₁ : ∀ n : ℕ, (3 : ℂ) + (n : ℂ) ≠ 0 := natCast_pos_add_ne_zero (by decide)
  have hc₂ : ∀ n : ℕ, (2 : ℂ) + (n : ℂ) ≠ 0 := natCast_pos_add_ne_zero (by decide)
  have hc₁s : ∀ n : ℕ, (3 : ℂ) - ((1 : ℕ) : ℂ) + (n : ℂ) ≠ 0 := fun n ↦ by
    rw [show (3 : ℂ) - ((1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
    exact hc₂ n
  have hcr : ∀ r ∈ Finset.Icc (1 : ℕ) 1,
      (3 : ℂ) - (r : ℂ) ≠ 0 ∧ (3 : ℂ) - (r : ℂ) + 1 ≠ 0 := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    obtain ⟨rfl⟩ : r = 1 := by omega
    constructor <;> norm_num
  refine ⟨discreteAppellF4₁_c₁_sub 2 3 (c₁ := 3) (c₂ := 2) (t₁ := 2) (t₂ := 2)
    (k₁ := 1) (k₂ := 1) (s := 1) hc₁ hc₂ hcr hc₁s
    (Or.inl ⟨one_ne_zero, one_ne_zero, 2, 2, by norm_num, by norm_num, fun _ ↦ by decide⟩)
    (1 / 9) (1 / 9), ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_t_natCast (T₁ := 2) (T₂ := 2) (k₁ := 1) (k₂ := 1)
    2 3 (3 - (1 : ℕ)) 2 one_ne_zero one_ne_zero (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_succ_right, eval_one, eval_X,
    eval_mul, eval_add, eval_natCast, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
  norm_num

end Papers.arxiv_2402_18931
