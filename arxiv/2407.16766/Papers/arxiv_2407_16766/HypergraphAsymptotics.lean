module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2407_16766.HypergraphDiagrams

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Exceedance-3 Closed Forms, Exponential Series, and Section 3 Errata

Formalizes the closed-form, series, and non-disjoint divergence parts of Section 3
(lines 337--345) of `anotedef.tex` (`arXiv:2407.16766v1`,
2024-07-23).

## Main declarations

- `Papers.arxiv_2407_16766.tripleFactorial`,
  `Papers.arxiv_2407_16766.tripleFactorial_three_mul`,
  `Papers.arxiv_2407_16766.tripleFactorial_three_mul_pred`,
  `Papers.arxiv_2407_16766.disjointHyperConfig3_paper_formula_ne_at_one`,
  `Papers.arxiv_2407_16766.disjointHyperConfig3_paper_recurrence_ne_at_one`,
  `Papers.arxiv_2407_16766.card_disjointHyperConfig3Quotient_eq`,
  `Papers.arxiv_2407_16766.paper_exceedanceThree_series_term_ne_at_one`,
  `Papers.arxiv_2407_16766.not_hasSum_paper_exceedanceThree_series`,
  `Papers.arxiv_2407_16766.hasSum_repaired_exceedanceThree_series`:
  triple factorial, errata disproofs, repaired closed form, and series summing to $1 - e^{-441}$.
- `Papers.arxiv_2407_16766.nonDisjointThreePairSum`,
  `Papers.arxiv_2407_16766.tendsto_nonDisjointThreePairSum_atTop`: divergence at $k = 2$.

## Source correspondence

Source: `anotedef.tex` (`arXiv:2407.16766v1`), Section 3:
- Lines 337--339: `tripleFactorial`, `disjointHyperConfig3_paper_recurrence_ne_at_one`,
  `disjointHyperConfig3_paper_formula_ne_at_one`, `card_disjointHyperConfig3Quotient_eq`.
- Lines 340--345: `nonDisjointThreePairSum`, `tendsto_nonDisjointThreePairSum_atTop`,
  `tripleFactorial_three_mul`, `tripleFactorial_three_mul_pred`,
  `paper_exceedanceThree_series_term_ne_at_one`, `not_hasSum_paper_exceedanceThree_series`,
  `hasSum_repaired_exceedanceThree_series`.

## Formalization Notes

Four discrepancies in Section 3 (`anotedef.tex`,
`arXiv:2407.16766v1`):
1. Lines 337--338 assume $n \ge 3k$ suffices for the disjoint recurrence; at $k = 1$, exceedance $3$
   needs $|X \cdot X| = 6$, so $n < 6$ gives $0$ configurations
   (`disjointHyperConfig3_paper_recurrence_ne_at_one`).
2. Line 339 writes $(3(k-1))! / (3(k-1))!\!!\!!$ instead of $(3k)! / (3k)!\!!\!!$, giving
   $1323 \ne 2646$ at $k = 1$ (`disjointHyperConfig3_paper_formula_ne_at_one`,
   `card_disjointHyperConfig3Quotient_eq`).
3. Line 343 keeps $(3(k-1))! / (3(k-1))!\!!\!!$, giving first term $441 / 2 \ne 441$
   (`paper_exceedanceThree_series_term_ne_at_one`) and failing to sum to $1 - e^{-441}$
   (`not_hasSum_paper_exceedanceThree_series`, `hasSum_repaired_exceedanceThree_series`).
4. Line 340 conjectures $o(1)$ non-disjoint sum; at $k = 2$, pairs $\{\{a,b,c\}, \{a,b,d\}\}$ with
   $\{a,b\}$ of type $T_0$ drive `nonDisjointThreePairSum` to $+\infty$
   (`tendsto_nonDisjointThreePairSum_atTop`).
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped Nat

/-! ### Triple factorial, closed forms, series evaluation, and Section 3 errata -/

section TripleFactorialAndSeries

/-- The triple factorial `n‼! = n * (n - 3) * (n - 6) * ⋯`, with `0‼! = 1`, `1‼! = 1`, `2‼! = 2`. -/
def tripleFactorial : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | n + 3 => (n + 3) * tripleFactorial n

@[inherit_doc] scoped notation:10000 n "‼!" => Papers.arxiv_2407_16766.tripleFactorial n

/-- Base value `0‼! = 1`. -/ @[simp] theorem tripleFactorial_zero : (0 : ℕ)‼! = 1 := rfl
/-- Base value `1‼! = 1`. -/ @[simp] theorem tripleFactorial_one : (1 : ℕ)‼! = 1 := rfl
/-- Base value `2‼! = 2`. -/ @[simp] theorem tripleFactorial_two : (2 : ℕ)‼! = 2 := rfl

/-- Recurrence `tripleFactorial (n + 3) = (n + 3) * tripleFactorial n`. -/
theorem tripleFactorial_add_three (n : ℕ) :
    tripleFactorial (n + 3) = (n + 3) * tripleFactorial n := rfl

/-- Positivity `0 < n‼!` for every `n : ℕ`. -/
theorem tripleFactorial_pos : ∀ n : ℕ, 0 < n‼!
  | 0 => Nat.one_pos | 1 => Nat.one_pos | 2 => by decide
  | n + 3 => Nat.mul_pos (Nat.succ_pos _) (tripleFactorial_pos n)

/-- Closed form `(3 * k)‼! = 3 ^ k * k !` for all `k : ℕ`. -/
theorem tripleFactorial_three_mul (k : ℕ) : (3 * k)‼! = 3 ^ k * k ! := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, tripleFactorial_add_three, ih,
      Nat.factorial_succ, pow_succ']; ring

/-- Shifted identity `(3 * (k - 1))‼! = 3 ^ (k - 1) * (k - 1)!` for `1 ≤ k`. -/
theorem tripleFactorial_three_mul_pred {k : ℕ} (hk : 1 ≤ k) :
    (3 * (k - 1))‼! = 3 ^ (k - 1) * (k - 1)! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simpa using tripleFactorial_three_mul m

/-- At `k = 1` and `6 ≤ n`, there are `2646` disjoint configuration equivalence classes. -/
theorem card_disjointHyperConfig3Quotient_one {n : ℕ} (hn : 6 ≤ n) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid 1 n)) = 2646 := by
  rw [card_disjointHyperConfig3Quotient_succ (le_refl 1) hn (by omega),
    card_disjointHyperConfig3Quotient_zero]

/-- At `k = 1` and `6 ≤ n`, the number of disjoint 3-hypergraph configuration classes is
`2646`, whereas the shifted expression $2646^1 / 2^1 \cdot 0! / 0!\!!\!!$ evaluates to `1323`. -/
theorem disjointHyperConfig3_paper_formula_ne_at_one {n : ℕ} (hn : 6 ≤ n) :
    (Fintype.card (Quotient (disjointHyperConfig3Setoid 1 n)) : ℝ) = 2646 ∧
      (2646 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 1 * ((3 * (1 - 1))! : ℝ) / ((3 * (1 - 1))‼! : ℝ) = 1323 ∧
      (Fintype.card (Quotient (disjointHyperConfig3Setoid 1 n)) : ℝ) ≠
        (2646 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 1 * ((3 * (1 - 1))! : ℝ) / ((3 * (1 - 1))‼! : ℝ) := by
  have h1 : (Fintype.card (Quotient (disjointHyperConfig3Setoid 1 n)) : ℝ) = 2646 :=
    mod_cast card_disjointHyperConfig3Quotient_one hn
  have h2 : (2646 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 1 * ((3 * (1 - 1))! : ℝ) /
      ((3 * (1 - 1))‼! : ℝ) = 1323 := by norm_num
  refine ⟨h1, h2, ?_⟩; rw [h1, h2]; norm_num

/-- For `n < 6`, the `k = 1` disjoint 3-hypergraph configuration count is `0`, so the
one-step recurrence value `2646` does not hold below `n = 6`. -/
theorem disjointHyperConfig3_paper_recurrence_ne_at_one {n : ℕ} (hn6 : n < 6) :
    Fintype.card (Quotient (disjointHyperConfig3Setoid 1 n)) ≠
      2646 * ((3 * 1 - 1) * (3 * 1 - 2) / 2) *
        Fintype.card (Quotient (disjointHyperConfig3Setoid (1 - 1) n)) := by
  rw [card_disjointHyperConfig3Quotient_eq_zero_of_lt_six (le_refl 1) hn6,
    show (1 - 1 : ℕ) = 0 from rfl, card_disjointHyperConfig3Quotient_zero]; norm_num

/-- Repaired natural-number closed form:
$2^k (3k)!\!!\!! \, |\mathcal{D}_{k,n}^3 / {\sim}| = 2646^k (3k)!$ when `3 * k ≤ n` and
`k = 0 ∨ 6 ≤ n`. -/
theorem two_pow_mul_tripleFactorial_mul_card_disjointHyperConfig3Quotient_eq {k n : ℕ}
    (h6 : k = 0 ∨ 6 ≤ n) (hn : 3 * k ≤ n) :
    2 ^ k * (3 * k)‼! * Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) =
      2646 ^ k * (3 * k)! := by
  induction k with
  | zero => rw [card_disjointHyperConfig3Quotient_zero]; simp
  | succ k ih =>
    have hn6 : 6 ≤ n := h6.resolve_left (Nat.succ_ne_zero k)
    rw [card_disjointHyperConfig3Quotient_succ (Nat.succ_pos k) hn6 hn, Nat.add_one_sub_one,
      show 3 * (k + 1) - 1 = 3 * k + 2 by omega, show 3 * (k + 1) - 2 = 3 * k + 1 by omega]
    have heven : 2 * ((3 * k + 2) * (3 * k + 1) / 2) = (3 * k + 2) * (3 * k + 1) :=
      Nat.mul_div_cancel' (by simpa [show 3 * k + 2 - 1 = 3 * k + 1 by omega] using
        (Nat.even_mul_pred_self (3 * k + 2)).two_dvd)
    have hfac : (3 * (k + 1))! = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k)! := by
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]; ring
    have htf : (3 * (k + 1))‼! = (3 * k + 3) * (3 * k)‼! := by
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, tripleFactorial_add_three]
    calc 2 ^ (k + 1) * (3 * (k + 1))‼! *
          (2646 * ((3 * k + 2) * (3 * k + 1) / 2) *
            Fintype.card (Quotient (disjointHyperConfig3Setoid k n)))
          = 2646 * (3 * k + 3) * (2 * ((3 * k + 2) * (3 * k + 1) / 2)) *
              (2 ^ k * (3 * k)‼! * Fintype.card (Quotient (disjointHyperConfig3Setoid k n))) := by
            rw [htf, pow_succ']; ring
      _ = 2646 * (3 * k + 3) * ((3 * k + 2) * (3 * k + 1)) * (2646 ^ k * (3 * k)!) := by
            rw [heven, ih (Or.inr hn6) (by omega)]
      _ = 2646 ^ (k + 1) * (3 * (k + 1))! := by rw [hfac, pow_succ']; ring

/-- Whenever `3 * k ≤ n` and (`k = 0` or `6 ≤ n`), the number of disjoint 3-hypergraph
configuration classes is $|\mathcal{D}_{k,n}^3 / {\sim}| = 2646^k / 2^k \cdot (3k)! / (3k)!\!!\!!$.
-/
theorem card_disjointHyperConfig3Quotient_eq {k n : ℕ} (h6 : k = 0 ∨ 6 ≤ n) (hn : 3 * k ≤ n) :
    (Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) : ℝ) =
      (2646 : ℝ) ^ k / (2 : ℝ) ^ k * ((3 * k)! : ℝ) / ((3 * k)‼! : ℝ) := by
  have hnat : ((2 ^ k * (3 * k)‼! *
      Fintype.card (Quotient (disjointHyperConfig3Setoid k n)) : ℕ) : ℝ) =
      ((2646 ^ k * (3 * k)! : ℕ) : ℝ) :=
    congrArg Nat.cast (two_pow_mul_tripleFactorial_mul_card_disjointHyperConfig3Quotient_eq h6 hn)
  push_cast at hnat
  have htf_ne : ((3 * k)‼! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tripleFactorial_pos _).ne'
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2_ne, htf_ne]; linarith

/-- At `k = 1`, the shifted factor $(2646 / 2)^1 \frac{0!}{0!\!!\!!} \frac{1}{3!}$ evaluates
to $441 / 2 \ne 441$. -/
theorem paper_exceedanceThree_series_term_ne_at_one :
    ((2646 / 2 : ℝ) ^ 1 * ((3 * (1 - 1))! : ℝ) / ((3 * (1 - 1))‼! : ℝ) / ((3 * 1)! : ℝ)) =
        441 / 2 ∧
      ((2646 / 2 : ℝ) ^ 1 * ((3 * (1 - 1))! : ℝ) / ((3 * (1 - 1))‼! : ℝ) / ((3 * 1)! : ℝ)) ≠
        (2646 / 6 : ℝ) ^ 1 / (1 ! : ℝ) := by
  norm_num

private lemma hasDerivAt_tsum_pow_series (c : ℕ → ℝ) (e : ℕ → ℕ)
    (he_pos : ∀ m, 1 ≤ e m) (he_le : ∀ m, e m ≤ 3 * (m + 1))
    (hc : ∀ m, |c m * (e m : ℝ)| ≤ (441 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ))
    {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun y ↦ ∑' m, c m * y ^ e m) (∑' m, c m * (e m : ℝ) * x ^ (e m - 1)) x :=
  hasDerivAt_tsum_of_isPreconnected
    ((NormedSpace.expSeries_div_summable (3528 : ℝ)).comp_injective Nat.succ_injective)
    isOpen_Ioo isPreconnected_Ioo
    (g := fun m y ↦ c m * y ^ e m) (g' := fun m y ↦ c m * (e m : ℝ) * y ^ (e m - 1))
    (fun m y _ ↦ by simpa only [mul_assoc] using (hasDerivAt_pow (e m) y).const_mul (c m))
    (fun m y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hpow : |y| ^ (e m - 1) ≤ (8 : ℝ) ^ (m + 1) :=
        (pow_le_pow_left₀ (abs_nonneg _) (le_of_lt (abs_lt.mpr ⟨hy.1, hy.2⟩)) _).trans
          ((pow_le_pow_right₀ (by norm_num)
            (by have hm_le : e m ≤ 3 * (m + 1) := he_le m; omega : e m - 1 ≤ 3 * (m + 1))).trans_eq
            (by rw [pow_mul]; norm_num))
      calc |c m * (e m : ℝ)| * |y| ^ (e m - 1)
          ≤ (441 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ) * (8 : ℝ) ^ (m + 1) := by gcongr; exact hc m
        _ = (3528 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ) := by
            rw [show (3528 : ℝ) = 441 * 8 by norm_num, mul_pow]; ring)
    (show (0 : ℝ) ∈ Set.Ioo (-2) 2 by norm_num)
    (by
      have h0 : (fun m : ℕ ↦ c m * (0 : ℝ) ^ e m) = fun _ ↦ 0 := funext fun m ↦ by
        rw [zero_pow (by have := he_pos m; omega), mul_zero]
      rw [h0]; exact summable_zero) hx

private lemma slope_lower_bound {f f' : ℝ → ℝ} {a b c₀ k : ℝ}
    (hf : ∀ x ∈ Set.Ioo (-2 : ℝ) 2, HasDerivAt f (f' x) x) (ha : -2 < a) (hb : b < 2)
    (hfa : c₀ ≤ f a) (hk : ∀ x ∈ Set.Ico a b, k ≤ f' x) :
    ∀ x ∈ Set.Icc a b, c₀ + k * (x - a) ≤ f x :=
  image_le_of_deriv_right_le_deriv_boundary (by fun_prop)
    (fun x _ ↦ (by simpa using ((hasDerivAt_id x).sub_const a |>.const_mul k).const_add c₀ :
      HasDerivAt (fun x ↦ c₀ + k * (x - a)) k x).hasDerivWithinAt) (by simpa using hfa)
    (fun x hx ↦
      (hf x ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x ⟨lt_of_lt_of_le ha hx.1, lt_trans hx.2 hb⟩).hasDerivWithinAt) hk

/-- The alternating series with shifted factor $(3(k-1))! / (3(k-1))!\!!\!!$ does not sum to
$1 - e^{-441}$. -/
theorem not_hasSum_paper_exceedanceThree_series :
    ¬ HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ k * ((2646 / 2 : ℝ) ^ (k + 1) * ((3 * k)! : ℝ) / ((3 * k)‼! : ℝ) /
          ((3 * (k + 1))! : ℝ)))
      (1 - Real.exp (-441)) := by
  let a₂ (m : ℕ) : ℝ := (-1 : ℝ) ^ m * (441 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)
  let a₁ (m : ℕ) : ℝ := a₂ m / ((3 * m + 1 : ℕ) : ℝ)
  let a₀ (m : ℕ) : ℝ := a₁ m / ((3 * m + 2 : ℕ) : ℝ)
  let F (y : ℝ) : ℝ := ∑' m, a₀ m * y ^ (3 * m + 2)
  let G (y : ℝ) : ℝ := ∑' m, a₁ m * y ^ (3 * m + 1)
  let H (y : ℝ) : ℝ := ∑' m, a₂ m * y ^ (3 * m)
  have ha₂_abs : ∀ m, |a₂ m| = (441 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ) := fun m ↦ by
    dsimp only [a₂]; simp [abs_div, abs_mul, abs_pow, abs_neg]
  have hF_deriv : ∀ x ∈ Set.Ioo (-2 : ℝ) 2, HasDerivAt F (G x) x := fun x hx ↦ by
    have hd := hasDerivAt_tsum_pow_series a₀ (fun m ↦ 3 * m + 2) (fun _ ↦ by omega)
      (fun _ ↦ by omega) (fun m ↦ by
        rw [show a₀ m * ((3 * m + 2 : ℕ) : ℝ) = a₁ m from div_mul_cancel₀ _ (by positivity)]
        dsimp only [a₁]
        rw [abs_div, ha₂_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((3 * m + 1 : ℕ) : ℝ))]
        exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ 3 * m + 1))) hx
    convert hd using 1; exact tsum_congr fun m ↦ by
      rw [show a₀ m * ((3 * m + 2 : ℕ) : ℝ) = a₁ m from div_mul_cancel₀ _ (by positivity),
        show 3 * m + 2 - 1 = 3 * m + 1 by omega]
  have hG_deriv : ∀ x ∈ Set.Ioo (-2 : ℝ) 2, HasDerivAt G (H x) x := fun x hx ↦ by
    have hd := hasDerivAt_tsum_pow_series a₁ (fun m ↦ 3 * m + 1) (fun _ ↦ by omega)
      (fun _ ↦ by omega) (fun m ↦ by
        rw [show a₁ m * ((3 * m + 1 : ℕ) : ℝ) = a₂ m from div_mul_cancel₀ _ (by positivity),
          ha₂_abs]) hx
    convert hd using 1; exact tsum_congr fun m ↦ by
      rw [show a₁ m * ((3 * m + 1 : ℕ) : ℝ) = a₂ m from div_mul_cancel₀ _ (by positivity),
        show 3 * m + 1 - 1 = 3 * m by omega]
  have hmul : ∀ x : ℝ, x ^ 3 * H x = 1 - Real.exp (-441 * x ^ 3) := fun x ↦ by
    have hexp : HasSum (fun m : ℕ ↦ (-441 * x ^ 3) ^ m / (m ! : ℝ))
        (Real.exp (-441 * x ^ 3)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-441 * x ^ 3)
    have hsum : HasSum (fun m : ℕ ↦ (-441 * x ^ 3) ^ (m + 1) / ((m + 1)! : ℝ))
        (Real.exp (-441 * x ^ 3) - 1) := by
      simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
    have hneg : HasSum (fun m : ℕ ↦ x ^ 3 * (a₂ m * x ^ (3 * m)))
        (1 - Real.exp (-441 * x ^ 3)) := by
      convert hsum.neg using 1
      · ext m; dsimp only [a₂]
        rw [show (-441 * x ^ 3 : ℝ) = (-1 : ℝ) * (441 * x ^ 3) by ring, mul_pow, mul_pow,
          pow_succ (-1 : ℝ) m, pow_succ (x ^ 3) m, ← pow_mul]; ring
      · ring
    dsimp only [H]; rw [← tsum_mul_left, hneg.tsum_eq]
  have hH_nn : ∀ x ≥ (0 : ℝ), 0 ≤ H x := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx_pos
    · have h0 : (fun m : ℕ ↦ a₂ m * (0 : ℝ) ^ (3 * m)) = fun m ↦ if m = 0 then 441 else 0 := by
        ext m; cases m <;> simp [a₂, Nat.mul_add]
      dsimp only [H]; rw [h0, tsum_ite_eq]; norm_num
    · have hexp_lt : Real.exp (-441 * x ^ 3) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [pow_pos hx_pos 3])
      nlinarith [hmul x, pow_pos hx_pos 3]
  have hH_ge : ∀ x ∈ Set.Ico (1 / 6 : ℝ) (1 / 3), (27 / 2 : ℝ) ≤ H x := fun x hx ↦ by
    have h16 : (1 / 6 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx.1 3
    have hexp_le : Real.exp (-441 * x ^ 3) ≤ 1 / 2 := calc
      Real.exp (-441 * x ^ 3) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
      _ ≤ 1 / 2 := by norm_num
    have hx3_le : x ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le 3
    nlinarith [hmul x, pow_pos (by linarith [hx.1] : (0 : ℝ) < x) 3]
  have hG_nn : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), 0 ≤ G x := fun x hx ↦ by
    simpa using slope_lower_bound hG_deriv (by norm_num) (by norm_num) (by simp [G])
      (fun y hy ↦ hH_nn y hy.1) x hx
  have hG_ge : ∀ x ∈ Set.Icc (1 / 3 : ℝ) 1, (9 / 4 : ℝ) ≤ G x := fun x hx ↦ by
    have h13 : (9 / 4 : ℝ) ≤ G (1 / 3) := by
      linarith [slope_lower_bound hG_deriv (by norm_num) (by norm_num)
        (hG_nn (1 / 6) (by norm_num)) hH_ge (1 / 3) (by norm_num)]
    simpa using slope_lower_bound hG_deriv (by norm_num) (by norm_num) h13
      (fun y hy ↦ hH_nn y (by linarith [hy.1])) x hx
  have hF1 : (3 / 2 : ℝ) ≤ F 1 := by
    have h13 : 0 ≤ F (1 / 3) := by
      simpa using slope_lower_bound hF_deriv (by norm_num) (by norm_num) (by simp [F])
        (fun y hy ↦ hG_nn y (Set.Ico_subset_Icc_self hy)) (1 / 3) (by norm_num)
    linarith [slope_lower_bound hF_deriv (by norm_num) (by norm_num) h13
      (fun x hx ↦ hG_ge x (Set.Ico_subset_Icc_self hx)) 1 (by norm_num)]
  have hterm : ∀ m : ℕ, a₀ m * (1 : ℝ) ^ (3 * m + 2) =
      (-1 : ℝ) ^ m * ((2646 / 2 : ℝ) ^ (m + 1) * ((3 * m)! : ℝ) / ((3 * m)‼! : ℝ) /
        ((3 * (m + 1))! : ℝ)) := fun m ↦ by
    have htf : ((3 * m)‼! : ℝ) = (3 : ℝ) ^ m * (m ! : ℝ) := mod_cast tripleFactorial_three_mul m
    have hfac1 : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := mod_cast Nat.factorial_succ m
    have hfac3 : ((3 * (m + 1))! : ℝ) = ((3 * m + 3 : ℕ) : ℝ) * ((3 * m + 2 : ℕ) : ℝ) *
        ((3 * m + 1 : ℕ) : ℝ) * ((3 * m)! : ℝ) :=
      mod_cast (by rw [show 3 * (m + 1) = 3 * m + 3 by omega, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]; ring :
        (3 * (m + 1))! = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m)!)
    have h2646 : (2646 / 2 : ℝ) ^ (m + 1) = (3 : ℝ) ^ (m + 1) * (441 : ℝ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    have h3m3 : ((3 * m + 3 : ℕ) : ℝ) = 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    dsimp only [a₀, a₁, a₂]; rw [one_pow, mul_one, htf, hfac3, hfac1, h2646, h3m3, pow_succ]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * m))]; ring
  intro hsum
  have hF1_eq : F 1 = 1 - Real.exp (-441) := by dsimp only [F]; simp_rw [hterm]; exact hsum.tsum_eq
  linarith [Real.exp_pos (-441)]

/-- The alternating series with unshifted factor $(3k)! / (3k)!\!!\!!$ converges to
$1 - e^{-441}$. -/
theorem hasSum_repaired_exceedanceThree_series :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k *
          ((2646 / 2 : ℝ) ^ (k + 1) * ((3 * (k + 1))! : ℝ) / ((3 * (k + 1))‼! : ℝ) /
            ((3 * (k + 1))! : ℝ)))
      (1 - Real.exp (-441)) := by
  have hexp : HasSum (fun m : ℕ ↦ (-441 : ℝ) ^ m / (m ! : ℝ)) (Real.exp (-441)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-441 : ℝ)
  have hshift : HasSum (fun k : ℕ ↦ (-441 : ℝ) ^ (k + 1) / ((k + 1)! : ℝ))
      (Real.exp (-441) - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
  convert hshift.neg using 1
  · ext k
    have htf : ((3 * (k + 1))‼! : ℝ) = (3 : ℝ) ^ (k + 1) * ((k + 1)! : ℝ) :=
      mod_cast tripleFactorial_three_mul (k + 1)
    have h2646 : (2646 / 2 : ℝ) ^ (k + 1) = (3 : ℝ) ^ (k + 1) * (441 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    have hneg_pow : (-441 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k * (441 : ℝ) ^ (k + 1)) := by
      rw [show (-441 : ℝ) = (-1 : ℝ) * 441 by ring, mul_pow, pow_succ']; ring
    rw [htf, h2646, hneg_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * (k + 1))),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))]
  · ring

end TripleFactorialAndSeries

/-! ### Disproof of non-disjoint 3-hypergraph vanishing conjecture at $k = 2$ -/

section NonDisjointDivergence

/-- Sum of exceedance-3 probabilities over all non-disjoint pairs of 3-element subsets of
`Fin n`. -/
noncomputable def nonDisjointThreePairSum (n : ℕ) : ℝ :=
  ∑ P ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).powersetCard 2 |>.filter
      (fun P ↦ ∃ e₁ ∈ P, ∃ e₂ ∈ P, e₁ ≠ e₂ ∧ ¬ Disjoint e₁ e₂),
    (uniformGroupoidMeasure n).real {op | ∀ e ∈ P, opExceedance op e = 3}

private lemma op_exceedanceThree_pair_count_le {n : ℕ} (hn : 11 ≤ n)
    {S : Finset (Fin n)} (hS : S.card = 2) {c d : Fin n} (hcd : c ≠ d)
    (hcS : c ∉ S) (hdS : d ∉ S) :
    ((n.descFactorial 11 : ℝ) / (n : ℝ) ^ 14) ≤ (uniformGroupoidMeasure n).real
      {op | ∀ e ∈ ({insert c S, insert d S} : Finset (Finset (Fin n))),
        opExceedance op e = 3} := by
  classical
  let e₁ := insert c S; let e₂ := insert d S
  let U := (e₁ ×ˢ e₁) ∪ (e₂ ×ˢ e₂); let R := U \ (S ×ˢ S); let α := Unit ⊕ ↥R
  have he₁ : e₁.card = 3 := by rw [Finset.card_insert_of_notMem hcS, hS]
  have he₂ : e₂.card = 3 := by rw [Finset.card_insert_of_notMem hdS, hS]
  have he_inter : e₁ ∩ e₂ = S := Finset.ext fun x ↦ by
    simp only [e₁, e₂, Finset.mem_inter, Finset.mem_insert]
    exact ⟨by rintro ⟨rfl | h, rfl | h'⟩; exacts [False.elim (hcd rfl), h', h, h],
      fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
  have hU : U.card = 14 := by
    have hadd := Finset.card_union_add_card_inter (e₁ ×ˢ e₁) (e₂ ×ˢ e₂)
    change U.card + ((e₁ ×ˢ e₁) ∩ (e₂ ×ˢ e₂)).card = _ at hadd
    rw [Finset.product_inter_product, he_inter, Finset.card_product, Finset.card_product,
      Finset.card_product, he₁, he₂, hS] at hadd; omega
  have hSS : S ×ˢ S ⊆ U := Finset.Subset.trans
    (Finset.product_subset_product (Finset.subset_insert c S) (Finset.subset_insert c S))
    Finset.subset_union_left
  let buildOp (p : (α ↪ Fin n) × ({q : Fin n × Fin n // q ∉ U} → Fin n)) :
      Fin n → Fin n → Fin n := fun a b ↦
    if h : (a, b) ∈ U then if hS' : (a, b) ∈ S ×ˢ S then p.1 (Sum.inl ())
      else p.1 (Sum.inr ⟨(a, b), Finset.mem_sdiff.mpr ⟨h, hS'⟩⟩)
    else p.2 ⟨(a, b), h⟩
  have hss : ∀ p {a b : Fin n}, (a, b) ∈ S ×ˢ S → buildOp p a b = p.1 (Sum.inl ()) :=
    fun p {a b} habS ↦ by dsimp only [buildOp]; simp only [hSS habS, habS, ↓reduceDIte]
  have hr : ∀ p {q : Fin n × Fin n} (hq : q ∈ R), buildOp p q.1 q.2 = p.1 (Sum.inr ⟨q, hq⟩) :=
    fun p {q} hq ↦ by
      obtain ⟨hqU, hqS⟩ := Finset.mem_sdiff.mp hq
      dsimp only [buildOp]; simp only [hqU, hqS, ↓reduceDIte]
  have hinj : Function.Injective buildOp := fun ⟨f₁, out₁⟩ ⟨f₂, out₂⟩ hEq ↦ by
    have hfun := fun a b ↦ congrFun (congrFun hEq a) b
    refine Prod.ext (DFunLike.ext f₁ f₂ fun x ↦ ?_) (funext fun q ↦ by
      simpa [buildOp, q.2] using hfun q.1.1 q.1.2)
    cases x with
    | inl _ => obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
               simpa only [hss _ (Finset.mem_product.mpr ⟨ha₀, ha₀⟩)] using hfun a₀ a₀
    | inr r => simpa only [hr _ r.2] using hfun r.1.1 r.1.2
  have hmem : ∀ p, ∀ e ∈ ({e₁, e₂} : Finset (Finset (Fin n))),
      opExceedance (buildOp p) e = 3 := fun p e he ↦ by
    have hcard_im : ∀ {X : Finset (Fin n)}, X.card = 3 → S ⊆ X → X ×ˢ X ⊆ U →
        (opImage (buildOp p) X).card = 6 := fun {X} hXc hSX hXU ↦ by
      let f : ↥((X ×ˢ X) \ (S ×ˢ S)) → Fin n := fun q ↦ p.1 (Sum.inr ⟨q.1,
        Finset.mem_sdiff.mpr ⟨hXU (Finset.mem_sdiff.mp q.2).1, (Finset.mem_sdiff.mp q.2).2⟩⟩)
      have him : opImage (buildOp p) X =
          insert (p.1 (Sum.inl ())) (((X ×ˢ X) \ (S ×ˢ S)).attach.image f) := by
        ext z; simp only [mem_opImage_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_sdiff, Prod.exists]
        refine ⟨?_, by
          rintro (rfl | ⟨a, b, ⟨habX, habS⟩, rfl⟩)
          · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            exact ⟨a₀, hSX ha₀, a₀, hSX ha₀, hss p (Finset.mem_product.mpr ⟨ha₀, ha₀⟩)⟩
          · exact ⟨a, (Finset.mem_product.mp habX).1, b, (Finset.mem_product.mp habX).2,
              hr p (Finset.mem_sdiff.mpr ⟨hXU habX, habS⟩)⟩⟩
        rintro ⟨a, ha, b, hb, rfl⟩
        have habX : (a, b) ∈ X ×ˢ X := Finset.mem_product.mpr ⟨ha, hb⟩
        by_cases habS : (a, b) ∈ S ×ˢ S
        · exact Or.inl (hss p habS)
        · exact Or.inr ⟨a, b, ⟨habX, habS⟩, (hr p (Finset.mem_sdiff.mpr ⟨hXU habX, habS⟩)).symm⟩
      rw [him]; dsimp only [f]
      rw [Finset.card_insert_of_notMem (by
        rw [Finset.mem_image]; rintro ⟨_, _, hEq⟩; exact absurd (p.1.injective hEq) Sum.inr_ne_inl),
        Finset.card_image_of_injective ((X ×ˢ X) \ (S ×ˢ S)).attach (fun _ _ hEq ↦
          Subtype.ext (congrArg (fun x : ↥R ↦ x.1) (Sum.inr.inj (p.1.injective hEq)))),
        Finset.card_attach, Finset.card_sdiff_of_subset (Finset.product_subset_product hSX hSX),
        Finset.card_product, hXc, Finset.card_product, hS]
    rw [opExceedance_def]; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [hcard_im he₁ (Finset.subset_insert c S) Finset.subset_union_left, he₁]; decide
    · rw [hcard_im he₂ (Finset.subset_insert d S) Finset.subset_union_right, he₂]; decide
  rw [uniformGroupoidMeasure_real_apply]
  have hcount : n.descFactorial 11 * n ^ (n ^ 2 - 14) ≤
      #(Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
        ∀ e ∈ ({e₁, e₂} : Finset (Finset (Fin n))), opExceedance op e = 3})) := by
    rw [← show Fintype.card ((α ↪ Fin n) × ({q : Fin n × Fin n // q ∉ U} → Fin n)) =
        n.descFactorial 11 * n ^ (n ^ 2 - 14) by
      rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_sum,
        Fintype.card_unit, Fintype.card_coe, Finset.card_sdiff_of_subset hSS, hU,
        Finset.card_product, hS, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_prod, Fintype.card_fin, ← sq, Fintype.card_coe, hU]; norm_num; left; rw [sq],
      ← Fintype.card_subtype]
    exact Fintype.card_le_of_injective (fun p ↦ ⟨buildOp p, hmem p⟩)
      fun _ _ hEq ↦ hinj (congrArg Subtype.val hEq)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpow : (n : ℝ) ^ (n ^ 2) = (n : ℝ) ^ 14 * (n : ℝ) ^ (n ^ 2 - 14) := by
    rw [← pow_add, Nat.add_sub_of_le (by nlinarith : 14 ≤ n ^ 2)]
  calc (n.descFactorial 11 : ℝ) / (n : ℝ) ^ 14
      = ((n.descFactorial 11 * n ^ (n ^ 2 - 14) : ℕ) : ℝ) / ((n ^ (n ^ 2) : ℕ) : ℝ) := by
          push_cast; rw [hpow]; field_simp [hn0, (pow_ne_zero (n ^ 2 - 14) hn0)]
    _ ≤ (#(Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
          ∀ e ∈ ({e₁, e₂} : Finset (Finset (Fin n))), opExceedance op e = 3})) : ℝ) /
          ((n ^ (n ^ 2) : ℕ) : ℝ) := by gcongr

/-- As $n \to \infty$, the $k = 2$ non-disjoint sum `nonDisjointThreePairSum n` diverges to
$+\infty$. -/
theorem tendsto_nonDisjointThreePairSum_atTop :
    Tendsto nonDisjointThreePairSum atTop atTop := by
  classical
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (r := (1 / 2 ^ 17 : ℝ)) (by positivity) tendsto_natCast_atTop_atTop)
  refine eventually_atTop.mpr ⟨22, fun n hn ↦ ?_⟩
  let Dom := ((Finset.univ : Finset (Fin n)).powersetCard 2).sigma fun S ↦
    ((Finset.univ : Finset (Fin n)) \ S).powersetCard 2
  let mkPair (x : Σ S : Finset (Fin n), Finset (Fin n)) : Finset (Finset (Fin n)) :=
    x.2.image (fun c ↦ insert c x.1)
  have hDom : ∀ x ∈ Dom, ∃ c d, c ≠ d ∧ c ∉ x.1 ∧ d ∉ x.1 ∧ x.1.card = 2 ∧
      x.2 = {c, d} ∧ mkPair x = {insert c x.1, insert d x.1} := fun x hx ↦ by
    obtain ⟨hS, hT⟩ := Finset.mem_sigma.mp hx
    obtain ⟨c, d, hcd, hTcd⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
    have hTsub := (Finset.mem_powersetCard.mp hT).1
    exact ⟨c, d, hcd, (Finset.mem_sdiff.mp (hTsub (hTcd ▸ by simp))).2,
      (Finset.mem_sdiff.mp (hTsub (hTcd ▸ by simp))).2, (Finset.mem_powersetCard.mp hS).2,
      hTcd, by simp [mkPair, hTcd]⟩
  have hmk_mem : ∀ x ∈ Dom, mkPair x ∈
      (((Finset.univ : Finset (Fin n)).powersetCard 3).powersetCard 2 |>.filter
        (fun P ↦ ∃ e₁ ∈ P, ∃ e₂ ∈ P, e₁ ≠ e₂ ∧ ¬ Disjoint e₁ e₂)) := fun x hx ↦ by
    obtain ⟨c, d, hcd, hcS, hdS, hS2, _, hmk⟩ := hDom x hx
    have hne : insert c x.1 ≠ insert d x.1 := fun hEq ↦ hcd <|
      (Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self c x.1)).resolve_right hcS
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < x.1.card)
    rw [hmk]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hcS,
        hS2]⟩, Finset.singleton_subset_iff.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hdS, hS2]⟩)⟩, Finset.card_pair hne⟩,
      insert c x.1, Finset.mem_insert_self _ _, insert d x.1,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne,
      Finset.not_disjoint_iff.mpr ⟨a, Finset.mem_insert_of_mem haS, Finset.mem_insert_of_mem haS⟩⟩
  have hmk_inj : Set.InjOn mkPair Dom := fun x₁ hx₁ x₂ hx₂ hEq ↦ by
    obtain ⟨c₁, d₁, hc₁d₁, hc₁S, hd₁S, _, hT₁cd, h1⟩ := hDom x₁ hx₁
    obtain ⟨c₂, d₂, hc₂d₂, hc₂S, hd₂S, _, hT₂cd, h2⟩ := hDom x₂ hx₂
    have hpairEq : ({insert c₁ x₁.1, insert d₁ x₁.1} : Finset (Finset (Fin n))) =
        {insert c₂ x₂.1, insert d₂ x₂.1} := h1.symm.trans (hEq.trans h2)
    have hcap : ∀ {S : Finset (Fin n)} {c d : Fin n}, c ≠ d →
        (Finset.univ.filter fun z ↦ ∀ e ∈ ({insert c S, insert d S} : Finset (Finset (Fin n))),
          z ∈ e) = S := fun {S c d} hcd ↦ Finset.ext fun z ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨by rintro ⟨rfl | h, rfl | h'⟩; exacts [False.elim (hcd rfl), h', h, h],
        fun hz ↦ ⟨Or.inr hz, Or.inr hz⟩⟩
    have hS_eq : x₁.1 = x₂.1 := by
      rw [← hcap hc₁d₁ (S := x₁.1), ← hcap hc₂d₂ (S := x₂.1), hpairEq]
    have hcup : ∀ {S : Finset (Fin n)} {c d : Fin n}, c ∉ S → d ∉ S →
        ({insert c S, insert d S} : Finset (Finset (Fin n))).biUnion id \ S = {c, d} := by
      intro S c d hcS hdS; ext z
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        id_eq, exists_eq_or_imp, exists_eq_left]
      exact ⟨by rintro ⟨(rfl | hz) | (rfl | hz), hzS⟩; exacts [Or.inl rfl, absurd hz hzS,
          Or.inr rfl, absurd hz hzS],
        fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl (Or.inl h1), h1 ▸ hcS⟩)
          (fun h2 ↦ ⟨Or.inr (Or.inl h2), h2 ▸ hdS⟩)⟩
    exact Sigma.ext hS_eq (heq_of_eq <| by
      rw [hT₁cd, hT₂cd, ← hcup hc₁S hd₁S, ← hcup hc₂S hd₂S, hpairEq, hS_eq])
  have hsum_ge : ((n.choose 2 * (n - 2).choose 2 : ℕ) : ℝ) *
      ((n.descFactorial 11 : ℝ) / (n : ℝ) ^ 14) ≤ nonDisjointThreePairSum n := calc
    ((n.choose 2 * (n - 2).choose 2 : ℕ) : ℝ) * ((n.descFactorial 11 : ℝ) / (n : ℝ) ^ 14)
        = ∑ _P ∈ Dom.image mkPair, ((n.descFactorial 11 : ℝ) / (n : ℝ) ^ 14) := by
          have hDomCard : Dom.card = n.choose 2 * (n - 2).choose 2 := by
            rw [Finset.card_sigma,
              Finset.sum_congr rfl (g := fun _ ↦ (n - 2).choose 2) fun S hS ↦ by
                rw [Finset.mem_powersetCard] at hS
                rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS.1, Finset.card_univ,
                  Fintype.card_fin, hS.2],
              Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin]
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injOn hmk_inj, hDomCard]
    _ ≤ ∑ P ∈ Dom.image mkPair,
          (uniformGroupoidMeasure n).real {op | ∀ e ∈ P, opExceedance op e = 3} :=
        Finset.sum_le_sum fun P hP ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
          obtain ⟨c, d, hcd, hcS, hdS, hS2, _, hmk⟩ := hDom x hx
          rw [hmk]; exact op_exceedanceThree_pair_count_le (by omega) hS2 hcd hcS hdS
    _ ≤ nonDisjointThreePairSum n := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmk_mem) fun _ _ _ ↦ measureReal_nonneg
  have hhalf : (n : ℝ) / 2 ≤ ((n - 10 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 10 ≤ n)]; linarith [show (22 : ℝ) ≤ n from mod_cast hn]
  have hdesc_ge : ∀ m ≤ 11, (n - 10) ^ m ≤ n.descFactorial m := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih => intro hm; rw [pow_succ', Nat.descFactorial_succ]
                   exact Nat.mul_le_mul (by omega) (ih (by omega))
  have hdescR : ((n : ℝ) / 2) ^ 11 ≤ (n.descFactorial 11 : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hhalf 11).trans (mod_cast hdesc_ge 11 le_rfl)
  have hch_ge : ∀ m, n - 2 ≤ m → (n : ℝ) ^ 2 / 8 ≤ (m.choose 2 : ℝ) := fun m hm ↦ by
    have hnat : (n - 10) ^ 2 ≤ 2 * m.choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hpow2 : ((n : ℝ) / 2) ^ 2 ≤ 2 * (m.choose 2 : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hhalf 2).trans (mod_cast hnat)
    have hsq4 : ((n : ℝ) / 2) ^ 2 = (n : ℝ) ^ 2 / 4 := by ring
    linarith
  have hch1 := hch_ge n (by omega); have hch2 := hch_ge (n - 2) le_rfl
  have hn_pos : (0 : ℝ) < n := by positivity
  refine le_trans ?_ hsum_ge
  calc (1 / 2 ^ 17 : ℝ) * (n : ℝ)
      = ((n : ℝ) ^ 2 / 8 * ((n : ℝ) ^ 2 / 8)) * (((n : ℝ) / 2) ^ 11 / (n : ℝ) ^ 14) := by
          field_simp [hn_pos.ne']; ring
    _ ≤ ((n.choose 2 : ℝ) * ((n - 2).choose 2 : ℝ)) *
          ((n.descFactorial 11 : ℝ) / (n : ℝ) ^ 14) := by gcongr
    _ = ((n.choose 2 * (n - 2).choose 2 : ℕ) : ℝ) *
          ((n.descFactorial 11 : ℝ) / (n : ℝ) ^ 14) := by push_cast; rfl

end NonDisjointDivergence

end Papers.arxiv_2407_16766
