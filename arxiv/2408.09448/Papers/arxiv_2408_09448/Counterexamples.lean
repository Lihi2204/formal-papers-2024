module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darsana N, S. S. Rout, "Zeros and $S$-units
   in sums of terms of recurrence sequences in function fields", arXiv:2408.09448,
   https://arxiv.org/abs/2408.09448. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2408_09448.Theorem2
public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Joint Non-Vacuity Witnesses and Compiled-Source Counterexamples (`arXiv:2408.09448v1`)

This module instantiates the hypotheses of Theorems 2.1 and 2.2 (`\label{thm1}`, `\label{thm2}`)
and Lemma 5.1 (`\label{lemfuchs}`) on non-degenerate linear recurrence sequences over the rational
function field `ℂ(x)` (`k = ℂ`), confirming joint satisfiability on genuine non-degenerate
recurrences, and formalizes explicit counterexamples for all compiled-source discrepancies
documented in `README.md#formalization-notes`, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.09448».ratFuncLinearUnit`: the linear unit `x - r` in `ℂ(x)ˣ`.
* `Papers.«arxiv-2408.09448».nonvacuous_witness_ratFunc`: joint satisfiability of the hypotheses of
  `theorem1_sUnit_sum_bound`, `fuchs_petho_two_recurrence_eq`, and
  `theorem2_three_recurrence_sum_dichotomy` on non-degenerate recurrences over `ℂ(x)`.
* `Papers.«arxiv-2408.09448».erratum1_omitted_constant_index_family`: counterexample to the
  necessity direction of Theorem 2.2 (`main.tex` lines 157–179).
* `Papers.«arxiv-2408.09448».erratum2_uncoupled_progression_no_solutions`: counterexample to the
  sufficiency direction of Theorem 2.2 (`main.tex` lines 172–178) and Proposition 5.3.
* `Papers.«arxiv-2408.09448».erratum3_prop53_index_range_counterexample`: counterexample to the
  summation range `d₁ + 1 ≤ u ≤ (d₂ + d₃ - d₁)/2` in Proposition 5.3 (`main.tex` lines 416–437).
* `Papers.«arxiv-2408.09448».erratum4_lemma51_negative_step_counterexample`: counterexample to
  `rs ≠ 0` implying infinitely many solutions in `ℕ²` in Lemma 5.1 (`main.tex` lines 318–322).
* `Papers.«arxiv-2408.09448».erratum5_remark23_sign_typo`: verification that the printed `+2` in
  Remark 2.3 (`main.tex` line 182) yields `U_n + V_n + W_n = 4(x - 2)^n ≠ 0` for all `n`.
* `Papers.«arxiv-2408.09448».erratum6_remark55_step_derivation`: counterexample to the equal-step
  derivation in Remark 5.5 (`main.tex` lines 501–509) on order-`2` non-degenerate recurrences.
* `Papers.«arxiv-2408.09448».erratum7_lemma31_zero_value_counterexample`: verification that under
  `ℋ(0) = ∞` (`main.tex` line 198), Lemma 3.1(b) and 3.1(f) require `f + g ≠ 0` and `P(f) ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2408.09448v1`):
  * Theorem 2.1 (`\label{thm1}`), Lemma 5.1 (`\label{lemfuchs}`), Theorem 2.2 (`\label{thm2}`):
    `nonvacuous_witness_ratFunc`.
  * Theorem 2.2 (`\label{thm2}`): `erratum1_omitted_constant_index_family`,
    `erratum2_uncoupled_progression_no_solutions`.
  * Proposition 5.3 (`\label{thm2prop2}`): `erratum3_prop53_index_range_counterexample`.
  * Lemma 5.1 (`\label{lemfuchs}`): `erratum4_lemma51_negative_step_counterexample`.
  * Remark 2.3 (`\label{rem3}`): `erratum5_remark23_sign_typo`.
  * Remark 5.5 (`\label{rem2}`): `erratum6_remark55_step_derivation`.
  * Lemma 3.1 (`\label{lem1}`): `erratum7_lemma31_zero_value_counterexample`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09448

/-! ### 1. Linear factor units in `ℂ(x)` and multiplicative independence -/

section RatFuncHelpers

/-- The linear polynomial `X - C r` in `ℂ[X]`, embedded as a unit of `RatFunc ℂ`. -/
def ratFuncLinearUnit (r : ℂ) : (RatFunc ℂ)ˣ :=
  Units.mk0 (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C r))
    (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero r))

/-- Defining equation for `ratFuncLinearUnit`. -/
theorem ratFuncLinearUnit_def (r : ℂ) :
    ratFuncLinearUnit r =
      Units.mk0 (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C r))
        (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero r)) := rfl

/-- Value of `ratFuncLinearUnit r` in `RatFunc ℂ`. -/
@[simp]
theorem ratFuncLinearUnit_val (r : ℂ) :
    (ratFuncLinearUnit r : RatFunc ℂ) = RatFunc.X - RatFunc.C r := by
  simp [ratFuncLinearUnit, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

private theorem not_associated_X_sub_C {r₁ r₂ : ℂ} (h12 : r₁ ≠ r₂) :
    ¬ Associated (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₂) := by
  intro hassoc
  have heq := Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_X_sub_C r₁) (Polynomial.monic_X_sub_C r₂) hassoc
  have hev := congrArg (Polynomial.eval 0) heq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_inj] at hev
  exact h12 hev

/-- Distinct linear units `(x - r₁)` and `(x - r₂)` in `ℂ(x)` are multiplicatively independent
modulo `ℂˣ`. -/
theorem ratFuncLinearUnit_zpow_mul_notMem_range {r₁ r₂ : ℂ} (h12 : r₁ ≠ r₂)
    {e₁ e₂ : ℤ} (hne : e₁ ≠ 0 ∨ e₂ ≠ 0) :
    ((ratFuncLinearUnit r₁ : RatFunc ℂ) ^ e₁ * (ratFuncLinearUnit r₂ : RatFunc ℂ) ^ e₂) ∉
      Set.range (algebraMap ℂ (RatFunc ℂ)) := by
  intro ⟨c, hc⟩
  let P₁ : Place ℂ (RatFunc ℂ) := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C r₁)
  let P₂ : Place ℂ (RatFunc ℂ) := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C r₂)
  have hne₁ : (ratFuncLinearUnit r₁ : RatFunc ℂ) ≠ 0 := (ratFuncLinearUnit r₁).ne_zero
  have hne₂ : (ratFuncLinearUnit r₂ : RatFunc ℂ) ≠ 0 := (ratFuncLinearUnit r₂).ne_zero
  have hord₁ : P₁.ord ((ratFuncLinearUnit r₁ : RatFunc ℂ) ^ e₁ *
      (ratFuncLinearUnit r₂ : RatFunc ℂ) ^ e₂) = e₁ := by
    rw [P₁.ord_mul (zpow_ne_zero e₁ hne₁) (zpow_ne_zero e₂ hne₂),
      P₁.ord_zpow (ratFuncLinearUnit r₁ : RatFunc ℂ) e₁,
      P₁.ord_zpow (ratFuncLinearUnit r₂ : RatFunc ℂ) e₂,
      ratFuncLinearUnit_val r₁, ratFuncLinearUnit_val r₂,
      Place.ord_adicOfIrreducible_X_sub_C_self r₁,
      Place.ord_adicOfIrreducible_X_sub_C_of_not_associated
        (Polynomial.irreducible_X_sub_C r₁) (not_associated_X_sub_C h12)]
    ring
  have hord₂ : P₂.ord ((ratFuncLinearUnit r₁ : RatFunc ℂ) ^ e₁ *
      (ratFuncLinearUnit r₂ : RatFunc ℂ) ^ e₂) = e₂ := by
    rw [P₂.ord_mul (zpow_ne_zero e₁ hne₁) (zpow_ne_zero e₂ hne₂),
      P₂.ord_zpow (ratFuncLinearUnit r₁ : RatFunc ℂ) e₁,
      P₂.ord_zpow (ratFuncLinearUnit r₂ : RatFunc ℂ) e₂,
      ratFuncLinearUnit_val r₁, ratFuncLinearUnit_val r₂,
      Place.ord_adicOfIrreducible_X_sub_C_of_not_associated
        (Polynomial.irreducible_X_sub_C r₂) (not_associated_X_sub_C h12.symm),
      Place.ord_adicOfIrreducible_X_sub_C_self r₂]
    ring
  have hc₁ : P₁.ord ((ratFuncLinearUnit r₁ : RatFunc ℂ) ^ e₁ *
      (ratFuncLinearUnit r₂ : RatFunc ℂ) ^ e₂) = 0 := by
    rw [← hc]
    exact P₁.ord_algebraMap c
  have hc₂ : P₂.ord ((ratFuncLinearUnit r₁ : RatFunc ℂ) ^ e₁ *
      (ratFuncLinearUnit r₂ : RatFunc ℂ) ^ e₂) = 0 := by
    rw [← hc]
    exact P₂.ord_algebraMap c
  omega

/-- Every linear unit `x - r` lies outside the constant field `ℂ`. -/
theorem ratFuncLinearUnit_notMem_range (r : ℂ) :
    (ratFuncLinearUnit r : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) := by
  have h := ratFuncLinearUnit_zpow_mul_notMem_range (r₁ := r) (r₂ := r + 1)
    (by simp) (e₁ := 1) (e₂ := 0) (Or.inl one_ne_zero)
  simpa using h

/-- The ratio `(x - r₁) / (x - r₂)` of distinct linear units lies outside `ℂ`. -/
theorem ratFuncLinearUnit_div_notMem_range {r₁ r₂ : ℂ} (h12 : r₁ ≠ r₂) :
    ((ratFuncLinearUnit r₁ : RatFunc ℂ) / (ratFuncLinearUnit r₂ : RatFunc ℂ)) ∉
      Set.range (algebraMap ℂ (RatFunc ℂ)) := by
  have h := ratFuncLinearUnit_zpow_mul_notMem_range h12 (e₁ := 1) (e₂ := -1) (Or.inl one_ne_zero)
  simpa [div_eq_mul_inv] using h

/-- Distinct linear units in `ℂ(x)` satisfy `TauCeti.IsMulIndepModConstants`. -/
theorem ratFuncLinearUnit_mulIndep {r₁ r₂ : ℂ} (h12 : r₁ ≠ r₂) :
    IsMulIndepModConstants ℂ (RatFunc ℂ) (ratFuncLinearUnit r₁) (ratFuncLinearUnit r₂) := by
  intro m n hmn
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val] at hmn
  by_contra hne
  push Not at hne
  have hor : m ≠ 0 ∨ n ≠ 0 := by
    by_cases hm : m = 0
    · exact Or.inr (hne hm)
    · exact Or.inl hm
  exact ratFuncLinearUnit_zpow_mul_notMem_range h12 hor hmn

private theorem pair_linearUnit_zpow_valid {r₁ r₂ : ℂ} (h12 : r₁ ≠ r₂) {e : ℤ} (he : e ≠ 0) :
    (∀ i : Fin 2,
      ((![(ratFuncLinearUnit r₁) ^ e, (ratFuncLinearUnit r₂) ^ e] i : (RatFunc ℂ)ˣ) :
        RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) ![(ratFuncLinearUnit r₁) ^ e, (ratFuncLinearUnit r₂) ^ e] := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · simpa using ratFuncLinearUnit_zpow_mul_notMem_range h12
        (e₁ := e) (e₂ := 0) (Or.inl he)
    · simpa using ratFuncLinearUnit_zpow_mul_notMem_range h12.symm
        (e₁ := e) (e₂ := 0) (Or.inl he)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [div_eq_mul_inv] using ratFuncLinearUnit_zpow_mul_notMem_range h12
        (e₁ := e) (e₂ := -e) (Or.inl he)
    · simpa [div_eq_mul_inv] using ratFuncLinearUnit_zpow_mul_notMem_range h12.symm
        (e₁ := e) (e₂ := -e) (Or.inl he)
    · exact absurd rfl hij

private theorem pair_linearUnit_valid {r₁ r₂ : ℂ} (h12 : r₁ ≠ r₂) :
    (∀ i : Fin 2,
      ((![ratFuncLinearUnit r₁, ratFuncLinearUnit r₂] i : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∉
        Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) ![ratFuncLinearUnit r₁, ratFuncLinearUnit r₂] := by
  simpa using pair_linearUnit_zpow_valid h12 (e := 1) one_ne_zero

end RatFuncHelpers

/-! ### 2. Joint non-vacuity on non-degenerate recurrences over `ℂ(x)` -/

section NonVacuity

/-- Joint satisfiability witness for `theorem1_sUnit_sum_bound` and
`theorem2_three_recurrence_sum_dichotomy` on concrete order-`2` non-degenerate simple linear
recurrences over `ℂ(x)`. -/
theorem nonvacuous_witness_ratFunc :
    let α : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
    let β : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 3, ratFuncLinearUnit 4]
    let γ : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 5, ratFuncLinearUnit 6]
    (∀ i, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) α ∧
    PairwiseMulIndepModConst ℂ (RatFunc ℂ) α ∧
    (∀ j, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) β ∧
    (∀ l, (γ l : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) γ ∧
    (∀ S : Finset (Place ℂ (RatFunc ℂ)), ∀ a : Fin 2 → (RatFunc ℂ)ˣ, ∀ r : ℕ,
      ∃ C : ℕ, ∀ n : Fin r → ℕ, StrictAnti n →
        (∃ u ∈ Place.sUnits S,
          ∑ k : Fin r, LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ))
            (fun i ↦ (α i : RatFunc ℂ)) (n k) = (u : RatFunc ℂ)) →
        ∀ j : Fin r, n j ≤ C) ∧
    (∀ a b c : Fin 2 → (RatFunc ℂ)ˣ,
      (∃ C : ℕ, ∀ n m ℓ : ℕ,
        LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) n +
          LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (β j : RatFunc ℂ)) m +
          LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ))
            (fun l ↦ (γ l : RatFunc ℂ)) ℓ = 0 →
        (∀ (i j l : Fin 2),
          (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ n + (b j : RatFunc ℂ) * (β j : RatFunc ℂ) ^ m +
            (c l : RatFunc ℂ) * (γ l : RatFunc ℂ) ^ ℓ ≠ 0) →
        max n (max m ℓ) ≤ C) ∨
      ThreeRecurrenceInfiniteFamily a α b β c γ) := by
  intro α β γ
  obtain ⟨hα_nc, hα_nd⟩ := pair_linearUnit_valid (r₁ := 1) (r₂ := 2) (by norm_num)
  obtain ⟨hβ_nc, hβ_nd⟩ := pair_linearUnit_valid (r₁ := 3) (r₂ := 4) (by norm_num)
  obtain ⟨hγ_nc, hγ_nd⟩ := pair_linearUnit_valid (r₁ := 5) (r₂ := 6) (by norm_num)
  have hα_ind : PairwiseMulIndepModConst ℂ (RatFunc ℂ) α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact ratFuncLinearUnit_mulIndep (by norm_num)
  refine ⟨hα_nc, hα_nd, hα_ind, hβ_nc, hβ_nd, hγ_nc, hγ_nd,
    fun S a r ↦ theorem1_sUnit_sum_bound (IsFunctionField.ratFunc ℂ) S (le_refl 2) a α
      hα_nc hα_nd hα_ind r,
    fun a b c ↦ theorem2_three_recurrence_sum_dichotomy (IsFunctionField.ratFunc ℂ)
      (le_refl 2) (le_refl 2) (le_refl 2) a α b β c γ
      hα_nc hβ_nc hγ_nc hα_nd hβ_nd hγ_nd⟩

end NonVacuity

/-! ### 3. Formal counterexamples for compiled-source discrepancies -/

section CompiledSourceCounterexamples

private theorem X_sub_C_pow_coeff_of_le {R : Type*} [CommRing R] [IsDomain R]
    (r : R) {n D : ℕ} (hn : n ≤ D) :
    ((Polynomial.X - Polynomial.C r) ^ n).coeff D = if n = D then 1 else 0 := by
  split_ifs with heq
  · subst heq
    have hdeg : ((Polynomial.X - Polynomial.C r) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hlead : ((Polynomial.X - Polynomial.C r) ^ n).leadingCoeff = 1 :=
      ((Polynomial.monic_X_sub_C r).pow n).leadingCoeff
    nth_rw 2 [← hdeg]
    rw [Polynomial.coeff_natDegree, hlead]
  · have hlt : ((Polynomial.X - Polynomial.C r) ^ n).natDegree < D := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

private theorem X_sub_C_pow_coeff_pred {R : Type*} [CommRing R] [IsDomain R] (r : R) :
    ∀ t : ℕ, 1 ≤ t → ((Polynomial.X - Polynomial.C r) ^ t).coeff (t - 1) = -(t : R) * r := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hk
    · simp
    · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hsucc : k + 1 - 1 = k := by omega
      have hmul : ((Polynomial.X - Polynomial.C r) ^ k *
          (Polynomial.X - Polynomial.C r)).coeff (k - 1 + 1) =
          ((Polynomial.X - Polynomial.C r) ^ k).coeff (k - 1) -
            r * ((Polynomial.X - Polynomial.C r) ^ k).coeff (k - 1 + 1) := by
        rw [Polynomial.coeff_mul_X_sub_C]
        ring
      rw [hk1] at hmul
      have hlead : ((Polynomial.X - Polynomial.C r) ^ k).coeff k = 1 := by
        simpa using X_sub_C_pow_coeff_of_le r (le_refl k)
      rw [hsucc, pow_succ, hmul, ih hk, hlead]
      push_cast
      ring

private theorem zpow_ineq_two_four : ∀ m : ℕ, 2 ≤ m →
    (1 : ℤ) + 2 ^ m + 3 ^ m < 2 * 4 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hk
    · norm_num
    · have h1 := ih hk
      have h2 : (1 : ℤ) + 2 ^ (k + 1) + 3 ^ (k + 1) ≤ 4 * (1 + 2 ^ k + 3 ^ k) := by
        have h2p : (0 : ℤ) ≤ 2 ^ k := by positivity
        have h3p : (0 : ℤ) ≤ 3 ^ k := by positivity
        ring_nf
        linarith
      calc (1 : ℤ) + 2 ^ (k + 1) + 3 ^ (k + 1)
          ≤ 4 * (1 + 2 ^ k + 3 ^ k) := h2
        _ < 4 * (2 * 4 ^ k) := by linarith
        _ = 2 * 4 ^ (k + 1) := by ring

private theorem zpow_ineq_two_three : ∀ m : ℕ, 2 ≤ m → (1 : ℤ) + 2 ^ m < 3 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hk
    · norm_num
    · have h1 := ih hk
      have h2 : (1 : ℤ) + 2 ^ (k + 1) ≤ 3 * (1 + 2 ^ k) := by
        have h2p : (0 : ℤ) ≤ 2 ^ k := by positivity
        ring_nf
        linarith
      calc (1 : ℤ) + 2 ^ (k + 1)
          ≤ 3 * (1 + 2 ^ k) := h2
        _ < 3 * 3 ^ k := by linarith
        _ = 3 ^ (k + 1) := by ring

private theorem zpow_ineq_one_two : ∀ m : ℕ, 2 ≤ m → (1 : ℤ) < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hk
    · norm_num
    · have h1 := ih hk
      calc (1 : ℤ) < 2 * 2 ^ k := by linarith
        _ = 2 ^ (k + 1) := by ring

private theorem erratum1_subsum_ne_zero (s : ℤ) (hs : s = 1 ∨ s = -1)
    (I : Finset (Fin 2)) (hI : I.Nonempty) (K : Finset (Fin 3)) (hK : K.Nonempty)
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    let cInt : Fin 3 → ℤ := ![1, 1, -2]
    let Q : ℤ[X] :=
      Polynomial.C s * (∑ i ∈ I, (Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N) +
        (∑ l ∈ K, Polynomial.C (cInt l) * (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M)
    Q ≠ 0 := by
  intro cInt Q hQ0
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hcs : ∀ {ι : Type} (t : Finset ι) (f : ι → ℤ[X]) (k : ℕ),
      (∑ x ∈ t, f x).coeff k = ∑ x ∈ t, (f x).coeff k :=
    fun t f k ↦ map_sum (Polynomial.lcoeff ℤ k) f t
  have hes : ∀ {ι : Type} (t : Finset ι) (f : ι → ℤ[X]),
      (∑ x ∈ t, f x).eval 1 = ∑ x ∈ t, (f x).eval 1 :=
    fun t f ↦ map_sum (Polynomial.evalRingHom (1 : ℤ)) f t
  by_cases hNM : M < N
  · have hcoeff : Q.coeff N = s * (I.card : ℤ) := by
      have hcoeff0 : Q.coeff N =
          s * (∑ i ∈ I, ((Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N).coeff N) +
            (∑ l ∈ K, (Polynomial.C (cInt l) *
              (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M).coeff N) := by
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        rw [hcs, hcs]
        simp only [Polynomial.coeff_C_mul]
      have h1 : ∑ i ∈ I, ((Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N).coeff N =
          (I.card : ℤ) := by
        calc ∑ i ∈ I, ((Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N).coeff N
            = ∑ _i ∈ I, (1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ by
                simpa using X_sub_C_pow_coeff_of_le ((i : ℤ) + 1) (le_refl N)
          _ = (I.card : ℤ) := by simp
      have h2 : ∑ l ∈ K,
          (Polynomial.C (cInt l) * (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M).coeff N = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [Polynomial.coeff_C_mul,
            X_sub_C_pow_coeff_of_le ((l : ℤ) + 3) hNM.le, ite_eq_right (by omega), mul_zero]
      rw [hcoeff0, h1, h2, add_zero]
    rw [hQ0, Polynomial.coeff_zero] at hcoeff
    have hpos : 0 < I.card := Finset.Nonempty.card_pos hI
    rcases mul_eq_zero.mp hcoeff.symm with h | h
    · exact hs_ne h
    · omega
  · by_cases hMN : N + 2 ≤ M
    · by_cases hKuniv : K = Finset.univ
      · have hcoeff : Q.coeff (M - 1) = 3 * (M : ℤ) := by
          have hcoeff0 : Q.coeff (M - 1) =
              s * (∑ i ∈ I, ((Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N).coeff (M - 1)) +
                (∑ l : Fin 3, (Polynomial.C (cInt l) *
                  (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M).coeff (M - 1)) := by
            simp only [Q, hKuniv, Polynomial.coeff_add, Polynomial.coeff_C_mul]
            rw [hcs, hcs]
            simp only [Polynomial.coeff_C_mul]
          have h1 : ∑ i ∈ I,
              ((Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N).coeff (M - 1) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [X_sub_C_pow_coeff_of_le ((i : ℤ) + 1) (by omega), ite_eq_right (by omega)]
          have h2 : ∑ l : Fin 3,
              (Polynomial.C (cInt l) *
                (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M).coeff (M - 1) =
              3 * (M : ℤ) := by
            simp_rw [Polynomial.coeff_C_mul]
            rw [Fin.sum_univ_three,
              X_sub_C_pow_coeff_pred _ M (by omega),
              X_sub_C_pow_coeff_pred _ M (by omega),
              X_sub_C_pow_coeff_pred _ M (by omega)]
            simp [cInt]
            ring
          rw [hcoeff0, h1, mul_zero, h2, zero_add]
        rw [hQ0, Polynomial.coeff_zero] at hcoeff
        omega
      · have hcoeff : Q.coeff M = ∑ l ∈ K, cInt l := by
          have hcoeff0 : Q.coeff M =
              s * (∑ i ∈ I, ((Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N).coeff M) +
                (∑ l ∈ K, (Polynomial.C (cInt l) *
                  (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M).coeff M) := by
            simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul]
            rw [hcs, hcs]
            simp only [Polynomial.coeff_C_mul]
          have h1 : ∑ i ∈ I, ((Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ N).coeff M = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [X_sub_C_pow_coeff_of_le ((i : ℤ) + 1) (by omega), ite_eq_right (by omega)]
          have h2 : ∑ l ∈ K, (Polynomial.C (cInt l) *
              (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M).coeff M = ∑ l ∈ K, cInt l :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [Polynomial.coeff_C_mul]
              have hc : ((Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ M).coeff M = 1 := by
                simpa using X_sub_C_pow_coeff_of_le ((l : ℤ) + 3) (le_refl M)
              rw [hc, mul_one]
          rw [hcoeff0, h1, mul_zero, h2, zero_add]
        have hne_sum : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ →
            ∑ l ∈ S, ![1, 1, -2] l ≠ 0 := by decide
        rw [hQ0, Polynomial.coeff_zero] at hcoeff
        exact hne_sum K hK hKuniv hcoeff.symm
    · have heval' : s * (∑ i ∈ I, ((1 : ℤ) - ((i : ℤ) + 1)) ^ N) +
          (∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) = 0 := by
        have hev : Q.eval 1 = 0 := by rw [hQ0, Polynomial.eval_zero]
        dsimp only [Q] at hev
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hes, hes] at hev
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hev
        exact hev
      have hI_bound : |s * (∑ i ∈ I, ((1 : ℤ) - ((i : ℤ) + 1)) ^ N)| ≤ 1 := by
        rw [abs_mul, hs_abs, one_mul]
        have hle_sum : |∑ i ∈ I, ((1 : ℤ) - ((i : ℤ) + 1)) ^ N| ≤
            ∑ i ∈ I, |((1 : ℤ) - ((i : ℤ) + 1)) ^ N| := Finset.abs_sum_le_sum_abs _ _
        have hle_univ : ∑ i ∈ I, |((1 : ℤ) - ((i : ℤ) + 1)) ^ N| ≤
            ∑ i : Fin 2, |((1 : ℤ) - ((i : ℤ) + 1)) ^ N| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ abs_nonneg _
        have huniv : ∑ i : Fin 2, |((1 : ℤ) - ((i : ℤ) + 1)) ^ N| = 1 := by
          rw [Fin.sum_univ_two]
          simp [zero_pow (by omega : N ≠ 0)]
        omega
      have hK_bound : |∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| ≤ 1 := by
        rw [eq_neg_of_add_eq_zero_right heval', abs_neg]
        exact hI_bound
      by_cases h2K : (2 : Fin 3) ∈ K
      · have hrest : |∑ l ∈ K.erase 2, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| ≤
            (2 : ℤ) ^ M + (3 : ℤ) ^ M := by
          have h1 := Finset.abs_sum_le_sum_abs
            (fun l : Fin 3 ↦ cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) (K.erase 2)
          have h2 : ∑ l ∈ K.erase 2, |cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| ≤
              ∑ l ∈ ({0, 1} : Finset (Fin 3)), |cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦ abs_nonneg _
            have hlne : l ≠ 2 := Finset.ne_of_mem_erase hl
            fin_cases l <;> simp_all
          have h3 : ∑ l ∈ ({0, 1} : Finset (Fin 3)),
              |cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| = (2 : ℤ) ^ M + (3 : ℤ) ^ M := by
            rw [Finset.sum_pair (by decide)]
            simp [cInt, abs_pow]
          omega
        have hsplit : ∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M =
            (-2 : ℤ) * (-4 : ℤ) ^ M + ∑ l ∈ K.erase 2, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M := by
          rw [← Finset.add_sum_erase K (fun l : Fin 3 ↦ cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) h2K]
          simp [cInt]
        have habs4 : 2 * (4 : ℤ) ^ M ≤
            |∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| +
              |∑ l ∈ K.erase 2, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| := by
          have htri := abs_sub
            (∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M)
            (∑ l ∈ K.erase 2, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M)
          have hsub : (∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) -
              (∑ l ∈ K.erase 2, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) =
              (-2 : ℤ) * (-4 : ℤ) ^ M := by rw [hsplit, add_sub_cancel_right]
          have hval : |(-2 : ℤ) * (-4 : ℤ) ^ M| = 2 * (4 : ℤ) ^ M := by
            rw [abs_mul, abs_pow]; norm_num
          rwa [hsub, hval] at htri
        have hineq := zpow_ineq_two_four M hM
        omega
      · by_cases h1K : (1 : Fin 3) ∈ K
        · have hrest : |∑ l ∈ K.erase 1, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| ≤ (2 : ℤ) ^ M := by
            have h1 := Finset.abs_sum_le_sum_abs
              (fun l : Fin 3 ↦ cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) (K.erase 1)
            have h2 : ∑ l ∈ K.erase 1, |cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| ≤
                ∑ l ∈ ({0} : Finset (Fin 3)), |cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦ abs_nonneg _
              have hlK := Finset.mem_of_mem_erase hl
              have hlne : l ≠ 1 := Finset.ne_of_mem_erase hl
              fin_cases l
              · simp
              · exact absurd rfl hlne
              · exact absurd hlK h2K
            have h3 : ∑ l ∈ ({0} : Finset (Fin 3)),
                |cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| = (2 : ℤ) ^ M := by
              simp [cInt, abs_pow]
            omega
          have hsplit : ∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M =
              (-3 : ℤ) ^ M + ∑ l ∈ K.erase 1, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M := by
            rw [← Finset.add_sum_erase K
              (fun l : Fin 3 ↦ cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) h1K]
            simp [cInt]
          have habs3 : (3 : ℤ) ^ M ≤
              |∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| +
                |∑ l ∈ K.erase 1, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M| := by
            have htri := abs_sub
              (∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M)
              (∑ l ∈ K.erase 1, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M)
            have hsub : (∑ l ∈ K, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) -
                (∑ l ∈ K.erase 1, cInt l * ((1 : ℤ) - ((l : ℤ) + 3)) ^ M) = (-3 : ℤ) ^ M := by
              rw [hsplit, add_sub_cancel_right]
            have hval : |(-3 : ℤ) ^ M| = (3 : ℤ) ^ M := by rw [abs_pow]; norm_num
            rwa [hsub, hval] at htri
          have hineq := zpow_ineq_two_three M hM
          omega
        · have hK0 : K = {0} := by
            obtain ⟨l₀, hl₀⟩ := hK
            fin_cases l₀
            · refine Finset.Subset.antisymm (fun l hl ↦ ?_) (Finset.singleton_subset_iff.mpr hl₀)
              fin_cases l
              · exact Finset.mem_singleton_self _
              · exact absurd hl h1K
              · exact absurd hl h2K
            · exact absurd hl₀ h1K
            · exact absurd hl₀ h2K
          rw [hK0, Finset.sum_singleton] at hK_bound
          have habs2 : |cInt 0 * ((1 : ℤ) - ((0 : Fin 3) + 3)) ^ M| = (2 : ℤ) ^ M := by
            simp [cInt, abs_pow]
          have hineq := zpow_ineq_one_two M hM
          omega

/-- For `U_n = (x - 1)^n + (x - 2)^n`, `V_m = -(x - 1)^m - (x - 2)^m`, and
`W_ℓ = (x - 3)^ℓ + (x - 4)^ℓ - 2(x - 5)^ℓ` over `ℂ(x)` (`d₁ = 2, d₂ = 2, d₃ = 3`), all roots lie
outside `ℂ`, each recurrence is non-degenerate, and `(n, m, ℓ) = (t, t, 0)` (`t ≥ 2`) gives
infinitely many solutions to `U_n + V_m + W_ℓ = 0` with non-vanishing three-term cross-sums, yet
no nonempty block of `W` cancels against a nonempty block of `U` or `V` along any positive
arithmetic progression. -/
theorem erratum1_omitted_constant_index_family :
    let twoU : (RatFunc ℂ)ˣ := Units.mk0 (2 : RatFunc ℂ) (by norm_num)
    let a : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
    let α : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
    let b : Fin 2 → (RatFunc ℂ)ˣ := ![-1, -1]
    let β : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
    let c : Fin 3 → (RatFunc ℂ)ˣ := ![1, 1, -twoU]
    let γ : Fin 3 → (RatFunc ℂ)ˣ :=
      ![ratFuncLinearUnit 3, ratFuncLinearUnit 4, ratFuncLinearUnit 5]
    (∀ i : Fin 2, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    (∀ j : Fin 2, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    (∀ l : Fin 3, (γ l : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) α ∧ IsNonDegenerate ℂ (RatFunc ℂ) β ∧
    IsNonDegenerate ℂ (RatFunc ℂ) γ ∧
    (∀ t : ℕ, 2 ≤ t →
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) t +
        LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (β j : RatFunc ℂ)) t +
        LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ)) (fun l ↦ (γ l : RatFunc ℂ)) 0 = 0 ∧
      ∀ (i : Fin 2) (j : Fin 2) (l : Fin 3),
        (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ t + (b j : RatFunc ℂ) * (β j : RatFunc ℂ) ^ t +
          (c l : RatFunc ℂ) * (γ l : RatFunc ℂ) ^ 0 ≠ 0) ∧
    (∀ (I : Finset (Fin 2)) (K : Finset (Fin 3)), I.Nonempty → K.Nonempty →
      ∀ (n₀ ℓ₀ p q : ℕ), 0 < p → 0 < q →
        (¬ ∀ t : ℕ, subBinetSeq a α I (n₀ + p * t) + subBinetSeq c γ K (ℓ₀ + q * t) = 0) ∧
        (¬ ∀ t : ℕ, subBinetSeq b β I (n₀ + p * t) + subBinetSeq c γ K (ℓ₀ + q * t) = 0)) := by
  intro twoU a α b β c γ
  have htwoU : (twoU : RatFunc ℂ) = 2 := rfl
  obtain ⟨hα_nc, hα_nd⟩ := pair_linearUnit_valid (r₁ := 1) (r₂ := 2) (by norm_num)
  have hγ_nc : ∀ l, (γ l : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) := fun l ↦ by
    fin_cases l <;> exact ratFuncLinearUnit_notMem_range _
  have hγ_nd : IsNonDegenerate ℂ (RatFunc ℂ) γ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact ratFuncLinearUnit_div_notMem_range (by norm_num)
  refine ⟨hα_nc, hα_nc, hγ_nc, hα_nd, hα_nd, hγ_nd, fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · simp [a, α, b, β, c, γ, htwoU, LinearRecurrence.binetSeq_apply, Fin.sum_univ_two,
      Fin.sum_univ_three]
    ring
  · intro i j l
    let c₀ : Fin 3 → ℂ := ![1, 1, -2]
    let f : ℂ[X] :=
      (Polynomial.X - Polynomial.C ((i : ℂ) + 1)) ^ t -
        (Polynomial.X - Polynomial.C ((j : ℂ) + 1)) ^ t + Polynomial.C (c₀ l)
    have hmap : algebraMap ℂ[X] (RatFunc ℂ) f =
        (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ t + (b j : RatFunc ℂ) * (β j : RatFunc ℂ) ^ t +
          (c l : RatFunc ℂ) * (γ l : RatFunc ℂ) ^ 0 := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [f, c₀, a, α, b, β, c, γ, htwoU, ratFuncLinearUnit, map_ofNat] <;> ring
    rw [← hmap]
    refine RatFunc.algebraMap_ne_zero fun hf0 ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · have hfC : f = Polynomial.C (c₀ l) := by simp [f]
      rw [hfC] at hf0
      have hc0 : c₀ l = 0 := Polynomial.C_eq_zero.mp hf0
      fin_cases l <;> norm_num [c₀] at hc0
    · have hcoeff : f.coeff (t - 1) = (t : ℂ) * (((j : ℂ) + 1) - ((i : ℂ) + 1)) := by
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_sub]
        rw [X_sub_C_pow_coeff_pred ((i : ℂ) + 1) t (by omega),
          X_sub_C_pow_coeff_pred ((j : ℂ) + 1) t (by omega),
          Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
        ring
      rw [hf0, Polynomial.coeff_zero] at hcoeff
      rcases mul_eq_zero.mp hcoeff.symm with ht0 | hr0
      · exact absurd (Nat.cast_eq_zero.mp ht0) (by omega)
      · have hij_c : ((i : ℂ) + 1) = ((j : ℂ) + 1) := (sub_eq_zero.mp hr0).symm
        exact hij (Fin.ext (by exact_mod_cast add_right_cancel hij_c))
  · intro I K hI hK n₀ ℓ₀ p q hp hq
    let cInt : Fin 3 → ℤ := ![1, 1, -2]
    have hkill : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (d : Fin 2 → (RatFunc ℂ)ˣ),
        (∀ i, (d i : RatFunc ℂ) = (s : RatFunc ℂ)) →
        ¬ ∀ t : ℕ, subBinetSeq d α I (n₀ + p * t) + subBinetSeq c γ K (ℓ₀ + q * t) = 0 := by
      intro s hs d hd hall
      have h2 := hall 2
      let Q : ℤ[X] :=
        Polynomial.C s * (∑ i ∈ I, (Polynomial.X - Polynomial.C ((i : ℤ) + 1)) ^ (n₀ + p * 2)) +
          (∑ l ∈ K, Polynomial.C (cInt l) *
            (Polynomial.X - Polynomial.C ((l : ℤ) + 3)) ^ (ℓ₀ + q * 2))
      have hQne : Q ≠ 0 := erratum1_subsum_ne_zero s hs I hI K hK (n₀ + p * 2) (ℓ₀ + q * 2)
        (by nlinarith) (by nlinarith)
      have hQ_C : (Q.map (Int.castRingHom ℂ) : ℂ[X]) ≠ 0 := fun h0 ↦ hQne (by
        ext deg
        have hd0 := congrArg (fun p : ℂ[X] ↦ p.coeff deg) h0
        simp at hd0
        exact hd0.trans (Polynomial.coeff_zero deg).symm)
      have hmap : algebraMap ℂ[X] (RatFunc ℂ) (Q.map (Int.castRingHom ℂ)) =
          subBinetSeq d α I (n₀ + p * 2) + subBinetSeq c γ K (ℓ₀ + q * 2) := by
        rw [subBinetSeq_def, subBinetSeq_def]
        simp only [Q, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          map_add, map_sum, map_mul, map_pow, map_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hd i]
          congr 1
          · simp
          · fin_cases i <;> simp [α, ratFuncLinearUnit, map_ofNat]; ring
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          fin_cases l <;> simp [c, γ, cInt, htwoU, ratFuncLinearUnit, map_ofNat] <;> ring
      rw [← hmap] at h2
      exact RatFunc.algebraMap_ne_zero hQ_C h2
    exact ⟨hkill 1 (Or.inl rfl) a (fun i ↦ by fin_cases i <;> simp [a]),
      hkill (-1) (Or.inr rfl) b (fun i ↦ by fin_cases i <;> simp [b])⟩

/-- For `U_n = (x - 1)^n + (x - 2)^n`, `V_m = -(x - 1)^{2m} + 2(x - 3)^{2m}`, and
`W_ℓ = -(x - 2)^{2ℓ+1} - 2(x - 3)^{2ℓ}` over `ℂ(x)` (`d₁ = d₂ = d₃ = 2`, satisfying
`d₁ ≥ d₂ ≥ d₃` and `d₁ < d₂ + d₃`), all roots lie outside `ℂ`, each recurrence is
non-degenerate, and the uncoupled six-block progression sum vanishes identically for all
`(m, ℓ) ∈ ℕ²` with positive steps, yet `U_n + V_m + W_ℓ = 0` has no solutions `(n, m, ℓ) ∈ ℕ³`. -/
theorem erratum2_uncoupled_progression_no_solutions :
    let twoU : (RatFunc ℂ)ˣ := Units.mk0 (2 : RatFunc ℂ) (by norm_num)
    let a : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
    let α : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
    let b : Fin 2 → (RatFunc ℂ)ˣ := ![-1, twoU]
    let β : Fin 2 → (RatFunc ℂ)ˣ := ![(ratFuncLinearUnit 1) ^ 2, (ratFuncLinearUnit 3) ^ 2]
    let c : Fin 2 → (RatFunc ℂ)ˣ := ![-(ratFuncLinearUnit 2), -twoU]
    let γ : Fin 2 → (RatFunc ℂ)ˣ := ![(ratFuncLinearUnit 2) ^ 2, (ratFuncLinearUnit 3) ^ 2]
    (∀ i, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    (∀ j, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    (∀ l, (γ l : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) α ∧ IsNonDegenerate ℂ (RatFunc ℂ) β ∧
    IsNonDegenerate ℂ (RatFunc ℂ) γ ∧
    (∀ m ℓ : ℕ,
      (subBinetSeq a α {0} (2 * m) + subBinetSeq b β {0} m) +
        (subBinetSeq a α {1} (1 + 2 * ℓ) + subBinetSeq c γ {0} ℓ) +
        (subBinetSeq b β {1} ℓ + subBinetSeq c γ {1} ℓ) = 0) ∧
    (∀ n m ℓ : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (β j : RatFunc ℂ)) m +
        LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ))
          (fun l ↦ (γ l : RatFunc ℂ)) ℓ ≠ 0) := by
  intro twoU a α b β c γ
  have htwoU : (twoU : RatFunc ℂ) = 2 := rfl
  obtain ⟨hα_nc, hα_nd⟩ := pair_linearUnit_valid (r₁ := 1) (r₂ := 2) (by norm_num)
  have hβ : (∀ j, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      IsNonDegenerate ℂ (RatFunc ℂ) β := by
    simpa [β, zpow_ofNat] using pair_linearUnit_zpow_valid
      (r₁ := 1) (r₂ := 3) (by norm_num) (e := 2) (by decide)
  have hγ : (∀ l, (γ l : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      IsNonDegenerate ℂ (RatFunc ℂ) γ := by
    simpa [γ, zpow_ofNat] using pair_linearUnit_zpow_valid
      (r₁ := 2) (r₂ := 3) (by norm_num) (e := 2) (by decide)
  refine ⟨hα_nc, hβ.1, hγ.1, hα_nd, hβ.2, hγ.2, fun m ℓ ↦ ?_, fun n m ℓ hsum ↦ ?_⟩
  · simp [a, α, b, β, c, γ, htwoU, pow_add, pow_mul]
    ring
  · let P : ℂ[X] :=
      (Polynomial.X - Polynomial.C 1) ^ n + (Polynomial.X - Polynomial.C 2) ^ n -
        (Polynomial.X - Polynomial.C 1) ^ (2 * m) +
        Polynomial.C 2 * (Polynomial.X - Polynomial.C 3) ^ (2 * m) -
        (Polynomial.X - Polynomial.C 2) ^ (2 * ℓ + 1) -
        Polynomial.C 2 * (Polynomial.X - Polynomial.C 3) ^ (2 * ℓ)
    have hmap : algebraMap ℂ[X] (RatFunc ℂ) P =
        LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) n +
          LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (β j : RatFunc ℂ)) m +
          LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ)) (fun l ↦ (γ l : RatFunc ℂ)) ℓ := by
      simp only [P, LinearRecurrence.binetSeq_apply, Fin.sum_univ_two, a, α, b, β, c, γ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Units.val_one, Units.val_neg, htwoU, Units.val_pow_eq_pow_val,
        ratFuncLinearUnit_val, map_sub, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, map_ofNat, pow_add, pow_mul]
      ring
    rw [← hmap] at hsum
    have hP0 : P = 0 := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (by simpa using hsum)
    let D : ℕ := max n (max (2 * m) (2 * ℓ + 1))
    have hcoeff : P.coeff D =
        ((if n = D then (2 : ℤ) else 0) + (if 2 * m = D then 1 else 0) -
          (if 2 * ℓ + 1 = D then 1 else 0) : ℤ) := by
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rw [X_sub_C_pow_coeff_of_le (1 : ℂ) (le_max_left n _),
        X_sub_C_pow_coeff_of_le (2 : ℂ) (le_max_left n _),
        X_sub_C_pow_coeff_of_le (1 : ℂ) ((le_max_left (2 * m) _).trans (le_max_right n _)),
        X_sub_C_pow_coeff_of_le (3 : ℂ) ((le_max_left (2 * m) _).trans (le_max_right n _)),
        X_sub_C_pow_coeff_of_le (2 : ℂ) ((le_max_right (2 * m) _).trans (le_max_right n _)),
        X_sub_C_pow_coeff_of_le (3 : ℂ) (by omega : 2 * ℓ ≤ D),
        ite_eq_right (by omega : ¬ 2 * ℓ = D)]
      split_ifs <;> push_cast <;> ring
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    have hint : ((if n = D then (2 : ℤ) else 0) + (if 2 * m = D then 1 else 0) -
        (if 2 * ℓ + 1 = D then 1 else 0)) = (0 : ℤ) := by
      exact_mod_cast hcoeff.symm
    omega

/-- Whenever `d₂ ≤ d₁`, `d₃ ≤ d₂`, and `d₁ < d₂ + d₃`, exact integer arithmetic gives
`d₂ + d₃ - d₁ < d₁ + 1` and `d₂ + d₃ - d₁ < 2 * (d₁ + 1)`, so the integer interval
`Finset.Icc ((d₁ : ℤ) + 1) (((d₂ : ℤ) + d₃ - d₁) / 2)` is empty; for `d₁ = d₂ = d₃ = 2`,
`U_n = (x - 1)^n + (x - 2)^n`, `V_m = -(x - 1)^m + (x - 3)^m`, and
`W_ℓ = -(x - 2)^ℓ - (x - 3)^ℓ` over `ℂ(x)` satisfy all non-degeneracy and non-constant root
hypotheses and solve `U_t + V_t + W_t = 0` with non-vanishing three-term cross-sums for every
`t : ℕ`, while the printed third-block index interval `Finset.Icc (2 + 1) ((2 + 2 - 2) / 2)`
is empty. -/
theorem erratum3_prop53_index_range_counterexample :
    (∀ d₁ d₂ d₃ : ℕ, d₂ ≤ d₁ → d₃ ≤ d₂ → d₁ < d₂ + d₃ →
      (d₂ : ℤ) + d₃ - d₁ < (d₁ : ℤ) + 1 ∧
      (d₂ : ℤ) + d₃ - d₁ < 2 * ((d₁ : ℤ) + 1) ∧
      Finset.Icc ((d₁ : ℤ) + 1) (((d₂ : ℤ) + d₃ - d₁) / 2) = ∅) ∧
    (let a : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
     let α : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
     let b : Fin 2 → (RatFunc ℂ)ˣ := ![-1, 1]
     let β : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 3]
     let c : Fin 2 → (RatFunc ℂ)ˣ := ![-1, -1]
     let γ : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 2, ratFuncLinearUnit 3]
     ((∀ i, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
       IsNonDegenerate ℂ (RatFunc ℂ) α) ∧
     ((∀ j, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
       IsNonDegenerate ℂ (RatFunc ℂ) β) ∧
     ((∀ l, (γ l : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
       IsNonDegenerate ℂ (RatFunc ℂ) γ) ∧
     Finset.Icc (2 + 1) ((2 + 2 - 2) / 2) = ∅ ∧
     ∀ t : ℕ,
       LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) t +
         LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (β j : RatFunc ℂ)) t +
         LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ)) (fun l ↦ (γ l : RatFunc ℂ)) t =
           0 ∧
       ∀ (i j l : Fin 2),
         (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ t +
           (b j : RatFunc ℂ) * (β j : RatFunc ℂ) ^ t +
           (c l : RatFunc ℂ) * (γ l : RatFunc ℂ) ^ t ≠ 0) := by
  refine ⟨fun d₁ d₂ d₃ h12 h23 htri ↦ ⟨by omega, by omega,
    Finset.Icc_eq_empty_of_lt (by omega)⟩, ?_⟩
  intro a α b β c γ
  refine ⟨pair_linearUnit_valid (r₁ := 1) (r₂ := 2) (by norm_num),
    pair_linearUnit_valid (r₁ := 1) (r₂ := 3) (by norm_num),
    pair_linearUnit_valid (r₁ := 2) (r₂ := 3) (by norm_num),
    by decide, fun t ↦ ⟨?_, fun i j l ↦ ?_⟩⟩
  · simp [a, α, b, β, c, γ, LinearRecurrence.binetSeq_apply, Fin.sum_univ_two]
    ring
  · let s₁ : Fin 2 → ℂ := ![1, 1]
    let r₁ : Fin 2 → ℂ := ![1, 2]
    let s₂ : Fin 2 → ℂ := ![-1, 1]
    let r₂ : Fin 2 → ℂ := ![1, 3]
    let s₃ : Fin 2 → ℂ := ![-1, -1]
    let r₃ : Fin 2 → ℂ := ![2, 3]
    let f : ℂ[X] :=
      Polynomial.C (s₁ i) * (Polynomial.X - Polynomial.C (r₁ i)) ^ t +
        Polynomial.C (s₂ j) * (Polynomial.X - Polynomial.C (r₂ j)) ^ t +
        Polynomial.C (s₃ l) * (Polynomial.X - Polynomial.C (r₃ l)) ^ t
    have hmap : algebraMap ℂ[X] (RatFunc ℂ) f =
        (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ t +
          (b j : RatFunc ℂ) * (β j : RatFunc ℂ) ^ t +
          (c l : RatFunc ℂ) * (γ l : RatFunc ℂ) ^ t := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [f, s₁, r₁, s₂, r₂, s₃, r₃, a, α, b, β, c, γ, ratFuncLinearUnit, map_ofNat]
    rw [← hmap]
    refine RatFunc.algebraMap_ne_zero fun hf0 ↦ ?_
    have hcoeff : f.coeff t = s₁ i + s₂ j + s₃ l := by
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rw [X_sub_C_pow_coeff_of_le (r₁ i) (le_refl t),
        X_sub_C_pow_coeff_of_le (r₂ j) (le_refl t),
        X_sub_C_pow_coeff_of_le (r₃ l) (le_refl t)]
      simp
    rw [hf0, Polynomial.coeff_zero] at hcoeff
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [s₁, s₂, s₃] at hcoeff

/-- For `U_n = (x - 1)^n + (x - 2)^n` and `V_m = (x - 1)^{-m} + (x - 2)^{-m}` over `ℂ(x)`, both
recurrences are simple, non-degenerate of order `2` with roots outside `ℂ`, and
`(n₀, m₀, r, s) = (0, 0, 1, -1)` satisfies `r * s ≠ 0`, `a_i α_i^{n₀} = b_i β_i^{m₀}`, and
`α_i^r = β_i^s`, yet `U_n = V_m` has only the single solution `(n, m) = (0, 0)` in `ℕ²`. -/
theorem erratum4_lemma51_negative_step_counterexample :
    let a : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
    let α : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
    let b : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
    let β : Fin 2 → (RatFunc ℂ)ˣ := ![(ratFuncLinearUnit 1)⁻¹, (ratFuncLinearUnit 2)⁻¹]
    (∀ i, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    (∀ j, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) α ∧ IsNonDegenerate ℂ (RatFunc ℂ) β ∧
    ((1 : ℤ) * (-1 : ℤ) ≠ 0 ∧
      ∀ i : Fin 2,
        (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ (0 : ℤ) =
          (b i : RatFunc ℂ) * (β i : RatFunc ℂ) ^ (0 : ℤ) ∧
        (α i : RatFunc ℂ) ^ (1 : ℤ) = (β i : RatFunc ℂ) ^ (-1 : ℤ)) ∧
    (∀ n m : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) n =
        LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (β j : RatFunc ℂ)) m →
      n = 0 ∧ m = 0) := by
  intro a α b β
  obtain ⟨hα_nc, hα_nd⟩ := pair_linearUnit_valid (r₁ := 1) (r₂ := 2) (by norm_num)
  have hβ : (∀ j, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      IsNonDegenerate ℂ (RatFunc ℂ) β := by
    simpa [β] using pair_linearUnit_zpow_valid (r₁ := 1) (r₂ := 2) (by norm_num)
      (e := -1) (by decide)
  refine ⟨hα_nc, hβ.1, hα_nd, hβ.2, ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [a, α, b, β]⟩,
    fun n m heq ↦ ?_⟩
  simp only [LinearRecurrence.binetSeq_apply, Fin.sum_univ_two, a, α, b, β,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Units.val_one, one_mul, Units.val_inv_eq_inv_val] at heq
  have h1ne : (ratFuncLinearUnit 1 : RatFunc ℂ) ^ m ≠ 0 :=
    pow_ne_zero m (ratFuncLinearUnit 1).ne_zero
  have h2ne : (ratFuncLinearUnit 2 : RatFunc ℂ) ^ m ≠ 0 :=
    pow_ne_zero m (ratFuncLinearUnit 2).ne_zero
  have hclear : ((ratFuncLinearUnit 1 : RatFunc ℂ) ^ n + (ratFuncLinearUnit 2 : RatFunc ℂ) ^ n) *
      (ratFuncLinearUnit 1 : RatFunc ℂ) ^ m * (ratFuncLinearUnit 2 : RatFunc ℂ) ^ m =
      (ratFuncLinearUnit 2 : RatFunc ℂ) ^ m + (ratFuncLinearUnit 1 : RatFunc ℂ) ^ m := by
    rw [heq, inv_pow, inv_pow]
    field_simp
  let P : ℂ[X] :=
    ((Polynomial.X - Polynomial.C 1) ^ n + (Polynomial.X - Polynomial.C 2) ^ n) *
      (Polynomial.X - Polynomial.C 1) ^ m * (Polynomial.X - Polynomial.C 2) ^ m
  let Q : ℂ[X] := (Polynomial.X - Polynomial.C 2) ^ m + (Polynomial.X - Polynomial.C 1) ^ m
  have hPQ : P = Q := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (by
    simpa [P, Q, ratFuncLinearUnit, map_mul, map_add, map_pow, map_sub] using hclear)
  have hm0 : m = 0 := by
    by_contra hm
    have hev := congrArg (Polynomial.eval (1 : ℂ)) hPQ
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow hm,
      mul_zero, zero_mul, add_zero] at hev
    exact pow_ne_zero m (by norm_num : (1 : ℂ) - 2 ≠ 0) hev.symm
  subst hm0
  refine ⟨?_, rfl⟩
  by_contra hn
  have hcoeff := congrArg (fun f : ℂ[X] ↦ f.coeff n) hPQ
  have hP' : P = (Polynomial.X - Polynomial.C 1) ^ n + (Polynomial.X - Polynomial.C 2) ^ n := by
    simp [P]
  have hQ' : Q = Polynomial.C 2 := by
    simp [Q, map_ofNat]
    ring
  rw [hP', hQ', Polynomial.coeff_add, X_sub_C_pow_coeff_of_le (1 : ℂ) (le_refl n),
    X_sub_C_pow_coeff_of_le (2 : ℂ) (le_refl n), Polynomial.coeff_C_of_ne_zero hn] at hcoeff
  norm_num at hcoeff

/-- For `U_n = (x - 1)^n + (x - 2)^n`, `V_m = (x - 1)^m + 2(x - 2)^m`, and
`W_ℓ = -2(x - 1)^ℓ + (x - 2)^ℓ` over `ℂ(x)`, every diagonal sum equals
`U_n + V_n + W_n = 4(x - 2)^n ≠ 0`, yielding zero diagonal solutions. -/
theorem erratum5_remark23_sign_typo :
    let twoU : (RatFunc ℂ)ˣ := Units.mk0 (2 : RatFunc ℂ) (by norm_num)
    let a : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
    let b : Fin 2 → (RatFunc ℂ)ˣ := ![1, twoU]
    let c : Fin 2 → (RatFunc ℂ)ˣ := ![-twoU, 1]
    let α : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
    (∀ i, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
    IsNonDegenerate ℂ (RatFunc ℂ) α ∧
    ∀ n : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (α j : RatFunc ℂ)) n +
        LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ)) (fun l ↦ (α l : RatFunc ℂ)) n =
        (4 : RatFunc ℂ) * (ratFuncLinearUnit 2 : RatFunc ℂ) ^ n ∧
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) n +
        LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (α j : RatFunc ℂ)) n +
        LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ)) (fun l ↦ (α l : RatFunc ℂ)) n ≠
        0 := by
  intro twoU a b c α
  have htwoU : (twoU : RatFunc ℂ) = 2 := rfl
  obtain ⟨hα_nc, hα_nd⟩ := pair_linearUnit_valid (r₁ := 1) (r₂ := 2) (by norm_num)
  refine ⟨hα_nc, hα_nd, fun n ↦ ?_⟩
  have heq : LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) n +
      LinearRecurrence.binetSeq (fun j ↦ (b j : RatFunc ℂ)) (fun j ↦ (α j : RatFunc ℂ)) n +
      LinearRecurrence.binetSeq (fun l ↦ (c l : RatFunc ℂ)) (fun l ↦ (α l : RatFunc ℂ)) n =
      (4 : RatFunc ℂ) * (ratFuncLinearUnit 2 : RatFunc ℂ) ^ n := by
    simp [a, b, c, α, htwoU, LinearRecurrence.binetSeq_apply, Fin.sum_univ_two]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_ne_zero (by norm_num) (pow_ne_zero n (ratFuncLinearUnit 2).ne_zero)

/-- For the order-`2` non-degenerate recurrences `U_n = (x - 1)^{2n} + (x - 2)^{2n}`,
`V_m = (x - 1)^{4m} + (x - 2)^{4m}`, and `W_ℓ = -2(x - 1)^ℓ - 2(x - 2)^ℓ` over `ℂ(x)`, every
characteristic root lies outside `ℂ`, `(α_i)^2 = (β_i)^1` (`1 < 2`) and `(α_i)^1 = (γ_i)^2`
(`1 < 2`), and `(0, 0, 0)` solves `a_i α_i^{n₀} + b_i β_i^{m₀} + c_i γ_i^{ℓ₀} = 0` for all `i`,
yet `(β_i / α_i)^1 ≠ 1`, `(γ_i / α_i)^1 ≠ 1`, and no positive equal-step increment `h > 0`
satisfies `U_h + V_h + W_h = 0` (whereas the scaled-step progression `(2u, u, 4u)` solves
`U_{2u} + V_u + W_{4u} = 0` for every `u : ℕ`). -/
theorem erratum6_remark55_step_derivation :
    let twoU : (RatFunc ℂ)ˣ := Units.mk0 (2 : RatFunc ℂ) (by norm_num)
    let a : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
    let α : Fin 2 → (RatFunc ℂ)ˣ := ![(ratFuncLinearUnit 1) ^ 2, (ratFuncLinearUnit 2) ^ 2]
    let b : Fin 2 → (RatFunc ℂ)ˣ := ![1, 1]
    let β : Fin 2 → (RatFunc ℂ)ˣ := ![(ratFuncLinearUnit 1) ^ 4, (ratFuncLinearUnit 2) ^ 4]
    let c : Fin 2 → (RatFunc ℂ)ˣ := ![-twoU, -twoU]
    let γ : Fin 2 → (RatFunc ℂ)ˣ := ![ratFuncLinearUnit 1, ratFuncLinearUnit 2]
    ((∀ i : Fin 2, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) ∧
        (β i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) ∧
        (γ i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      IsNonDegenerate ℂ (RatFunc ℂ) α ∧ IsNonDegenerate ℂ (RatFunc ℂ) β ∧
      IsNonDegenerate ℂ (RatFunc ℂ) γ) ∧
    (∀ i : Fin 2,
      (α i : RatFunc ℂ) ^ 2 = (β i : RatFunc ℂ) ^ 1 ∧ (1 : ℕ) < 2 ∧
      (α i : RatFunc ℂ) ^ 1 = (γ i : RatFunc ℂ) ^ 2 ∧ (1 : ℕ) < 2) ∧
    (∀ i : Fin 2,
      (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ 0 +
        (b i : RatFunc ℂ) * (β i : RatFunc ℂ) ^ 0 +
        (c i : RatFunc ℂ) * (γ i : RatFunc ℂ) ^ 0 = 0) ∧
    (∀ i : Fin 2,
      ((β i : RatFunc ℂ) / (α i : RatFunc ℂ)) ^ 1 ≠ 1 ∧
      ((γ i : RatFunc ℂ) / (α i : RatFunc ℂ)) ^ 1 ≠ 1) ∧
    (∀ h : ℕ, 0 < h →
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) h +
        LinearRecurrence.binetSeq (fun i ↦ (b i : RatFunc ℂ)) (fun i ↦ (β i : RatFunc ℂ)) h +
        LinearRecurrence.binetSeq (fun i ↦ (c i : RatFunc ℂ)) (fun i ↦ (γ i : RatFunc ℂ)) h ≠ 0) ∧
    (∀ u : ℕ,
      LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) (2 * u) +
        LinearRecurrence.binetSeq (fun i ↦ (b i : RatFunc ℂ)) (fun i ↦ (β i : RatFunc ℂ)) u +
        LinearRecurrence.binetSeq (fun i ↦ (c i : RatFunc ℂ)) (fun i ↦ (γ i : RatFunc ℂ))
          (4 * u) = 0) := by
  intro twoU a α b β c γ
  have htwoU : (twoU : RatFunc ℂ) = 2 := rfl
  have hα : (∀ i, (α i : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      IsNonDegenerate ℂ (RatFunc ℂ) α := by
    simpa [α, zpow_ofNat] using pair_linearUnit_zpow_valid
      (r₁ := 1) (r₂ := 2) (by norm_num) (e := 2) (by decide)
  have hβ : (∀ j, (β j : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      IsNonDegenerate ℂ (RatFunc ℂ) β := by
    simpa [β, zpow_ofNat] using pair_linearUnit_zpow_valid
      (r₁ := 1) (r₂ := 2) (by norm_num) (e := 4) (by decide)
  obtain ⟨hγ_nc, hγ_nd⟩ := pair_linearUnit_valid (r₁ := 1) (r₂ := 2) (by norm_num)
  have hinit : ∀ i : Fin 2,
      (a i : RatFunc ℂ) * (α i : RatFunc ℂ) ^ 0 +
        (b i : RatFunc ℂ) * (β i : RatFunc ℂ) ^ 0 +
        (c i : RatFunc ℂ) * (γ i : RatFunc ℂ) ^ 0 = 0 := fun i ↦ by
    fin_cases i <;> simp [a, b, c, htwoU] <;> ring
  refine ⟨⟨fun i ↦ ⟨hα.1 i, hβ.1 i, hγ_nc i⟩, hα.2, hβ.2, hγ_nd⟩,
    fun i ↦ by fin_cases i <;> refine ⟨by simp [α, β]; ring, by omega, by simp [α, γ], by omega⟩,
    hinit, fun i ↦ ?_, fun h hh h0 ↦ ?_, fun u ↦ ?_⟩
  · have hunit_not_one : ∀ r : ℂ,
        (((ratFuncLinearUnit r) ^ 4 : (RatFunc ℂ)ˣ) : RatFunc ℂ) /
            (((ratFuncLinearUnit r) ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) ≠ 1 ∧
          (ratFuncLinearUnit r : RatFunc ℂ) /
            (((ratFuncLinearUnit r) ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) ≠ 1 := fun r ↦ by
      have hr_ne : (ratFuncLinearUnit r : RatFunc ℂ) ≠ 0 := (ratFuncLinearUnit r).ne_zero
      have hr_nc := ratFuncLinearUnit_notMem_range r
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Units.val_pow_eq_pow_val] at heq
        rw [div_eq_one_iff_eq (pow_ne_zero 2 hr_ne)] at heq
        have hsq : (ratFuncLinearUnit r : RatFunc ℂ) ^ 2 = 1 :=
          mul_right_cancel₀ (pow_ne_zero 2 hr_ne) (by linear_combination heq)
        exact not_zpow_eq_one_of_notMem_range (IsFunctionField.ratFunc ℂ) hr_nc
          (z := (2 : ℤ)) (by decide) (by simpa using hsq)
      · simp only [Units.val_pow_eq_pow_val] at heq
        rw [div_eq_one_iff_eq (pow_ne_zero 2 hr_ne)] at heq
        have h1 : (ratFuncLinearUnit r : RatFunc ℂ) = 1 :=
          mul_right_cancel₀ hr_ne (by linear_combination -heq)
        exact hr_nc ⟨1, by simpa using h1.symm⟩
    fin_cases i
    · simpa [α, β, γ] using hunit_not_one 1
    · simpa [α, β, γ] using hunit_not_one 2
  · let P : ℂ[X] :=
      (Polynomial.X - Polynomial.C 1) ^ (2 * h) + (Polynomial.X - Polynomial.C 2) ^ (2 * h) +
        (Polynomial.X - Polynomial.C 1) ^ (4 * h) + (Polynomial.X - Polynomial.C 2) ^ (4 * h) -
        Polynomial.C 2 * (Polynomial.X - Polynomial.C 1) ^ h -
        Polynomial.C 2 * (Polynomial.X - Polynomial.C 2) ^ h
    have hmap : algebraMap ℂ[X] (RatFunc ℂ) P =
        LinearRecurrence.binetSeq (fun i ↦ (a i : RatFunc ℂ)) (fun i ↦ (α i : RatFunc ℂ)) h +
          LinearRecurrence.binetSeq (fun i ↦ (b i : RatFunc ℂ)) (fun i ↦ (β i : RatFunc ℂ)) h +
          LinearRecurrence.binetSeq (fun i ↦ (c i : RatFunc ℂ)) (fun i ↦ (γ i : RatFunc ℂ)) h := by
      simp only [P, LinearRecurrence.binetSeq_apply, Fin.sum_univ_two, a, α, b, β, c, γ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Units.val_one, Units.val_neg, htwoU, Units.val_pow_eq_pow_val,
        ratFuncLinearUnit_val, map_sub, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, map_ofNat, ← pow_mul]
      ring
    rw [← hmap] at h0
    have hP0 : P = 0 := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (by simpa using h0)
    have hcoeff := congrArg (fun f : ℂ[X] ↦ f.coeff (4 * h)) hP0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_zero] at hcoeff
    rw [X_sub_C_pow_coeff_of_le (1 : ℂ) (by omega : 2 * h ≤ 4 * h),
      X_sub_C_pow_coeff_of_le (2 : ℂ) (by omega : 2 * h ≤ 4 * h),
      X_sub_C_pow_coeff_of_le (1 : ℂ) (le_refl (4 * h)),
      X_sub_C_pow_coeff_of_le (2 : ℂ) (le_refl (4 * h)),
      X_sub_C_pow_coeff_of_le (1 : ℂ) (by omega : h ≤ 4 * h),
      X_sub_C_pow_coeff_of_le (2 : ℂ) (by omega : h ≤ 4 * h),
      ite_eq_right (by omega : ¬ 2 * h = 4 * h),
      ite_eq_right (by omega : ¬ h = 4 * h)] at hcoeff
    norm_num at hcoeff
  · simpa using remark5_mulDep_scaled_step_family a α b β c γ 2 1 4 0 0 0
      (fun i ↦ by fin_cases i <;> simp [α, β] <;> ring)
      (fun i ↦ by fin_cases i <;> simp [α, γ] <;> ring) hinit u

/-- Over `ℂ(x)` with the extended global height `Divisor.extGlobalHeight` (`ĥ(0) = ⊤`), taking
`f = x - 1` and `g = -(x - 1)` gives non-constant units `f, g ∈ ℂ(x)ˣ` with `ĥ(f + g) = ⊤`,
violating `ĥ(f + g) ≤ ĥ(f) + ĥ(g)`, and taking `f = 1 ∈ ℂ(x)ˣ` with `P(X) = X - 1 ≠ 0` gives
`ĥ(P(1)) = ⊤ ≠ deg(P) * ĥ(1)`. -/
theorem erratum7_lemma31_zero_value_counterexample :
    let hL := IsFunctionField.ratFunc ℂ
    let f : (RatFunc ℂ)ˣ := ratFuncLinearUnit 1
    let g : (RatFunc ℂ)ˣ := -ratFuncLinearUnit 1
    let P : ℂ[X] := Polynomial.X - Polynomial.C 1
    (f : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) ∧
    (g : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) ∧
    Divisor.extGlobalHeight hL ((f : RatFunc ℂ) + (g : RatFunc ℂ)) = (⊤ : WithTop ℕ) ∧
    ¬ (Divisor.extGlobalHeight hL ((f : RatFunc ℂ) + (g : RatFunc ℂ)) ≤
        Divisor.extGlobalHeight hL (f : RatFunc ℂ) + Divisor.extGlobalHeight hL (g : RatFunc ℂ)) ∧
    P ≠ 0 ∧
    Divisor.extGlobalHeight hL (Polynomial.aeval ((1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) P) =
      (⊤ : WithTop ℕ) ∧
    Divisor.extGlobalHeight hL (Polynomial.aeval ((1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) P) ≠
      P.natDegree * Divisor.extGlobalHeight hL ((1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
  intro hL f g P
  have hf_nc : (f : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) :=
    ratFuncLinearUnit_notMem_range 1
  have hg_nc : (g : RatFunc ℂ) ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) := by
    intro ⟨c, hc⟩
    exact hf_nc ⟨-c, by
      rw [map_neg, hc]
      simp [f, g]⟩
  have hfg0 : (f : RatFunc ℂ) + (g : RatFunc ℂ) = 0 := by simp [f, g]
  have hfg_top : Divisor.extGlobalHeight hL ((f : RatFunc ℂ) + (g : RatFunc ℂ)) = ⊤ := by
    rw [hfg0, Divisor.extGlobalHeight_zero]
  have hnot_le : ¬ (Divisor.extGlobalHeight hL ((f : RatFunc ℂ) + (g : RatFunc ℂ)) ≤
      Divisor.extGlobalHeight hL (f : RatFunc ℂ) +
        Divisor.extGlobalHeight hL (g : RatFunc ℂ)) := by
    rw [hfg_top, Divisor.extGlobalHeight_coe_units, Divisor.extGlobalHeight_coe_units, top_le_iff]
    exact WithTop.coe_ne_top
  have hP_ne : P ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have haeval0 : Polynomial.aeval ((1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) P = 0 := by
    simp [P]
  have haeval_top :
      Divisor.extGlobalHeight hL (Polynomial.aeval ((1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) P) = ⊤ := by
    rw [haeval0, Divisor.extGlobalHeight_zero]
  have hdeg : P.natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have haeval_ne :
      Divisor.extGlobalHeight hL (Polynomial.aeval ((1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) P) ≠
        P.natDegree * Divisor.extGlobalHeight hL ((1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    rw [haeval_top, hdeg, Nat.cast_one, one_mul, Divisor.extGlobalHeight_coe_units]
    exact WithTop.coe_ne_top.symm
  exact ⟨hf_nc, hg_nc, hfg_top, hnot_le, hP_ne, haeval_top, haeval_ne⟩

end CompiledSourceCounterexamples

end Papers.arxiv_2408_09448
