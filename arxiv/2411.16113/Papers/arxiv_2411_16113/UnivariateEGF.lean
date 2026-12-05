module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2411_16113.Basic
public import Papers.arxiv_2411_16113.MainTheorem
public import Papers.arxiv_2411_16113.Recurrence
public import Papers.arxiv_2411_16113.SeidelArrays

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Univariate Exponential Generating Functions and First Derivation of `\eqref{e-0}`

This module formalizes the univariate combinatorial identities ($W_n = 2 n U_n$ and
$W_n = 2 p_n(n)$), the first derivation of the univariate generating function `\eqref{e-0}`
via specializing `\eqref{e-2var}` at $y = 0$ to obtain `\eqref{e-1var}`, small coefficient
computations through $n = 13$, and formal witnesses for Section 1 typographical discrepancies
from Ira M. Gessel, "Counting up-up-or-down-down permutations" (`arXiv:2411.16113`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `uuddCount_even_eq_two_mul_mul`: $W_n = 2 n U_n$ (`uuddCount (2 * n) = 2 * n * uuddCount
  (2 * n - 1)` for `1 ≤ n`).
* `uuddCount_even_eq_two_mul_p_diag`, `two_mul_p_succ_diag`, `p_succ_diag_eq`: bijection with
  length-$2n$ up-up-or-down-down permutations ending with an up, yielding $W_n = 2 p_n(n)$.
* `pDiagEGF`, `subst_X_zero_pEGF_eq_pDiagEGF`, `pDiagEGF_mul_denom`, `isUnit_pDiagEGF_denom`,
  `pDiagEGF_eq_mul_inv`, `pDiagEGF_eq_div`, `pDiagEGF_real_eq_div`: diagonal EGF `\eqref{e-1var}`.
* `uuddEGF`, `uuddEvenEGF`, `two_mul_pDiagEGF_sub_one`, `uuddEvenEGF_eq_X_mul_uuddEGF`:
  univariate EGFs for `uuddCount (2 * n + 1)` and `uuddCount (2 * n)`.
* `uuddEGF_mul_sinh_cosh_denom`, `uuddEGF_eq_mul_inv_sinh_cosh`, `uuddEGF_eq_div_sinh_cosh`,
  `uuddEGF_real_eq_div_sinh_cosh`, `uuddEGF_mul_tanh_denom`, `uuddEGF_eq_mul_inv_tanh`,
  `uuddEGF_eq_div_tanh`, `uuddEGF_real_eq_div_tanh`, `uuddEvenEGF_eq_X_mul_div_sinh_cosh`,
  `uuddEvenEGF_eq_X_mul_div_tanh`: univariate generating functions `\eqref{e-0}` and $x$ times
  `\eqref{e-0}`.
* `uuddCount_eleven`, `uuddCount_thirteen`, `uuddEGF_coeff_small`: small coefficient checks.
* `literal_valley_typo_counterexample`, `uuddCount_index_shift_ne`, `uuddCount_eleven_ne_zero`:
  formal witnesses for Section 1 typographical discrepancies.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Section 1 (`L53`): `uuddCount_even_eq_two_mul_mul`.
  * Section 1 (`L55`): `literal_valley_typo_counterexample` (`$a_{i-1} > a_i < a_i$` typo).
  * Section 1 (`L57-L63`): `uuddEGF`, `uuddEvenEGF`, `uuddEGF_real_eq_div_sinh_cosh`,
    `uuddEGF_real_eq_div_tanh`, `uuddEvenEGF_eq_X_mul_div_sinh_cosh`,
    `uuddEvenEGF_eq_X_mul_div_tanh`, `uuddEGF_coeff_small`, `uuddCount_index_shift_ne`,
    `uuddCount_eleven_ne_zero`.
  * Section 3 (`L297-L304`): `pDiagEGF`, `subst_X_zero_pEGF_eq_pDiagEGF`, `pDiagEGF_eq_div`,
    `pDiagEGF_real_eq_div`, `uuddCount_even_eq_two_mul_p_diag`, `two_mul_pDiagEGF_sub_one`,
    `uuddEvenEGF_eq_X_mul_uuddEGF`, `uuddEGF_mul_sinh_cosh_denom`, `uuddEGF_mul_tanh_denom`.

## Formalization Notes

* `L55` (`up-up-or-down-down.tex:55`): defines a valley by `$a_{i-1} > a_i < a_i$` (a typo for
  `$a_{i-1} > a_i < a_{i+1}$`), witnessed by `literal_valley_typo_counterexample`.
* `L53` vs `L59` (`up-up-or-down-down.tex:53,59`): Section 1 defines $U_n$ for length $2n-1$
  while `\eqref{e-0}` indexes $U_n$ at length $2n+1$, witnessed by `uuddCount_index_shift_ne`.
* `L61` (`up-up-or-down-down.tex:61`): omits the $195040 \frac{x^{11}}{11!}$ term between
  $5104 \frac{x^9}{9!}$ and $10570416 \frac{x^{13}}{13!}$, witnessed by `uuddCount_eleven`,
  `uuddCount_eleven_ne_zero`, `uuddCount_thirteen`, and `uuddEGF_coeff_small`.
-/

public section

namespace Papers.arxiv_2411_16113

open scoped Nat

/-! ### Combinatorial Identities (`W_n = 2n U_n` and `W_n = 2 p_n(n)`) -/

section CombinatorialIdentities

private noncomputable def appendLast {N : ℕ} (τ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) :
    Equiv.Perm (Fin (N + 1)) :=
  Equiv.ofBijective
    (fun i : Fin (N + 1) ↦ if h : i.val < N then k.succAbove (τ ⟨i.val, h⟩) else k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      dsimp only at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by
          simpa using congrArg Fin.val (τ.injective (k.succAbove_right_injective hij)))
      · exact absurd hij (Fin.succAbove_ne k _)
      · exact absurd hij.symm (Fin.succAbove_ne k _)
      · exact Fin.ext (by omega), rfl⟩)

private lemma appendLast_lt {N : ℕ} (τ : Equiv.Perm (Fin N)) (k : Fin (N + 1))
    {i : Fin (N + 1)} (hi : i.val < N) :
    appendLast τ k i = k.succAbove (τ ⟨i.val, hi⟩) := by
  simp [appendLast, Equiv.ofBijective_apply, hi]

private lemma appendLast_last {N : ℕ} (τ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) :
    appendLast τ k (Fin.last N) = k := by simp [appendLast, Equiv.ofBijective_apply]

private lemma appendLast_injective {N : ℕ} {τ₁ τ₂ : Equiv.Perm (Fin N)} {k₁ k₂ : Fin (N + 1)}
    (heq : appendLast τ₁ k₁ = appendLast τ₂ k₂) : τ₁ = τ₂ ∧ k₁ = k₂ := by
  have hk : k₁ = k₂ := by
    simpa [appendLast_last] using congrArg (fun σ : Equiv.Perm (Fin (N + 1)) ↦ σ (Fin.last N)) heq
  subst hk; refine ⟨?_, rfl⟩; ext j
  have hj := congrArg (fun σ : Equiv.Perm (Fin (N + 1)) ↦ σ j.castSucc) heq
  rw [appendLast_lt _ _ j.isLt, appendLast_lt _ _ j.isLt] at hj
  exact congrArg Fin.val (k₁.succAbove_right_injective hj)

private lemma isUpUpOrDownDown_appendLast_odd_iff {m : ℕ}
    (τ : Equiv.Perm (Fin (2 * m + 1))) (k : Fin (2 * m + 2)) :
    IsUpUpOrDownDown (appendLast τ k) ↔ IsUpUpOrDownDown τ := by
  rw [isUpUpOrDownDown_iff, isUpUpOrDownDown_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h0 := h i (by omega)
    rwa [appendLast_lt _ _ (by dsimp; omega), appendLast_lt _ _ (by dsimp; omega),
      appendLast_lt _ _ (by dsimp; omega), k.succAbove_lt_succAbove_iff,
      k.succAbove_lt_succAbove_iff] at h0
  · have h0 := h i (by omega)
    rwa [appendLast_lt _ _ (by dsimp; omega), appendLast_lt _ _ (by dsimp; omega),
      appendLast_lt _ _ (by dsimp; omega), k.succAbove_lt_succAbove_iff,
      k.succAbove_lt_succAbove_iff]

private lemma exists_appendLast_eq {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    ∃ τ : Equiv.Perm (Fin N), appendLast τ (σ (Fin.last N)) = σ := by
  let k : Fin (N + 1) := σ (Fin.last N)
  have hne : ∀ j : Fin N, σ j.castSucc ≠ k := fun j h ↦ by
    have hinj := congrArg Fin.val (σ.injective h); simp at hinj; omega
  let f : Fin N → Fin N := fun j ↦ Classical.choose (Fin.exists_succAbove_eq (hne j))
  have hf : ∀ j : Fin N, k.succAbove (f j) = σ j.castSucc :=
    fun j ↦ Classical.choose_spec (Fin.exists_succAbove_eq (hne j))
  have hfinj : Function.Injective f := fun j₁ j₂ hj ↦ by
    have hsucc : k.succAbove (f j₁) = k.succAbove (f j₂) := congrArg k.succAbove hj
    rw [hf, hf] at hsucc; exact Fin.castSucc_injective _ (σ.injective hsucc)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩), ?_⟩
  ext i
  by_cases hi : i.val < N
  · rw [appendLast_lt _ _ hi]; change (k.succAbove (f ⟨i.val, hi⟩)).val = (σ i).val; rw [hf]; rfl
  · rw [show i = Fin.last N from Fin.ext (by simp; omega), appendLast_last]

/-- Removing the unrestricted last entry of an up-up-or-down-down permutation of length `2 * n`
gives `uuddCount (2 * n) = 2 * n * uuddCount (2 * n - 1)` (`W_n = 2 n U_n`, `L53`). -/
theorem uuddCount_even_eq_two_mul_mul {n : ℕ} (hn : 1 ≤ n) :
    uuddCount (2 * n) = 2 * n * uuddCount (2 * n - 1) := by
  rcases n with _ | m
  · omega
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    uuddCount_def, uuddCount_def]
  have hprod : (uuddPerms ((2 * m + 1) + 1)).card =
      ((uuddPerms (2 * m + 1)) ×ˢ (Finset.univ : Finset (Fin (2 * m + 2)))).card := by
    symm; refine Finset.card_bij (fun p _ ↦ appendLast p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, mem_uuddPerms_iff] at hp
      rw [mem_uuddPerms_iff, isUpUpOrDownDown_appendLast_odd_iff]; exact hp.1
    · intro _ _ _ _ heq; obtain ⟨hτ, hk⟩ := appendLast_injective heq; exact Prod.ext hτ hk
    · intro σ hσ; rw [mem_uuddPerms_iff] at hσ; obtain ⟨τ, hτ⟩ := exists_appendLast_eq σ
      refine ⟨(τ, σ (Fin.last (2 * m + 1))), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hτ⟩
      rw [mem_uuddPerms_iff, ← isUpUpOrDownDown_appendLast_odd_iff, hτ]; exact hσ
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

private lemma card_uuddPerms_two_mul_eq_two_mul_filter {n : ℕ} (hn : 1 ≤ n) :
    uuddCount (2 * n) =
      2 * ((uuddPerms (2 * n)).filter
        (fun τ ↦ τ ⟨2 * n - 2, by omega⟩ < τ ⟨2 * n - 1, by omega⟩)).card := by
  let Uup : Finset (Equiv.Perm (Fin (2 * n))) :=
    (uuddPerms (2 * n)).filter fun τ ↦ τ ⟨2 * n - 2, by omega⟩ < τ ⟨2 * n - 1, by omega⟩
  let Udn : Finset (Equiv.Perm (Fin (2 * n))) :=
    (uuddPerms (2 * n)).filter fun τ ↦ τ ⟨2 * n - 1, by omega⟩ < τ ⟨2 * n - 2, by omega⟩
  have hunion : Uup ∪ Udn = uuddPerms (2 * n) := by
    ext τ; simp only [Uup, Udn, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
    have hne : τ ⟨2 * n - 2, by omega⟩ ≠ τ ⟨2 * n - 1, by omega⟩ := fun heq ↦ by
      have hinj := congrArg Fin.val (τ.injective heq); dsimp only at hinj; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> [exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, hgt⟩]
  have hdisj : Disjoint Uup Udn := by
    rw [Finset.disjoint_left]; intro τ h1 h2
    simp only [Uup, Udn, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  have hrev_uudd : ∀ τ : Equiv.Perm (Fin (2 * n)),
      IsUpUpOrDownDown ((Fin.revPerm : Equiv.Perm (Fin (2 * n))) * τ) ↔ IsUpUpOrDownDown τ :=
    fun τ ↦ by
    rw [isUpUpOrDownDown_def, isUpUpOrDownDown_def,
      show ⇑((Fin.revPerm : Equiv.Perm (Fin (2 * n))) * τ) = Fin.rev ∘ ⇑τ from by
        ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]]
    exact isUpUpOrDownDownSeq_comp_strictAnti (fun _ _ h ↦ Fin.rev_lt_rev.mpr h) τ.injective
  have hcard_eq : Uup.card = Udn.card := by
    refine Finset.card_bij (fun τ _ ↦ (Fin.revPerm : Equiv.Perm (Fin (2 * n))) * τ) ?_ ?_ ?_
    · intro τ hτ; simp only [Uup, Udn, Finset.mem_filter, mem_uuddPerms_iff] at hτ ⊢
      exact ⟨(hrev_uudd τ).mpr hτ.1, by
        simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using hτ.2⟩
    · intro _ _ _ _ heq; exact mul_left_cancel heq
    · intro σ hσ; simp only [Udn, Finset.mem_filter, mem_uuddPerms_iff] at hσ
      refine ⟨Fin.revPerm * σ, ?_, by
        ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]⟩
      simp only [Uup, Finset.mem_filter, mem_uuddPerms_iff]
      exact ⟨(hrev_uudd σ).mpr hσ.1, by
        simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using hσ.2⟩
  conv_lhs =>
    rw [uuddCount_def, ← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, ← two_mul]

private lemma isUpUpOrDownDown_appendLast_last_iff {n : ℕ} (hn : 1 ≤ n)
    (τ : Equiv.Perm (Fin (2 * n))) :
    IsUpUpOrDownDown (appendLast τ (Fin.last (2 * n))) ↔
      IsUpUpOrDownDown τ ∧ τ ⟨2 * n - 2, by omega⟩ < τ ⟨2 * n - 1, by omega⟩ := by
  have hlast_step :
      (appendLast τ (Fin.last (2 * n)) ⟨2 * (n - 1), by omega⟩ <
          appendLast τ (Fin.last (2 * n)) ⟨2 * (n - 1) + 1, by omega⟩ ↔
        appendLast τ (Fin.last (2 * n)) ⟨2 * (n - 1) + 1, by omega⟩ <
          appendLast τ (Fin.last (2 * n)) ⟨2 * (n - 1) + 2, by omega⟩) ↔
      τ ⟨2 * n - 2, by omega⟩ < τ ⟨2 * n - 1, by omega⟩ := by
    rw [appendLast_lt _ _ (by dsimp; omega), appendLast_lt _ _ (by dsimp; omega),
      show (⟨2 * (n - 1) + 2, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) from
        Fin.ext (by simp; omega),
      appendLast_last, Fin.succAbove_last, Fin.castSucc_lt_castSucc_iff,
      show (⟨2 * (n - 1), _⟩ : Fin (2 * n)) = ⟨2 * n - 2, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨2 * (n - 1) + 1, _⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
    exact ⟨fun h ↦ h.mpr (Fin.castSucc_lt_last _), fun h ↦ iff_of_true h (Fin.castSucc_lt_last _)⟩
  have hprefix :
      (∀ i, ∀ hi : 2 * i + 2 < 2 * n,
        appendLast τ (Fin.last (2 * n)) ⟨2 * i, by omega⟩ <
          appendLast τ (Fin.last (2 * n)) ⟨2 * i + 1, by omega⟩ ↔
        appendLast τ (Fin.last (2 * n)) ⟨2 * i + 1, by omega⟩ <
          appendLast τ (Fin.last (2 * n)) ⟨2 * i + 2, by omega⟩) ↔
      IsUpUpOrDownDown τ := by
    rw [isUpUpOrDownDown_iff]; refine forall₂_congr fun i hi ↦ ?_
    rw [appendLast_lt _ _ (by dsimp; omega), appendLast_lt _ _ (by dsimp; omega),
      appendLast_lt _ _ (by dsimp; omega), Fin.succAbove_last, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_lt_castSucc_iff]
  rw [isUpUpOrDownDown_iff, ← hprefix, ← hlast_step]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (by omega), by simpa using h (n - 1) (by omega)⟩,
    fun ⟨h1, h2⟩ i hi ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le (show 2 * i + 2 ≤ 2 * n by omega) with hlt | heq
  · exact h1 i hlt
  · obtain rfl : i = n - 1 := by omega
    exact h2

private lemma p_diag_eq_card_filter {n : ℕ} (hn : 1 ≤ n) :
    p n (n : ℤ) =
      ((uuddPerms (2 * n)).filter
        (fun τ ↦ τ ⟨2 * n - 2, by omega⟩ < τ ⟨2 * n - 1, by omega⟩)).card := by
  rw [p_eq_card_uuddPerms_filter]; symm
  refine Finset.card_bij (fun τ _ ↦ appendLast τ (Fin.last (2 * n))) ?_ ?_ ?_
  · intro τ hτ; simp only [Finset.mem_filter, mem_uuddPerms_iff] at hτ ⊢
    refine ⟨(isUpUpOrDownDown_appendLast_last_iff hn τ).mpr hτ, ?_⟩
    rw [appendLast_last]; simp [Fin.val_last]; omega
  · intro _ _ _ _ heq; exact (appendLast_injective heq).1
  · intro σ hσ; simp only [Finset.mem_filter, mem_uuddPerms_iff] at hσ
    have hlast : σ (Fin.last (2 * n)) = Fin.last (2 * n) := by
      apply Fin.ext; simp only [Fin.val_last]; omega
    obtain ⟨τ, hτ⟩ := exists_appendLast_eq σ; rw [hlast] at hτ
    refine ⟨τ, ?_, hτ⟩; simp only [Finset.mem_filter, mem_uuddPerms_iff]
    rw [← hτ] at hσ; exact (isUpUpOrDownDown_appendLast_last_iff hn τ).mp hσ.1

/-- Removing the final `n` from a centered up-up-or-down-down permutation of `{-n, …, n}` ending
at `n` leaves an up-up-or-down-down permutation of length `2 * n` ending with an up, and pairing
with negation gives `uuddCount (2 * n) = 2 * p n n` for `1 ≤ n` (`L303`). -/
theorem uuddCount_even_eq_two_mul_p_diag {n : ℕ} (hn : 1 ≤ n) :
    uuddCount (2 * n) = 2 * p n n := by
  rw [card_uuddPerms_two_mul_eq_two_mul_filter hn, p_diag_eq_card_filter hn]

/-- Boundary-diagonal identity `2 * p (n + 1) (n + 1) = (2 * n + 2) * uuddCount (2 * n + 1)`. -/
theorem two_mul_p_succ_diag (n : ℕ) :
    2 * p (n + 1) (n + 1) = (2 * n + 2) * uuddCount (2 * n + 1) := by
  have h1 := uuddCount_even_eq_two_mul_p_diag (n := n + 1) (by omega)
  have h2 := uuddCount_even_eq_two_mul_mul (n := n + 1) (by omega)
  rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega] at h1
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at h2
  rw [← h1, h2]; ring

/-- Diagonal count formula `p (n + 1) (n + 1) = (n + 1) * uuddCount (2 * n + 1)`. -/
theorem p_succ_diag_eq (n : ℕ) :
    p (n + 1) (n + 1) = (n + 1) * uuddCount (2 * n + 1) := by
  have h := two_mul_p_succ_diag n
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, mul_assoc] at h
  omega

end CombinatorialIdentities

/-! ### Diagonal EGF and `\eqref{e-1var}` (`L297-L302`) -/

section DiagonalEGF

private lemma hasSubst_X_zero {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) :=
  MvPowerSeries.HasSubst.X_zero (i := ())

private lemma constantCoeff_cosh_rescale (R : Type*) [CommRing R] [Algebra ℚ R] (s : R) :
    PowerSeries.constantCoeff ((PowerSeries.cosh R).rescale s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_cosh]

private lemma constantCoeff_sinh_cosh_denom (R : Type*) [CommRing R] [Algebra ℚ R] (s : R) :
    PowerSeries.constantCoeff
      ((PowerSeries.cosh R).rescale s - s • PowerSeries.X * (PowerSeries.sinh R).rescale s) =
      1 := by
  rw [map_sub, map_mul, constantCoeff_cosh_rescale,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul, PowerSeries.coeff_X,
    ite_eq_right (by omega), smul_zero, zero_mul, sub_zero]

private lemma subst_X_zero_subst_smul {R : Type*} [CommRing R] (s : R)
    (u : MvPowerSeries (Fin 2) R) (hu0 : MvPowerSeries.constantCoeff u = 0)
    (hu : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) u =
      s • PowerSeries.X)
    (f : PowerSeries R) :
    MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) (f.subst u) =
      f.rescale s := by
  rw [MvPowerSeries.subst_powerSeriesSubst hasSubst_X_zero
    (PowerSeries.HasSubst.of_constantCoeff_zero hu0), hu, PowerSeries.rescale_eq_subst]

/-- The diagonal exponential generating function $\sum_{n=0}^\infty p_n(n) \frac{x^{2n}}{(2n)!}$
over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def pDiagEGF (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.egf (fun i ↦ if Even i then (p (i / 2) (i / 2 : ℤ) : R) else 0)

/-- Definitional formula for `pDiagEGF`. -/
theorem pDiagEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    pDiagEGF R =
      PowerSeries.egf (fun i ↦ if Even i then (p (i / 2) (i / 2 : ℤ) : R) else 0) := (rfl)

/-- Coefficient extraction for `pDiagEGF R`. -/
@[simp, grind =]
theorem coeff_pDiagEGF (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) :
    PowerSeries.coeff i (pDiagEGF R) =
      if Even i then algebraMap ℚ R (1 / (i ! : ℚ)) * (p (i / 2) (i / 2 : ℤ) : R) else 0 := by
  rw [pDiagEGF_def, PowerSeries.coeff_egf]; split_ifs <;> simp

/-- Even-degree coefficient of `pDiagEGF R`: $[x^{2n}] P_0(x, 0) = p_n(n) / (2n)!$. -/
theorem coeff_pDiagEGF_two_mul (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff (2 * n) (pDiagEGF R) =
      algebraMap ℚ R (1 / ((2 * n)! : ℚ)) * (p n n : R) := by
  rw [coeff_pDiagEGF, ite_eq_left (even_two_mul n), show (2 * n) / 2 = n by omega,
    show ((2 * n : ℕ) : ℤ) / 2 = (n : ℤ) by omega]

/-- Odd-degree coefficient of `pDiagEGF R` vanishes. -/
theorem coeff_pDiagEGF_two_mul_add_one (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (pDiagEGF R) = 0 := by
  rw [coeff_pDiagEGF, ite_eq_right (Nat.not_even_two_mul_add_one n)]

/-- Setting $y = 0$ in the bivariate EGF `pEGF R` yields `pDiagEGF R` (`L297-L300`). -/
theorem subst_X_zero_pEGF_eq_pDiagEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.subst ![PowerSeries.X, 0] (pEGF R) = pDiagEGF R := by
  rw [pEGF_def, subst_X_zero_egf2D, pDiagEGF_def]; congr 1; funext i; simp [pArray_apply]

/-- **Equation `\eqref{e-1var}` (multiplicative form)**: for any commutative
$\mathbb{Q}$-algebra $R$ and any $s \in R$ with $2 s^2 = 1$,
$(\cosh(s x) - s x \sinh(s x)) \sum_{n \ge 0} p_n(n) \frac{x^{2n}}{(2n)!} = \cosh(s x)$. -/
theorem pDiagEGF_mul_denom (R : Type*) [CommRing R] [Algebra ℚ R] {s : R} (hs : 2 * s ^ 2 = 1) :
    ((PowerSeries.cosh R).rescale s - s • PowerSeries.X * (PowerSeries.sinh R).rescale s) *
      pDiagEGF R = (PowerSeries.cosh R).rescale s := by
  have h := congrArg (MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R))
    (pEGF_mul_denom R hs)
  have hadd : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)
      ((s • (MvPowerSeries.X 0 + MvPowerSeries.X 1)) : MvPowerSeries (Fin 2) R) =
      s • PowerSeries.X := by
    rw [MvPowerSeries.subst_smul hasSubst_X_zero, MvPowerSeries.subst_add hasSubst_X_zero,
      MvPowerSeries.subst_X hasSubst_X_zero, MvPowerSeries.subst_X hasSubst_X_zero]; simp
  have hsub : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)
      ((s • (MvPowerSeries.X 0 - MvPowerSeries.X 1)) : MvPowerSeries (Fin 2) R) =
      s • PowerSeries.X := by
    rw [MvPowerSeries.subst_smul hasSubst_X_zero, MvPowerSeries.subst_sub hasSubst_X_zero,
      MvPowerSeries.subst_X hasSubst_X_zero, MvPowerSeries.subst_X hasSubst_X_zero]; simp
  rw [MvPowerSeries.subst_mul hasSubst_X_zero, MvPowerSeries.subst_sub hasSubst_X_zero,
    MvPowerSeries.subst_mul hasSubst_X_zero, hadd,
    subst_X_zero_subst_smul s _ (by simp) hadd, subst_X_zero_subst_smul s _ (by simp) hadd,
    subst_X_zero_subst_smul s _ (by simp) hsub, subst_X_zero_pEGF_eq_pDiagEGF] at h
  exact h

/-- The denominator $\cosh(s x) - s x \sinh(s x)$ is a unit in `PowerSeries R` for all $s \in R$.
-/
theorem isUnit_pDiagEGF_denom (R : Type*) [CommRing R] [Algebra ℚ R] (s : R) :
    IsUnit
      ((PowerSeries.cosh R).rescale s - s • PowerSeries.X * (PowerSeries.sinh R).rescale s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_sinh_cosh_denom]; exact isUnit_one

/-- **Equation `\eqref{e-1var}` (unit-inverse form)** over any commutative $\mathbb{Q}$-algebra
$R$ for any $s \in R$ with $2 s^2 = 1$. -/
theorem pDiagEGF_eq_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R] {s : R} (hs : 2 * s ^ 2 = 1) :
    pDiagEGF R =
      (PowerSeries.cosh R).rescale s *
        Ring.inverse ((PowerSeries.cosh R).rescale s -
          s • PowerSeries.X * (PowerSeries.sinh R).rescale s) := by
  rw [← Ring.inverse_mul_cancel_left _ (pDiagEGF R) (isUnit_pDiagEGF_denom R s),
    pDiagEGF_mul_denom R hs, mul_comm]

/-- **Equation `\eqref{e-1var}` (field-inverse form)** over a field $K$ of characteristic $0$
for any $s \in K$ with $2 s^2 = 1$. -/
theorem pDiagEGF_eq_div (K : Type*) [Field K] [Algebra ℚ K] {s : K} (hs : 2 * s ^ 2 = 1) :
    pDiagEGF K =
      (PowerSeries.cosh K).rescale s *
        ((PowerSeries.cosh K).rescale s - s • PowerSeries.X * (PowerSeries.sinh K).rescale s)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq
    (by rw [constantCoeff_sinh_cosh_denom]; exact one_ne_zero)).mpr
    (by rw [mul_comm]; exact pDiagEGF_mul_denom K hs)

/-- **Equation `\eqref{e-1var}` (real specialization)** with $s = (\sqrt{2})^{-1}$ over
$\mathbb{R}$. -/
theorem pDiagEGF_real_eq_div :
    pDiagEGF ℝ =
      (PowerSeries.cosh ℝ).rescale (Real.sqrt 2)⁻¹ *
        ((PowerSeries.cosh ℝ).rescale (Real.sqrt 2)⁻¹ -
          (Real.sqrt 2)⁻¹ • PowerSeries.X * (PowerSeries.sinh ℝ).rescale (Real.sqrt 2)⁻¹)⁻¹ :=
  pDiagEGF_eq_div ℝ (by rw [inv_pow, Real.sq_sqrt (by norm_num), mul_inv_cancel₀ (by norm_num)])

end DiagonalEGF

/-! ### Univariate EGFs `uuddEGF`, `uuddEvenEGF`, and `\eqref{e-0}` (`L57-L63`, `L303-L304`) -/

section UnivariateEGFs

/-- Univariate exponential generating function $\sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!}$
for odd-length up-up-or-down-down permutations (`L59`). -/
noncomputable def uuddEGF (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.egf (fun m ↦ if Odd m then (uuddCount m : R) else 0)

/-- Definitional formula for `uuddEGF`. -/
theorem uuddEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    uuddEGF R = PowerSeries.egf (fun m ↦ if Odd m then (uuddCount m : R) else 0) := (rfl)

/-- Coefficient extraction for `uuddEGF R`. -/
@[simp, grind =]
theorem coeff_uuddEGF (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    PowerSeries.coeff m (uuddEGF R) =
      if Odd m then algebraMap ℚ R (1 / (m ! : ℚ)) * (uuddCount m : R) else 0 := by
  rw [uuddEGF_def, PowerSeries.coeff_egf]; split_ifs <;> simp

/-- Even-degree coefficient of `uuddEGF R` vanishes. -/
theorem coeff_uuddEGF_two_mul (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff (2 * n) (uuddEGF R) = 0 := by
  rw [coeff_uuddEGF, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul n))]

/-- Odd-degree coefficient of `uuddEGF R`: $[x^{2n+1}] \mathrm{uuddEGF} = U_n / (2n+1)!$. -/
theorem coeff_uuddEGF_two_mul_add_one (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (uuddEGF R) =
      algebraMap ℚ R (1 / ((2 * n + 1)! : ℚ)) * (uuddCount (2 * n + 1) : R) := by
  rw [coeff_uuddEGF, ite_eq_left (odd_two_mul_add_one n)]

/-- Scaled coefficient `(2n + 1)! * coeff (2n + 1) (uuddEGF R) = uuddCount (2n + 1)`. -/
theorem factorial_mul_coeff_uuddEGF_two_mul_add_one (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    (((2 * n + 1)! : ℕ) : R) * PowerSeries.coeff (2 * n + 1) (uuddEGF R) =
      (uuddCount (2 * n + 1) : R) := by
  rw [coeff_uuddEGF_two_mul_add_one, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one, one_mul]

/-- Univariate exponential generating function $\sum_{n=1}^\infty W_n \frac{x^{2n}}{(2n)!}$ for
positive even-length up-up-or-down-down permutations (`L63`, `L303`). -/
noncomputable def uuddEvenEGF (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.egf (fun m ↦ if Even m ∧ 0 < m then (uuddCount m : R) else 0)

/-- Definitional formula for `uuddEvenEGF`. -/
theorem uuddEvenEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    uuddEvenEGF R =
      PowerSeries.egf (fun m ↦ if Even m ∧ 0 < m then (uuddCount m : R) else 0) := (rfl)

/-- Coefficient extraction for `uuddEvenEGF R`. -/
@[simp, grind =]
theorem coeff_uuddEvenEGF (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    PowerSeries.coeff m (uuddEvenEGF R) =
      if Even m ∧ 0 < m then algebraMap ℚ R (1 / (m ! : ℚ)) * (uuddCount m : R) else 0 := by
  rw [uuddEvenEGF_def, PowerSeries.coeff_egf]; split_ifs <;> simp

/-- Subtracting `1` from `pDiagEGF R` and multiplying by `2` yields `uuddEvenEGF R` (`L303`). -/
theorem two_mul_pDiagEGF_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    (2 : R) • (pDiagEGF R - 1) = uuddEvenEGF R := by
  ext m
  rw [PowerSeries.coeff_smul, map_sub, coeff_pDiagEGF, coeff_uuddEvenEGF, PowerSeries.coeff_one]
  rcases m with _ | k
  · simp [p_zero_zero]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.succ_pos, and_true]
    rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ho
    · rcases r with _ | n
      · omega
      · rw [ite_eq_left ⟨n + 1, hr⟩, ite_eq_left ⟨n + 1, hr⟩]
        have hdiag := congrArg (Nat.cast (R := R))
          (uuddCount_even_eq_two_mul_p_diag (n := n + 1) (by omega))
        push_cast at hdiag
        rw [show k + 1 = 2 * (n + 1) by omega, show (2 * (n + 1)) / 2 = n + 1 by omega,
          show ((2 * (n + 1) : ℕ) : ℤ) / 2 = (n : ℤ) + 1 by omega, hdiag]
        simp only [smul_eq_mul]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),
        ite_eq_right (Nat.not_even_iff_odd.mpr ho), smul_zero]

/-- Relation $W_n = 2 n U_n$ at the level of generating functions: `uuddEvenEGF R = X * uuddEGF R`
(`L63`, `L303`). -/
theorem uuddEvenEGF_eq_X_mul_uuddEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    uuddEvenEGF R = PowerSeries.X * uuddEGF R := by
  ext m; cases m with
  | zero => simp
  | succ k =>
    rw [coeff_uuddEvenEGF, PowerSeries.coeff_succ_X_mul, coeff_uuddEGF]
    rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ho
    · rcases r with _ | n
      · omega
      · have hk1 : k + 1 = 2 * (n + 1) := by omega
        have hk : k = 2 * n + 1 := by omega
        rw [ite_eq_left ⟨⟨n + 1, hr⟩, Nat.succ_pos k⟩, ite_eq_left ⟨n, hk⟩]
        have hmul := congrArg (Nat.cast (R := R))
          (uuddCount_even_eq_two_mul_mul (n := n + 1) (by omega))
        rw [show 2 * (n + 1) - 1 = k by omega] at hmul; push_cast at hmul; rw [hk1, hmul]
        have hq : (1 / ((2 * (n + 1))! : ℚ)) * ((2 * (n + 1) : ℕ) : ℚ) = 1 / (k ! : ℚ) := by
          rw [show ((2 * (n + 1))! : ℚ) = ((2 * (n + 1) : ℕ) : ℚ) * (k ! : ℚ) from by
            rw [← hk1]; exact_mod_cast Nat.factorial_succ k]
          have : ((2 * (n + 1) : ℕ) : ℚ) ≠ 0 := by positivity
          have : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          field_simp
        have hqR := congrArg (algebraMap ℚ R) hq; rw [map_mul, map_natCast] at hqR
        calc algebraMap ℚ R (1 / ((2 * (n + 1))! : ℚ)) *
              ((2 * ((n : R) + 1)) * (uuddCount k : R)) =
              (algebraMap ℚ R (1 / ((2 * (n + 1))! : ℚ)) * ((2 * (n + 1) : ℕ) : R)) *
                (uuddCount k : R) := by push_cast; ring
          _ = algebraMap ℚ R (1 / (k ! : ℚ)) * (uuddCount k : R) := by rw [hqR]
    · obtain ⟨r, hr⟩ := ho
      rw [ite_eq_right (fun h ↦ Nat.not_even_iff_odd.mpr ⟨r, hr⟩ h.1),
        ite_eq_right (Nat.not_odd_iff_even.mpr ⟨r, by omega⟩)]

private lemma cancel_X_mul {R : Type*} [CommRing R] {f g : PowerSeries R}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n; simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h

/-- **Main Theorem `\eqref{e-0}` (`sinh`/`cosh` multiplicative form)** (`L60`, `L303-L304`):
for any commutative $\mathbb{Q}$-algebra $R$ and any $s \in R$ with $2 s^2 = 1$,
$$(\cosh(s x) - s x \sinh(s x)) \sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!} =
  2 s \sinh(s x).$$ -/
theorem uuddEGF_mul_sinh_cosh_denom (R : Type*) [CommRing R] [Algebra ℚ R] {s : R}
    (hs : 2 * s ^ 2 = 1) :
    ((PowerSeries.cosh R).rescale s - s • PowerSeries.X * (PowerSeries.sinh R).rescale s) *
      uuddEGF R = (2 • s) • (PowerSeries.sinh R).rescale s := by
  set C : PowerSeries R := (PowerSeries.cosh R).rescale s
  set S : PowerSeries R := (PowerSeries.sinh R).rescale s
  set D : PowerSeries R := C - s • PowerSeries.X * S
  have hdiag : D * (pDiagEGF R - 1) = s • PowerSeries.X * S := by
    have h1 := pDiagEGF_mul_denom R hs; change D * pDiagEGF R = C at h1
    rw [mul_sub, mul_one, h1]; dsimp only [D]; abel
  have h2 := congrArg ((2 : R) • ·) hdiag
  rw [← mul_smul_comm, two_mul_pDiagEGF_sub_one, uuddEvenEGF_eq_X_mul_uuddEGF,
    ← mul_assoc, mul_comm D PowerSeries.X, mul_assoc,
    show (2 : R) • (s • PowerSeries.X * S) = PowerSeries.X * ((2 • s) • S) from by
      rw [two_nsmul s, ← two_mul, smul_mul_assoc, ← smul_assoc, smul_eq_mul,
        ← mul_smul_comm]] at h2
  exact cancel_X_mul h2

/-- **Main Theorem `\eqref{e-0}` (`sinh`/`cosh` unit-inverse form)** over any commutative
$\mathbb{Q}$-algebra $R$ for any $s \in R$ with $2 s^2 = 1$. -/
theorem uuddEGF_eq_mul_inv_sinh_cosh (R : Type*) [CommRing R] [Algebra ℚ R] {s : R}
    (hs : 2 * s ^ 2 = 1) :
    uuddEGF R =
      (2 • s) • (PowerSeries.sinh R).rescale s *
        Ring.inverse ((PowerSeries.cosh R).rescale s -
          s • PowerSeries.X * (PowerSeries.sinh R).rescale s) := by
  rw [← Ring.inverse_mul_cancel_left _ (uuddEGF R) (isUnit_pDiagEGF_denom R s),
    uuddEGF_mul_sinh_cosh_denom R hs, mul_comm]

/-- **Main Theorem `\eqref{e-0}` (`sinh`/`cosh` field-inverse form)** over a field $K$ of
characteristic $0$ for any $s \in K$ with $2 s^2 = 1$. -/
theorem uuddEGF_eq_div_sinh_cosh (K : Type*) [Field K] [Algebra ℚ K] {s : K}
    (hs : 2 * s ^ 2 = 1) :
    uuddEGF K =
      (2 • s) • (PowerSeries.sinh K).rescale s *
        ((PowerSeries.cosh K).rescale s - s • PowerSeries.X * (PowerSeries.sinh K).rescale s)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq
    (by rw [constantCoeff_sinh_cosh_denom]; exact one_ne_zero)).mpr
    (by rw [mul_comm]; exact uuddEGF_mul_sinh_cosh_denom K hs)

private lemma two_smul_inv_sqrt_two : 2 • (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
  rw [two_nsmul, ← two_mul]; nth_rw 1 [← Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- **Main Theorem `\eqref{e-0}` (`sinh`/`cosh` real specialization)** (`L60`):
$\sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!} =
\frac{\sqrt{2}\sinh(x/\sqrt{2})}{\cosh(x/\sqrt{2}) - (x/\sqrt{2})\sinh(x/\sqrt{2})}$. -/
theorem uuddEGF_real_eq_div_sinh_cosh :
    uuddEGF ℝ =
      Real.sqrt 2 • (PowerSeries.sinh ℝ).rescale (Real.sqrt 2)⁻¹ *
        ((PowerSeries.cosh ℝ).rescale (Real.sqrt 2)⁻¹ -
          (Real.sqrt 2)⁻¹ • PowerSeries.X * (PowerSeries.sinh ℝ).rescale (Real.sqrt 2)⁻¹)⁻¹ := by
  have h := uuddEGF_eq_div_sinh_cosh ℝ (s := (Real.sqrt 2)⁻¹)
    (by rw [inv_pow, Real.sq_sqrt (by norm_num), mul_inv_cancel₀ (by norm_num)])
  rwa [two_smul_inv_sqrt_two] at h

/-- Formal hyperbolic tangent power series `tanh(X) = sinh(X) * cosh(X)⁻¹` over any commutative
`ℚ`-algebra `R`, realized as `PowerSeries.sinh R * PowerSeries.euler R`. -/
noncomputable def _root_.PowerSeries.tanh (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.sinh R * PowerSeries.euler R

private lemma cosh_mul_tanh (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.cosh R * PowerSeries.tanh R = PowerSeries.sinh R := by
  rw [PowerSeries.tanh, ← mul_assoc, mul_comm (PowerSeries.cosh R), mul_assoc,
    PowerSeries.cosh_mul_euler, mul_one]

private lemma constantCoeff_tanh_denom (R : Type*) [CommRing R] [Algebra ℚ R] (s : R) :
    PowerSeries.constantCoeff (1 - s • PowerSeries.X * (PowerSeries.tanh R).rescale s) = 1 := by
  rw [map_sub, map_one, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_smul, PowerSeries.coeff_X, ite_eq_right (by omega), smul_zero, zero_mul,
    sub_zero]

private lemma isUnit_tanh_denom (R : Type*) [CommRing R] [Algebra ℚ R] (s : R) :
    IsUnit (1 - s • PowerSeries.X * (PowerSeries.tanh R).rescale s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_tanh_denom]; exact isUnit_one

/-- **Main Theorem `\eqref{e-0}` (`tanh` multiplicative form)** (`L60`):
for any commutative $\mathbb{Q}$-algebra $R$ and any $s \in R$ with $2 s^2 = 1$,
$(1 - s x \tanh(s x)) \sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!} = 2 s \tanh(s x)$. -/
theorem uuddEGF_mul_tanh_denom (R : Type*) [CommRing R] [Algebra ℚ R] {s : R}
    (hs : 2 * s ^ 2 = 1) :
    (1 - s • PowerSeries.X * (PowerSeries.tanh R).rescale s) * uuddEGF R =
      (2 • s) • (PowerSeries.tanh R).rescale s := by
  have hcosh_unit : IsUnit ((PowerSeries.cosh R).rescale s) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_cosh_rescale]; exact isUnit_one
  have hct : (PowerSeries.cosh R).rescale s * (PowerSeries.tanh R).rescale s =
      (PowerSeries.sinh R).rescale s := by rw [← map_mul, cosh_mul_tanh]
  have hmain := uuddEGF_mul_sinh_cosh_denom R hs
  rw [← hct] at hmain
  refine hcosh_unit.mul_left_cancel ?_
  calc (PowerSeries.cosh R).rescale s *
        ((1 - s • PowerSeries.X * (PowerSeries.tanh R).rescale s) * uuddEGF R) =
        ((PowerSeries.cosh R).rescale s - s • PowerSeries.X *
          ((PowerSeries.cosh R).rescale s * (PowerSeries.tanh R).rescale s)) * uuddEGF R := by
        ring
    _ = (2 • s) • ((PowerSeries.cosh R).rescale s * (PowerSeries.tanh R).rescale s) := hmain
    _ = (PowerSeries.cosh R).rescale s * ((2 • s) • (PowerSeries.tanh R).rescale s) := by
        rw [mul_smul_comm]

/-- **Main Theorem `\eqref{e-0}` (`tanh` unit-inverse form)** over any commutative
$\mathbb{Q}$-algebra $R$ for any $s \in R$ with $2 s^2 = 1$. -/
theorem uuddEGF_eq_mul_inv_tanh (R : Type*) [CommRing R] [Algebra ℚ R] {s : R}
    (hs : 2 * s ^ 2 = 1) :
    uuddEGF R =
      (2 • s) • (PowerSeries.tanh R).rescale s *
        Ring.inverse (1 - s • PowerSeries.X * (PowerSeries.tanh R).rescale s) := by
  rw [← Ring.inverse_mul_cancel_left _ (uuddEGF R) (isUnit_tanh_denom R s),
    uuddEGF_mul_tanh_denom R hs, mul_comm]

/-- **Main Theorem `\eqref{e-0}` (`tanh` field-inverse form)** over a field $K$ of
characteristic $0$ for any $s \in K$ with $2 s^2 = 1$. -/
theorem uuddEGF_eq_div_tanh (K : Type*) [Field K] [Algebra ℚ K] {s : K} (hs : 2 * s ^ 2 = 1) :
    uuddEGF K =
      (2 • s) • (PowerSeries.tanh K).rescale s *
        (1 - s • PowerSeries.X * (PowerSeries.tanh K).rescale s)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by rw [constantCoeff_tanh_denom]; exact one_ne_zero)).mpr
    (by rw [mul_comm]; exact uuddEGF_mul_tanh_denom K hs)

/-- **Main Theorem `\eqref{e-0}` (`tanh` real specialization)** (`L60`):
$\sum_{n=0}^\infty U_n \frac{x^{2n+1}}{(2n+1)!} =
\frac{\sqrt{2}\tanh(x/\sqrt{2})}{1 - (x/\sqrt{2})\tanh(x/\sqrt{2})}$. -/
theorem uuddEGF_real_eq_div_tanh :
    uuddEGF ℝ =
      Real.sqrt 2 • (PowerSeries.tanh ℝ).rescale (Real.sqrt 2)⁻¹ *
        (1 - (Real.sqrt 2)⁻¹ • PowerSeries.X *
          (PowerSeries.tanh ℝ).rescale (Real.sqrt 2)⁻¹)⁻¹ := by
  have h := uuddEGF_eq_div_tanh ℝ (s := (Real.sqrt 2)⁻¹)
    (by rw [inv_pow, Real.sq_sqrt (by norm_num), mul_inv_cancel₀ (by norm_num)])
  rwa [two_smul_inv_sqrt_two] at h

/-- **Generating function for `W_n` (`sinh`/`cosh` form)** (`L63`): `uuddEvenEGF K` is `X` times
`\eqref{e-0}`. -/
theorem uuddEvenEGF_eq_X_mul_div_sinh_cosh (K : Type*) [Field K] [Algebra ℚ K] {s : K}
    (hs : 2 * s ^ 2 = 1) :
    uuddEvenEGF K =
      PowerSeries.X *
        ((2 • s) • (PowerSeries.sinh K).rescale s *
          ((PowerSeries.cosh K).rescale s -
            s • PowerSeries.X * (PowerSeries.sinh K).rescale s)⁻¹) := by
  rw [uuddEvenEGF_eq_X_mul_uuddEGF, uuddEGF_eq_div_sinh_cosh K hs]

/-- **Generating function for `W_n` (`tanh` form)** (`L63`): `uuddEvenEGF K` is `X` times
`\eqref{e-0}`. -/
theorem uuddEvenEGF_eq_X_mul_div_tanh (K : Type*) [Field K] [Algebra ℚ K] {s : K}
    (hs : 2 * s ^ 2 = 1) :
    uuddEvenEGF K =
      PowerSeries.X *
        ((2 • s) • (PowerSeries.tanh K).rescale s *
          (1 - s • PowerSeries.X * (PowerSeries.tanh K).rescale s)⁻¹) := by
  rw [uuddEvenEGF_eq_X_mul_uuddEGF, uuddEGF_eq_div_tanh K hs]

end UnivariateEGFs

/-! ### Small Coefficient Computations and Section 1 Typographical Witnesses (`L53-L61`) -/

section SmallCoefficientsAndErrata

private lemma sum_Icc_neg_self (n : ℕ) (f : ℤ → ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, f j =
      f 0 + ∑ j ∈ Finset.Icc (1 : ℤ) n, (f (-j) + f j) := by
  have hsplit : Finset.Icc (-(n : ℤ)) n =
      insert 0 (Finset.Icc (-(n : ℤ)) (-1) ∪ Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(n : ℤ)) (-1)) (Finset.Icc (1 : ℤ) n) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hnot0 : (0 : ℤ) ∉ Finset.Icc (-(n : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) n := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot0, Finset.sum_union hdisj]
  have hneg : ∑ j ∈ Finset.Icc (-(n : ℤ)) (-1), f j = ∑ j ∈ Finset.Icc (1 : ℤ) n, f (-j) :=
    Finset.sum_bij (fun j _ ↦ -j)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun j hj ↦ ⟨-j, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), neg_neg j⟩)
      fun _ _ ↦ by simp
  rw [hneg, Finset.sum_add_distrib]

private lemma p_succ_eq_sum_pos (n : ℕ) {k : ℤ} (hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1) :
    p (n + 1) k = k.natAbs * p n 0 +
      ∑ j ∈ Finset.Icc (1 : ℤ) n, ((-j - k).natAbs + (j - k).natAbs) * p n j := by
  rw [p_succ_eq_sum n hk, sum_Icc_neg_self]; simp only [zero_sub, Int.natAbs_neg]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj; rw [p_neg n (by omega), Nat.add_mul]

private lemma sum_Icc_p_eq_pos (n : ℕ) :
    uuddCount (2 * n + 1) = p n 0 + 2 * ∑ j ∈ Finset.Icc (1 : ℤ) n, p n j := by
  rw [← sum_Icc_p_eq_uuddCount n, sum_Icc_neg_self, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj; rw [p_neg n (by omega), two_mul]

private lemma Icc_one_four : Finset.Icc (1 : ℤ) (4 : ℕ) = {1, 2, 3, 4} := by decide
private lemma Icc_one_five : Finset.Icc (1 : ℤ) (5 : ℕ) = {1, 2, 3, 4, 5} := by decide
private lemma Icc_one_six : Finset.Icc (1 : ℤ) (6 : ℕ) = {1, 2, 3, 4, 5, 6} := by decide

private lemma p_five_vals :
    p 5 0 = 13024 ∧ p 5 1 = 13432 ∧ p 5 2 = 14696 ∧
      p 5 3 = 16944 ∧ p 5 4 = 20416 ∧ p 5 5 = 25520 := by
  have hev : ∀ {k : ℤ}, -(5 : ℤ) ≤ k ∧ k ≤ 5 →
      p 5 k = 408 * k.natAbs + 428 * ((-1 - k).natAbs + (1 - k).natAbs) +
        492 * ((-2 - k).natAbs + (2 - k).natAbs) + 612 * ((-3 - k).natAbs + (3 - k).natAbs) +
        816 * ((-4 - k).natAbs + (4 - k).natAbs) := fun hk ↦ by
    rw [p_succ_eq_sum_pos 4 hk, Icc_one_four, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      p_four_zero, p_four_one, p_four_two, p_four_three, p_four_four]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hev (by omega)] <;> norm_num

/-- Total count `uuddCount 11 = 195040` (omitted in `\eqref{e-0}`, `L61`). -/
theorem uuddCount_eleven : uuddCount 11 = 195040 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := p_five_vals
  rw [show (11 : ℕ) = 2 * 5 + 1 by decide, sum_Icc_p_eq_pos 5, Icc_one_five,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3, h4, h5]
  norm_num

/-- Total count `uuddCount 13 = 10570416` (`L61`). -/
theorem uuddCount_thirteen : uuddCount 13 = 10570416 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := p_five_vals
  have hev : ∀ {k : ℤ}, -(6 : ℤ) ≤ k ∧ k ≤ 6 →
      p 6 k = 13024 * k.natAbs + 13432 * ((-1 - k).natAbs + (1 - k).natAbs) +
        14696 * ((-2 - k).natAbs + (2 - k).natAbs) +
        16944 * ((-3 - k).natAbs + (3 - k).natAbs) +
        20416 * ((-4 - k).natAbs + (4 - k).natAbs) +
        25520 * ((-5 - k).natAbs + (5 - k).natAbs) := fun hk ↦ by
    rw [p_succ_eq_sum_pos 5 hk, Icc_one_five, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h0, h1, h2, h3, h4, h5]
    ring
  rw [show (13 : ℕ) = 2 * 6 + 1 by decide, sum_Icc_p_eq_pos 6, Icc_one_six,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hev (by omega), hev (by omega), hev (by omega), hev (by omega), hev (by omega),
    hev (by omega), hev (by omega)]
  norm_num

/-- Scaled coefficients `(2n + 1)! * coeff (2n + 1) (uuddEGF ℚ)` for `n = 0, …, 6` (`L61`). -/
theorem uuddEGF_coeff_small :
    (List.range 7).map
        (fun n ↦ (((2 * n + 1)! : ℕ) : ℚ) * PowerSeries.coeff (2 * n + 1) (uuddEGF ℚ)) =
      [1, 2, 14, 204, 5104, 195040, 10570416] := by
  simp only [factorial_mul_coeff_uuddEGF_two_mul_add_one]
  norm_num [List.range_succ, uuddCount_one, uuddCount_three, uuddCount_five, uuddCount_seven,
    uuddCount_nine, uuddCount_eleven, uuddCount_thirteen]

/-- Errata witness (`L55`): the literal typo `$a_{i-1} > a_i < a_i$` in Section 1 fails to
characterize up-up-or-down-down permutations, since the permutation `(2, 0, 1)` in `Equiv.Perm
(Fin 3)` satisfies the literal condition vacuously yet is not up-up-or-down-down. -/
theorem literal_valley_typo_counterexample :
    ∃ σ : Equiv.Perm (Fin 3),
      ¬ IsUpUpOrDownDown σ ∧
        ∀ i : Fin 3,
          (σ.IsPeakAt i ∨
            (∃ (h1 : 0 < i.val) (h2 : i.val + 1 < 3),
              σ ⟨i.val - 1, by omega⟩ > σ i ∧ σ i < σ i)) →
          Odd (i.val + 1) := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 0 2, fun h ↦ ?_, fun i hi ↦ ?_⟩
  · have h0 := (isUpUpOrDownDown_iff _).mp h 0 (by omega)
    revert h0; decide
  · fin_cases i
    · decide
    · exfalso; rcases hi with hpk | ⟨_, _, _, hlt⟩
      · rw [Equiv.Perm.isPeakAt_iff] at hpk; revert hpk; decide
      · exact lt_irrefl _ hlt
    · decide

/-- Errata witness (`L53` vs `L59`): length-`2n-1` convention in the introduction differs by an
index shift from length-`2n+1` in `\eqref{e-0}`, already at `n = 1` (`1 ≠ 2`). -/
theorem uuddCount_index_shift_ne : uuddCount (2 * 1 - 1) ≠ uuddCount (2 * 1 + 1) := by
  rw [show 2 * 1 - 1 = 1 by decide, show 2 * 1 + 1 = 3 by decide, uuddCount_one, uuddCount_three]
  decide

/-- Errata witness (`L61`): the coefficient of `x^11 / 11!` in `\eqref{e-0}` is nonzero
(`195040`), confirming that the $x^{11}/11!$ term was omitted in the series display on `L61`. -/
theorem uuddCount_eleven_ne_zero : uuddCount 11 ≠ 0 := by rw [uuddCount_eleven]; decide

end SmallCoefficientsAndErrata

end Papers.arxiv_2411_16113
