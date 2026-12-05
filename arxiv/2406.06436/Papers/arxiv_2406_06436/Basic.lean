module

/- Source paper attribution (adapted work):
Title: On other two representations of the C-recursive integer sequences by terms in modular
arithmetic
Authors: Mihai Prunescu
Source: arXiv:2406.06436, https://arxiv.org/abs/2406.06436
Copyright: Copyright (c) 2024 Mihai Prunescu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Basic

/-!
# Foundational Definitions and Polynomials for C-Recursive Sequences

This module formalizes the foundational definitions for homogeneous linear recurrences and
C-recursive sequences over an arbitrary ring `R`, the associated monic recurrence polynomial
`B_s(X)` and reversed prefix polynomials `S_k(X)`, and the bridge to `LinearRecurrence R` over
commutative rings.

## Main declarations

* `IsHomogRecurrence`, `IsCRecursiveDeg`, `IsCRecursive`: homogeneous linear recurrence relations
  and C-recursive sequences over an arbitrary ring `R`.
* `recurrencePoly`, `revPrefixPoly`: the monic recurrence polynomial `B_s(X)` and reversed prefix
  polynomial `S_k(X)`.
* `ofCoeffRule`, `isHomogRecurrence_iff_isSolution`, `IsCRecursive.isCFinite`,
  `charPoly_ofCoeffRule`: bridge to `LinearRecurrence R` and `LinearRecurrence.IsCFinite`.

## Source correspondence

* Section 1 (`arXiv:2406.06436`): `IsHomogRecurrence`, `IsCRecursiveDeg`, `IsCRecursive`.
* Section 2 (`arXiv:2406.06436`): `recurrencePoly`, `revPrefixPoly`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial LinearRecurrence

section Recurrence

variable {R : Type*} [Ring R]

/-- A sequence `s : ℕ → R` satisfies the homogeneous linear recurrence of order `d` with
coefficients `α : Fin d → R` when `s (n + d) + ∑ j : Fin d, α j * s (n + (d - 1 - j)) = 0` for
every `n : ℕ`. -/
def IsHomogRecurrence (d : ℕ) (α : Fin d → R) (s : ℕ → R) : Prop :=
  ∀ n : ℕ, s (n + d) + ∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ))) = 0

/-- Definitional equality for `IsHomogRecurrence`. -/
theorem isHomogRecurrence_def (d : ℕ) (α : Fin d → R) (s : ℕ → R) :
    IsHomogRecurrence d α s =
      ∀ n : ℕ, s (n + d) + ∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ))) = 0 :=
  rfl

/-- Characterization of `IsHomogRecurrence`. -/
@[simp, grind =]
theorem isHomogRecurrence_iff (d : ℕ) (α : Fin d → R) (s : ℕ → R) :
    IsHomogRecurrence d α s ↔
      ∀ n : ℕ, s (n + d) + ∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ))) = 0 :=
  Iff.rfl

/-- Shifting a sequence satisfying `IsHomogRecurrence d α` by `k` steps preserves the recurrence
relation. -/
theorem IsHomogRecurrence.shift {d : ℕ} {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) (k : ℕ) :
    IsHomogRecurrence d α (fun n ↦ s (n + k)) := by
  intro n
  have h := hs (n + k)
  simpa only [add_right_comm n _ k] using h

/-- Pushing a sequence satisfying `IsHomogRecurrence d α` forward along a ring homomorphism
`f : R →+* S` yields a solution to the pushed-forward recurrence `f ∘ α`. -/
theorem IsHomogRecurrence.map {S : Type*} [Ring S] (f : R →+* S) {d : ℕ} {α : Fin d → R}
    {s : ℕ → R} (hs : IsHomogRecurrence d α s) :
    IsHomogRecurrence d (f ∘ α) (f ∘ s) := by
  intro n
  simp only [Function.comp_apply, ← map_mul, ← map_sum, ← map_add, hs n, map_zero]

/-- A sequence `s : ℕ → R` is C-recursive of degree `d` when `0 < d` and `s` satisfies a
homogeneous linear recurrence of order `d` whose trailing coefficient `α ⟨d - 1, _⟩` is nonzero. -/
def IsCRecursiveDeg (d : ℕ) (s : ℕ → R) : Prop :=
  ∃ (hd : 0 < d) (α : Fin d → R), α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≠ 0 ∧
    IsHomogRecurrence d α s

/-- Definitional equality for `IsCRecursiveDeg`. -/
theorem isCRecursiveDeg_def (d : ℕ) (s : ℕ → R) :
    IsCRecursiveDeg d s =
      ∃ (hd : 0 < d) (α : Fin d → R), α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≠ 0 ∧
        IsHomogRecurrence d α s :=
  rfl

/-- Characterization of `IsCRecursiveDeg`. -/
@[simp, grind =]
theorem isCRecursiveDeg_iff (d : ℕ) (s : ℕ → R) :
    IsCRecursiveDeg d s ↔
      ∃ (hd : 0 < d) (α : Fin d → R), α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≠ 0 ∧
        IsHomogRecurrence d α s :=
  Iff.rfl

/-- A C-recursive sequence of degree `d` has positive degree `0 < d`. -/
theorem IsCRecursiveDeg.pos {d : ℕ} {s : ℕ → R} (hs : IsCRecursiveDeg d s) : 0 < d :=
  hs.1

/-- Shifting a C-recursive sequence of degree `d` preserves `IsCRecursiveDeg d`. -/
theorem IsCRecursiveDeg.shift {d : ℕ} {s : ℕ → R} (hs : IsCRecursiveDeg d s) (k : ℕ) :
    IsCRecursiveDeg d (fun n ↦ s (n + k)) := by
  obtain ⟨hd, α, hα, hrec⟩ := hs
  exact ⟨hd, α, hα, hrec.shift k⟩

/-- A sequence `s : ℕ → R` is C-recursive if it is C-recursive of some degree `d : ℕ`. -/
def IsCRecursive (s : ℕ → R) : Prop :=
  ∃ d : ℕ, IsCRecursiveDeg d s

/-- Definitional equality for `IsCRecursive`. -/
theorem isCRecursive_def (s : ℕ → R) :
    IsCRecursive s = ∃ d : ℕ, IsCRecursiveDeg d s :=
  rfl

/-- Characterization of `IsCRecursive`. -/
@[simp, grind =]
theorem isCRecursive_iff (s : ℕ → R) :
    IsCRecursive s ↔ ∃ d : ℕ, IsCRecursiveDeg d s :=
  Iff.rfl

/-- Shifting a C-recursive sequence preserves `IsCRecursive`. -/
theorem IsCRecursive.shift {s : ℕ → R} (hs : IsCRecursive s) (k : ℕ) :
    IsCRecursive (fun n ↦ s (n + k)) := by
  obtain ⟨d, hd⟩ := hs
  exact ⟨d, hd.shift k⟩

end Recurrence

section Polynomials

variable {R : Type*} [Ring R]

/-- The recurrence polynomial `B_s(X) = X ^ d + ∑ j : Fin d, α j * X ^ (d - 1 - j)` associated
to a homogeneous linear recurrence of order `d` with coefficients `α : Fin d → R`. -/
noncomputable def recurrencePoly (d : ℕ) (α : Fin d → R) : R[X] :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.monomial (d - 1 - (j : ℕ)) (α j)

/-- Explicit sum formula for `recurrencePoly`. -/
theorem recurrencePoly_def (d : ℕ) (α : Fin d → R) :
    recurrencePoly d α =
      Polynomial.X ^ d + ∑ j : Fin d, Polynomial.monomial (d - 1 - (j : ℕ)) (α j) :=
  rfl

/-- Coefficient formula for `recurrencePoly` across all degrees `m : ℕ`. -/
@[simp, grind =]
theorem coeff_recurrencePoly (d : ℕ) (α : Fin d → R) (m : ℕ) :
    (recurrencePoly d α).coeff m =
      if m = d then 1 else if hm : m < d then α ⟨d - 1 - m, by omega⟩ else 0 := by
  rw [recurrencePoly_def, coeff_add, coeff_X_pow, finsetSum_coeff]
  split_ifs with hmd hlt
  · subst m
    have hzero : ∑ j : Fin d, (Polynomial.monomial (d - 1 - (j : ℕ)) (α j)).coeff d = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [coeff_monomial, Finsupp.single_apply]
      rw [ite_eq_right]
      omega
    rw [hzero, add_zero]
  · have hsum :
        ∑ j : Fin d, (Polynomial.monomial (d - 1 - (j : ℕ)) (α j)).coeff m =
          α ⟨d - 1 - m, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨d - 1 - m, by omega⟩]
      · simp only [coeff_monomial, Finsupp.single_apply]
        rw [ite_eq_left]
        omega
      · intro j _ hj
        simp only [coeff_monomial, Finsupp.single_apply]
        rw [ite_eq_right]
        intro heq
        have hj_lt : (j : ℕ) < d := j.isLt
        apply hj
        ext
        dsimp only
        omega
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum, zero_add]
  · have hzero : ∑ j : Fin d, (Polynomial.monomial (d - 1 - (j : ℕ)) (α j)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [coeff_monomial, Finsupp.single_apply]
      rw [ite_eq_right]
      omega
    rw [hzero, add_zero]

/-- The degree-`d` coefficient of `recurrencePoly d α` is `1`. -/
theorem coeff_recurrencePoly_self (d : ℕ) (α : Fin d → R) :
    (recurrencePoly d α).coeff d = 1 := by
  simp

/-- For `m < d`, the degree-`m` coefficient of `recurrencePoly d α` is `α ⟨d - 1 - m, _⟩`. -/
theorem coeff_recurrencePoly_of_lt {d : ℕ} (α : Fin d → R) {m : ℕ} (hm : m < d) :
    (recurrencePoly d α).coeff m = α ⟨d - 1 - m, by omega⟩ := by
  simp [hm.ne, hm]

/-- Every coefficient of `recurrencePoly d α` strictly above `d` vanishes. -/
theorem coeff_recurrencePoly_of_gt {d : ℕ} (α : Fin d → R) {m : ℕ} (hm : d < m) :
    (recurrencePoly d α).coeff m = 0 := by
  simp [hm.ne', not_lt_of_gt hm]

/-- The recurrence polynomial `recurrencePoly d α` is monic over any ring `R`. -/
theorem monic_recurrencePoly (d : ℕ) (α : Fin d → R) : (recurrencePoly d α).Monic := by
  rw [recurrencePoly_def]
  refine monic_X_pow_add ?_
  calc
    (∑ j : Fin d, Polynomial.monomial (d - 1 - (j : ℕ)) (α j)).degree
      ≤ Finset.univ.sup fun j : Fin d ↦ (Polynomial.monomial (d - 1 - (j : ℕ)) (α j)).degree :=
        degree_sum_le Finset.univ _
    _ < d := by
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ ↦ ?_
      refine (degree_monomial_le _ _).trans_lt ?_
      have hj_lt : (j : ℕ) < d := j.isLt
      exact Nat.cast_lt.mpr (by omega)

/-- Over a nontrivial ring `R`, `recurrencePoly d α` has degree `d`. -/
theorem degree_recurrencePoly [Nontrivial R] (d : ℕ) (α : Fin d → R) :
    (recurrencePoly d α).degree = d := by
  rw [recurrencePoly_def, degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow d
  · rw [degree_X_pow d]
    calc
      (∑ j : Fin d, Polynomial.monomial (d - 1 - (j : ℕ)) (α j)).degree
        ≤ Finset.univ.sup fun j : Fin d ↦ (Polynomial.monomial (d - 1 - (j : ℕ)) (α j)).degree :=
          degree_sum_le Finset.univ _
      _ < d := by
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ ↦ ?_
        refine (degree_monomial_le _ _).trans_lt ?_
        have hj_lt : (j : ℕ) < d := j.isLt
        exact Nat.cast_lt.mpr (by omega)

/-- Over a nontrivial ring `R`, `recurrencePoly d α` has natural degree `d`. -/
theorem natDegree_recurrencePoly [Nontrivial R] (d : ℕ) (α : Fin d → R) :
    (recurrencePoly d α).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_recurrencePoly d α)

/-- Evaluation formula for `recurrencePoly d α` at `x : R`. -/
theorem eval_recurrencePoly (d : ℕ) (α : Fin d → R) (x : R) :
    (recurrencePoly d α).eval x = x ^ d + ∑ j : Fin d, α j * x ^ (d - 1 - (j : ℕ)) := by
  rw [recurrencePoly_def, eval_add, eval_X_pow, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_monomial]

/-- The reversed prefix polynomial `S_k(X) = ∑ i ≤ k, s (k - i) * X ^ i`. -/
noncomputable def revPrefixPoly (s : ℕ → R) (k : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (s (k - i))

/-- Explicit sum formula for `revPrefixPoly`. -/
theorem revPrefixPoly_def (s : ℕ → R) (k : ℕ) :
    revPrefixPoly s k = ∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (s (k - i)) :=
  rfl

/-- Coefficient formula for `revPrefixPoly` across all degrees `m : ℕ`. -/
@[simp, grind =]
theorem coeff_revPrefixPoly (s : ℕ → R) (k m : ℕ) :
    (revPrefixPoly s k).coeff m = if m ≤ k then s (k - m) else 0 := by
  rw [revPrefixPoly_def, finsetSum_coeff]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi
      simp only [coeff_monomial, Finsupp.single_apply]
      rw [ite_eq_right]
      exact hi
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [ite_eq_right]
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega

/-- For `m ≤ k`, the degree-`m` coefficient of `revPrefixPoly s k` is `s (k - m)`. -/
theorem coeff_revPrefixPoly_of_le (s : ℕ → R) {k m : ℕ} (hm : m ≤ k) :
    (revPrefixPoly s k).coeff m = s (k - m) := by
  simp [hm]

/-- Every coefficient of `revPrefixPoly s k` strictly above `k` vanishes. -/
theorem coeff_revPrefixPoly_of_gt (s : ℕ → R) {k m : ℕ} (hm : k < m) :
    (revPrefixPoly s k).coeff m = 0 := by
  simp [not_le_of_gt hm]

/-- The degree of `revPrefixPoly s k` is at most `k` in `WithBot ℕ`. -/
theorem degree_revPrefixPoly_le (s : ℕ → R) (k : ℕ) :
    (revPrefixPoly s k).degree ≤ k := by
  rw [revPrefixPoly_def]
  refine (degree_sum_le (Finset.range (k + 1)) _).trans ?_
  refine Finset.sup_le fun i hi ↦ ?_
  refine (degree_monomial_le _ _).trans ?_
  exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- The natural degree of `revPrefixPoly s k` is at most `k`. -/
theorem natDegree_revPrefixPoly_le (s : ℕ → R) (k : ℕ) :
    (revPrefixPoly s k).natDegree ≤ k :=
  natDegree_le_of_degree_le (degree_revPrefixPoly_le s k)

/-- Evaluation formula for `revPrefixPoly s k` at `x : R`. -/
theorem eval_revPrefixPoly (s : ℕ → R) (k : ℕ) (x : R) :
    (revPrefixPoly s k).eval x = ∑ i ∈ Finset.range (k + 1), s (k - i) * x ^ i := by
  rw [revPrefixPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_monomial]

end Polynomials

section Bridge

variable {R : Type*} [CommRing R]

/-- Converts a coefficient rule `α : Fin d → R` for `IsHomogRecurrence d α` into a
`LinearRecurrence R` of order `d` with reversed negated coefficients. -/
def ofCoeffRule (d : ℕ) (α : Fin d → R) : LinearRecurrence R :=
  ⟨d, fun i ↦ -α ⟨d - 1 - (i : ℕ),
    Nat.lt_of_le_of_lt (Nat.sub_le (d - 1) i) (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one)⟩⟩

/-- Explicit constructor formula for `ofCoeffRule`. -/
theorem ofCoeffRule_def (d : ℕ) (α : Fin d → R) :
    ofCoeffRule d α = ⟨d, fun i ↦ -α ⟨d - 1 - (i : ℕ),
      Nat.lt_of_le_of_lt (Nat.sub_le (d - 1) i)
        (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one)⟩⟩ :=
  rfl

/-- The order of `ofCoeffRule d α` equals `d`. -/
@[simp, grind =]
theorem ofCoeffRule_order (d : ℕ) (α : Fin d → R) :
    (ofCoeffRule d α).order = d :=
  rfl

/-- The `i`-th coefficient of `ofCoeffRule d α` is `-α ⟨d - 1 - i, _⟩`. -/
@[simp, grind =]
theorem ofCoeffRule_coeffs (d : ℕ) (α : Fin d → R) (i : Fin (ofCoeffRule d α).order) :
    (ofCoeffRule d α).coeffs i =
      -α ⟨d - 1 - (i : ℕ),
        Nat.lt_of_le_of_lt (Nat.sub_le (d - 1) i)
          (Nat.sub_lt (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq i.isLt (ofCoeffRule_order d α)))
            zero_lt_one)⟩ :=
  rfl

/-- A sequence `s : ℕ → R` over a commutative ring satisfies `IsHomogRecurrence d α s` if and only
if it is a solution to `ofCoeffRule d α`. -/
theorem isHomogRecurrence_iff_isSolution (d : ℕ) (α : Fin d → R) (s : ℕ → R) :
    IsHomogRecurrence d α s ↔ (ofCoeffRule d α).IsSolution s := by
  rw [isHomogRecurrence_iff, LinearRecurrence.IsSolution]
  refine forall_congr' fun n ↦ ?_
  have hsum :
      ∑ i : Fin (ofCoeffRule d α).order, (ofCoeffRule d α).coeffs i * s (n + (i : ℕ)) =
        -∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv ((finCongr (ofCoeffRule_order d α)).trans Fin.revPerm) _ _
      fun i ↦ ?_
    have hi : (i : ℕ) < d := Nat.lt_of_lt_of_eq i.isLt (ofCoeffRule_order d α)
    simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_cast,
      ofCoeffRule_coeffs, neg_mul, Fin.val_rev]
    congr 1
    exact congrArg₂ (· * ·)
      (congrArg α (Fin.ext (by dsimp only; rw [Fin.val_rev, Fin.val_cast]; omega)))
      (congrArg s (by omega))
  calc
    s (n + d) + ∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ))) = 0
      ↔ s (n + d) = -∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ))) := eq_neg_iff_add_eq_zero.symm
    _ ↔ s (n + (ofCoeffRule d α).order) =
          ∑ i : Fin (ofCoeffRule d α).order, (ofCoeffRule d α).coeffs i * s (n + (i : ℕ)) := by
        rw [hsum, ofCoeffRule_order]

/-- Every C-recursive sequence over a commutative ring is C-finite. -/
theorem IsCRecursive.isCFinite {s : ℕ → R} (hs : IsCRecursive s) : IsCFinite s := by
  rw [isCFinite_iff]
  obtain ⟨d, _, α, _, hrec⟩ := hs
  exact ⟨ofCoeffRule d α, (isHomogRecurrence_iff_isSolution d α s).mp hrec⟩

/-- The characteristic polynomial of `ofCoeffRule d α` equals `recurrencePoly d α`. -/
theorem charPoly_ofCoeffRule (d : ℕ) (α : Fin d → R) :
    (ofCoeffRule d α).charPoly = recurrencePoly d α := by
  rw [charPoly, recurrencePoly_def, X_pow_eq_monomial, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have horder : (ofCoeffRule d α).order = d := ofCoeffRule_order d α
  congr 1
  refine Fintype.sum_equiv ((finCongr horder).trans Fin.revPerm) _ _ fun i ↦ ?_
  have hi : (i : ℕ) < d := Nat.lt_of_lt_of_eq i.isLt horder
  simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_cast,
    ofCoeffRule_coeffs, map_neg, neg_neg, Fin.val_rev]
  exact congrArg₂ (fun n r ↦ Polynomial.monomial n r) (by omega)
    (congrArg α (Fin.ext (by dsimp only; rw [Fin.val_rev, Fin.val_cast]; omega)))

end Bridge

end Papers.arxiv_2406_06436

end
