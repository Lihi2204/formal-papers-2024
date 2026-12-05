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

public import Papers.arxiv_2406_06436.Representations

/-!
# Sums of C-Recursive Sequences and Integer Sequence Representations

This module formalizes the product-rule recurrence lemma for sums of C-recursive sequences
(together with its noncommutative counterexample over `Matrix (Fin 2) (Fin 2) ℤ` and repaired
commuting/commutative versions), the shift construction converting arbitrary integer C-recursive
sequences into nonnegative ones, and the resulting remainder–quotient and remainder–remainder
representations for arbitrary C-recursive integer sequences.

## Main declarations

* `prodRuleCoeffs`, `coeff_mul_eq_prodRuleCoeffs`, `sum_prodRuleCoeffs_add_eq_zero_of_commute`,
  `sum_prodRuleCoeffs_add_eq_zero`, `counterexample_sum_rule_noncomm`: product-rule coefficients
  for recurrence sums, repaired commuting and commutative theorems, and noncommutative
  counterexample.
* `shiftPolyCoeffs`, `recurrencePoly_shiftPolyCoeffs`, `shiftPolyCoeffs_last`,
  `IsHomogRecurrence.add_pow_succ_of_commute`, `IsHomogRecurrence.add_pow_succ`,
  `exists_add_pow_isCRecursive_nonneg`: multiplication of `recurrencePoly d α` by `X - C c` and
  nonnegativity of `s n + c ^ (n + 1)`.
* `modDiv_int_rep`, `floor_modDiv_int_rep`, `modMod_int_rep`, `real_modMod_int_rep`:
  remainder–quotient and remainder–remainder representations for C-recursive sequences of integers.

## Source correspondence

* Section 6 (`arXiv:2406.06436`, `Lemmarecurrencesumisprod`, `TheoremIntegers`, `Cormoddivforint`,
  `Cormodmodforint`): `prodRuleCoeffs`, `sum_prodRuleCoeffs_add_eq_zero_of_commute`,
  `sum_prodRuleCoeffs_add_eq_zero`, `counterexample_sum_rule_noncomm`, `shiftPolyCoeffs`,
  `exists_add_pow_isCRecursive_nonneg`, `modDiv_int_rep`, `floor_modDiv_int_rep`,
  `modMod_int_rep`, `real_modMod_int_rep`.

## Formalization notes

* `Lemmarecurrencesumisprod` (`arXiv:2406.06436`, Section 6) is stated over an arbitrary ring `R`,
  but the cancellation of `∑ γ_i s (n + i)` fails when the recurrence coefficients of `s` and `t`
  do not commute (`counterexample_sum_rule_noncomm` over `Matrix (Fin 2) (Fin 2) ℤ`). The
  statement holds whenever `∀ a b, Commute (α a) (β b)`
  (`sum_prodRuleCoeffs_add_eq_zero_of_commute`), and in particular over any commutative ring
  (`sum_prodRuleCoeffs_add_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial

section SumProductRule

section Ring

variable {R : Type*} [Ring R]

/-- Coefficients of the product polynomial `B_s(X) * B_t(X)` associated to two recurrence rules
`α : Fin (d + 1) → R` and `β : Fin (g + 1) → R`. -/
def prodRuleCoeffs {d g : ℕ} (α : Fin (d + 1) → R) (β : Fin (g + 1) → R)
    (i : Fin (d + g + 1)) : R :=
  ∑ a : Fin (d + 1), ∑ b : Fin (g + 1),
    if (a : ℕ) + (b : ℕ) = (i : ℕ) then α a * β b else 0

/-- Definitional formula for `prodRuleCoeffs`. -/
theorem prodRuleCoeffs_def {d g : ℕ} (α : Fin (d + 1) → R) (β : Fin (g + 1) → R) :
    prodRuleCoeffs α β = fun i : Fin (d + g + 1) ↦
      ∑ a : Fin (d + 1), ∑ b : Fin (g + 1),
        if (a : ℕ) + (b : ℕ) = (i : ℕ) then α a * β b else 0 :=
  rfl

/-- Evaluation formula for `prodRuleCoeffs`. -/
@[simp, grind =]
theorem prodRuleCoeffs_apply {d g : ℕ} (α : Fin (d + 1) → R) (β : Fin (g + 1) → R)
    (i : Fin (d + g + 1)) :
    prodRuleCoeffs α β i =
      ∑ a : Fin (d + 1), ∑ b : Fin (g + 1),
        if (a : ℕ) + (b : ℕ) = (i : ℕ) then α a * β b else 0 :=
  rfl

/-- Relating `prodRuleCoeffs` to polynomial multiplication
`(∑ a, α a * X ^ a) * (∑ b, β b * X ^ b)`. -/
theorem coeff_mul_eq_prodRuleCoeffs {d g : ℕ} (α : Fin (d + 1) → R) (β : Fin (g + 1) → R)
    (i : Fin (d + g + 1)) :
    ((∑ a : Fin (d + 1), Polynomial.monomial (a : ℕ) (α a)) *
      (∑ b : Fin (g + 1), Polynomial.monomial (b : ℕ) (β b))).coeff (i : ℕ) =
      prodRuleCoeffs α β i := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, monomial_mul_monomial, finsetSum_coeff, coeff_monomial,
    Finsupp.single_apply]
  rfl

private lemma sum_prodRuleCoeffs_mul {d g : ℕ} (α : Fin (d + 1) → R) (β : Fin (g + 1) → R)
    (f : ℕ → R) (n : ℕ) :
    ∑ i : Fin (d + g + 1), prodRuleCoeffs α β i * f (n + (i : ℕ)) =
      ∑ a : Fin (d + 1), ∑ b : Fin (g + 1), (α a * β b) * f (n + ((a : ℕ) + (b : ℕ))) := by
  simp_rw [prodRuleCoeffs_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hab : (a : ℕ) + (b : ℕ) < d + g + 1 := by omega
  let i₀ : Fin (d + g + 1) := ⟨(a : ℕ) + (b : ℕ), hab⟩
  rw [Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro i _ hi
    rw [ite_eq_right]
    intro heq
    exact (hi (Fin.ext heq.symm)).elim
  · intro hmem
    exact (hmem (Finset.mem_univ i₀)).elim

/-- **Repaired `Lemmarecurrencesumisprod`:** if `α : Fin (d + 1) → R` and `β : Fin (g + 1) → R`
commute pairwise (`∀ a b, Commute (α a) (β b)`), and `s, t : ℕ → R` satisfy the corresponding
homogeneous linear recurrences, then `u n = s n + t n` is annihilated by `prodRuleCoeffs α β`. -/
theorem sum_prodRuleCoeffs_add_eq_zero_of_commute {d g : ℕ} (α : Fin (d + 1) → R)
    (β : Fin (g + 1) → R) (hcomm : ∀ a : Fin (d + 1), ∀ b : Fin (g + 1), Commute (α a) (β b))
    {s t : ℕ → R} (hs : ∀ n : ℕ, ∑ a : Fin (d + 1), α a * s (n + (a : ℕ)) = 0)
    (ht : ∀ n : ℕ, ∑ b : Fin (g + 1), β b * t (n + (b : ℕ)) = 0) (n : ℕ) :
    ∑ i : Fin (d + g + 1), prodRuleCoeffs α β i * (s (n + (i : ℕ)) + t (n + (i : ℕ))) = 0 := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hs_sum :
      ∑ i : Fin (d + g + 1), prodRuleCoeffs α β i * s (n + (i : ℕ)) = 0 := by
    rw [sum_prodRuleCoeffs_mul α β s n, Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    calc
      ∑ a : Fin (d + 1), (α a * β b) * s (n + ((a : ℕ) + (b : ℕ)))
        = ∑ a : Fin (d + 1), β b * (α a * s ((n + (b : ℕ)) + (a : ℕ))) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [(hcomm a b).eq, mul_assoc, add_comm (a : ℕ) (b : ℕ), add_assoc]
      _ = β b * ∑ a : Fin (d + 1), α a * s ((n + (b : ℕ)) + (a : ℕ)) := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hs (n + (b : ℕ)), mul_zero]
  have ht_sum :
      ∑ i : Fin (d + g + 1), prodRuleCoeffs α β i * t (n + (i : ℕ)) = 0 := by
    rw [sum_prodRuleCoeffs_mul α β t n]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    calc
      ∑ b : Fin (g + 1), (α a * β b) * t (n + ((a : ℕ) + (b : ℕ)))
        = ∑ b : Fin (g + 1), α a * (β b * t ((n + (a : ℕ)) + (b : ℕ))) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_assoc, add_assoc]
      _ = α a * ∑ b : Fin (g + 1), β b * t ((n + (a : ℕ)) + (b : ℕ)) := by rw [← Finset.mul_sum]
      _ = 0 := by rw [ht (n + (a : ℕ)), mul_zero]
  rw [hs_sum, ht_sum, add_zero]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, the pointwise sum `u n = s n + t n` of solutions to `α` and `β`
is annihilated by `prodRuleCoeffs α β`. -/
theorem sum_prodRuleCoeffs_add_eq_zero {d g : ℕ} (α : Fin (d + 1) → R) (β : Fin (g + 1) → R)
    {s t : ℕ → R} (hs : ∀ n : ℕ, ∑ a : Fin (d + 1), α a * s (n + (a : ℕ)) = 0)
    (ht : ∀ n : ℕ, ∑ b : Fin (g + 1), β b * t (n + (b : ℕ)) = 0) (n : ℕ) :
    ∑ i : Fin (d + g + 1), prodRuleCoeffs α β i * (s (n + (i : ℕ)) + t (n + (i : ℕ))) = 0 :=
  sum_prodRuleCoeffs_add_eq_zero_of_commute α β (fun a b ↦ Commute.all (α a) (β b)) hs ht n

end CommRing

/-- Counterexample refuting `Lemmarecurrencesumisprod` over an arbitrary noncommutative ring: in
`Matrix (Fin 2) (Fin 2) ℤ`, there exist order-`1` recurrences `α, β : Fin 2 → R` with all
coefficients nonzero and valid solutions `s, t : ℕ → R` whose sum `s + t` fails to satisfy
`∑ i, prodRuleCoeffs α β i * (s (0 + i) + t (0 + i)) = 0`. -/
theorem counterexample_sum_rule_noncomm :
    ∃ (R : Type) (_ : Ring R) (α β : Fin 2 → R) (s t : ℕ → R),
      α 0 ≠ 0 ∧ α 1 ≠ 0 ∧ β 0 ≠ 0 ∧ β 1 ≠ 0 ∧
      (∀ n : ℕ, ∑ a : Fin 2, α a * s (n + (a : ℕ)) = 0) ∧
      (∀ n : ℕ, ∑ b : Fin 2, β b * t (n + (b : ℕ)) = 0) ∧
      ∑ i : Fin 3, prodRuleCoeffs α β i * (s (0 + (i : ℕ)) + t (0 + (i : ℕ))) ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0
  let α : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![A, 1]
  let β : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![B, 1]
  let s : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun n ↦ (-A) ^ n
  let t : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun n ↦ (-B) ^ n
  refine ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, α, β, s, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h; simp [A, α] at h01
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h; simp [α] at h00
  · intro h; have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) h; simp [B, β] at h10
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h; simp [β] at h00
  · intro n
    rw [Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.add_zero, Nat.one_mod, s, α,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, pow_succ']
    rw [← add_mul, add_neg_cancel, zero_mul]
  · intro n
    rw [Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.add_zero, Nat.one_mod, t, β,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, pow_succ']
    rw [← add_mul, add_neg_cancel, zero_mul]
  · intro hsum
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hsum
    rw [Fin.sum_univ_three] at h00
    simp only [prodRuleCoeffs_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      zero_add, add_zero, s, t, α, β, pow_zero, pow_one, sq] at h00
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply,
      Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue] at h00
    have hA00 : A 0 0 = 0 := rfl
    have hA01 : A 0 1 = 1 := rfl
    have hA10 : A 1 0 = 0 := rfl
    have hA11 : A 1 1 = 0 := rfl
    have hB00 : B 0 0 = 0 := rfl
    have hB01 : B 0 1 = 0 := rfl
    have hB10 : B 1 0 = 1 := rfl
    have hB11 : B 1 1 = 0 := rfl
    have hAB00 : (A * B) 0 0 = 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hB00, hB10]
    simp [hA00, hA01, hA10, hA11, hB00, hB01, hB10, hB11, hAB00] at h00

end SumProductRule

section TheoremIntegers

section Ring

variable {R : Type*} [Ring R]

/-- Recurrence coefficients of `recurrencePoly d α * (Polynomial.X - Polynomial.C c)` in
order `d + 1`. -/
def shiftPolyCoeffs (d : ℕ) (α : Fin d → R) (c : R) (k : Fin (d + 1)) : R :=
  (if hk : (k : ℕ) < d then α ⟨k, hk⟩ else 0) -
    (if hk0 : (k : ℕ) = 0 then c else α ⟨(k : ℕ) - 1, by omega⟩ * c)

/-- Definitional formula for `shiftPolyCoeffs`. -/
theorem shiftPolyCoeffs_def (d : ℕ) (α : Fin d → R) (c : R) :
    shiftPolyCoeffs d α c = fun k : Fin (d + 1) ↦
      (if hk : (k : ℕ) < d then α ⟨k, hk⟩ else 0) -
        (if hk0 : (k : ℕ) = 0 then c else α ⟨(k : ℕ) - 1, by omega⟩ * c) :=
  rfl

/-- Evaluation formula for `shiftPolyCoeffs`. -/
@[simp, grind =]
theorem shiftPolyCoeffs_apply (d : ℕ) (α : Fin d → R) (c : R) (k : Fin (d + 1)) :
    shiftPolyCoeffs d α c k =
      (if hk : (k : ℕ) < d then α ⟨k, hk⟩ else 0) -
        (if hk0 : (k : ℕ) = 0 then c else α ⟨(k : ℕ) - 1, by omega⟩ * c) :=
  rfl

/-- When `0 < d`, the trailing coefficient of `shiftPolyCoeffs d α c` is `-(α ⟨d - 1, _⟩ * c)`. -/
theorem shiftPolyCoeffs_last {d : ℕ} (hd : 0 < d) (α : Fin d → R) (c : R) :
    shiftPolyCoeffs d α c ⟨d, Nat.lt_succ_self d⟩ =
      -(α ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ * c) := by
  simp [Nat.ne_of_gt hd]

/-- Multiplying `recurrencePoly d α` on the right by `X - C c` produces
`recurrencePoly (d + 1) (shiftPolyCoeffs d α c)`. -/
theorem recurrencePoly_shiftPolyCoeffs (d : ℕ) (α : Fin d → R) (c : R) :
    recurrencePoly (d + 1) (shiftPolyCoeffs d α c) =
      recurrencePoly d α * (Polynomial.X - Polynomial.C c) := by
  ext m
  rcases m with _ | m
  · rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [coeff_recurrencePoly]
    · rw [coeff_recurrencePoly_of_lt (shiftPolyCoeffs d α c) (Nat.zero_lt_succ d),
        coeff_recurrencePoly_of_lt α hd]
      simp [hd.ne']
  · rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
    rcases lt_trichotomy (m + 1) (d + 1) with hlt | heq | hgt
    · rw [coeff_recurrencePoly_of_lt (shiftPolyCoeffs d α c) hlt]
      have hidx : d + 1 - 1 - (m + 1) = d - 1 - m := by omega
      simp only [shiftPolyCoeffs_apply, hidx]
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with hm_eq | hm_lt
      · have hm_lt' : m < d := by omega
        have hlt1 : d - 1 - m < d := by omega
        have hzero1 : d - 1 - m = 0 := by omega
        have hcoeff_self : (recurrencePoly d α).coeff (m + 1) = 1 :=
          hm_eq ▸ coeff_recurrencePoly_self d α
        rw [dite_eq_left hlt1, dite_eq_left hzero1, coeff_recurrencePoly_of_lt α hm_lt',
          hcoeff_self, one_mul]
      · have hne1 : d - 1 - m ≠ 0 := by omega
        have hlt1 : d - 1 - m < d := by omega
        rw [dite_eq_left hlt1, dite_eq_right hne1, coeff_recurrencePoly_of_lt α (by omega : m < d),
          coeff_recurrencePoly_of_lt α hm_lt]
        exact congrArg (fun x ↦ α ⟨d - 1 - m, hlt1⟩ - x * c)
          (congrArg α (Fin.ext (by dsimp only; omega)))
    · have hmd : m = d := by omega
      subst hmd
      simp [coeff_recurrencePoly]
    · have hdm : d < m := by omega
      have hdm1 : d < m + 1 := by omega
      rw [coeff_recurrencePoly_of_gt (shiftPolyCoeffs d α c) hgt,
        coeff_recurrencePoly_of_gt α hdm, coeff_recurrencePoly_of_gt α hdm1, zero_mul, sub_zero]

/-- If `s : ℕ → R` satisfies `IsHomogRecurrence d α s` and `c : R` commutes with every `α j`,
then `n ↦ s n + c ^ (n + 1)` satisfies `IsHomogRecurrence (d + 1) (shiftPolyCoeffs d α c)`. -/
theorem IsHomogRecurrence.add_pow_succ_of_commute {d : ℕ} {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) (c : R) (hc : ∀ j : Fin d, Commute (α j) c) :
    IsHomogRecurrence (d + 1) (shiftPolyCoeffs d α c) (fun n ↦ s n + c ^ (n + 1)) := by
  intro n
  dsimp only
  simp only [Nat.add_sub_cancel]
  have hsplit :
      (s (n + (d + 1)) + c ^ (n + (d + 1) + 1)) +
          ∑ k : Fin (d + 1), shiftPolyCoeffs d α c k * (s (n + (d - (k : ℕ))) +
            c ^ (n + (d - (k : ℕ)) + 1)) =
        (s (n + (d + 1)) +
            ∑ k : Fin (d + 1), shiftPolyCoeffs d α c k * s (n + (d - (k : ℕ)))) +
          (c ^ (n + (d + 1) + 1) +
            ∑ k : Fin (d + 1), shiftPolyCoeffs d α c k * c ^ (n + (d - (k : ℕ)) + 1)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    abel
  rw [hsplit]
  have hs_zero :
      s (n + (d + 1)) + ∑ k : Fin (d + 1), shiftPolyCoeffs d α c k * s (n + (d - (k : ℕ))) =
        0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hs0 := hs n
      have hs1 := hs (n + 1)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hs0 hs1
      simp [hs0, hs1]
    · have hs_part1 :
          ∑ k : Fin (d + 1), (if hk : (k : ℕ) < d then α ⟨k, hk⟩ else 0) *
              s (n + (d - (k : ℕ))) =
            ∑ j : Fin d, α j * s (n + 1 + (d - 1 - (j : ℕ))) := by
        rw [Fin.sum_univ_castSucc]
        have hlast :
            (if hk : (Fin.last d : ℕ) < d then α ⟨Fin.last d, hk⟩ else 0) *
                s (n + (d - (Fin.last d : ℕ))) = 0 := by simp
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < d := j.isLt
        simp only [Fin.val_castSucc, dite_eq_left hj]
        exact congrArg (fun m ↦ α j * s m) (by omega)
      have hs_part2 :
          ∑ k : Fin (d + 1),
              (if hk0 : (k : ℕ) = 0 then c else α ⟨(k : ℕ) - 1, by omega⟩ * c) *
                s (n + (d - (k : ℕ))) =
            c * (s (n + d) + ∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ)))) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte, tsub_zero, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_one_sub_one, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hc j).eq, mul_assoc]
        exact congrArg (fun m ↦ c * (α j * s m)) (by omega)
      have hsub_sum :
          ∑ k : Fin (d + 1), shiftPolyCoeffs d α c k * s (n + (d - (k : ℕ))) =
            (∑ j : Fin d, α j * s (n + 1 + (d - 1 - (j : ℕ)))) -
              c * (s (n + d) + ∑ j : Fin d, α j * s (n + (d - 1 - (j : ℕ)))) := by
        simp_rw [shiftPolyCoeffs_apply, sub_mul, Finset.sum_sub_distrib]
        rw [hs_part1, hs_part2]
      have hn1 := hs (n + 1)
      have hn0 := hs n
      have hnd1 : n + (d + 1) = n + 1 + d := by omega
      rw [hsub_sum, hnd1, hn0, mul_zero, sub_zero, hn1]
  have hc_zero :
      c ^ (n + (d + 1) + 1) +
          ∑ k : Fin (d + 1), shiftPolyCoeffs d α c k * c ^ (n + (d - (k : ℕ)) + 1) = 0 := by
    have hc_part1 :
        ∑ k : Fin (d + 1), (if hk : (k : ℕ) < d then α ⟨k, hk⟩ else 0) *
            c ^ (n + (d - (k : ℕ)) + 1) =
          ∑ j : Fin d, α j * c ^ (n + (d - (j : ℕ)) + 1) := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (if hk : (Fin.last d : ℕ) < d then α ⟨Fin.last d, hk⟩ else 0) *
              c ^ (n + (d - (Fin.last d : ℕ)) + 1) = 0 := by simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
    have hc_part2 :
        ∑ k : Fin (d + 1),
            (if hk0 : (k : ℕ) = 0 then c else α ⟨(k : ℕ) - 1, by omega⟩ * c) *
              c ^ (n + (d - (k : ℕ)) + 1) =
          c ^ (n + (d + 1) + 1) + ∑ j : Fin d, α j * c ^ (n + (d - (j : ℕ)) + 1) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, tsub_zero, Fin.val_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_one_sub_one]
      congr 1
      · rw [← pow_succ']
        exact congrArg (c ^ ·) (by omega)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← pow_succ']
        have hj : (j : ℕ) < d := j.isLt
        exact congrArg (fun m ↦ α j * c ^ m) (by omega)
    simp_rw [shiftPolyCoeffs_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hc_part1, hc_part2]
    abel
  rw [hs_zero, hc_zero, add_zero]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, if `s : ℕ → R` satisfies `IsHomogRecurrence d α s`, then
`n ↦ s n + c ^ (n + 1)` satisfies `IsHomogRecurrence (d + 1) (shiftPolyCoeffs d α c)`. -/
theorem IsHomogRecurrence.add_pow_succ {d : ℕ} {α : Fin d → R} {s : ℕ → R}
    (hs : IsHomogRecurrence d α s) (c : R) :
    IsHomogRecurrence (d + 1) (shiftPolyCoeffs d α c) (fun n ↦ s n + c ^ (n + 1)) :=
  hs.add_pow_succ_of_commute c (fun j ↦ Commute.all (α j) c)

end CommRing

/-- **`TheoremIntegers`:** for every C-recursive integer sequence `s : ℕ → ℤ`, there exists
`c : ℕ` with `1 ≤ c` such that `n ↦ s n + (c : ℤ) ^ (n + 1)` is C-recursive and everywhere
nonnegative. -/
theorem exists_add_pow_isCRecursive_nonneg {s : ℕ → ℤ} (hs : IsCRecursive s) :
    ∃ c : ℕ, 1 ≤ c ∧ IsCRecursive (fun n ↦ s n + (c : ℤ) ^ (n + 1)) ∧
      ∀ n : ℕ, 0 ≤ s n + (c : ℤ) ^ (n + 1) := by
  obtain ⟨cℤ, hc1, hc_lt⟩ := exists_abs_lt_pow_succ_int hs
  let c : ℕ := cℤ.toNat
  have hc_eq : (c : ℤ) = cℤ := Int.toNat_of_nonneg (by omega)
  have hc_ge1 : 1 ≤ c := by omega
  have hc_nonneg : ∀ n : ℕ, 0 ≤ s n + (c : ℤ) ^ (n + 1) := by
    intro n
    have hn := abs_lt.mp (hc_lt n)
    rw [hc_eq]
    linarith [hn.1]
  obtain ⟨d, hd, α, hα, hrec⟩ := hs
  have hrec' :
      IsHomogRecurrence (d + 1) (shiftPolyCoeffs d α (c : ℤ))
        (fun n ↦ s n + (c : ℤ) ^ (n + 1)) :=
    hrec.add_pow_succ (c : ℤ)
  have hlast_ne :
      shiftPolyCoeffs d α (c : ℤ) ⟨(d + 1) - 1, Nat.sub_lt (Nat.succ_pos d) zero_lt_one⟩ ≠ 0 := by
    have hlast := shiftPolyCoeffs_last hd α (c : ℤ)
    have hidx : (⟨(d + 1) - 1, Nat.sub_lt (Nat.succ_pos d) zero_lt_one⟩ : Fin (d + 1)) =
        ⟨d, Nat.lt_succ_self d⟩ := Fin.ext rfl
    rw [hidx, hlast, neg_ne_zero]
    exact mul_ne_zero hα (by omega)
  exact ⟨c, hc_ge1, ⟨d + 1, Nat.succ_pos d, shiftPolyCoeffs d α (c : ℤ), hlast_ne, hrec'⟩,
    hc_nonneg⟩

private lemma shifted_nat_rec {d : ℕ} (α : Fin d → ℤ) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {c : ℤ} (hc0 : 0 < c) (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    (∀ n : ℕ, (((s n + c ^ (n + 1)).toNat : ℤ)) = s n + c ^ (n + 1)) ∧
      IsHomogRecurrence (d + 1) (shiftPolyCoeffs d α c)
        (fun n ↦ ((s n + c ^ (n + 1)).toNat : ℤ)) := by
  have hu_eq : ∀ n : ℕ, ((s n + c ^ (n + 1)).toNat : ℤ) = s n + c ^ (n + 1) := by
    intro n
    refine Int.toNat_of_nonneg ?_
    have hpow_pos : 0 ≤ c ^ (n + 1) := pow_nonneg hc0.le (n + 1)
    linarith [(abs_lt.mp (hc n)).1, hpow_pos]
  refine ⟨hu_eq, ?_⟩
  have heq : (fun n ↦ ((s n + c ^ (n + 1)).toNat : ℤ)) = fun n ↦ s n + c ^ (n + 1) :=
    funext hu_eq
  rw [heq]
  exact hs.add_pow_succ c

/-- **`Cormoddivforint`:** remainder–quotient representation for an arbitrary C-recursive integer
sequence `s : ℕ → ℤ` of order `d ≥ 2`, shifted by `c ^ (n + 1)` where `0 < c` and
`∀ n, |s n| < c ^ (n + 1)`. -/
theorem modDiv_int_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {c : ℤ} (hc0 : 0 < c)
    (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      s n =
        (((b : ℤ) ^ (n * (d - 1) + Nat.ceil ((n : ℝ) / 2)) +
            (b : ℤ) ^ (n ^ 2) *
              (numPoly (d + 1) (shiftPolyCoeffs d α c) (fun m ↦ s m + c ^ (m + 1))).eval
                ((b : ℤ) ^ n)) %
          (recurrencePoly (d + 1) (shiftPolyCoeffs d α c)).eval ((b : ℤ) ^ n)) /
          (b : ℤ) ^ (n * d) - c ^ (n + 1) := by
  let cNat : ℕ := c.toNat
  have hc_eq : (cNat : ℤ) = c := Int.toNat_of_nonneg hc0.le
  obtain ⟨hu_eq, hu_rec⟩ := shifted_nat_rec α hs hc0 hc
  obtain ⟨n₀, b₀, hrep⟩ := modDiv_rep (by omega : 2 ≤ d + 1) (shiftPolyCoeffs d α c) hu_rec
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  have hrep_n := hrep b hb n hn
  have hfn : (fun m ↦ ((s m + c ^ (m + 1)).toNat : ℤ)) = fun m ↦ s m + c ^ (m + 1) :=
    funext hu_eq
  have hd1 : d + 1 - 2 = d - 1 := by omega
  have hd2 : d + 1 - 1 = d := by omega
  have hu_n : s n = ((s n + c ^ (n + 1)).toNat : ℤ) - c ^ (n + 1) := by
    linarith [hu_eq n, hc_eq]
  rw [hu_n, hrep_n, hfn, hd1, hd2]

/-- Real-floor form of `modDiv_int_rep`. -/
theorem floor_modDiv_int_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {c : ℤ} (hc0 : 0 < c)
    (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      s n =
        ⌊((((((b : ℤ) ^ (n * (d - 1) + Nat.ceil ((n : ℝ) / 2)) +
              (b : ℤ) ^ (n ^ 2) *
                (numPoly (d + 1) (shiftPolyCoeffs d α c) (fun m ↦ s m + c ^ (m + 1))).eval
                  ((b : ℤ) ^ n)) %
            (recurrencePoly (d + 1) (shiftPolyCoeffs d α c)).eval ((b : ℤ) ^ n)) : ℤ) : ℝ) /
          ((b : ℝ) ^ (n * d)))⌋ - c ^ (n + 1) := by
  let cNat : ℕ := c.toNat
  have hc_eq : (cNat : ℤ) = c := Int.toNat_of_nonneg hc0.le
  obtain ⟨hu_eq, hu_rec⟩ := shifted_nat_rec α hs hc0 hc
  obtain ⟨n₀, b₀, hrep⟩ := floor_modDiv_rep (by omega : 2 ≤ d + 1) (shiftPolyCoeffs d α c) hu_rec
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  have hrep_n := hrep b hb n hn
  have hfn : (fun m ↦ ((s m + c ^ (m + 1)).toNat : ℤ)) = fun m ↦ s m + c ^ (m + 1) :=
    funext hu_eq
  have hd1 : d + 1 - 2 = d - 1 := by omega
  have hd2 : d + 1 - 1 = d := by omega
  have hu_n : s n = ((s n + c ^ (n + 1)).toNat : ℤ) - c ^ (n + 1) := by
    linarith [hu_eq n, hc_eq]
  rw [hu_n, hrep_n, hfn, hd1, hd2]

/-- **`Cormodmodforint`:** remainder–remainder representation for an arbitrary C-recursive integer
sequence `s : ℕ → ℤ` of order `d ≥ 2` with nonzero trailing coefficient `α ⟨d - 1, _⟩ ≠ 0`,
shifted by `c ^ (n + 1)` where `0 < c` and `∀ n, |s n| < c ^ (n + 1)`. -/
theorem modMod_int_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ)
    (hα : α ⟨d - 1, by omega⟩ ≠ 0) {s : ℕ → ℤ} (hs : IsHomogRecurrence d α s) {c : ℤ}
    (hc0 : 0 < c) (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      s n =
        ((((b : ℤ) ^ (n * d + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) *
              Int.sign (shiftPolyCoeffs d α c ⟨d, Nat.lt_succ_self d⟩) *
              (numPoly (d + 1) (shiftPolyCoeffs d α c) (fun m ↦ s m + c ^ (m + 1))).eval
                ((b : ℤ) ^ n)) %
          (recurrencePoly (d + 1) (shiftPolyCoeffs d α c)).eval ((b : ℤ) ^ n)) %
          (b : ℤ) ^ n) /
          |shiftPolyCoeffs d α c ⟨d, Nat.lt_succ_self d⟩| - c ^ (n + 1) := by
  obtain ⟨hu_eq, hu_rec⟩ := shifted_nat_rec α hs hc0 hc
  have hlast_ne : shiftPolyCoeffs d α c ⟨(d + 1) - 1, by omega⟩ ≠ 0 := by
    have hd0 : 0 < d := by omega
    have hlast := shiftPolyCoeffs_last hd0 α c
    have hidx : (⟨(d + 1) - 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext rfl
    rw [hidx, hlast, neg_ne_zero]
    exact mul_ne_zero hα hc0.ne'
  obtain ⟨n₀, b₀, hrep⟩ :=
    modMod_rep (by omega : 2 ≤ d + 1) (shiftPolyCoeffs d α c) hlast_ne hu_rec
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  have hrep_n := hrep b hb n hn
  have hfn : (fun m ↦ ((s m + c ^ (m + 1)).toNat : ℤ)) = fun m ↦ s m + c ^ (m + 1) :=
    funext hu_eq
  have hu_n : s n = ((s n + c ^ (n + 1)).toNat : ℤ) - c ^ (n + 1) := by linarith [hu_eq n]
  rw [hu_n, hrep_n, hfn]
  rfl

/-- Real-division form of `modMod_int_rep`. -/
theorem real_modMod_int_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ)
    (hα : α ⟨d - 1, by omega⟩ ≠ 0) {s : ℕ → ℤ} (hs : IsHomogRecurrence d α s) {c : ℤ}
    (hc0 : 0 < c) (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      1 / |((shiftPolyCoeffs d α c ⟨d, Nat.lt_succ_self d⟩ : ℤ) : ℝ)| *
        (((((b : ℤ) ^ (n * d + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) *
              Int.sign (shiftPolyCoeffs d α c ⟨d, Nat.lt_succ_self d⟩) *
              (numPoly (d + 1) (shiftPolyCoeffs d α c) (fun m ↦ s m + c ^ (m + 1))).eval
                ((b : ℤ) ^ n)) %
            (recurrencePoly (d + 1) (shiftPolyCoeffs d α c)).eval ((b : ℤ) ^ n)) %
          (b : ℤ) ^ n : ℤ) : ℝ) - (c : ℝ) ^ (n + 1) = (s n : ℝ) := by
  obtain ⟨hu_eq, hu_rec⟩ := shifted_nat_rec α hs hc0 hc
  have hlast_ne : shiftPolyCoeffs d α c ⟨(d + 1) - 1, by omega⟩ ≠ 0 := by
    have hd0 : 0 < d := by omega
    have hlast := shiftPolyCoeffs_last hd0 α c
    have hidx : (⟨(d + 1) - 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext rfl
    rw [hidx, hlast, neg_ne_zero]
    exact mul_ne_zero hα hc0.ne'
  obtain ⟨n₀, b₀, hrep⟩ :=
    real_modMod_rep (by omega : 2 ≤ d + 1) (shiftPolyCoeffs d α c) hlast_ne hu_rec
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  have hrep_n := hrep b hb n hn
  have hfn : (fun m ↦ ((s m + c ^ (m + 1)).toNat : ℤ)) = fun m ↦ s m + c ^ (m + 1) :=
    funext hu_eq
  have hu_nR : ((s n + c ^ (n + 1)).toNat : ℝ) - (c : ℝ) ^ (n + 1) = (s n : ℝ) := by
    have hR := congrArg (Int.cast : ℤ → ℝ) (hu_eq n)
    push_cast at hR
    linarith
  rw [hfn] at hrep_n
  have hrep_n' :
      1 / |((shiftPolyCoeffs d α c ⟨d, Nat.lt_succ_self d⟩ : ℤ) : ℝ)| *
          (((((b : ℤ) ^ (n * d + Nat.ceil ((n : ℝ) / 2)) -
              (b : ℤ) ^ (n * (n + 1)) *
                Int.sign (shiftPolyCoeffs d α c ⟨d, Nat.lt_succ_self d⟩) *
                (numPoly (d + 1) (shiftPolyCoeffs d α c) (fun m ↦ s m + c ^ (m + 1))).eval
                  ((b : ℤ) ^ n)) %
              (recurrencePoly (d + 1) (shiftPolyCoeffs d α c)).eval ((b : ℤ) ^ n)) %
            (b : ℤ) ^ n : ℤ) : ℝ) = ((s n + c ^ (n + 1)).toNat : ℝ) := by
    simpa only [Nat.add_sub_cancel] using hrep_n
  linarith [hrep_n', hu_nR]

end TheoremIntegers

section Witnesses

private def gaussFib : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * gaussFib (n + 1) - 3 * gaussFib n

/-- Non-vacuity witness exercising `modDiv_int_rep` and `modMod_int_rep` on the concrete
oscillating integer sequence `OEIS A088137` (`s (n + 2) = 2 * s (n + 1) - 3 * s n`, `s 0 = 0`,
`s 1 = 1`), which takes negative values such as `s 4 = -4`. -/
example :
    gaussFib 4 = -4 ∧
      (∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
        gaussFib n =
          (((b : ℤ) ^ (n * 1 + Nat.ceil ((n : ℝ) / 2)) +
              (b : ℤ) ^ (n ^ 2) *
                (numPoly 3 (shiftPolyCoeffs 2 ![-2, 3] 11)
                  (fun m ↦ gaussFib m + (11 : ℤ) ^ (m + 1))).eval ((b : ℤ) ^ n)) %
            (recurrencePoly 3 (shiftPolyCoeffs 2 ![-2, 3] 11)).eval ((b : ℤ) ^ n)) /
            (b : ℤ) ^ (n * 2) - (11 : ℤ) ^ (n + 1)) ∧
      (∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
        gaussFib n =
          ((((b : ℤ) ^ (n * 2 + Nat.ceil ((n : ℝ) / 2)) -
              (b : ℤ) ^ (n * (n + 1)) *
                Int.sign (shiftPolyCoeffs 2 ![-2, 3] 11 ⟨2, by decide⟩) *
                (numPoly 3 (shiftPolyCoeffs 2 ![-2, 3] 11)
                  (fun m ↦ gaussFib m + (11 : ℤ) ^ (m + 1))).eval ((b : ℤ) ^ n)) %
            (recurrencePoly 3 (shiftPolyCoeffs 2 ![-2, 3] 11)).eval ((b : ℤ) ^ n)) %
            (b : ℤ) ^ n) /
            |shiftPolyCoeffs 2 ![-2, 3] 11 ⟨2, by decide⟩| - (11 : ℤ) ^ (n + 1)) := by
  have hrec : IsHomogRecurrence 2 ![-2, 3] gaussFib := by
    intro n
    simp [gaussFib, Fin.sum_univ_two]
  have hα_bound : (2 : ℤ) * ∑ j : Fin 2, |![(-2 : ℤ), 3] j| < 11 := by
    simp [Fin.sum_univ_two]
  have hinit : ∀ j : Fin 2, |gaussFib (j : ℕ)| < (11 : ℤ) ^ ((j : ℕ) + 1) := by
    intro j
    fin_cases j <;> simp [gaussFib]
  have hbound : ∀ n : ℕ, |gaussFib n| < (11 : ℤ) ^ (n + 1) :=
    abs_lt_pow_succ_of_bound hrec hα_bound hinit
  refine ⟨rfl, modDiv_int_rep (by decide) ![-2, 3] hrec (by decide) hbound,
    modMod_int_rep (by decide) ![-2, 3] (by decide) hrec (by decide) hbound⟩

end Witnesses

end Papers.arxiv_2406_06436

end
