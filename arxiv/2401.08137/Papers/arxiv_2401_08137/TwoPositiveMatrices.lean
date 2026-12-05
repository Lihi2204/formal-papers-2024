module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicSignHelpers
public import Mathlib.Data.Matrix.Basic

import Mathlib.Topology.Algebra.Ring.Real

/-!
# $k$-Positive, $2$-Positive, and Strongly $2$-Positive Cyclic Matrices

This module develops the matrix sign-structure theory from Section 2.2 and Section 3 of Gao–Zhou
(`main.tex` L313–326, L347–365, L568–575):

1. **Reversal conjugation**: `reverseConj` conjugates `Matrix (Fin n) (Fin n) ℝ` by
   `reversePerm n`, intertwining subdiagonal and superdiagonal cyclic feedback conditions.
2. **$k$-positive, $2$-positive, and strongly $2$-positive matrices**:
   `IsKPositiveMatrix`, `IsTwoPositiveMatrix`, `IsStronglyTwoPositiveMatrix`,
   `IsStrictPrevTwoPositiveMatrix`, and `IsStrictNextTwoPositiveMatrix`, the equivalence
   `isTwoPositiveMatrix_iff_isKPositiveMatrix_two` ($n \ge 3$), and the exact strict-subdiagonal
   or strict-superdiagonal dichotomy `isStronglyTwoPositiveMatrix_iff_strict_prev_or_next`.
3. **Topological properties, strict perturbation, and `Fin 3` witnesses**:
   closedness of `IsTwoPositiveMatrix`, openness of `IsStronglyTwoPositiveMatrix` along
   continuous families, uniform strict subdiagonal approximation `strictPrevPerturb`, and positive
   and negative `Fin 3` matrix witnesses.

## Main declarations

- `Papers.«arxiv-2401.08137».reverseConj`, `Papers.«arxiv-2401.08137».IsKPositiveMatrix`,
  `Papers.«arxiv-2401.08137».IsTwoPositiveMatrix`,
  `Papers.«arxiv-2401.08137».IsStronglyTwoPositiveMatrix`,
  `Papers.«arxiv-2401.08137».IsStrictPrevTwoPositiveMatrix`,
  `Papers.«arxiv-2401.08137».IsStrictNextTwoPositiveMatrix`.
- `Papers.«arxiv-2401.08137».isTwoPositiveMatrix_iff_isKPositiveMatrix_two`,
  `Papers.«arxiv-2401.08137».isStronglyTwoPositiveMatrix_iff_strict_prev_or_next`,
  `Papers.«arxiv-2401.08137».strictPrevPerturb`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.2 (`\label{k-cooperative}`, L313–326): `IsKPositiveMatrix`.
- `\label{linear system}` & `\label{linear sys assumption}` (L347–365, L568–575):
  `IsTwoPositiveMatrix`, `IsStronglyTwoPositiveMatrix`, `IsStrictPrevTwoPositiveMatrix`,
  `IsStrictNextTwoPositiveMatrix`, `isTwoPositiveMatrix_iff_isKPositiveMatrix_two`,
  `isStronglyTwoPositiveMatrix_iff_strict_prev_or_next`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology

section Matrices

section ReversalConjDefs

variable {n : ℕ}

/-- Reversal conjugation of a matrix by `reversePerm`. -/
def reverseConj (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A (reversePerm n i) (reversePerm n j)

/-- Defining equality for `reverseConj`. -/
theorem reverseConj_def (A : Matrix (Fin n) (Fin n) ℝ) :
    reverseConj A = Matrix.of fun i j ↦ A (reversePerm n i) (reversePerm n j) := (rfl)

@[simp, grind =]
theorem reverseConj_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    reverseConj A i j = A (reversePerm n i) (reversePerm n j) := (rfl)

@[simp, grind =]
theorem reverseConj_reverseConj (A : Matrix (Fin n) (Fin n) ℝ) :
    reverseConj (reverseConj A) = A := by
  ext i j
  simp

theorem reverseConj_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (reverseConj A).mulVec (x ∘ reversePerm n) i = A.mulVec x (reversePerm n i) := by
  simp only [Matrix.mulVec, dotProduct, reverseConj_apply, Function.comp_apply]
  exact Equiv.sum_comp (reversePerm n) (fun j ↦ A (reversePerm n i) j * x j)

end ReversalConjDefs

variable {n : ℕ} [NeZero n]

/-- A real `n × n` matrix is `k`-positive (in the tridiagonal-cyclic sense of Section 2.2) if its
corner entries satisfy `0 ≤ (-1)^(k-1) * A 0 (n-1)` and `0 ≤ (-1)^(k-1) * A (n-1) 0`, its
off-diagonal entries with `|i - j| = 1` are nonnegative, and all other off-diagonal entries with
`1 < |i - j| < n - 1` vanish. -/
def IsKPositiveMatrix (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 ≤ (-1 : ℝ) ^ (k - 1) * A 0 finLast ∧
  0 ≤ (-1 : ℝ) ^ (k - 1) * A finLast 0 ∧
  (∀ i j : Fin n, |(i.val : ℤ) - j.val| = 1 → 0 ≤ A i j) ∧
  (∀ i j : Fin n, 1 < |(i.val : ℤ) - j.val| → |(i.val : ℤ) - j.val| < (n : ℤ) - 1 → A i j = 0)

/-- Defining equality for `IsKPositiveMatrix`. -/
theorem isKPositiveMatrix_def (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsKPositiveMatrix k A =
      (0 ≤ (-1 : ℝ) ^ (k - 1) * A 0 finLast ∧
        0 ≤ (-1 : ℝ) ^ (k - 1) * A finLast 0 ∧
        (∀ i j : Fin n, |(i.val : ℤ) - j.val| = 1 → 0 ≤ A i j) ∧
        (∀ i j : Fin n, 1 < |(i.val : ℤ) - j.val| →
          |(i.val : ℤ) - j.val| < (n : ℤ) - 1 → A i j = 0)) := (rfl)

@[simp, grind =]
theorem isKPositiveMatrix_iff (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsKPositiveMatrix k A ↔
      0 ≤ (-1 : ℝ) ^ (k - 1) * A 0 finLast ∧
        0 ≤ (-1 : ℝ) ^ (k - 1) * A finLast 0 ∧
        (∀ i j : Fin n, |(i.val : ℤ) - j.val| = 1 → 0 ≤ A i j) ∧
        (∀ i j : Fin n, 1 < |(i.val : ℤ) - j.val| →
          |(i.val : ℤ) - j.val| < (n : ℤ) - 1 → A i j = 0) := Iff.rfl

/-- Non-strict cyclic tridiagonal `2`-positive sign structure: off-tridiagonal entries vanish,
`0 ≤ δ_i * A i (cyclicPrev i)`, and `0 ≤ δ_{cyclicNext i} * A i (cyclicNext i)`. -/
def IsTwoPositiveMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
  (∀ i : Fin n, 0 ≤ feedbackSign i * A i (ODE.cyclicPrev i)) ∧
  (∀ i : Fin n, 0 ≤ feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i))

/-- Defining equality for `IsTwoPositiveMatrix`. -/
theorem isTwoPositiveMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveMatrix A =
      ((∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
        (∀ i : Fin n, 0 ≤ feedbackSign i * A i (ODE.cyclicPrev i)) ∧
        (∀ i : Fin n, 0 ≤ feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i))) := (rfl)

@[simp, grind =]
theorem isTwoPositiveMatrix_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveMatrix A ↔
      (∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0) ∧
        (∀ i : Fin n, 0 ≤ feedbackSign i * A i (ODE.cyclicPrev i)) ∧
        (∀ i : Fin n, 0 ≤ feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) := Iff.rfl

theorem IsTwoPositiveMatrix.zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsTwoPositiveMatrix A)
    {i j : Fin n} (hij : j ≠ i) (hprev : j ≠ ODE.cyclicPrev i) (hnext : j ≠ ODE.cyclicNext i) :
    A i j = 0 :=
  hA.1 i j hij hprev hnext

theorem IsTwoPositiveMatrix.prev {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsTwoPositiveMatrix A)
    (i : Fin n) : 0 ≤ feedbackSign i * A i (ODE.cyclicPrev i) :=
  hA.2.1 i

theorem IsTwoPositiveMatrix.next {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsTwoPositiveMatrix A)
    (i : Fin n) : 0 ≤ feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i) :=
  hA.2.2 i

/-- For `3 ≤ n`, `IsTwoPositiveMatrix A` is equivalent to `IsKPositiveMatrix 2 A`. -/
theorem isTwoPositiveMatrix_iff_isKPositiveMatrix_two (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveMatrix A ↔ IsKPositiveMatrix 2 A := by
  constructor
  · rintro ⟨hzero, hprev, hnext⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hprev 0
      rw [feedbackSign_zero, cyclicPrev_zero] at h
      simpa using h
    · have h := hnext finLast
      rw [cyclicNext_last, feedbackSign_zero] at h
      simpa using h
    · intro i j hij
      have hi := i.isLt; have hj := j.isLt
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hij with h1 | h1
      · have hj_eq : j = ODE.cyclicPrev i := by
          rw [cyclicPrev_eq_of_pos (by omega)]
          ext; dsimp; omega
        have hi0 : i ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
        have h := hprev i
        rw [feedbackSign_of_ne_zero hi0, one_mul, ← hj_eq] at h
        exact h
      · have hj_eq : j = ODE.cyclicNext i := by
          rw [ODE.cyclicNext_of_lt (by omega)]
          ext; dsimp; omega
        have hni0 : ODE.cyclicNext i ≠ 0 := by
          rw [ne_eq, cyclicNext_eq_zero_iff]
          intro h; have := congrArg Fin.val h; rw [finLast_val] at this; omega
        have h := hnext i
        rw [feedbackSign_of_ne_zero hni0, one_mul, ← hj_eq] at h
        exact h
    · intro i j hgt hlt
      apply hzero i j
      · intro h; subst h; simp at hgt
      · intro h
        rw [h] at hgt hlt
        by_cases hi0 : i.val = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          rw [hi_eq, cyclicPrev_zero, Fin.val_zero, finLast_val] at hlt
          dsimp at hlt
          rw [abs_of_nonpos (by omega)] at hlt
          omega
        · rw [cyclicPrev_eq_of_pos (by omega)] at hgt
          dsimp at hgt
          rw [abs_of_nonneg (by omega)] at hgt
          omega
      · intro h
        rw [h] at hgt hlt
        have hi_isLt := i.isLt
        by_cases hil : i.val + 1 < n
        · rw [ODE.cyclicNext_of_lt hil] at hgt
          dsimp at hgt
          rw [abs_of_nonpos (by omega)] at hgt
          omega
        · have hi_eq : i = finLast := Fin.ext (by
            rw [finLast_val]
            omega)
          rw [hi_eq, cyclicNext_last, finLast_val, Fin.val_zero] at hlt
          dsimp at hlt
          have hsub0 : ((n - 1 : ℕ) : ℤ) - 0 = (n : ℤ) - 1 := by omega
          rw [hsub0, abs_of_nonneg (by omega)] at hlt
          omega
  · rintro ⟨h0l, hl0, hadj, hout⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hne hp hnx
      apply hout i j
      · have hi := i.isLt; have hj := j.isLt
        have hne_v : i.val ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
        have h1 : (i.val : ℤ) - j.val ≠ 1 := by
          intro h
          apply hp
          rw [cyclicPrev_eq_of_pos (by omega)]
          ext; dsimp; omega
        have h2 : (i.val : ℤ) - j.val ≠ -1 := by
          intro h
          apply hnx
          rw [ODE.cyclicNext_of_lt (by omega)]
          ext; dsimp; omega
        rcases le_or_gt (i.val : ℤ) j.val with hij | hij
        · rw [abs_of_nonpos (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      · have hi := i.isLt; have hj := j.isLt
        have h1 : ¬ (i.val = 0 ∧ j.val = n - 1) := by
          rintro ⟨hi0, hjl⟩
          apply hp
          have hi_eq : i = 0 := Fin.ext hi0
          rw [hi_eq, cyclicPrev_zero]
          exact Fin.ext (by simp [finLast_val, hjl])
        have h2 : ¬ (i.val = n - 1 ∧ j.val = 0) := by
          rintro ⟨hil, hj0⟩
          apply hnx
          have hi_eq : i = finLast := Fin.ext (by rw [finLast_val]; exact hil)
          rw [hi_eq, cyclicNext_last]
          exact Fin.ext (by simp [hj0])
        rcases le_or_gt (i.val : ℤ) j.val with hij | hij
        · rw [abs_of_nonpos (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
    · intro i
      by_cases hi0 : i = 0
      · subst hi0
        rw [feedbackSign_zero, cyclicPrev_zero]
        simpa using h0l
      · rw [feedbackSign_of_ne_zero hi0, one_mul]
        have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
        apply hadj
        rw [cyclicPrev_eq_of_pos hi_pos]
        dsimp
        rw [abs_of_nonneg (by omega)]
        omega
    · intro i
      by_cases hil : i = finLast
      · subst hil
        rw [cyclicNext_last, feedbackSign_zero]
        simpa using hl0
      · have hni0 : ODE.cyclicNext i ≠ 0 := by
          rwa [ne_eq, cyclicNext_eq_zero_iff]
        rw [feedbackSign_of_ne_zero hni0, one_mul]
        have hlt : i.val + 1 < n := by
          have := i.isLt
          have hne : i.val ≠ n - 1 := fun h ↦ hil (Fin.ext (by rw [finLast_val]; exact h))
          omega
        apply hadj
        rw [ODE.cyclicNext_of_lt hlt]
        dsimp
        rw [abs_of_nonpos (by omega)]
        omega

/-- Strongly `2`-positive cyclic matrix: `IsTwoPositiveMatrix A` together with the irreducibility
product condition `∏ i, A i (cyclicPrev i) + ∏ i, A i (cyclicNext i) < 0`. -/
def IsStronglyTwoPositiveMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTwoPositiveMatrix A ∧
  (∏ i : Fin n, A i (ODE.cyclicPrev i)) + (∏ i : Fin n, A i (ODE.cyclicNext i)) < 0

/-- Defining equality for `IsStronglyTwoPositiveMatrix`. -/
theorem isStronglyTwoPositiveMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyTwoPositiveMatrix A =
      (IsTwoPositiveMatrix A ∧
        (∏ i : Fin n, A i (ODE.cyclicPrev i)) + (∏ i : Fin n, A i (ODE.cyclicNext i)) < 0) :=
  (rfl)

@[simp, grind =]
theorem isStronglyTwoPositiveMatrix_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyTwoPositiveMatrix A ↔
      IsTwoPositiveMatrix A ∧
        (∏ i : Fin n, A i (ODE.cyclicPrev i)) + (∏ i : Fin n, A i (ODE.cyclicNext i)) < 0 :=
  Iff.rfl

theorem IsStronglyTwoPositiveMatrix.toIsTwoPositiveMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStronglyTwoPositiveMatrix A) : IsTwoPositiveMatrix A :=
  hA.1

theorem IsStronglyTwoPositiveMatrix.prod_lt {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStronglyTwoPositiveMatrix A) :
    (∏ i : Fin n, A i (ODE.cyclicPrev i)) + (∏ i : Fin n, A i (ODE.cyclicNext i)) < 0 :=
  hA.2

/-- Strict-subdiagonal strongly `2`-positive matrix (`0 < δ_i * A i (cyclicPrev i)` for all `i`). -/
def IsStrictPrevTwoPositiveMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTwoPositiveMatrix A ∧ ∀ i : Fin n, 0 < feedbackSign i * A i (ODE.cyclicPrev i)

theorem isStrictPrevTwoPositiveMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictPrevTwoPositiveMatrix A =
      (IsTwoPositiveMatrix A ∧ ∀ i : Fin n, 0 < feedbackSign i * A i (ODE.cyclicPrev i)) := (rfl)

@[simp, grind =]
theorem isStrictPrevTwoPositiveMatrix_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictPrevTwoPositiveMatrix A ↔
      IsTwoPositiveMatrix A ∧ ∀ i : Fin n, 0 < feedbackSign i * A i (ODE.cyclicPrev i) := Iff.rfl

theorem IsStrictPrevTwoPositiveMatrix.toIsTwoPositiveMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStrictPrevTwoPositiveMatrix A) : IsTwoPositiveMatrix A :=
  hA.1

theorem IsStrictPrevTwoPositiveMatrix.prev {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStrictPrevTwoPositiveMatrix A) (i : Fin n) :
    0 < feedbackSign i * A i (ODE.cyclicPrev i) :=
  hA.2 i

/-- Strict-superdiagonal strongly `2`-positive matrix
(`0 < δ_{cyclicNext i} * A i (cyclicNext i)` for all `i`). -/
def IsStrictNextTwoPositiveMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsTwoPositiveMatrix A ∧
    ∀ i : Fin n, 0 < feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i)

theorem isStrictNextTwoPositiveMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictNextTwoPositiveMatrix A =
      (IsTwoPositiveMatrix A ∧
        ∀ i : Fin n, 0 < feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) := (rfl)

@[simp, grind =]
theorem isStrictNextTwoPositiveMatrix_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictNextTwoPositiveMatrix A ↔
      IsTwoPositiveMatrix A ∧
        ∀ i : Fin n, 0 < feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i) := Iff.rfl

theorem IsStrictNextTwoPositiveMatrix.toIsTwoPositiveMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStrictNextTwoPositiveMatrix A) : IsTwoPositiveMatrix A :=
  hA.1

theorem IsStrictNextTwoPositiveMatrix.next {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStrictNextTwoPositiveMatrix A) (i : Fin n) :
    0 < feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i) :=
  hA.2 i

theorem prod_cyclicPrev_eq_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ i : Fin n, A i (ODE.cyclicPrev i)) =
      -(∏ i : Fin n, feedbackSign i * A i (ODE.cyclicPrev i)) := by
  rw [Finset.prod_mul_distrib, prod_feedbackSign, neg_one_mul, neg_neg]

theorem prod_cyclicNext_eq_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ i : Fin n, A i (ODE.cyclicNext i)) =
      -(∏ i : Fin n, feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) := by
  rw [Finset.prod_mul_distrib, prod_feedbackSign_cyclicNext, neg_one_mul, neg_neg]

/-- Exact dichotomy for strongly `2`-positive matrices: the cyclic product sum is negative iff
either every subdiagonal cyclic entry is strictly signed or every superdiagonal cyclic entry is
strictly signed. -/
theorem isStronglyTwoPositiveMatrix_iff_strict_prev_or_next (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyTwoPositiveMatrix A ↔
      IsStrictPrevTwoPositiveMatrix A ∨ IsStrictNextTwoPositiveMatrix A := by
  constructor
  · rintro ⟨hA, hsum⟩
    rw [prod_cyclicPrev_eq_neg, prod_cyclicNext_eq_neg] at hsum
    have hpos : 0 < (∏ i : Fin n, feedbackSign i * A i (ODE.cyclicPrev i)) +
        (∏ i : Fin n, feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) := by linarith
    have hp0 : 0 ≤ ∏ i : Fin n, feedbackSign i * A i (ODE.cyclicPrev i) :=
      Finset.prod_nonneg fun i _ ↦ hA.2.1 i
    have hq0 : 0 ≤ ∏ i : Fin n, feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i) :=
      Finset.prod_nonneg fun i _ ↦ hA.2.2 i
    have hcases : (0 < ∏ i : Fin n, feedbackSign i * A i (ODE.cyclicPrev i)) ∨
        (0 < ∏ i : Fin n, feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) := by
      by_contra h
      push Not at h
      linarith
    rcases hcases with hp | hq
    · left
      refine ⟨hA, fun i ↦ lt_of_le_of_ne (hA.2.1 i) ?_⟩
      intro heq
      have hzero : (∏ j : Fin n, feedbackSign j * A j (ODE.cyclicPrev j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) heq.symm
      linarith
    · right
      refine ⟨hA, fun i ↦ lt_of_le_of_ne (hA.2.2 i) ?_⟩
      intro heq
      have hzero : (∏ j : Fin n, feedbackSign (ODE.cyclicNext j) * A j (ODE.cyclicNext j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) heq.symm
      linarith
  · rintro (⟨hA, hprev⟩ | ⟨hA, hnext⟩)
    · refine ⟨hA, ?_⟩
      rw [prod_cyclicPrev_eq_neg, prod_cyclicNext_eq_neg]
      have hp : 0 < ∏ i : Fin n, feedbackSign i * A i (ODE.cyclicPrev i) :=
        Finset.prod_pos fun i _ ↦ hprev i
      have hq : 0 ≤ ∏ i : Fin n, feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i) :=
        Finset.prod_nonneg fun i _ ↦ hA.2.2 i
      linarith
    · refine ⟨hA, ?_⟩
      rw [prod_cyclicPrev_eq_neg, prod_cyclicNext_eq_neg]
      have hp : 0 ≤ ∏ i : Fin n, feedbackSign i * A i (ODE.cyclicPrev i) :=
        Finset.prod_nonneg fun i _ ↦ hA.2.1 i
      have hq : 0 < ∏ i : Fin n, feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i) :=
        Finset.prod_pos fun i _ ↦ hnext i
      linarith

theorem isTwoPositiveMatrix_reverseConj_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveMatrix (reverseConj A) ↔ IsTwoPositiveMatrix A := by
  have fwd : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      IsTwoPositiveMatrix M → IsTwoPositiveMatrix (reverseConj M) := by
    intro M ⟨hzero, hprev, hnext⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hne hp hnx
      rw [reverseConj_apply]
      apply hzero (reversePerm n i) (reversePerm n j)
      · intro h; exact hne ((reversePerm n).injective h)
      · intro h
        apply hnx
        have := congrArg (reversePerm n) h
        simpa [reversePerm_cyclicPrev] using this
      · intro h
        apply hp
        have := congrArg (reversePerm n) h
        simpa [reversePerm_cyclicNext] using this
    · intro i
      rw [reverseConj_apply, reversePerm_cyclicPrev, ← feedbackSign_cyclicNext_reversePerm i]
      exact hnext (reversePerm n i)
    · intro i
      rw [reverseConj_apply, reversePerm_cyclicNext, ← feedbackSign_reversePerm i]
      exact hprev (reversePerm n i)
  exact ⟨fun h ↦ by simpa using fwd (reverseConj A) h, fwd A⟩

theorem isStrictPrevTwoPositiveMatrix_reverseConj_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictPrevTwoPositiveMatrix (reverseConj A) ↔ IsStrictNextTwoPositiveMatrix A := by
  rw [IsStrictPrevTwoPositiveMatrix, IsStrictNextTwoPositiveMatrix,
    isTwoPositiveMatrix_reverseConj_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i
    have hi := h (reversePerm n i)
    rw [reverseConj_apply, reversePerm_reversePerm, reversePerm_cyclicPrev,
      reversePerm_reversePerm, feedbackSign_reversePerm] at hi
    exact hi
  · intro h i
    rw [reverseConj_apply, reversePerm_cyclicPrev, ← feedbackSign_cyclicNext_reversePerm i]
    exact h (reversePerm n i)

theorem isStrictNextTwoPositiveMatrix_reverseConj_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictNextTwoPositiveMatrix (reverseConj A) ↔ IsStrictPrevTwoPositiveMatrix A := by
  simpa using (isStrictPrevTwoPositiveMatrix_reverseConj_iff (reverseConj A)).symm

theorem isStronglyTwoPositiveMatrix_reverseConj_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyTwoPositiveMatrix (reverseConj A) ↔ IsStronglyTwoPositiveMatrix A := by
  rw [isStronglyTwoPositiveMatrix_iff_strict_prev_or_next,
    isStronglyTwoPositiveMatrix_iff_strict_prev_or_next,
    isStrictPrevTwoPositiveMatrix_reverseConj_iff,
    isStrictNextTwoPositiveMatrix_reverseConj_iff, or_comm]

/-- The set of `2`-positive matrices is closed. -/
theorem isClosed_setOf_isTwoPositiveMatrix :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | IsTwoPositiveMatrix A} := by
  have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
      ∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → A i j = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have h2 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
      ∀ i : Fin n, 0 ≤ feedbackSign i * A i (ODE.cyclicPrev i)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    exact continuous_const.mul ((continuous_apply (ODE.cyclicPrev i)).comp (continuous_apply i))
  have h3 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
      ∀ i : Fin n, 0 ≤ feedbackSign (ODE.cyclicNext i) * A i (ODE.cyclicNext i)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    exact continuous_const.mul ((continuous_apply (ODE.cyclicNext i)).comp (continuous_apply i))
  exact h1.inter (h2.inter h3)

/-- The cyclic-product strict negativity condition defines an open set of matrices. -/
theorem isOpen_setOf_cyclicProd_neg :
    IsOpen {A : Matrix (Fin n) (Fin n) ℝ |
      (∏ i : Fin n, A i (ODE.cyclicPrev i)) + (∏ i : Fin n, A i (ODE.cyclicNext i)) < 0} := by
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      (∏ i : Fin n, A i (ODE.cyclicPrev i)) + (∏ i : Fin n, A i (ODE.cyclicNext i))) := by
    refine Continuous.add ?_ ?_
    · exact continuous_finsetProd _ fun i _ ↦
        (continuous_apply (ODE.cyclicPrev i)).comp (continuous_apply i)
    · exact continuous_finsetProd _ fun i _ ↦
        (continuous_apply (ODE.cyclicNext i)).comp (continuous_apply i)
  exact isOpen_lt hcont continuous_const

/-- For any continuous family `A : α → Matrix (Fin n) (Fin n) ℝ` of `2`-positive matrices on an
open set `s`, the locus where `A t` is strongly `2`-positive is open. -/
theorem isOpen_isStronglyTwoPositiveMatrix_of_continuousOn {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsOpen s) {A : α → Matrix (Fin n) (Fin n) ℝ} (hcont : ContinuousOn A s)
    (h2pos : ∀ t ∈ s, IsTwoPositiveMatrix (A t)) :
    IsOpen {t ∈ s | IsStronglyTwoPositiveMatrix (A t)} := by
  have heq : {t ∈ s | IsStronglyTwoPositiveMatrix (A t)} =
      s ∩ A ⁻¹' {M : Matrix (Fin n) (Fin n) ℝ |
        (∏ i : Fin n, M i (ODE.cyclicPrev i)) + (∏ i : Fin n, M i (ODE.cyclicNext i)) < 0} := by
    ext t
    constructor
    · rintro ⟨ht, _, hneg⟩
      exact ⟨ht, hneg⟩
    · rintro ⟨ht, hneg⟩
      exact ⟨ht, h2pos t ht, hneg⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage hs isOpen_setOf_cyclicProd_neg

/-- Adding `ε * feedbackSign i` to the `(i, cyclicPrev i)` entry of a `2`-positive matrix yields
a strict-subdiagonal strongly `2`-positive matrix within entrywise distance `ε`. -/
def strictPrevPerturb (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j + if j = ODE.cyclicPrev i then ε * feedbackSign i else 0

@[simp, grind =]
theorem strictPrevPerturb_apply (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (i j : Fin n) :
    strictPrevPerturb A ε i j =
      A i j + if j = ODE.cyclicPrev i then ε * feedbackSign i else 0 := (rfl)

theorem isStrictPrevTwoPositiveMatrix_strictPrevPerturb (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsTwoPositiveMatrix A) {ε : ℝ} (hε : 0 < ε) :
    IsStrictPrevTwoPositiveMatrix (strictPrevPerturb A ε) := by
  have hprev : ∀ i : Fin n,
      0 < feedbackSign i * strictPrevPerturb A ε i (ODE.cyclicPrev i) := fun i ↦ by
    rw [strictPrevPerturb_apply]
    simp only [↓reduceIte]
    have hmul : feedbackSign i * (A i (ODE.cyclicPrev i) + ε * feedbackSign i) =
        feedbackSign i * A i (ODE.cyclicPrev i) + ε := by
      calc feedbackSign i * (A i (ODE.cyclicPrev i) + ε * feedbackSign i)
          = feedbackSign i * A i (ODE.cyclicPrev i) +
              ε * (feedbackSign i * feedbackSign i) := by ring
        _ = feedbackSign i * A i (ODE.cyclicPrev i) + ε := by
              rw [feedbackSign_mul_self, mul_one]
    rw [hmul]
    linarith [hA.2.1 i]
  refine ⟨⟨?_, fun i ↦ (hprev i).le, ?_⟩, hprev⟩
  · intro i j hne hp hnx
    simp only [strictPrevPerturb_apply, hp, ↓reduceIte, add_zero]
    exact hA.1 i j hne hp hnx
  · intro i
    simp only [strictPrevPerturb_apply, cyclicNext_ne_cyclicPrev hn i, ↓reduceIte, add_zero]
    exact hA.2.2 i

theorem abs_strictPrevPerturb_sub_le (A : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (i j : Fin n) :
    |strictPrevPerturb A ε i j - A i j| ≤ ε := by
  rw [strictPrevPerturb_apply, add_sub_cancel_left]
  split_ifs
  · rw [abs_mul, abs_feedbackSign, mul_one, abs_of_nonneg hε]
  · simp [hε]

end Matrices

section Witnesses

/-- Positive witness for `IsStronglyTwoPositiveMatrix` (hence `IsTwoPositiveMatrix`) on the
nontrivial matrix space `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem exists_isStronglyTwoPositiveMatrix_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsStronglyTwoPositiveMatrix A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if j = ODE.cyclicPrev i then feedbackSign i else 0
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j _ hp _
    simp [A, hp]
  · intro i
    simp [A]
  · intro i
    have hne : ODE.cyclicNext i ≠ ODE.cyclicPrev i := cyclicNext_ne_cyclicPrev (by decide) i
    simp [A, hne]
  · have hprev : (∏ i : Fin 3, A i (ODE.cyclicPrev i)) = -1 := by
      have h : (fun i : Fin 3 ↦ A i (ODE.cyclicPrev i)) = feedbackSign := by
        ext i; simp [A]
      rw [h, prod_feedbackSign]
    have hnext : (∏ i : Fin 3, A i (ODE.cyclicNext i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
      have h0 : ODE.cyclicNext (0 : Fin 3) ≠ ODE.cyclicPrev (0 : Fin 3) := by decide
      simp only [A, Matrix.of_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h h0
    rw [hprev, hnext]
    norm_num

/-- Negative witness for `IsTwoPositiveMatrix` and `IsStronglyTwoPositiveMatrix` on `Fin 3`. -/
theorem exists_not_isTwoPositiveMatrix_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      ¬ IsTwoPositiveMatrix A ∧ ¬ IsStronglyTwoPositiveMatrix A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  have hnot : ¬ IsTwoPositiveMatrix A := fun h ↦ by
    have h0 := h.2.1 (0 : Fin 3)
    rw [feedbackSign_zero] at h0
    simp only [A, Matrix.of_apply, mul_one] at h0
    norm_num at h0
  exact ⟨A, hnot, fun h ↦ hnot h.1⟩

end Witnesses

end Papers.arxiv_2401_08137
