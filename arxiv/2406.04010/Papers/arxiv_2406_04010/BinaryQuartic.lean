module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of
   fourth order three dimensional symmetric tensors", arXiv:2406.04010,
   https://arxiv.org/abs/2406.04010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Binary Quartic Forms and Positivity Criteria for Order-4 Dimension-2 Symmetric Tensors

Formalization of Sections 1 and 2 of Yisheng Song, *Positive definiteness of fourth order three
dimensional symmetric tensors* (`arXiv:2406.04010`), covering the positive (semi-)definiteness
definitions for symmetric real tensors, the binary quartic expansion of a symmetric
`CubicTensor 4 2 ℝ`, the quartic invariants $I$, $J$, and discriminant $\Delta$, the analytic
positivity and nonnegativity characterizations, the zero-diagonal counterexample to the unguarded
statements, and the characterization for binary quartic symmetric tensors with $\{\pm 1\}$ entries.

## Main declarations

* Definition 1.1 bridges: `isPosSemidef_iff_sum`, `isPosDef_iff_sum`, `even_of_isPosDef`,
  `isSymmetric_and_isPosDef_iff_even`, `even_and_isSymmetric_and_isPosSemidef_iff`.
* Order-4 dimension-2 symmetric tensor API and binomial form: `mkSymmTensor42`,
  `isSymmetric_mkSymmTensor42`, `eq_mkSymmTensor42`, `symm_0110_eq_0011`,
  `homogForm_mkSymmTensor42`, `homogForm_four_two_eq`.
* Quartic invariants and discriminant: `quarticInvI`, `quarticInvJ`, `quarticDiscriminant`,
  `quarticDiscriminant_eq`, `quarticDiscriminant_pos_iff`, `quarticDiscriminant_nonneg_iff`,
  `quarticDiscriminant_eq_zero_iff`.
* Analytic positivity criteria and zero-diagonal analysis: `BinaryQuarticPosDefCond`,
  `BinaryQuarticPosSemidefCond`, `zeroDiagCounterexample`, `zeroDiagCounterexample_properties`,
  `isPosSemidef_four_two_iff_of_diag_pos`, `isPosSemidef_four_two_iff`, `isPosDef_four_two_iff`.
* Binary quartic $\{\pm 1\}$ criteria and witness: `isPosSemidef_four_two_pm_one_iff`,
  `isPosDef_four_two_pm_one_iff`, `pmOnePosDefWitness`, `pmOnePosDefWitness_properties`.

## Source correspondence

* `main.tex`, Section 1 Definition 1.1 -> `CubicTensor.IsPosSemidef`,
  `CubicTensor.IsPosDef`, `isPosSemidef_iff_sum`, `isPosDef_iff_sum`, `even_of_isPosDef`,
  `isSymmetric_and_isPosDef_iff_even`, `even_and_isSymmetric_and_isPosSemidef_iff`.
* `main.tex`, Eq. (2.1) -> `homogForm_four_two_eq`.
* `main.tex`, Section 2 (lines 186–194) -> `quarticInvI`,
  `quarticInvJ`, `quarticDiscriminant`, `quarticDiscriminant_eq`, sign equivalences.
* `main.tex`, Lemma 2.1 -> `BinaryQuarticPosDefCond`,
  `BinaryQuarticPosSemidefCond`, `zeroDiagCounterexample`, `zeroDiagCounterexample_properties`,
  `isPosSemidef_four_two_iff_of_diag_pos`, `isPosSemidef_four_two_iff`, `isPosDef_four_two_iff`.
* `main.tex`, Lemma 2.2 ->
  `isPosSemidef_four_two_pm_one_iff`, `isPosDef_four_two_pm_one_iff`, `pmOnePosDefWitness`.
-/

@[expose] public section

namespace Papers.arxiv_2406_04010

/-! ### Section 1: Definition 1.1 bridges, symmetric constructor, and binary quartic expansion -/

section DefAndExpansion

/-- A cubic tensor is positive semidefinite iff its homogeneous sum is nonnegative on all of
`Fin n → ℝ`. -/
theorem isPosSemidef_iff_sum {m n : ℕ} (T : CubicTensor m n ℝ) :
    T.IsPosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ ∑ idx : Fin m → Fin n, T idx * ∏ k : Fin m, x (idx k) :=
  Iff.rfl

/-- A cubic tensor is positive definite iff its homogeneous sum is strictly positive on every
nonzero `x : Fin n → ℝ`. -/
theorem isPosDef_iff_sum {m n : ℕ} (T : CubicTensor m n ℝ) :
    T.IsPosDef ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ idx : Fin m → Fin n, T idx * ∏ k : Fin m, x (idx k) :=
  Iff.rfl

/-- Any positive definite cubic tensor in positive dimension `0 < n` has even order. -/
theorem even_of_isPosDef {m n : ℕ} (hn : 0 < n) {T : CubicTensor m n ℝ} (hT : T.IsPosDef) :
    Even m := by
  rcases Nat.even_or_odd m with he | ho
  · exact he
  · exact absurd hT (CubicTensor.not_isPosDef_of_odd ho hn T)

/-- For symmetric tensors in positive dimension `0 < n`, positive definiteness matches the
even-order homogeneous polynomial positivity definition. -/
theorem isSymmetric_and_isPosDef_iff_even {m n : ℕ} (hn : 0 < n) (T : CubicTensor m n ℝ) :
    (T.IsSymmetric ∧ T.IsPosDef) ↔
      (Even m ∧ T.IsSymmetric ∧
        ∀ x : Fin n → ℝ, x ≠ 0 →
          0 < ∑ idx : Fin m → Fin n, T idx * ∏ k : Fin m, x (idx k)) :=
  ⟨fun ⟨hs, hd⟩ ↦ ⟨even_of_isPosDef hn hd, hs, hd⟩, fun ⟨_, hs, hd⟩ ↦ ⟨hs, hd⟩⟩

/-- For even-order symmetric tensors, positive semidefiniteness matches nonnegativity of the
homogeneous polynomial sum. -/
theorem even_and_isSymmetric_and_isPosSemidef_iff {m n : ℕ} (T : CubicTensor m n ℝ) :
    (Even m ∧ T.IsSymmetric ∧ T.IsPosSemidef) ↔
      (Even m ∧ T.IsSymmetric ∧
        ∀ x : Fin n → ℝ, 0 ≤ ∑ idx : Fin m → Fin n, T idx * ∏ k : Fin m, x (idx k)) :=
  Iff.rfl

/-- Canonical symmetric order-4, dimension-2 cubic tensor determined by the five distinct entry
values `(a, b, c, d, e)` corresponding to `0, 1, 2, 3, 4` occurrences of index `1`. -/
def mkSymmTensor42 (a b c d e : ℝ) : CubicTensor 4 2 ℝ :=
  fun idx ↦ match CubicTensor.countModeIdx idx 1 with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

/-- Definitional expansion of `mkSymmTensor42`. -/
theorem mkSymmTensor42_def (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e =
      fun idx ↦ match CubicTensor.countModeIdx idx 1 with
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
      | _ => e := rfl

/-- Entry evaluation of `mkSymmTensor42`. -/
theorem mkSymmTensor42_apply (a b c d e : ℝ) (idx : Fin 4 → Fin 2) :
    mkSymmTensor42 a b c d e idx =
      match CubicTensor.countModeIdx idx 1 with
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
      | _ => e := rfl

/-- Diagonal `0000` entry of `mkSymmTensor42`. -/
@[simp] theorem mkSymmTensor42_0000 (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e ![0, 0, 0, 0] = a := by
  rw [mkSymmTensor42_apply, show CubicTensor.countModeIdx (![0, 0, 0, 0] : Fin 4 → Fin 2) 1 = 0
    by decide]; rfl

/-- Constant-zero diagonal entry of `mkSymmTensor42`. -/
@[simp] theorem mkSymmTensor42_const_zero (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e (fun _ ↦ 0) = a := by
  rw [mkSymmTensor42_apply, show CubicTensor.countModeIdx (fun _ : Fin 4 ↦ (0 : Fin 2)) 1 = 0
    by decide]; rfl

/-- Entry `0001` of `mkSymmTensor42`. -/
@[simp] theorem mkSymmTensor42_0001 (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e ![0, 0, 0, 1] = b := by
  rw [mkSymmTensor42_apply, show CubicTensor.countModeIdx (![0, 0, 0, 1] : Fin 4 → Fin 2) 1 = 1
    by decide]; rfl

/-- Entry `0011` of `mkSymmTensor42`. -/
@[simp] theorem mkSymmTensor42_0011 (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e ![0, 0, 1, 1] = c := by
  rw [mkSymmTensor42_apply, show CubicTensor.countModeIdx (![0, 0, 1, 1] : Fin 4 → Fin 2) 1 = 2
    by decide]; rfl

/-- Entry `0111` of `mkSymmTensor42`. -/
@[simp] theorem mkSymmTensor42_0111 (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e ![0, 1, 1, 1] = d := by
  rw [mkSymmTensor42_apply, show CubicTensor.countModeIdx (![0, 1, 1, 1] : Fin 4 → Fin 2) 1 = 3
    by decide]; rfl

/-- Diagonal `1111` entry of `mkSymmTensor42`. -/
@[simp] theorem mkSymmTensor42_1111 (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e ![1, 1, 1, 1] = e := by
  rw [mkSymmTensor42_apply, show CubicTensor.countModeIdx (![1, 1, 1, 1] : Fin 4 → Fin 2) 1 = 4
    by decide]; rfl

/-- Constant-one diagonal entry of `mkSymmTensor42`. -/
@[simp] theorem mkSymmTensor42_const_one (a b c d e : ℝ) :
    mkSymmTensor42 a b c d e (fun _ ↦ 1) = e := by
  rw [mkSymmTensor42_apply, show CubicTensor.countModeIdx (fun _ : Fin 4 ↦ (1 : Fin 2)) 1 = 4
    by decide]; rfl

/-- Every tensor `mkSymmTensor42 a b c d e` is symmetric. -/
theorem isSymmetric_mkSymmTensor42 (a b c d e : ℝ) :
    (mkSymmTensor42 a b c d e).IsSymmetric := fun π idx ↦ by
  simp [mkSymmTensor42, CubicTensor.countModeIdx_comp_perm]

private lemma eq_of_perm42 {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (π : Equiv.Perm (Fin 4)) (u v : Fin 4 → Fin 2) (huv : u = v ∘ π) : T u = T v := by
  rw [huv, hT π v]

/-- For any symmetric `T : CubicTensor 4 2 ℝ`, `T ![0, 1, 1, 0] = T ![0, 0, 1, 1]`. -/
theorem symm_0110_eq_0011 {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) :
    T ![0, 1, 1, 0] = T ![0, 0, 1, 1] :=
  eq_of_perm42 hT (Equiv.swap 1 3) ![0, 1, 1, 0] ![0, 0, 1, 1] (by decide)

/-- Diagonal entry `![0, 0, 0, 0]` coincides with `T (fun _ ↦ 0)`. -/
theorem apply_0000_eq_const (T : CubicTensor 4 2 ℝ) : T ![0, 0, 0, 0] = T (fun _ ↦ 0) :=
  congrArg T (by decide)

/-- Diagonal entry `![1, 1, 1, 1]` coincides with `T (fun _ ↦ 1)`. -/
theorem apply_1111_eq_const (T : CubicTensor 4 2 ℝ) : T ![1, 1, 1, 1] = T (fun _ ↦ 1) :=
  congrArg T (by decide)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma symm_match_perm {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (π : Equiv.Perm (Fin 4)) (u v : Fin 4 → Fin 2) (huv : u = v ∘ π)
    (n : ℕ) (hc : CubicTensor.countModeIdx u 1 = n)
    (hv : T v = mkSymmTensor42 (T ![0, 0, 0, 0]) (T ![0, 0, 0, 1]) (T ![0, 0, 1, 1])
      (T ![0, 1, 1, 1]) (T ![1, 1, 1, 1]) v)
    (hvc : CubicTensor.countModeIdx v 1 = n) :
    T u = mkSymmTensor42 (T ![0, 0, 0, 0]) (T ![0, 0, 0, 1]) (T ![0, 0, 1, 1])
      (T ![0, 1, 1, 1]) (T ![1, 1, 1, 1]) u := by
  rw [eq_of_perm42 hT π u v huv, hv, mkSymmTensor42_apply, mkSymmTensor42_apply, hc, hvc]

/-- Any symmetric order-4, dimension-2 cubic tensor equals `mkSymmTensor42` on its five
canonical entries. -/
theorem eq_mkSymmTensor42 {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) :
    T = mkSymmTensor42 (T ![0, 0, 0, 0]) (T ![0, 0, 0, 1]) (T ![0, 0, 1, 1])
      (T ![0, 1, 1, 1]) (T ![1, 1, 1, 1]) := by
  funext idx
  rw [show idx = ![idx 0, idx 1, idx 2, idx 3] from funext fun k ↦ by fin_cases k <;> rfl]
  have hsm := symm_match_perm hT
  rcases fin2_cases (idx 0) with h0 | h0 <;> rcases fin2_cases (idx 1) with h1 | h1 <;>
    rcases fin2_cases (idx 2) with h2 | h2 <;> rcases fin2_cases (idx 3) with h3 | h3 <;>
    rw [h0, h1, h2, h3]
  · exact (mkSymmTensor42_0000 _ _ _ _ _).symm
  · exact (mkSymmTensor42_0001 _ _ _ _ _).symm
  · exact hsm (Equiv.swap 2 3) _ ![0, 0, 0, 1] (by decide) 1 (by decide) (by simp) (by decide)
  · exact (mkSymmTensor42_0011 _ _ _ _ _).symm
  · exact hsm (Equiv.swap 1 3) _ ![0, 0, 0, 1] (by decide) 1 (by decide) (by simp) (by decide)
  · exact hsm (Equiv.swap 1 2) _ ![0, 0, 1, 1] (by decide) 2 (by decide) (by simp) (by decide)
  · exact hsm (Equiv.swap 1 3) _ ![0, 0, 1, 1] (by decide) 2 (by decide) (by simp) (by decide)
  · exact (mkSymmTensor42_0111 _ _ _ _ _).symm
  · exact hsm (Equiv.swap 0 3) _ ![0, 0, 0, 1] (by decide) 1 (by decide) (by simp) (by decide)
  · exact hsm (Equiv.swap 0 2) _ ![0, 0, 1, 1] (by decide) 2 (by decide) (by simp) (by decide)
  · exact hsm (Equiv.swap 0 3) _ ![0, 0, 1, 1] (by decide) 2 (by decide) (by simp) (by decide)
  · exact hsm (Equiv.swap 0 1) _ ![0, 1, 1, 1] (by decide) 3 (by decide) (by simp) (by decide)
  · exact hsm (Equiv.swap 0 2 * Equiv.swap 1 3) _ ![0, 0, 1, 1] (by decide) 2 (by decide)
      (by simp) (by decide)
  · exact hsm (Equiv.swap 0 2) _ ![0, 1, 1, 1] (by decide) 3 (by decide) (by simp) (by decide)
  · exact hsm (Equiv.swap 0 3) _ ![0, 1, 1, 1] (by decide) 3 (by decide) (by simp) (by decide)
  · exact (mkSymmTensor42_1111 _ _ _ _ _).symm

private def fin4ToFin2Equiv : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

/-- Explicit binary quartic polynomial form of `mkSymmTensor42 a b c d e`. -/
theorem homogForm_mkSymmTensor42 (a b c d e : ℝ) (x : Fin 2 → ℝ) :
    (mkSymmTensor42 a b c d e).homogForm x =
      a * x 0 ^ 4 + 4 * b * x 0 ^ 3 * x 1 + 6 * c * x 0 ^ 2 * x 1 ^ 2 +
        4 * d * x 0 * x 1 ^ 3 + e * x 1 ^ 4 := by
  rw [CubicTensor.homogForm_def, ← Equiv.sum_comp fin4ToFin2Equiv.symm]
  have hsymm (p : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
      fin4ToFin2Equiv.symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2] := rfl
  simp_rw [hsymm, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    mkSymmTensor42_apply, CubicTensor.countModeIdx_def, Fin.sum_univ_four, Fin.ext_iff,
    Fin.val_zero, Fin.val_one]
  norm_num; ring

/-- Binary quartic expansion of the homogeneous form of any symmetric `CubicTensor 4 2 ℝ`. -/
theorem homogForm_four_two_eq {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) (x : Fin 2 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
        6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
        T ![1, 1, 1, 1] * x 1 ^ 4 := by
  conv_lhs => rw [eq_mkSymmTensor42 hT, homogForm_mkSymmTensor42]

end DefAndExpansion

/-! ### Section 2: Quartic invariants `I`, `J`, and discriminant `Δ` -/

section Invariants

/-- The classical quartic invariant `I` of a binary quartic tensor `T : CubicTensor 4 2 ℝ`. -/
def quarticInvI (T : CubicTensor 4 2 ℝ) : ℝ :=
  T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
    3 * T ![0, 0, 1, 1] ^ 2

/-- Definitional expansion of `quarticInvI`. -/
theorem quarticInvI_def (T : CubicTensor 4 2 ℝ) :
    quarticInvI T =
      T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
        3 * T ![0, 0, 1, 1] ^ 2 := rfl

/-- Evaluation of `quarticInvI` on `mkSymmTensor42 a b c d e`. -/
@[simp] theorem quarticInvI_mkSymmTensor42 (a b c d e : ℝ) :
    quarticInvI (mkSymmTensor42 a b c d e) = a * e - 4 * b * d + 3 * c ^ 2 := by
  simp [quarticInvI]

/-- The classical quartic invariant `J` of a binary quartic tensor `T : CubicTensor 4 2 ℝ`. -/
def quarticInvJ (T : CubicTensor 4 2 ℝ) : ℝ :=
  T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
    2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
    T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2 -
    T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1]

/-- Definitional expansion of `quarticInvJ`. -/
theorem quarticInvJ_def (T : CubicTensor 4 2 ℝ) :
    quarticInvJ T =
      T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
        2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
        T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2 -
        T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1] := rfl

/-- Evaluation of `quarticInvJ` on `mkSymmTensor42 a b c d e`. -/
@[simp] theorem quarticInvJ_mkSymmTensor42 (a b c d e : ℝ) :
    quarticInvJ (mkSymmTensor42 a b c d e) =
      a * c * e + 2 * b * c * d - c ^ 3 - a * d ^ 2 - b ^ 2 * e := by
  simp [quarticInvJ]

/-- The quartic discriminant `Δ` of `T : CubicTensor 4 2 ℝ`. -/
def quarticDiscriminant (T : CubicTensor 4 2 ℝ) : ℝ :=
  4 * 12 ^ 3 * quarticInvI T ^ 3 - 72 ^ 2 * 6 ^ 2 * quarticInvJ T ^ 2

/-- Definitional expansion of `quarticDiscriminant`. -/
theorem quarticDiscriminant_def (T : CubicTensor 4 2 ℝ) :
    quarticDiscriminant T =
      4 * 12 ^ 3 * quarticInvI T ^ 3 - 72 ^ 2 * 6 ^ 2 * quarticInvJ T ^ 2 := rfl

/-- Factorization `Δ = 4 * 12^3 * (I^3 - 27 * J^2)`. -/
theorem quarticDiscriminant_eq (T : CubicTensor 4 2 ℝ) :
    quarticDiscriminant T = 4 * 12 ^ 3 * (quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2) := by
  rw [quarticDiscriminant_def]; ring

/-- `quarticDiscriminant T > 0` iff `I^3 - 27 * J^2 > 0`. -/
theorem quarticDiscriminant_pos_iff (T : CubicTensor 4 2 ℝ) :
    0 < quarticDiscriminant T ↔ 0 < quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 := by
  rw [quarticDiscriminant_eq]; exact mul_pos_iff_of_pos_left (by norm_num)

/-- `quarticDiscriminant T ≥ 0` iff `I^3 - 27 * J^2 ≥ 0`. -/
theorem quarticDiscriminant_nonneg_iff (T : CubicTensor 4 2 ℝ) :
    0 ≤ quarticDiscriminant T ↔ 0 ≤ quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 := by
  rw [quarticDiscriminant_eq]; exact mul_nonneg_iff_of_pos_left (by norm_num)

/-- `quarticDiscriminant T = 0` iff `I^3 - 27 * J^2 = 0`. -/
theorem quarticDiscriminant_eq_zero_iff (T : CubicTensor 4 2 ℝ) :
    quarticDiscriminant T = 0 ↔ quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 = 0 := by
  rw [quarticDiscriminant_eq, mul_eq_zero]; simp [show (4 : ℝ) * 12 ^ 3 ≠ 0 by norm_num]

end Invariants

/-! ### Section 3: Analytic positivity predicates, zero-diagonal counterexample, and criteria -/

section AnalyticCriteria

/-- Analytic condition `(I)` on the entries and invariants of `T : CubicTensor 4 2 ℝ` for positive
definiteness (requiring `0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]` for equivalence). -/
def BinaryQuarticPosDefCond (T : CubicTensor 4 2 ℝ) : Prop :=
  let a := T ![0, 0, 0, 0]; let b := T ![0, 0, 0, 1]; let c := T ![0, 0, 1, 1]
  let d := T ![0, 1, 1, 1]; let e := T ![1, 1, 1, 1]
  (quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 = 0 ∧
    b * Real.sqrt e = d * Real.sqrt a ∧
    2 * b ^ 2 + a * Real.sqrt (a * e) = 3 * a * c ∧
    3 * a * c < 3 * a * Real.sqrt (a * e)) ∨
  (0 < quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ∧
    |b * Real.sqrt e - d * Real.sqrt a| ≤
      Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
    ((-Real.sqrt (a * e) < 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
      (Real.sqrt (a * e) < c ∧
        |b * Real.sqrt e + d * Real.sqrt a| ≤
          Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3)))))

/-- Definitional expansion of `BinaryQuarticPosDefCond`. -/
theorem binaryQuarticPosDefCond_def (T : CubicTensor 4 2 ℝ) :
    BinaryQuarticPosDefCond T =
      let a := T ![0, 0, 0, 0]; let b := T ![0, 0, 0, 1]; let c := T ![0, 0, 1, 1]
      let d := T ![0, 1, 1, 1]; let e := T ![1, 1, 1, 1]
      ((quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 = 0 ∧
        b * Real.sqrt e = d * Real.sqrt a ∧
        2 * b ^ 2 + a * Real.sqrt (a * e) = 3 * a * c ∧
        3 * a * c < 3 * a * Real.sqrt (a * e)) ∨
      (0 < quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ∧
        |b * Real.sqrt e - d * Real.sqrt a| ≤
          Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
        ((-Real.sqrt (a * e) < 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
          (Real.sqrt (a * e) < c ∧
            |b * Real.sqrt e + d * Real.sqrt a| ≤
              Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3)))))) := rfl

/-- Characterization of `BinaryQuarticPosDefCond`. -/
theorem binaryQuarticPosDefCond_iff (T : CubicTensor 4 2 ℝ) :
    BinaryQuarticPosDefCond T ↔
      let a := T ![0, 0, 0, 0]; let b := T ![0, 0, 0, 1]; let c := T ![0, 0, 1, 1]
      let d := T ![0, 1, 1, 1]; let e := T ![1, 1, 1, 1]
      (quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 = 0 ∧
        b * Real.sqrt e = d * Real.sqrt a ∧
        2 * b ^ 2 + a * Real.sqrt (a * e) = 3 * a * c ∧
        3 * a * c < 3 * a * Real.sqrt (a * e)) ∨
      (0 < quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ∧
        |b * Real.sqrt e - d * Real.sqrt a| ≤
          Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
        ((-Real.sqrt (a * e) < 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
          (Real.sqrt (a * e) < c ∧
            |b * Real.sqrt e + d * Real.sqrt a| ≤
              Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3))))) := Iff.rfl

/-- Analytic condition `(II)` on the entries and invariants of `T : CubicTensor 4 2 ℝ` for
positive semidefiniteness (requiring `0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]` for
equivalence). -/
def BinaryQuarticPosSemidefCond (T : CubicTensor 4 2 ℝ) : Prop :=
  let a := T ![0, 0, 0, 0]; let b := T ![0, 0, 0, 1]; let c := T ![0, 0, 1, 1]
  let d := T ![0, 1, 1, 1]; let e := T ![1, 1, 1, 1]
  0 ≤ quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ∧
  |b * Real.sqrt e - d * Real.sqrt a| ≤
    Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
  ((-Real.sqrt (a * e) ≤ 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
    (Real.sqrt (a * e) < c ∧
      |b * Real.sqrt e + d * Real.sqrt a| ≤
        Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3))))

/-- Definitional expansion of `BinaryQuarticPosSemidefCond`. -/
theorem binaryQuarticPosSemidefCond_def (T : CubicTensor 4 2 ℝ) :
    BinaryQuarticPosSemidefCond T =
      let a := T ![0, 0, 0, 0]; let b := T ![0, 0, 0, 1]; let c := T ![0, 0, 1, 1]
      let d := T ![0, 1, 1, 1]; let e := T ![1, 1, 1, 1]
      (0 ≤ quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ∧
      |b * Real.sqrt e - d * Real.sqrt a| ≤
        Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
      ((-Real.sqrt (a * e) ≤ 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
        (Real.sqrt (a * e) < c ∧
          |b * Real.sqrt e + d * Real.sqrt a| ≤
            Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3))))) := rfl

/-- Characterization of `BinaryQuarticPosSemidefCond`. -/
theorem binaryQuarticPosSemidefCond_iff (T : CubicTensor 4 2 ℝ) :
    BinaryQuarticPosSemidefCond T ↔
      let a := T ![0, 0, 0, 0]; let b := T ![0, 0, 0, 1]; let c := T ![0, 0, 1, 1]
      let d := T ![0, 1, 1, 1]; let e := T ![1, 1, 1, 1]
      0 ≤ quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ∧
      |b * Real.sqrt e - d * Real.sqrt a| ≤
        Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
      ((-Real.sqrt (a * e) ≤ 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
        (Real.sqrt (a * e) < c ∧
          |b * Real.sqrt e + d * Real.sqrt a| ≤
            Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3)))) := Iff.rfl

/-- Symmetric binary quartic counterexample with zero diagonal entries (`0, -1, 1, 1, 0`)
satisfying both analytic conditions `(I)` and `(II)` without `Real.sqrt` totalization artifacts,
while failing positive semidefiniteness at `![3, 1]`. -/
def zeroDiagCounterexample : CubicTensor 4 2 ℝ := mkSymmTensor42 0 (-1) 1 1 0

/-- Definitional expansion of `zeroDiagCounterexample`. -/
theorem zeroDiagCounterexample_def :
    zeroDiagCounterexample = mkSymmTensor42 0 (-1) 1 1 0 := rfl

/-- `zeroDiagCounterexample` is symmetric with nonnegative diagonals and satisfies both
`BinaryQuarticPosDefCond` and `BinaryQuarticPosSemidefCond`, yet evaluates to `-42` at `![3, 1]`,
so it is neither positive semidefinite nor positive definite. -/
theorem zeroDiagCounterexample_properties :
    zeroDiagCounterexample.IsSymmetric ∧
      0 ≤ zeroDiagCounterexample ![0, 0, 0, 0] ∧
      0 ≤ zeroDiagCounterexample ![1, 1, 1, 1] ∧
      BinaryQuarticPosDefCond zeroDiagCounterexample ∧
      BinaryQuarticPosSemidefCond zeroDiagCounterexample ∧
      zeroDiagCounterexample.homogForm ![3, 1] = -42 ∧
      ¬ zeroDiagCounterexample.IsPosSemidef ∧
      ¬ zeroDiagCounterexample.IsPosDef := by
  have hsym : zeroDiagCounterexample.IsSymmetric := isSymmetric_mkSymmTensor42 _ _ _ _ _
  have ha : zeroDiagCounterexample ![0, 0, 0, 0] = 0 := by simp [zeroDiagCounterexample]
  have hb : zeroDiagCounterexample ![0, 0, 0, 1] = -1 := by simp [zeroDiagCounterexample]
  have hc : zeroDiagCounterexample ![0, 0, 1, 1] = 1 := by simp [zeroDiagCounterexample]
  have hd : zeroDiagCounterexample ![0, 1, 1, 1] = 1 := by simp [zeroDiagCounterexample]
  have he : zeroDiagCounterexample ![1, 1, 1, 1] = 0 := by simp [zeroDiagCounterexample]
  have hD : quarticInvI zeroDiagCounterexample ^ 3 - 27 * quarticInvJ zeroDiagCounterexample ^ 2 =
      100 := by simp [zeroDiagCounterexample]; norm_num
  have hcond1 : BinaryQuarticPosDefCond zeroDiagCounterexample := by
    rw [binaryQuarticPosDefCond_iff]
    refine Or.inr ⟨by rw [hD]; norm_num, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> simp [ha, hb, hc, hd, he]
  have hcond2 : BinaryQuarticPosSemidefCond zeroDiagCounterexample := by
    rw [binaryQuarticPosSemidefCond_iff]
    refine ⟨by rw [hD]; norm_num, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> simp [ha, hb, hc, hd, he]
  have heval : zeroDiagCounterexample.homogForm ![3, 1] = -42 := by
    rw [zeroDiagCounterexample_def, homogForm_mkSymmTensor42]; norm_num
  have hnpsd : ¬ zeroDiagCounterexample.IsPosSemidef := fun h ↦ by linarith [h ![3, 1], heval]
  exact ⟨hsym, ha.ge, he.ge, hcond1, hcond2, heval, hnpsd,
    fun h ↦ hnpsd (h.isPosSemidef (by decide : 0 < 4))⟩

/-! #### Private normalized binary quartic helpers (`a = 1, e = 1`) -/

private def normQuartic (B C D t : ℝ) : ℝ :=
  t ^ 4 + 4 * B * t ^ 3 + 6 * C * t ^ 2 + 4 * D * t + 1

private def normInvI (B C D : ℝ) : ℝ := 1 - 4 * B * D + 3 * C ^ 2

private def normInvJ (B C D : ℝ) : ℝ := C + 2 * B * C * D - C ^ 3 - D ^ 2 - B ^ 2

private def ferrariCubic (B C D y : ℝ) : ℝ :=
  (6 * C - 4 * B ^ 2 - 2 * y) * (1 - y ^ 2) - 4 * (D - B * y) ^ 2

private def normCondI (B C D : ℝ) : Prop :=
  (normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 = 0 ∧
    B = D ∧ 2 * B ^ 2 + 1 = 3 * C ∧ 3 * C < 3) ∨
  (0 < normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 ∧
    |B - D| ≤ Real.sqrt (6 * C + 2) ∧
    ((-1 < 3 * C ∧ 3 * C ≤ 3) ∨ (1 < C ∧ |B + D| ≤ Real.sqrt (6 * C - 2))))

private def normCondII (B C D : ℝ) : Prop :=
  0 ≤ normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 ∧
  |B - D| ≤ Real.sqrt (6 * C + 2) ∧
  ((-1 ≤ 3 * C ∧ 3 * C ≤ 3) ∨ (1 < C ∧ |B + D| ≤ Real.sqrt (6 * C - 2)))

private lemma sq_le_iff_abs_le_sqrt {u v : ℝ} (hv : 0 ≤ v) : u ^ 2 ≤ v ↔ |u| ≤ Real.sqrt v :=
  ⟨fun h ↦ by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h, fun h ↦ by
    have hsq : |u| ^ 2 ≤ Real.sqrt v ^ 2 := by nlinarith [abs_nonneg u, Real.sqrt_nonneg v]
    simpa [sq_abs, Real.sq_sqrt hv] using hsq⟩

private lemma ferrariCubic_eq (B C D y : ℝ) :
    ferrariCubic B C D y =
      2 * (y - C) ^ 3 - 2 * normInvI B C D * (y - C) + 4 * normInvJ B C D := by
  simp only [ferrariCubic, normInvI, normInvJ]; ring

private lemma normInvI_nonneg_of_disc_nonneg {B C D : ℝ}
    (hdisc : 0 ≤ normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2) : 0 ≤ normInvI B C D := by
  by_contra hlt; push Not at hlt
  have h3 : normInvI B C D ^ 3 < 0 := by nlinarith [sq_pos_of_ne_zero hlt.ne]
  nlinarith [sq_nonneg (normInvJ B C D)]

private lemma normQuartic_nonneg_of_normCondII {B C D : ℝ} (h : normCondII B C D) (t : ℝ) :
    0 ≤ normQuartic B C D t := by
  rcases h with ⟨hdisc, hBD, hC⟩
  have hCge : -1 ≤ 3 * C := by rcases hC with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hBD_sq : (B - D) ^ 2 ≤ 6 * C + 2 := (sq_le_iff_abs_le_sqrt (by linarith)).mpr hBD
  have hI_nonneg : 0 ≤ normInvI B C D := normInvI_nonneg_of_disc_nonneg hdisc
  set s := Real.sqrt (normInvI B C D / 3)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : 3 * s ^ 2 = normInvI B C D := by
    have : s ^ 2 = normInvI B C D / 3 := Real.sq_sqrt (by linarith); linarith
  set y := C - s
  have hgy : 0 ≤ ferrariCubic B C D y := by
    have h1 : ferrariCubic B C D y = 4 * (s ^ 3 + normInvJ B C D) := by
      rw [ferrariCubic_eq, show y - C = -s by simp [y], ← hs_sq]; ring
    have hs6 : (s ^ 3) ^ 2 = normInvI B C D ^ 3 / 27 := by
      have : normInvI B C D ^ 3 = (3 * s ^ 2) ^ 3 := by rw [hs_sq]
      linarith
    have hs3 : -normInvJ B C D ≤ s ^ 3 := by nlinarith [pow_nonneg hs_nonneg 3]
    linarith
  have hy_low : -1 ≤ y := by
    have hid : normInvI B C D - 3 * (C + 1) ^ 2 =
        ((B - D) ^ 2 - (6 * C + 2)) - (B + D) ^ 2 := by simp only [normInvI]; ring
    have hsq : s ^ 2 ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg (B + D)]
    have hs_le : s ≤ C + 1 := by nlinarith [show 0 ≤ C + 1 by linarith]
    linarith
  have hy_high : y ≤ 1 := by
    by_cases hC1 : C ≤ 1
    · linarith
    · push Not at hC1
      rcases hC with ⟨_, hle⟩ | ⟨_, hBpD⟩
      · linarith
      · have hBpD_sq : (B + D) ^ 2 ≤ 6 * C - 2 :=
          (sq_le_iff_abs_le_sqrt (by linarith)).mpr hBpD
        have hid : 3 * (C - 1) ^ 2 - normInvI B C D =
            ((B + D) ^ 2 - (6 * C - 2)) - (B - D) ^ 2 := by simp only [normInvI]; ring
        have hsq : (C - 1) ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg (B - D)]
        have hle_s : C - 1 ≤ s := by nlinarith [show 0 ≤ C - 1 by linarith]
        linarith
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  set v := 6 * C - 4 * B ^ 2 - 2 * y
  have hv_nonneg : 0 ≤ v := by
    rcases lt_or_eq_of_le hy2 with hy2_pos | hy2_zero
    · have hid : v * (1 - y ^ 2) = ferrariCubic B C D y + 4 * (D - B * y) ^ 2 := by
        simp only [v, ferrariCubic]; ring
      exact nonneg_of_mul_nonneg_left (by nlinarith [sq_nonneg (D - B * y)]) hy2_pos
    · have hy_pm : y = 1 ∨ y = -1 := by
        rcases mul_eq_zero.mp (by linarith : (1 - y) * (1 + y) = 0) with h1 | h1 <;>
          [left; right] <;> linarith
      rcases hy_pm with hy1 | hym1
      · have h4BD : 4 * B * D = 6 * C - 2 := by
          have hid : normInvI B C D - 3 * (C - 1) ^ 2 = (6 * C - 2) - 4 * B * D := by
            simp only [normInvI]; ring
          have : normInvI B C D = 3 * (C - 1) ^ 2 := by rw [← hs_sq, show s = C - 1 by linarith]
          linarith
        have hC_ge1 : 1 ≤ C := by linarith
        rcases eq_or_lt_of_le hC_ge1 with hC1 | hC_gt1
        · have hs0 : s = 0 := by linarith
          have hI0 : normInvI B C D = 0 := by rw [← hs_sq, hs0]; norm_num
          have hJ0 : normInvJ B C D = 0 := by
            rw [hI0] at hdisc; nlinarith [sq_nonneg (normInvJ B C D)]
          have h4BD' : 4 * B * D = 4 := by rw [← hC1] at h4BD; linarith
          have hDB : (B - D) ^ 2 = 0 := by
            rw [← hC1] at hJ0; simp only [normInvJ] at hJ0; linarith
          have h4B2 : 4 * B ^ 2 = 4 := by nlinarith [hDB]
          have hv1 : v = 6 * C - 4 * B ^ 2 - 2 * y := rfl
          rw [hy1, ← hC1] at hv1; linarith
        · rcases hC with ⟨_, hle⟩ | ⟨_, hBpD⟩
          · linarith
          · have hBpD_sq : (B + D) ^ 2 ≤ 6 * C - 2 :=
              (sq_le_iff_abs_le_sqrt (by linarith)).mpr hBpD
            have hBD_eq : (B - D) ^ 2 ≤ 0 := by
              linarith [show (B + D) ^ 2 - 4 * B * D = (B - D) ^ 2 by ring]
            have hDB : B = D := by nlinarith [sq_nonneg (B - D)]
            have h4B2 : 4 * B ^ 2 = 6 * C - 2 := by rw [← hDB] at h4BD; linarith
            simp [v, hy1]; linarith
      · have h4BD : -4 * B * D = 6 * C + 2 := by
          have hid : normInvI B C D - 3 * (C + 1) ^ 2 = -(6 * C + 2) - 4 * B * D := by
            simp only [normInvI]; ring
          have : normInvI B C D = 3 * (C + 1) ^ 2 := by rw [← hs_sq, show s = C + 1 by linarith]
          linarith
        have hBpD_sq : (B + D) ^ 2 ≤ 0 := by
          linarith [show (B - D) ^ 2 + 4 * B * D = (B + D) ^ 2 by ring]
        have hDB : D = -B := by nlinarith [sq_nonneg (B + D)]
        have h4B2 : 4 * B ^ 2 = 6 * C + 2 := by rw [hDB] at h4BD; linarith
        simp [v, hym1]; linarith
  have hdec : normQuartic B C D t =
      (t ^ 2 + 2 * B * t + y) ^ 2 + (v * t ^ 2 + 4 * (D - B * y) * t + (1 - y ^ 2)) := by
    simp only [normQuartic, v]; ring
  rw [hdec]
  rcases lt_or_eq_of_le hv_nonneg with hv_pos | hv_zero
  · have hq : 0 ≤ v * (v * t ^ 2 + 4 * (D - B * y) * t + (1 - y ^ 2)) := by
      have hid : v * (v * t ^ 2 + 4 * (D - B * y) * t + (1 - y ^ 2)) =
          (v * t + 2 * (D - B * y)) ^ 2 + ferrariCubic B C D y := by
        simp only [v, ferrariCubic]; ring
      rw [hid]; exact add_nonneg (sq_nonneg _) hgy
    exact add_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right hq hv_pos)
  · have hDBy : D - B * y = 0 := by
      have hid : -4 * (D - B * y) ^ 2 = ferrariCubic B C D y - v * (1 - y ^ 2) := by
        simp only [v, ferrariCubic]; ring
      rw [← hv_zero, zero_mul, sub_zero] at hid; nlinarith [sq_nonneg (D - B * y)]
    rw [← hv_zero, hDBy]; nlinarith [sq_nonneg (t ^ 2 + 2 * B * t + y)]

private lemma normQuartic_hasDerivAt (B C D t : ℝ) :
    HasDerivAt (normQuartic B C D) (4 * t ^ 3 + 12 * B * t ^ 2 + 12 * C * t + 4 * D) t := by
  have h4 := hasDerivAt_pow 4 t
  have h3 := (hasDerivAt_pow 3 t).const_mul (4 * B)
  have h2 := (hasDerivAt_pow 2 t).const_mul (6 * C)
  have h1 := (hasDerivAt_id t).const_mul (4 * D)
  have h0 := hasDerivAt_const t (1 : ℝ)
  exact ((((h4.add h3).add h2).add h1).add h0).congr_deriv (by norm_num; ring)

private lemma exists_globalMin_normQuartic (B C D : ℝ) :
    ∃ t₀ : ℝ, (∀ t : ℝ, normQuartic B C D t₀ ≤ normQuartic B C D t) ∧
      t₀ ^ 3 + 3 * B * t₀ ^ 2 + 3 * C * t₀ + D = 0 := by
  let f := normQuartic B C D
  let R : ℝ := 2 + 4 * |B| + 6 * |C| + 4 * |D|
  have hR_ge : 2 ≤ R := by dsimp [R]; linarith [abs_nonneg B, abs_nonneg C, abs_nonneg D]
  have hcont : Continuous f := by
    change Continuous (fun t : ℝ ↦ t ^ 4 + 4 * B * t ^ 3 + 6 * C * t ^ 2 + 4 * D * t + 1); fun_prop
  obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hcont.continuousOn
  have ht₀_le1 : f t₀ ≤ 1 := by
    simpa [f, normQuartic] using ht₀_min (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (-R) R)
  have hbound : ∀ t : ℝ, R ≤ |t| → 1 ≤ f t := fun t ht ↦ by
    have ht1 : 1 ≤ |t| := by linarith
    have hsq : |t| ^ 2 ≤ |t| ^ 3 := by nlinarith
    have hlin : |t| ≤ |t| ^ 3 := by nlinarith
    have h4 : |(4 : ℝ)| = 4 := by norm_num
    have h6 : |(6 : ℝ)| = 6 := by norm_num
    have hB : -(4 * |B| * |t| ^ 3) ≤ 4 * B * t ^ 3 := by
      have := neg_abs_le (4 * B * t ^ 3); rw [abs_mul, abs_mul, abs_pow, h4] at this; linarith
    have hC : -(6 * |C| * |t| ^ 3) ≤ 6 * C * t ^ 2 := by
      have := neg_abs_le (6 * C * t ^ 2); rw [abs_mul, abs_mul, abs_pow, h6] at this
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 6 * |C|)]
    have hD : -(4 * |D| * |t| ^ 3) ≤ 4 * D * t := by
      have := neg_abs_le (4 * D * t); rw [abs_mul, abs_mul, h4] at this
      nlinarith [mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 4 * |D|)]
    have hlead : 0 ≤ |t| ^ 3 * (|t| - (4 * |B| + 6 * |C| + 4 * |D|)) :=
      mul_nonneg (pow_nonneg (abs_nonneg t) 3) (by dsimp [R] at ht; linarith)
    have hpow4 : t ^ 4 = |t| ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t]; ring
    change 1 ≤ t ^ 4 + 4 * B * t ^ 3 + 6 * C * t ^ 2 + 4 * D * t + 1
    linarith [show |t| ^ 4 - (4 * |B| * |t| ^ 3 + 6 * |C| * |t| ^ 3 + 4 * |D| * |t| ^ 3) =
      |t| ^ 3 * (|t| - (4 * |B| + 6 * |C| + 4 * |D|)) by ring]
  have hglobal : ∀ t : ℝ, f t₀ ≤ f t := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-R) R
    · exact ht₀_min ht
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact ht₀_le1.trans (hbound t (by rw [abs_of_neg (by linarith)]; linarith))
      · exact ht₀_le1.trans (hbound t (by rw [abs_of_pos (by linarith)]; linarith))
  have hloc : IsLocalMin f t₀ := Filter.Eventually.of_forall hglobal
  have hderiv : deriv f t₀ = 0 := hloc.deriv_eq_zero
  rw [(normQuartic_hasDerivAt B C D t₀).deriv] at hderiv; exact ⟨t₀, hglobal, by linarith⟩

private lemma ferrariCubic_nonneg_bounds {B C D y₀ : ℝ}
    (hy0_le1 : y₀ ^ 2 ≤ 1) (hv : 0 ≤ 6 * C - 4 * B ^ 2 - 2 * y₀)
    (hg : 0 ≤ ferrariCubic B C D y₀) :
    (B - D) ^ 2 ≤ 6 * C + 2 ∧ (1 < C → (B + D) ^ 2 ≤ 6 * C - 2) := by
  have hy0_bounds : -1 ≤ y₀ ∧ y₀ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hBD : (B - D) ^ 2 ≤ 6 * C + 2 := by
    by_cases hy1 : y₀ = 1
    · have hg1 : ferrariCubic B C D 1 = -4 * (D - B) ^ 2 := by simp [ferrariCubic]
      have hDB0 : (D - B) ^ 2 = 0 := by linarith [sq_nonneg (D - B), hg, hy1 ▸ hg1]
      have hDB : D = B := by linarith [sq_eq_zero_iff.mp hDB0]
      have : 0 ≤ 6 * C - 4 * B ^ 2 - 2 := by simpa [hy1] using hv
      rw [hDB]; nlinarith [sq_nonneg B]
    · by_cases hym1 : y₀ = -1
      · have hgm1 : ferrariCubic B C D (-1) = -4 * (D + B) ^ 2 := by simp [ferrariCubic]
        have hDB0 : (D + B) ^ 2 = 0 := by linarith [sq_nonneg (D + B), hg, hym1 ▸ hgm1]
        have hDB : D = -B := by linarith [sq_eq_zero_iff.mp hDB0]
        have hv' : 0 ≤ 6 * C - 4 * B ^ 2 + 2 := by simpa [hym1] using hv
        rw [hDB]; nlinarith [show (B - -B) ^ 2 = 4 * B ^ 2 by ring]
      · have hy2_pos : 0 < 1 - y₀ ^ 2 := by
          have h1 : 0 < 1 - y₀ := lt_of_le_of_ne (by linarith) (fun e ↦ hy1 (by linarith))
          have h2 : 0 < 1 + y₀ := lt_of_le_of_ne (by linarith) (fun e ↦ hym1 (by linarith))
          nlinarith
        have hid1 : (1 - y₀ ^ 2) * (6 * C + 2 - (B - D) ^ 2) =
            ferrariCubic B C D y₀ + 2 * (1 - y₀) * (B + D) ^ 2 +
              (1 + y₀) ^ 2 * (B - D) ^ 2 + 2 * (1 - y₀) * (1 + y₀) ^ 2 := by
          simp only [ferrariCubic]; ring
        have hprod : 0 ≤ (1 - y₀ ^ 2) * (6 * C + 2 - (B - D) ^ 2) := by
          rw [hid1]
          have t1 : 0 ≤ 2 * (1 - y₀) * (B + D) ^ 2 := by nlinarith [sq_nonneg (B + D)]
          have t2 : 0 ≤ (1 + y₀) ^ 2 * (B - D) ^ 2 := by positivity
          have t3 : 0 ≤ 2 * (1 - y₀) * (1 + y₀) ^ 2 := by nlinarith [sq_nonneg (1 + y₀)]
          linarith
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hy2_pos)
  refine ⟨hBD, fun hC_gt ↦ ?_⟩
  by_cases hy1 : y₀ = 1
  · have hg1 : ferrariCubic B C D 1 = -4 * (D - B) ^ 2 := by simp [ferrariCubic]
    have hDB0 : (D - B) ^ 2 = 0 := by linarith [sq_nonneg (D - B), hg, hy1 ▸ hg1]
    have hDB : D = B := by linarith [sq_eq_zero_iff.mp hDB0]
    have : 0 ≤ 6 * C - 4 * B ^ 2 - 2 := by simpa [hy1] using hv
    rw [hDB]; nlinarith [show (B + B) ^ 2 = 4 * B ^ 2 by ring]
  · by_cases hym1 : y₀ = -1
    · have hgm1 : ferrariCubic B C D (-1) = -4 * (D + B) ^ 2 := by simp [ferrariCubic]
      have hDB0 : (D + B) ^ 2 = 0 := by linarith [sq_nonneg (D + B), hg, hym1 ▸ hgm1]
      linarith [show (B + D) ^ 2 = (D + B) ^ 2 by ring]
    · have hy2_pos : 0 < 1 - y₀ ^ 2 := by
        have h1 : 0 < 1 - y₀ := lt_of_le_of_ne (by linarith) (fun e ↦ hy1 (by linarith))
        have h2 : 0 < 1 + y₀ := lt_of_le_of_ne (by linarith) (fun e ↦ hym1 (by linarith))
        nlinarith
      have hid2 : (3 - y₀) * (1 - y₀ ^ 2) * (6 * C - 2 - (B + D) ^ 2) =
          2 * ferrariCubic B C D y₀ + (1 - y₀) * (1 - y₀ ^ 2) * (6 * C - 6) +
            (1 - y₀) ^ 3 * (B + D) ^ 2 + 4 * (1 + y₀) * (B - D) ^ 2 := by
        simp only [ferrariCubic]; ring
      have hprod : 0 ≤ (3 - y₀) * (1 - y₀ ^ 2) * (6 * C - 2 - (B + D) ^ 2) := by
        rw [hid2]
        have t1 : 0 ≤ (1 - y₀) * (1 - y₀ ^ 2) * (6 * C - 6) :=
          mul_nonneg (mul_nonneg (by linarith) hy2_pos.le) (by linarith)
        have t2 : 0 ≤ (1 - y₀) ^ 3 * (B + D) ^ 2 :=
          mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _)
        have t3 : 0 ≤ 4 * (1 + y₀) * (B - D) ^ 2 := by nlinarith [sq_nonneg (B - D)]
        linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod (mul_pos (by linarith) hy2_pos))

private lemma ferrariCubic_C_sub_sqrt_ge {B C D y₀ t₀ : ℝ}
    (hy0_sq : y₀ ^ 2 ≤ 1) (hv : 0 ≤ 6 * C - 4 * B ^ 2 - 2 * y₀)
    (hg : 0 ≤ ferrariCubic B C D y₀)
    (h2DBy : 2 * (D - B * y₀) = -(6 * C - 4 * B ^ 2 - 2 * y₀) * t₀)
    (hI : 0 ≤ normInvI B C D) :
    let sI := Real.sqrt (normInvI B C D / 3)
    y₀ - C ≤ sI ∧ ferrariCubic B C D y₀ ≤ ferrariCubic B C D (C - sI) := by
  intro sI
  set v := 6 * C - 4 * B ^ 2 - 2 * y₀
  have hsI_nonneg : 0 ≤ sI := Real.sqrt_nonneg _
  have hsI_sq : 3 * sI ^ 2 = normInvI B C D := by
    have : sI ^ 2 = normInvI B C D / 3 := Real.sq_sqrt (by linarith); linarith
  have hy0C_le : y₀ - C ≤ sI := by
    by_cases hle : y₀ ≤ C
    · linarith
    · push Not at hle
      have hdiff_nonneg : 0 ≤ normInvI B C D - 3 * (y₀ - C) ^ 2 := by
        rcases lt_or_eq_of_le hv with hv_pos | hv_zero
        · have hid : 4 * v * (normInvI B C D - 3 * (y₀ - C) ^ 2) =
              4 * ferrariCubic B C D y₀ + 4 * (v * B - 2 * (D - B * y₀)) ^ 2 +
                6 * v ^ 2 * (y₀ - C) + v ^ 3 := by simp only [v, ferrariCubic, normInvI]; ring
          have hprod : 0 ≤ 4 * v * (normInvI B C D - 3 * (y₀ - C) ^ 2) := by
            rw [hid]
            have h1 : 0 ≤ 6 * v ^ 2 * (y₀ - C) := by positivity
            have h2 : 0 ≤ v ^ 3 := pow_nonneg hv_pos.le 3
            nlinarith [sq_nonneg (v * B - 2 * (D - B * y₀))]
          exact nonneg_of_mul_nonneg_right hprod (by linarith)
        · have hDBy : D = B * y₀ := by
            have : 2 * (D - B * y₀) = 0 := by rw [h2DBy, ← hv_zero]; ring
            linarith
          have hC_eq : C = (2 * B ^ 2 + y₀) / 3 := by linarith
          have hid : normInvI B C D - 3 * (y₀ - C) ^ 2 = 1 - y₀ ^ 2 := by
            simp only [normInvI]; rw [hDBy, hC_eq]; ring
          linarith
      have hsq : (y₀ - C) ^ 2 ≤ sI ^ 2 := by linarith
      nlinarith
  have hdiff : ferrariCubic B C D (C - sI) - ferrariCubic B C D y₀ =
      2 * (y₀ - C + sI) ^ 2 * (2 * sI - (y₀ - C)) := by
    rw [ferrariCubic_eq, ferrariCubic_eq, ← hsI_sq]; ring
  have hpos : 0 ≤ 2 * (y₀ - C + sI) ^ 2 * (2 * sI - (y₀ - C)) :=
    mul_nonneg (by positivity) (by linarith)
  exact ⟨hy0C_le, by linarith⟩

private lemma ferrariCubic_C_add_sqrt_le {B C D : ℝ}
    (hI : 0 ≤ normInvI B C D) (hC_gt : 1 < C → (B + D) ^ 2 ≤ 6 * C - 2) :
    let sI := Real.sqrt (normInvI B C D / 3)
    ferrariCubic B C D (C + sI) ≤ ferrariCubic B C D 1 := by
  intro sI
  have hsI_nonneg : 0 ≤ sI := Real.sqrt_nonneg _
  have hsI_sq : 3 * sI ^ 2 = normInvI B C D := by
    have : sI ^ 2 = normInvI B C D / 3 := Real.sq_sqrt (by linarith); linarith
  have hC1_le : C - 1 ≤ sI := by
    by_cases hC1 : C ≤ 1
    · linarith
    · push Not at hC1
      have hBpD := hC_gt hC1
      have hid : normInvI B C D - 3 * (C - 1) ^ 2 =
          (6 * C - 2 - (B + D) ^ 2) + (B - D) ^ 2 := by simp only [normInvI]; ring
      have hsq : (C - 1) ^ 2 ≤ sI ^ 2 := by nlinarith [sq_nonneg (B - D)]
      nlinarith
  have hdiff : ferrariCubic B C D 1 - ferrariCubic B C D (C + sI) =
      2 * (1 - C - sI) ^ 2 * (1 - C + 2 * sI) := by
    rw [ferrariCubic_eq, ferrariCubic_eq, ← hsI_sq]; ring
  linarith [mul_nonneg (by positivity : 0 ≤ 2 * (1 - C - sI) ^ 2)
    (by linarith : 0 ≤ 1 - C + 2 * sI)]

private lemma ferrariCubic_roots_prod {B C D sI : ℝ} (hsI : 3 * sI ^ 2 = normInvI B C D) :
    ferrariCubic B C D (C - sI) * ferrariCubic B C D (C + sI) =
      -(16 / 27) * (normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2) := by
  rw [ferrariCubic_eq, ferrariCubic_eq, ← hsI]; ring

private lemma normCondII_data_of_forall_nonneg {B C D : ℝ}
    (hf : ∀ t : ℝ, 0 ≤ normQuartic B C D t) :
    ∃ (t₀ y₀ : ℝ), y₀ ^ 2 ≤ 1 - normQuartic B C D t₀ ∧
      0 ≤ 6 * C - 4 * B ^ 2 - 2 * y₀ ∧
      ferrariCubic B C D y₀ = (6 * C - 4 * B ^ 2 - 2 * y₀) * normQuartic B C D t₀ ∧
      2 * (D - B * y₀) = -(6 * C - 4 * B ^ 2 - 2 * y₀) * t₀ ∧
      normCondII B C D := by
  obtain ⟨t₀, hglobal, hcrit⟩ := exists_globalMin_normQuartic B C D
  set m := normQuartic B C D t₀
  have hm_nonneg : 0 ≤ m := hf t₀
  have hD_eq : D = -(t₀ ^ 3 + 3 * B * t₀ ^ 2 + 3 * C * t₀) := by linarith
  set r := 2 * B + t₀
  set s₀ := 6 * C + 4 * r * t₀ - t₀ ^ 2
  set δ := s₀ - r ^ 2
  have hdecomp (t : ℝ) : normQuartic B C D t - m = (t - t₀) ^ 2 * ((t + r) ^ 2 + δ) := by
    simp only [m, normQuartic, δ, s₀, r]; rw [hD_eq]; ring
  have hδ_nonneg : 0 ≤ δ := by
    by_cases hne : -r ≠ t₀
    · have hval := hdecomp (-r)
      have hle : 0 ≤ normQuartic B C D (-r) - m := sub_nonneg.mpr (hglobal (-r))
      have hpos : 0 < (-r - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      rw [hval, neg_add_cancel, zero_pow two_ne_zero, zero_add] at hle
      exact nonneg_of_mul_nonneg_right hle hpos
    · push Not at hne; by_contra hlt; push Not at hlt
      set eps := Real.sqrt (-δ / 2)
      have heps_sq : eps ^ 2 = -δ / 2 := Real.sq_sqrt (by linarith)
      have hval := hdecomp (t₀ + eps)
      have hle : 0 ≤ normQuartic B C D (t₀ + eps) - m := sub_nonneg.mpr (hglobal (t₀ + eps))
      rw [hval, add_sub_cancel_left, show t₀ + eps + r = eps by linarith, heps_sq] at hle
      nlinarith
  set y₀ := -r * t₀
  have hy0_sq : y₀ ^ 2 ≤ 1 - m := by
    have h0 := hdecomp 0
    rw [show normQuartic B C D 0 = 1 by simp [normQuartic], zero_sub, neg_sq, zero_add] at h0
    have hy0_eq : y₀ ^ 2 = t₀ ^ 2 * r ^ 2 := by simp only [y₀]; ring
    nlinarith [sq_nonneg t₀]
  set v := 6 * C - 4 * B ^ 2 - 2 * y₀
  have hv_eq : v = δ := by simp only [v, δ, s₀, y₀, r]; ring
  have hv_nonneg : 0 ≤ v := hv_eq ▸ hδ_nonneg
  have h2DBy : 2 * (D - B * y₀) = -v * t₀ := by
    rw [hv_eq]; simp only [δ, s₀, y₀, r]; rw [hD_eq]; ring
  have hg_eq : ferrariCubic B C D y₀ = v * m := by
    rw [hv_eq]; simp only [ferrariCubic, δ, s₀, y₀, r, m, normQuartic]; rw [hD_eq]; ring
  have hg_nonneg : 0 ≤ ferrariCubic B C D y₀ := by rw [hg_eq]; exact mul_nonneg hv_nonneg hm_nonneg
  have hy0_le1 : y₀ ^ 2 ≤ 1 := by linarith
  obtain ⟨hBD_sq, hBpD_of_gt⟩ := ferrariCubic_nonneg_bounds hy0_le1 hv_nonneg hg_nonneg
  have h3C_low : -1 ≤ 3 * C := by nlinarith [sq_nonneg (B - D)]
  have hBD : |B - D| ≤ Real.sqrt (6 * C + 2) := (sq_le_iff_abs_le_sqrt (by linarith)).mp hBD_sq
  have hI_nonneg : 0 ≤ normInvI B C D := by
    rcases lt_or_eq_of_le hv_nonneg with hv_pos | hv_zero
    · have hid3 : 16 * v * normInvI B C D =
          16 * ferrariCubic B C D y₀ + 16 * (v * B - 2 * (D - B * y₀)) ^ 2 +
            3 * v * (4 * (y₀ - C) + v) ^ 2 + v ^ 3 := by simp only [v, ferrariCubic, normInvI]; ring
      have hprod : 0 ≤ 16 * v * normInvI B C D := by
        rw [hid3]
        have t1 : 0 ≤ 3 * v * (4 * (y₀ - C) + v) ^ 2 := by positivity
        have t2 : 0 ≤ v ^ 3 := pow_nonneg hv_pos.le 3
        nlinarith [sq_nonneg (v * B - 2 * (D - B * y₀))]
      exact nonneg_of_mul_nonneg_right hprod (by linarith)
    · have hDBy : D = B * y₀ := by
        have : 2 * (D - B * y₀) = 0 := by rw [h2DBy, ← hv_zero]; ring
        linarith
      have hC_eq : C = (2 * B ^ 2 + y₀) / 3 := by linarith
      have hid : 3 * normInvI B C D = 4 * (B ^ 2 - y₀) ^ 2 + 3 * (1 - y₀ ^ 2) := by
        simp only [normInvI]; rw [hDBy, hC_eq]; ring
      nlinarith [sq_nonneg (B ^ 2 - y₀)]
  set sI := Real.sqrt (normInvI B C D / 3)
  have hsI_sq : 3 * sI ^ 2 = normInvI B C D := by
    have : sI ^ 2 = normInvI B C D / 3 := Real.sq_sqrt (by linarith); linarith
  have hge := (ferrariCubic_C_sub_sqrt_ge hy0_le1 hv_nonneg hg_nonneg h2DBy hI_nonneg).2
  have hle := ferrariCubic_C_add_sqrt_le hI_nonneg hBpD_of_gt
  have hg1 : ferrariCubic B C D 1 ≤ 0 := by
    simp only [ferrariCubic]; nlinarith [sq_nonneg (D - B)]
  have hprod_le : ferrariCubic B C D (C - sI) * ferrariCubic B C D (C + sI) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hg_nonneg.trans hge) (hle.trans hg1)
  rw [ferrariCubic_roots_prod hsI_sq] at hprod_le
  refine ⟨t₀, y₀, hy0_sq, hv_nonneg, hg_eq, h2DBy, by linarith, hBD, ?_⟩
  by_cases hC1 : C ≤ 1
  · exact Or.inl ⟨h3C_low, by linarith⟩
  · push Not at hC1
    exact Or.inr ⟨hC1, (sq_le_iff_abs_le_sqrt (by linarith)).mp (hBpD_of_gt hC1)⟩

private lemma normCondII_of_forall_nonneg {B C D : ℝ}
    (hf : ∀ t : ℝ, 0 ≤ normQuartic B C D t) : normCondII B C D :=
  (normCondII_data_of_forall_nonneg hf).choose_spec.choose_spec.2.2.2.2

private lemma normQuartic_pos_of_normCondI {B C D : ℝ} (h : normCondI B C D) (t : ℝ) :
    0 < normQuartic B C D t := by
  rcases h with ⟨hdisc, hBD, hCeq, hClt⟩ | ⟨hdisc, hBD, hC⟩
  · have hB2 : B ^ 2 < 1 := by linarith
    have heq : normQuartic B C D t = ((t + B) ^ 2 + (1 - B ^ 2)) ^ 2 := by
      simp only [normQuartic]; rw [← hBD, show C = (2 * B ^ 2 + 1) / 3 by linarith]; ring
    rw [heq]; exact sq_pos_of_pos (by nlinarith [sq_nonneg (t + B)])
  · have hII : normCondII B C D := ⟨hdisc.le, hBD, by
      rcases hC with ⟨h1, h2⟩ | h2
      · exact Or.inl ⟨h1.le, h2⟩
      · exact Or.inr h2⟩
    have hnn := normQuartic_nonneg_of_normCondII hII
    rcases lt_or_eq_of_le (hnn t) with hpos | hzero
    · exact hpos
    · exfalso
      have hloc : IsLocalMin (normQuartic B C D) t :=
        Filter.Eventually.of_forall fun u ↦ by linarith [hnn u]
      have hderiv : deriv (normQuartic B C D) t = 0 := hloc.deriv_eq_zero
      rw [(normQuartic_hasDerivAt B C D t).deriv] at hderiv
      have hD_eq : D = -(t ^ 3 + 3 * B * t ^ 2 + 3 * C * t) := by linarith
      have ht_ne : t ≠ 0 := fun ht0 ↦ by
        have : normQuartic B C D 0 = 1 := by simp [normQuartic]
        linarith [ht0 ▸ hzero]
      set r := 2 * B + t; set s₀ := 6 * C + 4 * r * t - t ^ 2
      have hts0 : t ^ 2 * s₀ = 1 := by
        have hid : 1 - t ^ 2 * s₀ = normQuartic B C D t := by
          simp only [normQuartic, s₀, r]; rw [hD_eq]; ring
        linarith
      have hs0_eq : s₀ = (t ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
      have hB_eq : B = (r - t) / 2 := by simp only [r]; ring
      have hC_eq : C = (s₀ - 4 * r * t + t ^ 2) / 6 := by simp only [s₀]; ring
      have hD_eq' : D = t * (r * t - s₀) / 2 := by simp only [s₀, r]; rw [hD_eq]; ring
      have hzero_disc : normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 = 0 := by
        rw [hB_eq, hC_eq, hD_eq', hs0_eq]; simp only [normInvI, normInvJ]; field_simp; ring
      linarith

private lemma normCondI_of_forall_pos {B C D : ℝ}
    (hf : ∀ t : ℝ, 0 < normQuartic B C D t) : normCondI B C D := by
  obtain ⟨t₀, y₀, hy0_sq, hv_nonneg, hg_eq, h2DBy, hII⟩ :=
    normCondII_data_of_forall_nonneg fun t ↦ (hf t).le
  set m := normQuartic B C D t₀
  have hm_pos : 0 < m := hf t₀
  have h1y0_pos : 0 < 1 - y₀ ^ 2 := by linarith
  have h3C_gt : -1 < 3 * C := by
    have hsum : normQuartic B C D 1 + normQuartic B C D (-1) = 4 + 12 * C := by
      simp only [normQuartic]; ring
    linarith [hf 1, hf (-1)]
  rcases lt_or_eq_of_le hII.1 with hdisc_pos | hdisc_zero
  · refine Or.inr ⟨hdisc_pos, hII.2.1, ?_⟩
    rcases hII.2.2 with ⟨_, h2⟩ | h2
    · exact Or.inl ⟨h3C_gt, h2⟩
    · exact Or.inr h2
  · have hdisc0 : normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 = 0 := hdisc_zero.symm
    have hI_nonneg : 0 ≤ normInvI B C D := normInvI_nonneg_of_disc_nonneg hII.1
    set sI := Real.sqrt (normInvI B C D / 3)
    have hsI_sq : 3 * sI ^ 2 = normInvI B C D := by
      have : sI ^ 2 = normInvI B C D / 3 := Real.sq_sqrt (by linarith); linarith
    have hprod0 : ferrariCubic B C D (C - sI) * ferrariCubic B C D (C + sI) = 0 := by
      rw [ferrariCubic_roots_prod hsI_sq, hdisc0]; norm_num
    have hBpD_of_gt : 1 < C → (B + D) ^ 2 ≤ 6 * C - 2 := fun hC_gt ↦ by
      rcases hII.2.2 with ⟨_, hle⟩ | ⟨_, hBpD⟩
      · linarith
      · exact (sq_le_iff_abs_le_sqrt (by linarith)).mpr hBpD
    have hg_nonneg : 0 ≤ ferrariCubic B C D y₀ := by
      rw [hg_eq]; exact mul_nonneg hv_nonneg hm_pos.le
    have hsub := ferrariCubic_C_sub_sqrt_ge (by linarith) hv_nonneg hg_nonneg h2DBy hI_nonneg
    have hadd := ferrariCubic_C_add_sqrt_le hI_nonneg hBpD_of_gt
    have hgCm_ne : ferrariCubic B C D (C - sI) ≠ 0 := by
      intro hg0
      have hgy0 : ferrariCubic B C D y₀ = 0 := by linarith [hsub.2]
      have hv0 : 6 * C - 4 * B ^ 2 - 2 * y₀ = 0 := by
        rcases mul_eq_zero.mp (hg_eq.symm.trans hgy0) with h | h <;> linarith
      have hDBy : D = B * y₀ := by
        have : 2 * (D - B * y₀) = 0 := by rw [h2DBy, hv0]; ring
        linarith
      have hC_eq : C = (2 * B ^ 2 + y₀) / 3 := by linarith
      have hI_pos : 0 < normInvI B C D := by
        have hid : 3 * normInvI B C D = 4 * (B ^ 2 - y₀) ^ 2 + 3 * (1 - y₀ ^ 2) := by
          simp only [normInvI]; rw [hDBy, hC_eq]; ring
        nlinarith [sq_nonneg (B ^ 2 - y₀)]
      have hsI_pos : 0 < sI := Real.sqrt_pos.mpr (by linarith)
      have hgap : (y₀ - C) ^ 2 < sI ^ 2 := by
        have hid : normInvI B C D - 3 * (y₀ - C) ^ 2 = 1 - y₀ ^ 2 := by
          simp only [normInvI]; rw [hDBy, hC_eq]; ring
        linarith
      have h1 : 0 < y₀ - C + sI := by nlinarith
      have h2 : 0 < 2 * sI - (y₀ - C) := by linarith [hsub.1]
      have hid : ferrariCubic B C D (C - sI) - ferrariCubic B C D y₀ =
          2 * (y₀ - C + sI) ^ 2 * (2 * sI - (y₀ - C)) := by
        rw [ferrariCubic_eq, ferrariCubic_eq, ← hsI_sq]; ring
      linarith [mul_pos (by positivity : 0 < 2 * (y₀ - C + sI) ^ 2) h2]
    have hgCp_zero : ferrariCubic B C D (C + sI) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left hgCm_ne
    have hg1 : ferrariCubic B C D 1 = -4 * (D - B) ^ 2 := by simp [ferrariCubic]
    have hBD : B = D := by nlinarith [hgCp_zero, hadd, hg1, sq_nonneg (D - B)]
    have hfac : normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 =
        (3 * C + 1 + 4 * B) * (3 * C + 1 - 4 * B) * (3 * C - 2 * B ^ 2 - 1) ^ 2 := by
      rw [← hBD]; simp only [normInvI, normInvJ]; ring
    have hf1 : 0 < 3 * C + 1 + 4 * B := by
      have : normQuartic B C D 1 = 2 * (3 * C + 1 + 4 * B) := by
        rw [← hBD]; simp only [normQuartic]; ring
      linarith [hf 1]
    have hfm1 : 0 < 3 * C + 1 - 4 * B := by
      have : normQuartic B C D (-1) = 2 * (3 * C + 1 - 4 * B) := by
        rw [← hBD]; simp only [normQuartic]; ring
      linarith [hf (-1)]
    have hC_eq : 2 * B ^ 2 + 1 = 3 * C := by
      rw [hdisc0] at hfac
      rcases mul_eq_zero.mp hfac.symm with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2 <;> linarith
      · linarith [sq_eq_zero_iff.mp h3]
    have hC_lt : 3 * C < 3 := by
      by_contra hge; push Not at hge
      have hB2 : 1 ≤ B ^ 2 := by linarith
      set t₁ := -B + Real.sqrt (B ^ 2 - 1)
      have ht₁_sq : t₁ ^ 2 + 2 * B * t₁ + 1 = 0 := by
        have hsq : Real.sqrt (B ^ 2 - 1) ^ 2 = B ^ 2 - 1 := Real.sq_sqrt (by linarith)
        linarith [show (t₁ + B) ^ 2 = B ^ 2 - 1 by simpa [t₁, add_comm] using hsq]
      have hf_eq : normQuartic B C D t₁ = (t₁ ^ 2 + 2 * B * t₁ + 1) ^ 2 := by
        simp only [normQuartic]; rw [← hBD, show C = (2 * B ^ 2 + 1) / 3 by linarith]; ring
      have hz : (t₁ ^ 2 + 2 * B * t₁ + 1) ^ 2 = 0 := by rw [ht₁_sq]; norm_num
      linarith [hf t₁, hf_eq.trans hz]
    exact Or.inl ⟨hdisc0, hBD, hC_eq, hC_lt⟩

/-! #### Private rescaling bridge (`0 < a`, `0 < e` to `a = 1, e = 1`) -/

private lemma rescaled_equiv {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (ha : 0 < T ![0, 0, 0, 0]) (he : 0 < T ![1, 1, 1, 1]) :
    let a := T ![0, 0, 0, 0]; let b := T ![0, 0, 0, 1]; let c := T ![0, 0, 1, 1]
    let d := T ![0, 1, 1, 1]; let e := T ![1, 1, 1, 1]
    let sa := Real.sqrt (Real.sqrt a); let se := Real.sqrt (Real.sqrt e)
    let B := b / (sa ^ 3 * se); let C := c / (sa ^ 2 * se ^ 2); let D := d / (sa * se ^ 3)
    (T.IsPosSemidef ↔ ∀ t : ℝ, 0 ≤ normQuartic B C D t) ∧
    (T.IsPosDef ↔ ∀ t : ℝ, 0 < normQuartic B C D t) ∧
    (BinaryQuarticPosSemidefCond T ↔ normCondII B C D) ∧
    (BinaryQuarticPosDefCond T ↔ normCondI B C D) := by
  intro a b c d e sa se B C D
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)
  have hse_pos : 0 < se := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr he)
  have hsa2 : sa ^ 2 = Real.sqrt a := Real.sq_sqrt (Real.sqrt_nonneg a)
  have hse2 : se ^ 2 = Real.sqrt e := Real.sq_sqrt (Real.sqrt_nonneg e)
  have hsa4 : sa ^ 4 = a := by rw [show sa ^ 4 = (sa ^ 2) ^ 2 by ring, hsa2, Real.sq_sqrt ha.le]
  have hse4 : se ^ 4 = e := by rw [show se ^ 4 = (se ^ 2) ^ 2 by ring, hse2, Real.sq_sqrt he.le]
  have hb_eq : b = B * (sa ^ 3 * se) := by simp only [B]; field_simp [hsa_pos.ne', hse_pos.ne']
  have hc_eq : c = C * (sa ^ 2 * se ^ 2) := by simp only [C]; field_simp [hsa_pos.ne', hse_pos.ne']
  have hd_eq : d = D * (sa * se ^ 3) := by simp only [D]; field_simp [hsa_pos.ne', hse_pos.ne']
  have hform_nz (x : Fin 2 → ℝ) (hx1 : x 1 ≠ 0) :
      T.homogForm x = normQuartic B C D ((sa * x 0) / (se * x 1)) * (se * x 1) ^ 4 := by
    rw [homogForm_four_two_eq hT]
    change a * x 0 ^ 4 + 4 * b * x 0 ^ 3 * x 1 + 6 * c * x 0 ^ 2 * x 1 ^ 2 +
        4 * d * x 0 * x 1 ^ 3 + e * x 1 ^ 4 = _
    rw [← hsa4, ← hse4, hb_eq, hc_eq, hd_eq]; simp only [normQuartic]
    have hse_x1 : se * x 1 ≠ 0 := mul_ne_zero hse_pos.ne' hx1
    field_simp
  have hform_z (x : Fin 2 → ℝ) (hx1 : x 1 = 0) : T.homogForm x = a * x 0 ^ 4 := by
    rw [homogForm_four_two_eq hT, hx1]
    change a * x 0 ^ 4 + 4 * b * x 0 ^ 3 * 0 + 6 * c * x 0 ^ 2 * 0 ^ 2 +
        4 * d * x 0 * 0 ^ 3 + e * 0 ^ 4 = _; ring
  have htest (t : ℝ) : ![t / sa, 1 / se] ≠ (0 : Fin 2 → ℝ) ∧
      T.homogForm ![t / sa, 1 / se] = normQuartic B C D t := by
    have hx1 : (![t / sa, 1 / se] : Fin 2 → ℝ) 1 ≠ 0 := by simp [hse_pos.ne']
    have ht_eq : (sa * (![t / sa, 1 / se] : Fin 2 → ℝ) 0) /
        (se * (![t / sa, 1 / se] : Fin 2 → ℝ) 1) = t := by
      simp; field_simp [hsa_pos.ne', hse_pos.ne']
    have h1_eq : se * (![t / sa, 1 / se] : Fin 2 → ℝ) 1 = 1 := by simp [hse_pos.ne']
    refine ⟨fun h0 ↦ hx1 (by simpa using congrFun h0 1), ?_⟩
    rw [hform_nz _ hx1, ht_eq, h1_eq, one_pow, mul_one]
  have hpsd_iff : T.IsPosSemidef ↔ ∀ t : ℝ, 0 ≤ normQuartic B C D t :=
    ⟨fun h t ↦ by rw [← (htest t).2]; exact h ![t / sa, 1 / se], fun h x ↦ by
      by_cases hx1 : x 1 = 0
      · rw [hform_z x hx1, show x 0 ^ 4 = (x 0 ^ 2) ^ 2 by ring]; positivity
      · rw [hform_nz x hx1]; exact mul_nonneg (h _) (by positivity)⟩
  have hpd_iff : T.IsPosDef ↔ ∀ t : ℝ, 0 < normQuartic B C D t :=
    ⟨fun h t ↦ by rw [← (htest t).2]; exact h ![t / sa, 1 / se] (htest t).1, fun h x hx ↦ by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun k ↦ by fin_cases k <;> assumption)
        rw [hform_z x hx1, show x 0 ^ 4 = (x 0 ^ 2) ^ 2 by ring]; positivity
      · have hne : se * x 1 ≠ 0 := mul_ne_zero hse_pos.ne' hx1
        have hp4 : 0 < (se * x 1) ^ 4 := by
          rw [show (se * x 1) ^ 4 = ((se * x 1) ^ 2) ^ 2 by ring]; positivity
        rw [hform_nz x hx1]; exact mul_pos (h _) hp4⟩
  set k2 := sa ^ 2 * se ^ 2
  set k3 := sa ^ 3 * se ^ 3
  have hk2_pos : 0 < k2 := by positivity
  have hk3_pos : 0 < k3 := by positivity
  have hk62_pos : 0 < sa ^ 6 * se ^ 2 := by positivity
  have hae_eq : a * e = k2 ^ 2 := by rw [← hsa4, ← hse4]; simp only [k2]; ring
  have hsqrt_ae : Real.sqrt (a * e) = k2 := by rw [hae_eq, Real.sqrt_sq hk2_pos.le]
  have hsqrt_ae3 : Real.sqrt ((a * e) ^ 3) = k3 ^ 2 := by
    rw [hae_eq, show (k2 ^ 2) ^ 3 = (k3 ^ 2) ^ 2 by simp only [k2, k3]; ring,
      Real.sqrt_sq (by positivity)]
  have hdisc_eq : quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 =
      k2 ^ 6 * (normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2) := by
    have hI : quarticInvI T = k2 ^ 2 * normInvI B C D := by
      rw [quarticInvI_def]; change a * e - 4 * b * d + 3 * c ^ 2 = _
      rw [← hsa4, ← hse4, hb_eq, hc_eq, hd_eq]; simp only [k2, normInvI]; ring
    have hJ : quarticInvJ T = k2 ^ 3 * normInvJ B C D := by
      rw [quarticInvJ_def]; change a * c * e + 2 * b * c * d - c ^ 3 - a * d ^ 2 - b ^ 2 * e = _
      rw [← hsa4, ← hse4, hb_eq, hc_eq, hd_eq]; simp only [k2, normInvJ]; ring
    rw [hI, hJ]; ring
  have hsub_abs : |b * Real.sqrt e - d * Real.sqrt a| = k3 * |B - D| := by
    rw [← hse2, ← hsa2, hb_eq, hd_eq, show B * (sa ^ 3 * se) * se ^ 2 - D * (sa * se ^ 3) * sa ^ 2 =
      k3 * (B - D) by simp only [k3]; ring, abs_mul, abs_of_pos hk3_pos]
  have hadd_abs : |b * Real.sqrt e + d * Real.sqrt a| = k3 * |B + D| := by
    rw [← hse2, ← hsa2, hb_eq, hd_eq, show B * (sa ^ 3 * se) * se ^ 2 + D * (sa * se ^ 3) * sa ^ 2 =
      k3 * (B + D) by simp only [k3]; ring, abs_mul, abs_of_pos hk3_pos]
  have hsqrt_plus : Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) =
      k3 * Real.sqrt (6 * C + 2) := by
    rw [hsqrt_ae3, ← hsa4, ← hse4, hc_eq, show 6 * sa ^ 4 * (C * (sa ^ 2 * se ^ 2)) * se ^ 4 +
      2 * k3 ^ 2 = k3 ^ 2 * (6 * C + 2) by simp only [k3]; ring,
      Real.sqrt_mul (sq_nonneg k3), Real.sqrt_sq hk3_pos.le]
  have hsqrt_minus : Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3)) =
      k3 * Real.sqrt (6 * C - 2) := by
    rw [hsqrt_ae3, ← hsa4, ← hse4, hc_eq, show 6 * sa ^ 4 * (C * (sa ^ 2 * se ^ 2)) * se ^ 4 -
      2 * k3 ^ 2 = k3 ^ 2 * (6 * C - 2) by simp only [k3]; ring,
      Real.sqrt_mul (sq_nonneg k3), Real.sqrt_sq hk3_pos.le]
  have hdisc_nn : 0 ≤ quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ↔
      0 ≤ normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 :=
    hdisc_eq ▸ mul_nonneg_iff_of_pos_left (pow_pos hk2_pos 6)
  have hdisc_pos : 0 < quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ↔
      0 < normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 :=
    hdisc_eq ▸ mul_pos_iff_of_pos_left (pow_pos hk2_pos 6)
  have hdisc_z : quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 = 0 ↔
      normInvI B C D ^ 3 - 27 * normInvJ B C D ^ 2 = 0 := by
    rw [hdisc_eq, mul_eq_zero]; simp [(pow_pos hk2_pos 6).ne']
  have hC_ge : -Real.sqrt (a * e) ≤ 3 * c ↔ -1 ≤ 3 * C := by
    rw [hsqrt_ae, hc_eq, show -k2 = k2 * (-1) by ring, show 3 * (C * k2) = k2 * (3 * C) by ring]
    exact mul_le_mul_iff_right₀ hk2_pos
  have hC_gt_m1 : -Real.sqrt (a * e) < 3 * c ↔ -1 < 3 * C := by
    rw [hsqrt_ae, hc_eq, show -k2 = k2 * (-1) by ring, show 3 * (C * k2) = k2 * (3 * C) by ring]
    exact mul_lt_mul_iff_right₀ hk2_pos
  have hC_le3 : 3 * c ≤ 3 * Real.sqrt (a * e) ↔ 3 * C ≤ 3 := by
    rw [hsqrt_ae, hc_eq, show 3 * (C * k2) = k2 * (3 * C) by ring, show 3 * k2 = k2 * 3 by ring]
    exact mul_le_mul_iff_right₀ hk2_pos
  have hC_gt1 : Real.sqrt (a * e) < c ↔ 1 < C := by
    rw [hsqrt_ae, hc_eq, show k2 < C * k2 ↔ k2 * 1 < k2 * C by
      constructor <;> intro h <;> linarith]
    exact mul_lt_mul_iff_right₀ hk2_pos
  have hBD_sub : |b * Real.sqrt e - d * Real.sqrt a| ≤
      Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ↔ |B - D| ≤ Real.sqrt (6 * C + 2) :=
    hsub_abs ▸ hsqrt_plus ▸ mul_le_mul_iff_right₀ hk3_pos
  have hBD_add : |b * Real.sqrt e + d * Real.sqrt a| ≤
      Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3)) ↔ |B + D| ≤ Real.sqrt (6 * C - 2) :=
    hadd_abs ▸ hsqrt_minus ▸ mul_le_mul_iff_right₀ hk3_pos
  have hBD_eq : b * Real.sqrt e = d * Real.sqrt a ↔ B = D := by
    rw [← hse2, ← hsa2, hb_eq, hd_eq,
      show B * (sa ^ 3 * se) * se ^ 2 = k3 * B by simp only [k3]; ring,
      show D * (sa * se ^ 3) * sa ^ 2 = k3 * D by simp only [k3]; ring]
    exact ⟨mul_left_cancel₀ hk3_pos.ne', congrArg (k3 * ·)⟩
  have h2b_eq : 2 * b ^ 2 + a * Real.sqrt (a * e) = 3 * a * c ↔ 2 * B ^ 2 + 1 = 3 * C := by
    rw [hsqrt_ae, ← hsa4, hb_eq, hc_eq,
      show 2 * (B * (sa ^ 3 * se)) ^ 2 + sa ^ 4 * k2 = (sa ^ 6 * se ^ 2) * (2 * B ^ 2 + 1) by
        simp only [k2]; ring,
      show 3 * sa ^ 4 * (C * k2) = (sa ^ 6 * se ^ 2) * (3 * C) by simp only [k2]; ring]
    exact ⟨mul_left_cancel₀ hk62_pos.ne', congrArg ((sa ^ 6 * se ^ 2) * ·)⟩
  have h3a_lt : 3 * a * c < 3 * a * Real.sqrt (a * e) ↔ 3 * C < 3 := by
    rw [hsqrt_ae, ← hsa4, hc_eq,
      show 3 * sa ^ 4 * (C * k2) = (sa ^ 6 * se ^ 2) * (3 * C) by simp only [k2]; ring,
      show 3 * sa ^ 4 * k2 = (sa ^ 6 * se ^ 2) * 3 by simp only [k2]; ring]
    exact mul_lt_mul_iff_right₀ hk62_pos
  refine ⟨hpsd_iff, hpd_iff, ?_, ?_⟩
  · rw [binaryQuarticPosSemidefCond_iff]
    change (0 ≤ quarticInvI T ^ 3 - 27 * quarticInvJ T ^ 2 ∧ _) ↔ normCondII B C D
    rw [hdisc_nn, hBD_sub, hC_ge, hC_le3, hC_gt1, hBD_add]; rfl
  · rw [binaryQuarticPosDefCond_iff]
    change (_ ∨ _) ↔ normCondI B C D
    rw [hdisc_z, hBD_eq, h2b_eq, h3a_lt, hdisc_pos, hBD_sub, hC_gt_m1, hC_le3, hC_gt1, hBD_add]; rfl

/-! #### Private zero-diagonal boundary helper -/

private lemma zero_lead_quartic_nonneg_iff (b c d e : ℝ) :
    (∀ x₀ x₁ : ℝ,
        0 ≤ 4 * b * x₀ ^ 3 * x₁ + 6 * c * x₀ ^ 2 * x₁ ^ 2 + 4 * d * x₀ * x₁ ^ 3 + e * x₁ ^ 4) ↔
      (b = 0 ∧ 0 ≤ c ∧ 0 ≤ e ∧ 2 * d ^ 2 ≤ 3 * c * e) := by
  constructor
  · intro h
    have hb : b = 0 := by
      by_contra hb0
      set K : ℝ := 1 + 6 * |c| + 4 * |d| + |e|; set M : ℝ := 1 + K / (4 * |b|)
      have hM_ge1 : 1 ≤ M := le_add_of_nonneg_right (by positivity)
      set x₀ : ℝ := if 0 < b then -M else M
      have h4bx : 4 * b * x₀ ^ 3 = -(4 * |b| * M ^ 3) := by
        by_cases hbp : 0 < b
        · simp only [x₀, hbp, ↓reduceIte, abs_of_pos hbp]; ring
        · push Not at hbp; have hbn : b < 0 := lt_of_le_of_ne hbp hb0
          simp only [x₀, not_lt.mpr hbn.le, ↓reduceIte, abs_of_neg hbn]; ring
      have hx0_sq : x₀ ^ 2 = M ^ 2 := by by_cases hbp : 0 < b <;> simp [x₀, hbp]
      have h6c : 6 * c * x₀ ^ 2 ≤ 6 * |c| * M ^ 2 := by
        rw [hx0_sq]; nlinarith [le_abs_self c, sq_nonneg M]
      have h4d : 4 * d * x₀ ≤ 4 * |d| * M := by
        have hax : |x₀| = M := by
          by_cases hbp : 0 < b <;> simp [x₀, hbp, abs_of_nonneg (by linarith : 0 ≤ M)]
        calc 4 * d * x₀ ≤ |4 * d * x₀| := le_abs_self _
          _ = 4 * |d| * |x₀| := by rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
          _ = 4 * |d| * M := by rw [hax]
      have hK_lt : K < 4 * |b| * M := by
        have hbnz : 4 * |b| ≠ 0 := mul_ne_zero (by norm_num) (abs_ne_zero.mpr hb0)
        have hmulM : 4 * |b| * M = 4 * |b| + K := by dsimp [M]; field_simp
        linarith [abs_pos.mpr hb0]
      have hp := h x₀ 1; simp only [one_pow, mul_one] at hp
      have he_le : e ≤ |e| := le_abs_self e
      have hM_le : 4 * |d| * M ≤ 4 * |d| * M ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hM_ge1]) (by positivity)
      have h1_le : |e| ≤ |e| * M ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left (by nlinarith [hM_ge1] : 1 ≤ M ^ 2) (abs_nonneg e)
      have hsum_le : 6 * c * x₀ ^ 2 + 4 * d * x₀ + e ≤ K * M ^ 2 := by
        have hK_eq : K * M ^ 2 = (1 + 6 * |c| + 4 * |d| + |e|) * M ^ 2 := rfl
        nlinarith [sq_nonneg M]
      have hKM_lt : K * M ^ 2 < 4 * |b| * M ^ 3 :=
        (mul_lt_mul_of_pos_right hK_lt (by positivity)).trans_eq (by ring)
      linarith
    subst hb
    have he : 0 ≤ e := by simpa using h 0 1
    have hc : 0 ≤ c := by
      by_contra hcn; push Not at hcn
      set K : ℝ := 1 + 4 * |d| + |e|; set M : ℝ := 1 + K / (-6 * c)
      have hM_ge1 : 1 ≤ M := by
        have : 0 < -6 * c := by linarith
        exact le_add_of_nonneg_right (by positivity)
      have h6c_lt : K < -6 * c * M := by
        have hmulM : -6 * c * M = -6 * c + K := by dsimp [M]; field_simp [hcn.ne]; ring
        linarith
      have hp := h M 1; simp only [mul_zero, zero_mul, zero_add, one_pow, mul_one] at hp
      have hsum_le : 4 * d * M + e ≤ K * M := by
        have : 4 * d * M ≤ 4 * |d| * M := by nlinarith [le_abs_self d]
        nlinarith [le_abs_self e, abs_nonneg d, abs_nonneg e]
      have hKM : K * M < (-6 * c * M) * M := mul_lt_mul_of_pos_right h6c_lt (by linarith)
      linarith
    have hdisc : 2 * d ^ 2 ≤ 3 * c * e := by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hd : d = 0 := by
          by_contra hd0
          have hp := h (-(e + 1) / (4 * d)) 1
          simp only [mul_zero, zero_mul, zero_add, one_pow, mul_one] at hp
          have heq : 4 * d * (-(e + 1) / (4 * d)) + e = -1 := by field_simp [hd0]; ring
          linarith
        rw [hd]; norm_num
      · have hp := h (-d / (3 * c)) 1
        simp only [mul_zero, zero_mul, zero_add, one_pow, mul_one] at hp
        have hmul : 0 ≤ 3 * c * (6 * c * (-d / (3 * c)) ^ 2 + 4 * d * (-d / (3 * c)) + e) :=
          mul_nonneg (by linarith) hp
        have hid : 3 * c * (6 * c * (-d / (3 * c)) ^ 2 + 4 * d * (-d / (3 * c)) + e) =
            3 * c * e - 2 * d ^ 2 := by field_simp [hc_pos.ne']; ring
        linarith
    exact ⟨rfl, hc, he, hdisc⟩
  · rintro ⟨rfl, hc, he, hdisc⟩ x₀ x₁
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hd0 : d = 0 := by nlinarith [sq_nonneg d]
      rw [hd0]; simp only [mul_zero, zero_mul, zero_add]; exact mul_nonneg he (by positivity)
    · have hid : 6 * c * (4 * 0 * x₀ ^ 3 * x₁ + 6 * c * x₀ ^ 2 * x₁ ^ 2 +
          4 * d * x₀ * x₁ ^ 3 + e * x₁ ^ 4) =
          x₁ ^ 2 * ((6 * c * x₀ + 2 * d * x₁) ^ 2 + 2 * (3 * c * e - 2 * d ^ 2) * x₁ ^ 2) := by
        ring
      have hmul : 0 ≤ 6 * c * (4 * 0 * x₀ ^ 3 * x₁ + 6 * c * x₀ ^ 2 * x₁ ^ 2 +
          4 * d * x₀ * x₁ ^ 3 + e * x₁ ^ 4) := by
        rw [hid]; exact mul_nonneg (sq_nonneg x₁)
          (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg x₁)))
      exact nonneg_of_mul_nonneg_right hmul (by linarith)

/-! #### Public repaired Lemma 2.1 characterizations -/

/-- Repaired analytic characterization `(II)` of positive semidefiniteness for symmetric order-4,
dimension-2 real tensors with strictly positive diagonal entries `0 < T ![0, 0, 0, 0]` and
`0 < T ![1, 1, 1, 1]`. -/
theorem isPosSemidef_four_two_iff_of_diag_pos {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (ha : 0 < T ![0, 0, 0, 0]) (he : 0 < T ![1, 1, 1, 1]) :
    T.IsPosSemidef ↔ BinaryQuarticPosSemidefCond T := by
  obtain ⟨hpsd, _, hcondII, _⟩ := rescaled_equiv hT ha he
  rw [hpsd, hcondII]
  exact ⟨normCondII_of_forall_nonneg, normQuartic_nonneg_of_normCondII⟩

/-- Complete unconditional analytic characterization of positive semidefiniteness for any symmetric
order-4, dimension-2 real tensor, covering both the interior positive-diagonal case and the
boundary cases where one or both diagonal entries vanish. -/
theorem isPosSemidef_four_two_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) :
    T.IsPosSemidef ↔
      (0 < T ![0, 0, 0, 0] ∧ 0 < T ![1, 1, 1, 1] ∧ BinaryQuarticPosSemidefCond T) ∨
      (T ![0, 0, 0, 0] = 0 ∧ T ![0, 0, 0, 1] = 0 ∧ 0 ≤ T ![0, 0, 1, 1] ∧
        0 ≤ T ![1, 1, 1, 1] ∧ 2 * T ![0, 1, 1, 1] ^ 2 ≤ 3 * T ![0, 0, 1, 1] * T ![1, 1, 1, 1]) ∨
      (T ![1, 1, 1, 1] = 0 ∧ T ![0, 1, 1, 1] = 0 ∧ 0 ≤ T ![0, 0, 1, 1] ∧
        0 ≤ T ![0, 0, 0, 0] ∧ 2 * T ![0, 0, 0, 1] ^ 2 ≤ 3 * T ![0, 0, 1, 1] * T ![0, 0, 0, 0]) := by
  set a := T ![0, 0, 0, 0]; set b := T ![0, 0, 0, 1]; set c := T ![0, 0, 1, 1]
  set d := T ![0, 1, 1, 1]; set e := T ![1, 1, 1, 1]
  have hpsd_poly : T.IsPosSemidef ↔
      ∀ x₀ x₁ : ℝ, 0 ≤ a * x₀ ^ 4 + 4 * b * x₀ ^ 3 * x₁ + 6 * c * x₀ ^ 2 * x₁ ^ 2 +
        4 * d * x₀ * x₁ ^ 3 + e * x₁ ^ 4 := by
    rw [CubicTensor.isPosSemidef_iff]
    refine ⟨fun h x₀ x₁ ↦ by simpa [homogForm_four_two_eq hT ![x₀, x₁]] using h ![x₀, x₁],
      fun h x ↦ by rw [homogForm_four_two_eq hT]; exact h (x 0) (x 1)⟩
  constructor
  · intro hpsd
    have ha_nn : 0 ≤ a := by
      change 0 ≤ T ![0, 0, 0, 0]; rw [apply_0000_eq_const T]; exact hpsd.diag_nonneg 0
    have he_nn : 0 ≤ e := by
      change 0 ≤ T ![1, 1, 1, 1]; rw [apply_1111_eq_const T]; exact hpsd.diag_nonneg 1
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · right; left
      have ha0' : a = 0 := ha0.symm
      refine ⟨ha0', (zero_lead_quartic_nonneg_iff b c d e).mp fun x₀ x₁ ↦ ?_⟩
      have := hpsd_poly.mp hpsd x₀ x₁; rwa [ha0', zero_mul, zero_add] at this
    · rcases eq_or_lt_of_le he_nn with he0 | he_pos
      · right; right
        have he0' : e = 0 := he0.symm
        refine ⟨he0', (zero_lead_quartic_nonneg_iff d c b a).mp fun x₁ x₀ ↦ ?_⟩
        have h1 := hpsd_poly.mp hpsd x₀ x₁; rw [he0'] at h1; linarith
      · exact Or.inl ⟨ha_pos, he_pos,
          (isPosSemidef_four_two_iff_of_diag_pos hT ha_pos he_pos).mp hpsd⟩
  · rintro (⟨ha_pos, he_pos, hcond⟩ | ⟨ha0, hb0, hc_nn, he_nn, hdisc⟩ |
      ⟨he0, hd0, hc_nn, ha_nn, hdisc⟩)
    · exact (isPosSemidef_four_two_iff_of_diag_pos hT ha_pos he_pos).mpr hcond
    · rw [hpsd_poly]; intro x₀ x₁
      have hp := (zero_lead_quartic_nonneg_iff b c d e).mpr ⟨hb0, hc_nn, he_nn, hdisc⟩ x₀ x₁
      rw [ha0]; linarith
    · rw [hpsd_poly]; intro x₀ x₁
      have hp := (zero_lead_quartic_nonneg_iff d c b a).mpr ⟨hd0, hc_nn, ha_nn, hdisc⟩ x₁ x₀
      rw [he0]; linarith

/-- Repaired analytic characterization `(I)` of positive definiteness for any symmetric order-4,
dimension-2 real tensor, making explicit the required diagonal positivity conditions
`0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]`. -/
theorem isPosDef_four_two_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) :
    T.IsPosDef ↔ 0 < T ![0, 0, 0, 0] ∧ 0 < T ![1, 1, 1, 1] ∧ BinaryQuarticPosDefCond T := by
  constructor
  · intro hpd
    have ha : 0 < T ![0, 0, 0, 0] := by rw [apply_0000_eq_const T]; exact hpd.diag_pos 0
    have he : 0 < T ![1, 1, 1, 1] := by rw [apply_1111_eq_const T]; exact hpd.diag_pos 1
    obtain ⟨_, hpd_iff, _, hcondI⟩ := rescaled_equiv hT ha he
    exact ⟨ha, he, hcondI.mpr (normCondI_of_forall_pos (hpd_iff.mp hpd))⟩
  · rintro ⟨ha, he, hcond⟩
    obtain ⟨_, hpd_iff, _, hcondI⟩ := rescaled_equiv hT ha he
    exact hpd_iff.mpr (normQuartic_pos_of_normCondI (hcondI.mp hcond))

end AnalyticCriteria

/-! ### Section 4: Positive (semi-)definiteness of binary quartic `{±1}` symmetric tensors -/

section PmOneCriteria

private lemma eq_one_or_neg_one_of_abs_eq_one {x : ℝ} (hx : |x| = 1) : x = 1 ∨ x = -1 :=
  abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx

/-- Analytic criterion for positive semidefiniteness of a symmetric order-4, dimension-2 tensor
whose entries lie in `{±1}` and whose diagonal entries equal `1`. -/
theorem isPosSemidef_four_two_pm_one_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 2, |T idx| = 1)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1) :
    T.IsPosSemidef ↔ T ![0, 0, 1, 1] = 1 := by
  have ha : 0 < T ![0, 0, 0, 0] := by rw [h0]; norm_num
  have he : 0 < T ![1, 1, 1, 1] := by rw [h1]; norm_num
  rw [isPosSemidef_four_two_iff_of_diag_pos hT ha he, binaryQuarticPosSemidefCond_iff]
  set b := T ![0, 0, 0, 1]; set c := T ![0, 0, 1, 1]; set d := T ![0, 1, 1, 1]
  have hb_pm : b = 1 ∨ b = -1 := eq_one_or_neg_one_of_abs_eq_one (habs ![0, 0, 0, 1])
  have hc_pm : c = 1 ∨ c = -1 := eq_one_or_neg_one_of_abs_eq_one (habs ![0, 0, 1, 1])
  have hd_pm : d = 1 ∨ d = -1 := eq_one_or_neg_one_of_abs_eq_one (habs ![0, 1, 1, 1])
  constructor
  · rintro ⟨_, _, hc_branch⟩
    rcases hc_pm with hc1 | hcm1
    · exact hc1
    · exfalso; rcases hc_branch with ⟨hle, _⟩ | ⟨hlt, _⟩ <;>
        [simp [h0, h1, hcm1] at hle; simp [h0, h1, hcm1] at hlt]; linarith
  · intro hc1
    have hI : quarticInvI T = 4 - 4 * (b * d) := by
      rw [quarticInvI_def, h0, h1, show T ![0, 0, 1, 1] = 1 from hc1]; ring
    have hJ : quarticInvJ T = 2 * (b * d) - (b ^ 2 + d ^ 2) := by
      rw [quarticInvJ_def, h0, h1, show T ![0, 0, 1, 1] = 1 from hc1]; ring
    have hb2 : b ^ 2 = 1 := by rcases hb_pm with hbv | hbv <;> rw [hbv] <;> norm_num
    have hd2 : d ^ 2 = 1 := by rcases hd_pm with hdv | hdv <;> rw [hdv] <;> norm_num
    have hbd_pm : b * d = 1 ∨ b * d = -1 := by
      rcases hb_pm with hbv | hbv <;> rcases hd_pm with hdv | hdv <;>
        [left; right; right; left] <;> rw [hbv, hdv] <;> norm_num
    refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rcases hbd_pm with hbd | hbd <;> rw [hI, hJ, hbd, hb2, hd2] <;> norm_num
    · rw [h0, h1, hc1]
      have hle := (sq_le_iff_abs_le_sqrt (by norm_num)).mp
        (show (b - d) ^ 2 ≤ 8 by rcases hbd_pm with hbd | hbd <;> nlinarith [hb2, hd2])
      convert hle using 2 <;> simp; norm_num
    · simp [h0, h1, hc1]; norm_num
    · simp [h0, h1, hc1]

/-- Analytic criterion for positive definiteness of a symmetric order-4, dimension-2 tensor whose
entries lie in `{±1}` and whose diagonal entries equal `1`. -/
theorem isPosDef_four_two_pm_one_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (habs : ∀ idx : Fin 4 → Fin 2, |T idx| = 1)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1) :
    T.IsPosDef ↔ T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1 := by
  have ha : 0 < T ![0, 0, 0, 0] := by rw [h0]; norm_num
  have he : 0 < T ![1, 1, 1, 1] := by rw [h1]; norm_num
  rw [isPosDef_four_two_iff hT, binaryQuarticPosDefCond_iff]
  set b := T ![0, 0, 0, 1]; set c := T ![0, 0, 1, 1]; set d := T ![0, 1, 1, 1]
  have hb_pm : b = 1 ∨ b = -1 := eq_one_or_neg_one_of_abs_eq_one (habs ![0, 0, 0, 1])
  have hc_pm : c = 1 ∨ c = -1 := eq_one_or_neg_one_of_abs_eq_one (habs ![0, 0, 1, 1])
  have hd_pm : d = 1 ∨ d = -1 := eq_one_or_neg_one_of_abs_eq_one (habs ![0, 1, 1, 1])
  have hb2 : b ^ 2 = 1 := by rcases hb_pm with hbv | hbv <;> rw [hbv] <;> norm_num
  have hd2 : d ^ 2 = 1 := by rcases hd_pm with hdv | hdv <;> rw [hdv] <;> norm_num
  have hbd_pm : b * d = 1 ∨ b * d = -1 := by
    rcases hb_pm with hbv | hbv <;> rcases hd_pm with hdv | hdv <;>
      [left; right; right; left] <;> rw [hbv, hdv] <;> norm_num
  constructor
  · rintro ⟨_, _, hbranch1 | hbranch2⟩
    · exfalso; rcases hbranch1 with ⟨_, _, h2b, h3c⟩
      simp only [h0, h1, mul_one, Real.sqrt_one] at h2b h3c; rw [hb2] at h2b; linarith
    · rcases hbranch2 with ⟨hdisc, _, hc_branch⟩
      have hc1 : c = 1 := by
        rcases hc_pm with hc1 | hcm1
        · exact hc1
        · exfalso; rcases hc_branch with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;>
            [simp [h0, h1, hcm1] at hlt; simp [h0, h1, hcm1] at hlt]; linarith
      have hbd : b * d = -1 := by
        rcases hbd_pm with hbd1 | hbdm1
        · exfalso
          have hI : quarticInvI T = 0 := by
            rw [quarticInvI_def, h0, h1, show T ![0, 0, 1, 1] = 1 from hc1]; linarith
          have hJ : quarticInvJ T = 0 := by
            rw [quarticInvJ_def, h0, h1, show T ![0, 0, 1, 1] = 1 from hc1]
            have : b * T ![0, 0, 1, 1] * d = 1 := by
              rw [show T ![0, 0, 1, 1] = 1 from hc1]; linarith
            linarith [hb2, hd2]
          rw [hI, hJ] at hdisc; norm_num at hdisc
        · exact hbdm1
      exact ⟨hc1, hbd⟩
  · rintro ⟨hc1, hbd⟩
    refine ⟨ha, he, Or.inr ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩⟩
    · have hI : quarticInvI T = 8 := by
        rw [quarticInvI_def, h0, h1, show T ![0, 0, 1, 1] = 1 from hc1]; linarith
      have hJ : quarticInvJ T = -4 := by
        rw [quarticInvJ_def, h0, h1, show T ![0, 0, 1, 1] = 1 from hc1]
        have : b * T ![0, 0, 1, 1] * d = -1 := by
          rw [show T ![0, 0, 1, 1] = 1 from hc1]; linarith
        linarith [hb2, hd2]
      rw [hI, hJ]; norm_num
    · rw [h0, h1, hc1]
      have hle := (sq_le_iff_abs_le_sqrt (by norm_num)).mp
        (show (b - d) ^ 2 ≤ 8 by nlinarith [hb2, hd2, hbd])
      convert hle using 2 <;> simp; norm_num
    · simp [h0, h1, hc1]; norm_num
    · simp [h0, h1, hc1]

/-- Non-degenerate positive definite symmetric binary quartic `{±1}` witness (`1, 1, 1, -1, 1`)
satisfying all hypotheses of the `{±1}` characterization jointly with `IsPosDef`. -/
def pmOnePosDefWitness : CubicTensor 4 2 ℝ := mkSymmTensor42 1 1 1 (-1) 1

/-- Definitional expansion of `pmOnePosDefWitness`. -/
theorem pmOnePosDefWitness_def :
    pmOnePosDefWitness = mkSymmTensor42 1 1 1 (-1) 1 := rfl

/-- `pmOnePosDefWitness` satisfies symmetry, entrywise `|T idx| = 1`, unit diagonals, the
characterizing conditions `T ![0, 0, 1, 1] = 1` and `T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1`,
and `IsPosDef` (hence `IsPosSemidef`). -/
theorem pmOnePosDefWitness_properties :
    pmOnePosDefWitness.IsSymmetric ∧
      (∀ idx : Fin 4 → Fin 2, |pmOnePosDefWitness idx| = 1) ∧
      pmOnePosDefWitness ![0, 0, 0, 0] = 1 ∧
      pmOnePosDefWitness ![1, 1, 1, 1] = 1 ∧
      pmOnePosDefWitness ![0, 0, 1, 1] = 1 ∧
      pmOnePosDefWitness ![0, 0, 0, 1] * pmOnePosDefWitness ![0, 1, 1, 1] = -1 ∧
      pmOnePosDefWitness.IsPosDef ∧
      pmOnePosDefWitness.IsPosSemidef := by
  have hsym : pmOnePosDefWitness.IsSymmetric := isSymmetric_mkSymmTensor42 _ _ _ _ _
  have habs : ∀ idx : Fin 4 → Fin 2, |pmOnePosDefWitness idx| = 1 := fun idx ↦ by
    rw [pmOnePosDefWitness_def, mkSymmTensor42_apply]
    rcases Nat.lt_or_ge (CubicTensor.countModeIdx idx 1) 4 with hlt | hge
    · interval_cases CubicTensor.countModeIdx idx 1 <;> norm_num
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge; rw [hk]; norm_num
  have h0 : pmOnePosDefWitness ![0, 0, 0, 0] = 1 := by simp [pmOnePosDefWitness]
  have h1 : pmOnePosDefWitness ![1, 1, 1, 1] = 1 := by simp [pmOnePosDefWitness]
  have hc : pmOnePosDefWitness ![0, 0, 1, 1] = 1 := by simp [pmOnePosDefWitness]
  have hbd : pmOnePosDefWitness ![0, 0, 0, 1] * pmOnePosDefWitness ![0, 1, 1, 1] = -1 := by
    simp [pmOnePosDefWitness]
  have hpd : pmOnePosDefWitness.IsPosDef :=
    (isPosDef_four_two_pm_one_iff hsym habs h0 h1).mpr ⟨hc, hbd⟩
  exact ⟨hsym, habs, h0, h1, hc, hbd, hpd, hpd.isPosSemidef (by decide : 0 < 4)⟩

end PmOneCriteria

end Papers.arxiv_2406_04010
