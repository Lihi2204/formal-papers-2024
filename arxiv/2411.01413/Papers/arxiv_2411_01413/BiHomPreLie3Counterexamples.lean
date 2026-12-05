module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmen Ncib and Sergei Silvestrov, "Kupershmidt operators on 3-BiHom-Poisson color algebras and
3-BiHom-pre-Poisson color algebras structures", arXiv:2411.01413 (v1),
https://arxiv.org/abs/2411.01413v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_01413.BiHomPreLie3Defs
public import Papers.arxiv_2411_01413.BiHomPreLie3Ops

import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Counterexample to Literal Reversed `ε`-Arguments in `3`-BiHom-Pre-Lie Kupershmidt Induction

Formalization of an explicit Kupershmidt counterexample demonstrating that Theorem
`\label{3-BiH-pre-Lie-idu-Kup}` (`BiHomPreLie3ColorAlg.ofKupershmidt`, `main.tex` lines 991–1021)
fails under the literal reversed `ε`-arguments `ε(x₁, x₄ + x₅)` and `ε(x₁ + x₂, x₄ + x₅)` in
`\eqref{3-BiHom-pre-Lie-color3}`–`\eqref{3-BiHom-pre-Lie-color4}` (`main.tex` lines 858–866 of
Othmen Ncib and Sergei Silvestrov, `arXiv:2411.01413v1`), while all repaired axioms of
`BiHomPreLie3ColorAlg` hold on the induced `4`-dimensional `(ℤ × ℤ)`-graded algebra over any
characteristic-zero field `K` with `CommutationFactor.skewExpIntProd 2`.

## Main declarations

- `Papers.arxiv_2411_01413.cexPreLieStdVec`, `Papers.arxiv_2411_01413.cexPLDeg4`,
  `Papers.arxiv_2411_01413.cexPreLie4Grading`.
- `Papers.arxiv_2411_01413.counterexample_ofKupershmidt_fails_literal_preLie3_axioms`.

## Source correspondence

- `main.tex` (`arXiv:2411.01413v1`, Section 4, lines 858–866,
  991–1021): `\eqref{3-BiHom-pre-Lie-color3}`, `\eqref{3-BiHom-pre-Lie-color4}`, and Theorem
  `\label{3-BiH-pre-Lie-idu-Kup}`.
-/

@[expose] public section

open scoped DirectSum
open ColorAlgebra

namespace Papers.arxiv_2411_01413

section Counterexample

/-- Standard basis vector `e_i` of `Fin 4 → K`. -/
def cexPreLieStdVec {K : Type*} [Field K] (i : Fin 4) : Fin 4 → K :=
  Pi.single i 1

private def cexPLBrace (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦
      { toFun := fun z l ↦ match l with
          | 0 => 0
          | 1 => (x 0 * y 1 - x 1 * y 0) * z 0
          | 2 => (x 0 * y 2 - x 2 * y 0) * z 0
          | 3 => (x 0 * y 1 - x 1 * y 0) * z 2 + (1 / 2 : K) * (x 0 * y 2 - x 2 * y 0) * z 1
        map_add' := fun _ _ ↦ by funext l; fin_cases l <;> simp <;> ring
        map_smul' := fun _ _ ↦ by funext l; fin_cases l <;> simp <;> ring })
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp <;> ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp <;> ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp <;> ring)
    (fun _ _ _ ↦ by ext z l; fin_cases l <;> simp <;> ring)

private lemma cexPLBrace_apply {K : Type*} [Field K] (x y z : Fin 4 → K) (l : Fin 4) :
    cexPLBrace K x y z l =
      match l with
      | 0 => 0
      | 1 => (x 0 * y 1 - x 1 * y 0) * z 0
      | 2 => (x 0 * y 2 - x 2 * y 0) * z 0
      | 3 => (x 0 * y 1 - x 1 * y 0) * z 2 + (1 / 2 : K) * (x 0 * y 2 - x 2 * y 0) * z 1 := rfl

/-- Degrees of the four standard basis vectors in `cexPreLie4Grading`. -/
def cexPLDeg4 : Fin 4 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1)

/-- `(ℤ × ℤ)`-grading on `Fin 4 → K` with degrees `(0, 0), (1, 0), (0, 1), (1, 1)` used to separate
the repaired and literal `3`-BiHom-pre-Lie axioms over `skewExpIntProd 2`. -/
def cexPreLie4Grading (K : Type*) [Field K] (a : ℤ × ℤ) : Submodule K (Fin 4 → K) :=
  Submodule.span K (cexPreLieStdVec '' {i | cexPLDeg4 i = a})

private lemma stdVecPL_mem {K : Type*} [Field K] (i : Fin 4) :
    cexPreLieStdVec i ∈ cexPreLie4Grading K (cexPLDeg4 i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private lemma stdVecPL_apply {K : Type*} [Field K] (i l : Fin 4) :
    cexPreLieStdVec i l = if i = l then (1 : K) else 0 := by
  simp [cexPreLieStdVec, Pi.single_apply, eq_comm]

private lemma cexPLBrace_stdVecPL_val {K : Type*} [Field K] (i j k l : Fin 4) :
    cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) l =
      match l, i, j, k with
      | 1, 0, 1, 0 => 1
      | 1, 1, 0, 0 => -1
      | 2, 0, 2, 0 => 1
      | 2, 2, 0, 0 => -1
      | 3, 0, 1, 2 => 1
      | 3, 1, 0, 2 => -1
      | 3, 0, 2, 1 => 1 / 2
      | 3, 2, 0, 1 => -(1 / 2)
      | _, _, _, _ => 0 := by
  rw [cexPLBrace_apply]
  fin_cases l <;> try rfl
  all_goals
    simp only [stdVecPL_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

private lemma cexPLBrace_stdVecPL_zero_of_deg_ne {K : Type*} [Field K] (i j k l : Fin 4)
    (hdl : cexPLDeg4 l ≠ cexPLDeg4 i + cexPLDeg4 j + cexPLDeg4 k) :
    cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) l = 0 := by
  rw [cexPLBrace_stdVecPL_val]
  revert hdl
  fin_cases l
  · intro _; rfl
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | (intro h; exact False.elim (h (by decide))) | (intro _; rfl)
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | (intro h; exact False.elim (h (by decide))) | (intro _; rfl)
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | (intro h; exact False.elim (h (by decide))) | (intro _; rfl)

private lemma cexPLBrace_isEven (K : Type*) [Field K] :
    IsEvenTrilinear (cexPreLie4Grading K) (cexPreLie4Grading K) (cexPreLie4Grading K)
      (cexPreLie4Grading K) (cexPLBrace K) := by
  intro a b c x y z hx hy hz
  refine Submodule.span_induction
    (p := fun x' _ ↦ cexPLBrace K x' y z ∈ cexPreLie4Grading K (a + b + c))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦ cexPLBrace K (cexPreLieStdVec i) y' z ∈
      cexPreLie4Grading K (cexPLDeg4 i + b + c))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h1) hy
  rintro _ ⟨j, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun z' _ ↦ cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) z' ∈
      cexPreLie4Grading K (cexPLDeg4 i + cexPLDeg4 j + c))
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hz
  rintro _ ⟨k, rfl, rfl⟩
  have hbasis : cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) =
      ∑ l : Fin 4,
        cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) l •
          cexPreLieStdVec l := by
    funext t; simp [cexPreLieStdVec, Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  by_cases hdl : cexPLDeg4 l = cexPLDeg4 i + cexPLDeg4 j + cexPLDeg4 k
  · rw [← hdl]; exact Submodule.smul_mem _ _ (stdVecPL_mem l)
  · rw [cexPLBrace_stdVecPL_zero_of_deg_ne i j k l hdl, zero_smul]; exact Submodule.zero_mem _

private lemma smul_units_comm_pl {K : Type*} [Field K] (r : K) (s : Kˣ) (v : Fin 4 → K) :
    r • (s • v) = s • (r • v) := by
  funext k; simp [Units.smul_def, mul_left_comm]

private lemma cexPLBrace_stdVecPL_val_eq_zero {K : Type*} [Field K]
    {i j k l : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) l = 0 := by
  rw [cexPLBrace_stdVecPL_val]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp_all

private lemma cexPLBrace_stdVecPL_val_eq_zero_of_three {K : Type*} [Field K]
    {i j k l : Fin 4} (h : i = 3 ∨ j = 3 ∨ k = 3) :
    cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) l = 0 := by
  rw [cexPLBrace_stdVecPL_val]
  rcases h with rfl | rfl | rfl
  · fin_cases l
    · rfl
    · fin_cases j <;> fin_cases k <;> rfl
    · fin_cases j <;> fin_cases k <;> rfl
    · fin_cases j <;> fin_cases k <;> rfl
  · fin_cases l
    · rfl
    · fin_cases i <;> fin_cases k <;> rfl
    · fin_cases i <;> fin_cases k <;> rfl
    · fin_cases i <;> fin_cases k <;> rfl
  · fin_cases l
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl

private lemma cexPLBrace_stdVecPL_comm_zero_l12 {K : Type*} [Field K] [CharZero K]
    (i j k : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hk : k ≠ 3) (l : Fin 4) (hl : l = 1 ∨ l = 2) :
    (cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) -
      (2 : K) ^ ((cexPLDeg4 j).1 * (cexPLDeg4 k).2 - (cexPLDeg4 j).2 * (cexPLDeg4 k).1) •
        cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec k) (cexPreLieStdVec j) +
      (2 : K) ^ ((cexPLDeg4 i).1 * (cexPLDeg4 j + cexPLDeg4 k).2 -
        (cexPLDeg4 i).2 * (cexPLDeg4 j + cexPLDeg4 k).1) •
        cexPLBrace K (cexPreLieStdVec j) (cexPreLieStdVec k) (cexPreLieStdVec i)) l = 0 := by
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cexPLBrace_stdVecPL_val]
  rcases hl with rfl | rfl <;>
    (fin_cases i <;> try exact absurd rfl hi) <;>
    (fin_cases j <;> try exact absurd rfl hj) <;>
    (fin_cases k <;> try exact absurd rfl hk) <;>
    norm_num [cexPLDeg4]

private lemma cexPLBrace_stdVecPL_comm_zero_l3 {K : Type*} [Field K] [CharZero K]
    (i j k : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hk : k ≠ 3) :
    (cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) -
      (2 : K) ^ ((cexPLDeg4 j).1 * (cexPLDeg4 k).2 - (cexPLDeg4 j).2 * (cexPLDeg4 k).1) •
        cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec k) (cexPreLieStdVec j) +
      (2 : K) ^ ((cexPLDeg4 i).1 * (cexPLDeg4 j + cexPLDeg4 k).2 -
        (cexPLDeg4 i).2 * (cexPLDeg4 j + cexPLDeg4 k).1) •
        cexPLBrace K (cexPreLieStdVec j) (cexPreLieStdVec k) (cexPreLieStdVec i)) 3 = 0 := by
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cexPLBrace_stdVecPL_val]
  (fin_cases i <;> try exact absurd rfl hi) <;>
    (fin_cases j <;> try exact absurd rfl hj) <;>
    (fin_cases k <;> try exact absurd rfl hk) <;>
    norm_num [cexPLDeg4]

private lemma cexPLBrace_stdVecPL_comm_zero {K : Type*} [Field K] [CharZero K] (i j k : Fin 4) :
    cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) -
      (2 : K) ^ ((cexPLDeg4 j).1 * (cexPLDeg4 k).2 - (cexPLDeg4 j).2 * (cexPLDeg4 k).1) •
        cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec k) (cexPreLieStdVec j) +
      (2 : K) ^ ((cexPLDeg4 i).1 * (cexPLDeg4 j + cexPLDeg4 k).2 -
        (cexPLDeg4 i).2 * (cexPLDeg4 j + cexPLDeg4 k).1) •
        cexPLBrace K (cexPreLieStdVec j) (cexPreLieStdVec k) (cexPreLieStdVec i) = 0 := by
  by_cases h3 : i = 3 ∨ j = 3 ∨ k = 3
  · funext l
    have h3a : i = 3 ∨ k = 3 ∨ j = 3 := by tauto
    have h3b : j = 3 ∨ k = 3 ∨ i = 3 := by tauto
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      cexPLBrace_stdVecPL_val_eq_zero_of_three h3,
      cexPLBrace_stdVecPL_val_eq_zero_of_three h3a,
      cexPLBrace_stdVecPL_val_eq_zero_of_three h3b, sub_self, mul_zero, add_zero]
  · push Not at h3
    rcases h3 with ⟨hi, hj, hk⟩
    funext l
    fin_cases l
    · simp [cexPLBrace_stdVecPL_val]
    · exact cexPLBrace_stdVecPL_comm_zero_l12 i j k hi hj hk 1 (Or.inl rfl)
    · exact cexPLBrace_stdVecPL_comm_zero_l12 i j k hi hj hk 2 (Or.inr rfl)
    · exact cexPLBrace_stdVecPL_comm_zero_l3 i j k hi hj hk

private lemma cexPLBrace_stdVecPL_skew {K : Type*} [Field K] [CharZero K] (i j k : Fin 4) :
    cexPLBrace K (cexPreLieStdVec i) (cexPreLieStdVec j) (cexPreLieStdVec k) =
      -((2 : K) ^ ((cexPLDeg4 i).1 * (cexPLDeg4 j).2 - (cexPLDeg4 i).2 * (cexPLDeg4 j).1) •
        cexPLBrace K (cexPreLieStdVec j) (cexPreLieStdVec i) (cexPreLieStdVec k)) := by
  by_cases h0 : i = 0 ∨ j = 0
  · funext l
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, cexPLBrace_stdVecPL_val]
    rcases h0 with rfl | rfl
    · fin_cases l
      · simp
      · fin_cases j <;> fin_cases k <;> norm_num [cexPLDeg4]
      · fin_cases j <;> fin_cases k <;> norm_num [cexPLDeg4]
      · fin_cases j <;> fin_cases k <;> norm_num [cexPLDeg4]
    · fin_cases l
      · simp
      · fin_cases i <;> fin_cases k <;> norm_num [cexPLDeg4]
      · fin_cases i <;> fin_cases k <;> norm_num [cexPLDeg4]
      · fin_cases i <;> fin_cases k <;> norm_num [cexPLDeg4]
  · push Not at h0
    rcases h0 with ⟨hi, hj⟩
    funext l
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      cexPLBrace_stdVecPL_val_eq_zero hi hj, cexPLBrace_stdVecPL_val_eq_zero hj hi,
      mul_zero, neg_zero]

private lemma cexPLBrace_double_apply {K : Type*} [Field K] (u v p q z : Fin 4 → K) (l : Fin 4) :
    cexPLBrace K u v (cexPLBrace K p q z) l =
      match l with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => ((u 0 * v 1 - u 1 * v 0) * (p 0 * q 2 - p 2 * q 0) +
          (1 / 2 : K) * (u 0 * v 2 - u 2 * v 0) * (p 0 * q 1 - p 1 * q 0)) * z 0 := by
  fin_cases l <;> simp only [cexPLBrace_apply] <;> ring

private lemma cexPLBrace_pair_det1 {K : Type*} [Field K] (i j : Fin 4) :
    cexPreLieStdVec i 0 * cexPreLieStdVec j 1 - cexPreLieStdVec i 1 * cexPreLieStdVec j 0 =
      match i, j with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0 := by
  simp only [stdVecPL_apply]; fin_cases i <;> fin_cases j <;> norm_num

private lemma cexPLBrace_pair_det2 {K : Type*} [Field K] (i j : Fin 4) :
    cexPreLieStdVec i 0 * cexPreLieStdVec j 2 - cexPreLieStdVec i 2 * cexPreLieStdVec j 0 =
      match i, j with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0 := by
  simp only [stdVecPL_apply]; fin_cases i <;> fin_cases j <;> norm_num

private lemma cexPLBrace_pair_det1_eq_zero {K : Type*} [Field K] {i j : Fin 4}
    (h : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    (match i, j with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma cexPLBrace_pair_det2_eq_zero {K : Type*} [Field K] {i j : Fin 4}
    (h : ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))) :
    (match i, j with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma cexPLBrace_stdVecPL_id1 {K : Type*} [Field K] [CharZero K]
    (i₁ i₂ i₄ i₅ : Fin 4) (z : Fin 4 → K) :
    cexPLBrace K (cexPreLieStdVec i₄) (cexPreLieStdVec i₅)
        (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z) =
      (2 : K) ^ ((cexPLDeg4 i₄ + cexPLDeg4 i₅).1 * (cexPLDeg4 i₁ + cexPLDeg4 i₂).2 -
        (cexPLDeg4 i₄ + cexPLDeg4 i₅).2 * (cexPLDeg4 i₁ + cexPLDeg4 i₂).1) •
        cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂)
          (cexPLBrace K (cexPreLieStdVec i₄) (cexPreLieStdVec i₅) z) := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, cexPLBrace_double_apply]
  fin_cases l
  · simp
  · simp
  · simp
  · dsimp only
    rw [cexPLBrace_pair_det1 i₄ i₅, cexPLBrace_pair_det2 i₁ i₂,
      cexPLBrace_pair_det2 i₄ i₅, cexPLBrace_pair_det1 i₁ i₂]
    suffices hcoef :
        (match i₄, i₅ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) *
            (match i₁, i₂ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) +
          (1 / 2 : K) * (match i₄, i₅ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) *
            (match i₁, i₂ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) =
        (2 : K) ^ ((cexPLDeg4 i₄ + cexPLDeg4 i₅).1 * (cexPLDeg4 i₁ + cexPLDeg4 i₂).2 -
            (cexPLDeg4 i₄ + cexPLDeg4 i₅).2 * (cexPLDeg4 i₁ + cexPLDeg4 i₂).1) *
          ((match i₁, i₂ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) *
              (match i₄, i₅ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) +
            (1 / 2 : K) * (match i₁, i₂ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) *
              (match i₄, i₅ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0)) by
      rw [hcoef, mul_assoc]
    rcases eq_or_ne (i₁, i₂) (0, 1) with h12 | h12 <;>
      [rcases h12 with ⟨rfl, rfl⟩;
       rcases eq_or_ne (i₁, i₂) (1, 0) with h12' | h12']
    · fin_cases i₄ <;> fin_cases i₅ <;> norm_num [cexPLDeg4]
    · rcases h12' with ⟨rfl, rfl⟩
      fin_cases i₄ <;> fin_cases i₅ <;> norm_num [cexPLDeg4]
    · rcases eq_or_ne (i₁, i₂) (0, 2) with h12'' | h12''
      · rcases h12'' with ⟨rfl, rfl⟩
        fin_cases i₄ <;> fin_cases i₅ <;> norm_num [cexPLDeg4]
      · rcases eq_or_ne (i₁, i₂) (2, 0) with h12''' | h12'''
        · rcases h12''' with ⟨rfl, rfl⟩
          fin_cases i₄ <;> fin_cases i₅ <;> norm_num [cexPLDeg4]
        · rw [cexPLBrace_pair_det1_eq_zero (i := i₁) (j := i₂) (by grind),
            cexPLBrace_pair_det2_eq_zero (i := i₁) (j := i₂) (by grind)]
          ring

private lemma cexPLBrace_stdVecPL_id2_coef {K : Type*} [Field K] [CharZero K]
    (i₁ i₂ i₄ i₅ : Fin 4) :
    (2 : K) ^ ((cexPLDeg4 i₄).1 * (cexPLDeg4 i₅ + cexPLDeg4 i₁).2 -
        (cexPLDeg4 i₄).2 * (cexPLDeg4 i₅ + cexPLDeg4 i₁).1) *
      ((match i₅, i₁ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) *
          (match i₄, i₂ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) +
        (1 / 2 : K) * (match i₅, i₁ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) *
          (match i₄, i₂ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0)) +
    (2 : K) ^ ((cexPLDeg4 i₄ + cexPLDeg4 i₅).1 * (cexPLDeg4 i₁).2 -
        (cexPLDeg4 i₄ + cexPLDeg4 i₅).2 * (cexPLDeg4 i₁).1) *
      ((match i₁, i₄ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) *
          (match i₅, i₂ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) +
        (1 / 2 : K) * (match i₁, i₄ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) *
          (match i₅, i₂ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0)) +
    ((match i₄, i₅ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) *
        (match i₁, i₂ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) +
      (1 / 2 : K) * (match i₄, i₅ with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) *
        (match i₁, i₂ with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0)) = 0 := by
  by_cases h00 :
      (i₁ = 0 ∧ (i₂ = 0 ∨ i₄ = 0 ∨ i₅ = 0)) ∨ (i₂ = 0 ∧ (i₄ = 0 ∨ i₅ = 0)) ∨ (i₄ = 0 ∧ i₅ = 0)
  · rcases h00 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases i₄ <;> fin_cases i₅ <;> norm_num [cexPLDeg4]
    · fin_cases i₂ <;> fin_cases i₅ <;> norm_num [cexPLDeg4]
    · fin_cases i₂ <;> fin_cases i₄ <;> norm_num [cexPLDeg4]
    · fin_cases i₁ <;> fin_cases i₅ <;> norm_num [cexPLDeg4]
    · fin_cases i₁ <;> fin_cases i₄ <;> norm_num [cexPLDeg4]
    · fin_cases i₁ <;> fin_cases i₂ <;> norm_num [cexPLDeg4]
  · have hpair : ∀ {a b c d : Fin 4},
        ¬ ((a = 0 ∨ b = 0) ∧ (c = 0 ∨ d = 0)) →
        (match a, b with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) *
            (match c, d with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) +
          (1 / 2 : K) * (match a, b with | 0, 2 => (1 : K) | 2, 0 => -1 | _, _ => 0) *
            (match c, d with | 0, 1 => (1 : K) | 1, 0 => -1 | _, _ => 0) = 0 := by
      intro a b c d hab
      by_cases hab0 : a = 0 ∨ b = 0
      · have hcd0 : ¬ (c = 0 ∨ d = 0) := fun h ↦ hab ⟨hab0, h⟩
        rw [cexPLBrace_pair_det1_eq_zero (i := c) (j := d) (by grind),
          cexPLBrace_pair_det2_eq_zero (i := c) (j := d) (by grind)]
        ring
      · rw [cexPLBrace_pair_det1_eq_zero (i := a) (j := b) (by grind),
          cexPLBrace_pair_det2_eq_zero (i := a) (j := b) (by grind)]
        ring
    rw [hpair (a := i₅) (b := i₁) (c := i₄) (d := i₂) (by grind),
      hpair (a := i₁) (b := i₄) (c := i₅) (d := i₂) (by grind),
      hpair (a := i₄) (b := i₅) (c := i₁) (d := i₂) (by grind)]
    ring

private lemma cexPLBrace_stdVecPL_id2 {K : Type*} [Field K] [CharZero K]
    (i₁ i₂ i₄ i₅ : Fin 4) (z : Fin 4 → K) :
    (2 : K) ^ ((cexPLDeg4 i₄).1 * (cexPLDeg4 i₅ + cexPLDeg4 i₁).2 -
        (cexPLDeg4 i₄).2 * (cexPLDeg4 i₅ + cexPLDeg4 i₁).1) •
        cexPLBrace K (cexPreLieStdVec i₅) (cexPreLieStdVec i₁)
          (cexPLBrace K (cexPreLieStdVec i₄) (cexPreLieStdVec i₂) z) +
      (2 : K) ^ ((cexPLDeg4 i₄ + cexPLDeg4 i₅).1 * (cexPLDeg4 i₁).2 -
        (cexPLDeg4 i₄ + cexPLDeg4 i₅).2 * (cexPLDeg4 i₁).1) •
        cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₄)
          (cexPLBrace K (cexPreLieStdVec i₅) (cexPreLieStdVec i₂) z) +
      cexPLBrace K (cexPreLieStdVec i₄) (cexPreLieStdVec i₅)
        (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z) = 0 := by
  funext l
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cexPLBrace_double_apply]
  fin_cases l
  · simp
  · simp
  · simp
  · dsimp only
    rw [cexPLBrace_pair_det1 i₅ i₁, cexPLBrace_pair_det2 i₄ i₂,
      cexPLBrace_pair_det2 i₅ i₁, cexPLBrace_pair_det1 i₄ i₂,
      cexPLBrace_pair_det1 i₁ i₄, cexPLBrace_pair_det2 i₅ i₂,
      cexPLBrace_pair_det2 i₁ i₄, cexPLBrace_pair_det1 i₅ i₂,
      cexPLBrace_pair_det1 i₄ i₅, cexPLBrace_pair_det2 i₁ i₂,
      cexPLBrace_pair_det2 i₄ i₅, cexPLBrace_pair_det1 i₁ i₂]
    have hfactor : ∀ (a b c r₁ r₂ : K),
        r₁ * (a * z 0) + r₂ * (b * z 0) + c * z 0 = (r₁ * a + r₂ * b + c) * z 0 :=
      fun _ _ _ _ _ ↦ by ring
    rw [hfactor, cexPLBrace_stdVecPL_id2_coef, zero_mul]

private def cexPLGStdVec {K : Type*} [Field K] (i : Fin 3) : Fin 3 → K :=
  Pi.single i 1

private def cexPLGDeg3 : Fin 3 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1)

private def cexPLGGrading (K : Type*) [Field K] (a : ℤ × ℤ) : Submodule K (Fin 3 → K) :=
  Submodule.span K (cexPLGStdVec '' {i | cexPLGDeg3 i = a})

private lemma cexPLGStdVec_mem {K : Type*} [Field K] (i : Fin 3) :
    cexPLGStdVec i ∈ cexPLGGrading K (cexPLGDeg3 i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

private def cexPLLift3To4 (K : Type*) [Field K] : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun x := ![x 0, x 1, x 2, 0]
  map_add' _ _ := by funext l; fin_cases l <;> simp
  map_smul' _ _ := by funext l; fin_cases l <;> simp

private def cexPLProj4To3 (K : Type*) [Field K] : (Fin 4 → K) →ₗ[K] (Fin 3 → K) where
  toFun v := ![v 0, v 1, v 2]
  map_add' _ _ := by funext l; fin_cases l <;> simp
  map_smul' _ _ := by funext l; fin_cases l <;> simp

private lemma cexPLLift3To4_mem {K : Type*} [Field K] {a : ℤ × ℤ} {x : Fin 3 → K}
    (hx : x ∈ cexPLGGrading K a) :
    cexPLLift3To4 K x ∈ cexPreLie4Grading K a := by
  refine Submodule.span_induction
    (p := fun x' _ ↦ cexPLLift3To4 K x' ∈ cexPreLie4Grading K a)
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hx
  rintro _ ⟨i, rfl, rfl⟩
  have heq : cexPLLift3To4 K (cexPLGStdVec i) = cexPreLieStdVec i.castSucc := by
    fin_cases i <;> funext l <;> fin_cases l <;>
      simp [cexPLLift3To4, cexPLGStdVec, cexPreLieStdVec]
  rw [heq]
  have hdeg : cexPLGDeg3 i = cexPLDeg4 i.castSucc := by fin_cases i <;> rfl
  rw [hdeg]
  exact stdVecPL_mem i.castSucc

private lemma cexPLProj4To3_even (K : Type*) [Field K] :
    IsEvenLinear (cexPreLie4Grading K) (cexPLGGrading K) (cexPLProj4To3 K) := by
  intro a v hv
  refine Submodule.span_induction
    (p := fun v' _ ↦ cexPLProj4To3 K v' ∈ cexPLGGrading K a)
    ?_ (by simp only [map_zero, Submodule.zero_mem])
    (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r h1) hv
  rintro _ ⟨i, rfl, rfl⟩
  fin_cases i
  · have h0 : cexPLProj4To3 K (cexPreLieStdVec 0) = cexPLGStdVec 0 := by
      funext l; fin_cases l <;> simp [cexPLProj4To3, cexPreLieStdVec, cexPLGStdVec]
    change cexPLProj4To3 K (cexPreLieStdVec 0) ∈ cexPLGGrading K (cexPLGDeg3 0)
    rw [h0]; exact cexPLGStdVec_mem 0
  · have h1 : cexPLProj4To3 K (cexPreLieStdVec 1) = cexPLGStdVec 1 := by
      funext l; fin_cases l <;> simp [cexPLProj4To3, cexPreLieStdVec, cexPLGStdVec]
    change cexPLProj4To3 K (cexPreLieStdVec 1) ∈ cexPLGGrading K (cexPLGDeg3 1)
    rw [h1]; exact cexPLGStdVec_mem 1
  · have h2 : cexPLProj4To3 K (cexPreLieStdVec 2) = cexPLGStdVec 2 := by
      funext l; fin_cases l <;> simp [cexPLProj4To3, cexPreLieStdVec, cexPLGStdVec]
    change cexPLProj4To3 K (cexPreLieStdVec 2) ∈ cexPLGGrading K (cexPLGDeg3 2)
    rw [h2]; exact cexPLGStdVec_mem 2
  · have h3 : cexPLProj4To3 K (cexPreLieStdVec 3) = 0 := by
      funext l; fin_cases l <;> simp [cexPLProj4To3, cexPreLieStdVec]
    change cexPLProj4To3 K (cexPreLieStdVec 3) ∈ cexPLGGrading K (cexPLDeg4 3)
    rw [h3]; exact Submodule.zero_mem _

private lemma cexPLBrace_lift_proj {K : Type*} [Field K] (u v w : Fin 4 → K) :
    cexPLBrace K (cexPLLift3To4 K (cexPLProj4To3 K u))
        (cexPLLift3To4 K (cexPLProj4To3 K v)) w =
      cexPLBrace K u v w := by
  funext l; fin_cases l <;> simp [cexPLBrace_apply, cexPLLift3To4, cexPLProj4To3]

private lemma cexPLBrace_skew_all {K : Type*} [Field K] [CharZero K] (u : Kˣ) (hu : (u : K) = 2)
    {a b : ℤ × ℤ} {x y : Fin 4 → K} (z : Fin 4 → K)
    (hx : x ∈ cexPreLie4Grading K a) (hy : y ∈ cexPreLie4Grading K b) :
    cexPLBrace K x y z = -(CommutationFactor.skewExpIntProd u a b • cexPLBrace K y x z) := by
  refine Submodule.span_induction
    (p := fun x' _ ↦
      cexPLBrace K x' y z = -(CommutationFactor.skewExpIntProd u a b • cexPLBrace K y x' z))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero, neg_zero])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_comm_pl]) hx
  rintro _ ⟨i, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun y' _ ↦
      cexPLBrace K (cexPreLieStdVec i) y' z =
        -(CommutationFactor.skewExpIntProd u (cexPLDeg4 i) b •
          cexPLBrace K y' (cexPreLieStdVec i) z))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero, neg_zero])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, neg_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_neg, smul_units_comm_pl]) hy
  rintro _ ⟨j, rfl, rfl⟩
  have hz_eq : z = ∑ k : Fin 4, z k • cexPreLieStdVec k := by
    funext l; simp [cexPreLieStdVec, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz_eq]
  conv_rhs => rw [hz_eq]
  simp only [map_sum, map_smul, cexPLBrace_stdVecPL_skew i j, smul_neg, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm (z k), Units.smul_def, CommutationFactor.skewExpIntProd_apply,
    Units.val_zpow_eq_zpow_val, hu]

private lemma cexPLBrace_id1_all {K : Type*} [Field K] [CharZero K] (u : Kˣ) (hu : (u : K) = 2)
    {a₁ a₂ a₄ a₅ : ℤ × ℤ} {x₁ x₂ x₄ x₅ : Fin 4 → K} (z : Fin 4 → K)
    (hx₁ : x₁ ∈ cexPreLie4Grading K a₁) (hx₂ : x₂ ∈ cexPreLie4Grading K a₂)
    (hx₄ : x₄ ∈ cexPreLie4Grading K a₄) (hx₅ : x₅ ∈ cexPreLie4Grading K a₅) :
    cexPLBrace K x₄ x₅ (cexPLBrace K x₁ x₂ z) =
      CommutationFactor.skewExpIntProd u (a₄ + a₅) (a₁ + a₂) •
        cexPLBrace K x₁ x₂ (cexPLBrace K x₄ x₅ z) := by
  refine Submodule.span_induction
    (p := fun x₁' _ ↦ cexPLBrace K x₄ x₅ (cexPLBrace K x₁' x₂ z) =
      CommutationFactor.skewExpIntProd u (a₄ + a₅) (a₁ + a₂) •
        cexPLBrace K x₁' x₂ (cexPLBrace K x₄ x₅ z))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_comm_pl]) hx₁
  rintro _ ⟨i₁, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun x₂' _ ↦ cexPLBrace K x₄ x₅ (cexPLBrace K (cexPreLieStdVec i₁) x₂' z) =
      CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁ + a₂) •
        cexPLBrace K (cexPreLieStdVec i₁) x₂' (cexPLBrace K x₄ x₅ z))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_comm_pl]) hx₂
  rintro _ ⟨i₂, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun x₄' _ ↦ cexPLBrace K x₄' x₅
        (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z) =
      CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁ + cexPLDeg4 i₂) •
        cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) (cexPLBrace K x₄' x₅ z))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_comm_pl]) hx₄
  rintro _ ⟨i₄, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun x₅' _ ↦
      cexPLBrace K (cexPreLieStdVec i₄) x₅'
          (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z) =
        CommutationFactor.skewExpIntProd u (cexPLDeg4 i₄ + a₅) (cexPLDeg4 i₁ + cexPLDeg4 i₂) •
          cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂)
            (cexPLBrace K (cexPreLieStdVec i₄) x₅' z))
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; rw [h1, h2])
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]; rw [h1, smul_units_comm_pl]) hx₅
  rintro _ ⟨i₅, rfl, rfl⟩
  rw [Units.smul_def, CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val, hu]
  exact cexPLBrace_stdVecPL_id1 i₁ i₂ i₄ i₅ z

private lemma cexPLBrace_id2_all {K : Type*} [Field K] [CharZero K] (u : Kˣ) (hu : (u : K) = 2)
    {a₁ a₂ a₄ a₅ : ℤ × ℤ} {x₁ x₂ x₄ x₅ : Fin 4 → K} (z : Fin 4 → K)
    (hx₁ : x₁ ∈ cexPreLie4Grading K a₁) (hx₂ : x₂ ∈ cexPreLie4Grading K a₂)
    (hx₄ : x₄ ∈ cexPreLie4Grading K a₄) (hx₅ : x₅ ∈ cexPreLie4Grading K a₅) :
    CommutationFactor.skewExpIntProd u a₄ (a₅ + a₁) •
          cexPLBrace K x₅ x₁ (cexPLBrace K x₄ x₂ z) +
        CommutationFactor.skewExpIntProd u (a₄ + a₅) a₁ •
          cexPLBrace K x₁ x₄ (cexPLBrace K x₅ x₂ z) +
        cexPLBrace K x₄ x₅ (cexPLBrace K x₁ x₂ z) = 0 := by
  refine Submodule.span_induction
    (p := fun x₁' _ ↦
      CommutationFactor.skewExpIntProd u a₄ (a₅ + a₁) •
          cexPLBrace K x₅ x₁' (cexPLBrace K x₄ x₂ z) +
        CommutationFactor.skewExpIntProd u (a₄ + a₅) a₁ •
          cexPLBrace K x₁' x₄ (cexPLBrace K x₅ x₂ z) +
        cexPLBrace K x₄ x₅ (cexPLBrace K x₁' x₂ z) = 0)
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero])
    (fun u₁ u₂ _ _ h1 h2 ↦ by
      calc _ =
            (CommutationFactor.skewExpIntProd u a₄ (a₅ + a₁) •
                cexPLBrace K x₅ u₁ (cexPLBrace K x₄ x₂ z) +
              CommutationFactor.skewExpIntProd u (a₄ + a₅) a₁ •
                cexPLBrace K u₁ x₄ (cexPLBrace K x₅ x₂ z) +
              cexPLBrace K x₄ x₅ (cexPLBrace K u₁ x₂ z)) +
            (CommutationFactor.skewExpIntProd u a₄ (a₅ + a₁) •
                cexPLBrace K x₅ u₂ (cexPLBrace K x₄ x₂ z) +
              CommutationFactor.skewExpIntProd u (a₄ + a₅) a₁ •
                cexPLBrace K u₂ x₄ (cexPLBrace K x₅ x₂ z) +
              cexPLBrace K x₄ x₅ (cexPLBrace K u₂ x₂ z)) := by
            simp only [map_add, LinearMap.add_apply, smul_add]; abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := zero_add 0)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      simpa only [smul_zero, smul_add, smul_units_comm_pl] using congrArg (r • ·) h1) hx₁
  rintro _ ⟨i₁, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun x₂' _ ↦
      CommutationFactor.skewExpIntProd u a₄ (a₅ + cexPLDeg4 i₁) •
          cexPLBrace K x₅ (cexPreLieStdVec i₁) (cexPLBrace K x₄ x₂' z) +
        CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁) •
          cexPLBrace K (cexPreLieStdVec i₁) x₄ (cexPLBrace K x₅ x₂' z) +
        cexPLBrace K x₄ x₅ (cexPLBrace K (cexPreLieStdVec i₁) x₂' z) = 0)
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero])
    (fun u₁ u₂ _ _ h1 h2 ↦ by
      calc _ =
            (CommutationFactor.skewExpIntProd u a₄ (a₅ + cexPLDeg4 i₁) •
                cexPLBrace K x₅ (cexPreLieStdVec i₁) (cexPLBrace K x₄ u₁ z) +
              CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁) •
                cexPLBrace K (cexPreLieStdVec i₁) x₄ (cexPLBrace K x₅ u₁ z) +
              cexPLBrace K x₄ x₅ (cexPLBrace K (cexPreLieStdVec i₁) u₁ z)) +
            (CommutationFactor.skewExpIntProd u a₄ (a₅ + cexPLDeg4 i₁) •
                cexPLBrace K x₅ (cexPreLieStdVec i₁) (cexPLBrace K x₄ u₂ z) +
              CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁) •
                cexPLBrace K (cexPreLieStdVec i₁) x₄ (cexPLBrace K x₅ u₂ z) +
              cexPLBrace K x₄ x₅ (cexPLBrace K (cexPreLieStdVec i₁) u₂ z)) := by
            simp only [map_add, LinearMap.add_apply, smul_add]; abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := zero_add 0)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      simpa only [smul_zero, smul_add, smul_units_comm_pl] using congrArg (r • ·) h1) hx₂
  rintro _ ⟨i₂, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun x₄' _ ↦
      CommutationFactor.skewExpIntProd u a₄ (a₅ + cexPLDeg4 i₁) •
          cexPLBrace K x₅ (cexPreLieStdVec i₁) (cexPLBrace K x₄' (cexPreLieStdVec i₂) z) +
        CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁) •
          cexPLBrace K (cexPreLieStdVec i₁) x₄' (cexPLBrace K x₅ (cexPreLieStdVec i₂) z) +
        cexPLBrace K x₄' x₅ (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z) = 0)
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero])
    (fun u₁ u₂ _ _ h1 h2 ↦ by
      calc _ =
            (CommutationFactor.skewExpIntProd u a₄ (a₅ + cexPLDeg4 i₁) •
                cexPLBrace K x₅ (cexPreLieStdVec i₁) (cexPLBrace K u₁ (cexPreLieStdVec i₂) z) +
              CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁) •
                cexPLBrace K (cexPreLieStdVec i₁) u₁ (cexPLBrace K x₅ (cexPreLieStdVec i₂) z) +
              cexPLBrace K u₁ x₅ (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z)) +
            (CommutationFactor.skewExpIntProd u a₄ (a₅ + cexPLDeg4 i₁) •
                cexPLBrace K x₅ (cexPreLieStdVec i₁) (cexPLBrace K u₂ (cexPreLieStdVec i₂) z) +
              CommutationFactor.skewExpIntProd u (a₄ + a₅) (cexPLDeg4 i₁) •
                cexPLBrace K (cexPreLieStdVec i₁) u₂ (cexPLBrace K x₅ (cexPreLieStdVec i₂) z) +
              cexPLBrace K u₂ x₅ (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z)) := by
            simp only [map_add, LinearMap.add_apply, smul_add]; abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := zero_add 0)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      simpa only [smul_zero, smul_add, smul_units_comm_pl] using congrArg (r • ·) h1) hx₄
  rintro _ ⟨i₄, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun x₅' _ ↦
      CommutationFactor.skewExpIntProd u (cexPLDeg4 i₄) (a₅ + cexPLDeg4 i₁) •
          cexPLBrace K x₅' (cexPreLieStdVec i₁)
            (cexPLBrace K (cexPreLieStdVec i₄) (cexPreLieStdVec i₂) z) +
        CommutationFactor.skewExpIntProd u (cexPLDeg4 i₄ + a₅) (cexPLDeg4 i₁) •
          cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₄)
            (cexPLBrace K x₅' (cexPreLieStdVec i₂) z) +
        cexPLBrace K (cexPreLieStdVec i₄) x₅'
          (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z) = 0)
    ?_ (by simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero])
    (fun u₁ u₂ _ _ h1 h2 ↦ by
      calc _ =
            (CommutationFactor.skewExpIntProd u (cexPLDeg4 i₄) (a₅ + cexPLDeg4 i₁) •
                cexPLBrace K u₁ (cexPreLieStdVec i₁)
                  (cexPLBrace K (cexPreLieStdVec i₄) (cexPreLieStdVec i₂) z) +
              CommutationFactor.skewExpIntProd u (cexPLDeg4 i₄ + a₅) (cexPLDeg4 i₁) •
                cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₄)
                  (cexPLBrace K u₁ (cexPreLieStdVec i₂) z) +
              cexPLBrace K (cexPreLieStdVec i₄) u₁
                (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z)) +
            (CommutationFactor.skewExpIntProd u (cexPLDeg4 i₄) (a₅ + cexPLDeg4 i₁) •
                cexPLBrace K u₂ (cexPreLieStdVec i₁)
                  (cexPLBrace K (cexPreLieStdVec i₄) (cexPreLieStdVec i₂) z) +
              CommutationFactor.skewExpIntProd u (cexPLDeg4 i₄ + a₅) (cexPLDeg4 i₁) •
                cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₄)
                  (cexPLBrace K u₂ (cexPreLieStdVec i₂) z) +
              cexPLBrace K (cexPreLieStdVec i₄) u₂
                (cexPLBrace K (cexPreLieStdVec i₁) (cexPreLieStdVec i₂) z)) := by
            simp only [map_add, LinearMap.add_apply, smul_add]; abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := zero_add 0)
    (fun r _ _ h1 ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      simpa only [smul_zero, smul_add, smul_units_comm_pl] using congrArg (r • ·) h1) hx₅
  rintro _ ⟨i₅, rfl, rfl⟩
  rw [Units.smul_def, Units.smul_def, CommutationFactor.skewExpIntProd_apply,
    CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, hu]
  exact cexPLBrace_stdVecPL_id2 i₁ i₂ i₄ i₅ z

/-- Counterexample showing that the Kupershmidt-induced `3`-BiHom-pre-Lie color algebra
`BiHomPreLie3ColorAlg.ofKupershmidt` (`main.tex` lines 991–1021) fails the literal reversed
`ε`-arguments of `\eqref{3-BiHom-pre-Lie-color3}` (`main.tex` lines 860–861) and
`\eqref{3-BiHom-pre-Lie-color4}` (`main.tex` line 865): over any field `K` with `[CharZero K]`,
there exist a regular multiplicative `(ℤ × ℤ)`-graded `3`-BiHom-Lie color algebra `A` on
`Fin 3 → K` over `skewExpIntProd 2`, a representation `M : BiHomLie3Rep A (cexPreLie4Grading K)`
on `Fin 4 → K`, and a nonzero non-injective Kupershmidt operator
`T : (Fin 4 → K) →ₗ[K] (Fin 3 → K)` such that `B := BiHomPreLie3ColorAlg.ofKupershmidt`
satisfies `B.IsPreLie3Color` (and all repaired `BiHomPreLie3ColorAlg` axioms) while violating
both literal identities. -/
theorem counterexample_ofKupershmidt_fails_literal_preLie3_axioms
    {K : Type*} [Field K] [CharZero K] :
    ∃ (𝒢 : ℤ × ℤ → Submodule K (Fin 3 → K))
      (h𝒱 : DirectSum.Decomposition (cexPreLie4Grading K))
      (ε : CommutationFactor (ℤ × ℤ) K)
      (A : BiHomLie3ColorAlg 𝒢 ε)
      (M : BiHomLie3Rep A (cexPreLie4Grading K))
      (hαV : Function.Bijective M.alphaV) (hβV : Function.Bijective M.betaV)
      (T : (Fin 4 → K) →ₗ[K] (Fin 3 → K))
      (hT : IsBiHomLie3Kupershmidt A M hαV hβV T),
      let _ := h𝒱
      let B := BiHomPreLie3ColorAlg.ofKupershmidt A M hαV hβV T hT
      DirectSum.IsInternal 𝒢 ∧ A.IsMultiplicative ∧ A.IsRegular ∧ ¬ ε.IsSymmetric ∧
        T ≠ 0 ∧ ¬ Function.Injective T ∧ B.IsPreLie3Color ∧
      (∃ (a₁ a₂ a₃ a₄ a₅ : ℤ × ℤ) (x₁ x₂ x₃ x₄ x₅ : Fin 4 → K),
        x₁ ∈ cexPreLie4Grading K a₁ ∧ x₂ ∈ cexPreLie4Grading K a₂ ∧
        x₃ ∈ cexPreLie4Grading K a₃ ∧ x₄ ∈ cexPreLie4Grading K a₄ ∧
        x₅ ∈ cexPreLie4Grading K a₅ ∧
        B.brace (B.alpha (B.beta x₄)) (B.alpha (B.beta x₅)) (B.brace x₁ x₂ x₃) ≠
          B.brace (B.commutator (B.beta x₄) (B.beta x₅) x₁) (B.beta x₂) (B.beta x₃) +
            ε a₁ (a₄ + a₅) • B.brace (B.beta x₁)
              (B.commutator (B.beta x₄) (B.beta x₅) x₂) (B.beta x₃) +
            ε (a₁ + a₂) (a₄ + a₅) • B.brace (B.beta x₁) (B.beta x₂)
              (B.brace (B.alpha x₄) (B.alpha x₅) x₃)) ∧
      (∃ (a₁ a₂ a₃ a₄ a₅ : ℤ × ℤ) (x₁ x₂ x₃ x₄ x₅ : Fin 4 → K),
        x₁ ∈ cexPreLie4Grading K a₁ ∧ x₂ ∈ cexPreLie4Grading K a₂ ∧
        x₃ ∈ cexPreLie4Grading K a₃ ∧ x₄ ∈ cexPreLie4Grading K a₄ ∧
        x₅ ∈ cexPreLie4Grading K a₅ ∧
        B.brace (B.commutator (B.beta x₄) (B.beta x₅) x₁) (B.beta x₂) (B.beta x₃) ≠
          ε a₄ (a₅ + a₁) • B.brace (B.alpha (B.beta x₅)) (B.beta x₁)
              (B.brace (B.alpha x₄) x₂ x₃) +
            ε a₁ (a₄ + a₅) • B.brace (B.beta x₁) (B.alpha (B.beta x₄))
              (B.brace (B.alpha x₅) x₂ x₃) +
            B.brace (B.alpha (B.beta x₄)) (B.alpha (B.beta x₅)) (B.brace x₁ x₂ x₃)) := by
  let c2 : Kˣ := Units.mk0 (2 : K) two_ne_zero
  have hc2_val : (c2 : K) = 2 := rfl
  let ε := CommutationFactor.skewExpIntProd c2
  have hIntG : DirectSum.IsInternal (cexPLGGrading K) := by
    have h := (_root_.Pi.basisFun K (Fin 3)).isInternal_span_image_fiber cexPLGDeg3
    have hfam : (fun a : ℤ × ℤ ↦
        Submodule.span K (_root_.Pi.basisFun K (Fin 3) '' {i | cexPLGDeg3 i = a})) =
        cexPLGGrading K := by
      funext a; simp only [cexPLGGrading]; congr 1; ext v
      simp [_root_.Pi.basisFun_apply, cexPLGStdVec]
    rwa [hfam] at h
  have hIntV : DirectSum.IsInternal (cexPreLie4Grading K) := by
    have h := (_root_.Pi.basisFun K (Fin 4)).isInternal_span_image_fiber cexPLDeg4
    have hfam : (fun a : ℤ × ℤ ↦
        Submodule.span K (_root_.Pi.basisFun K (Fin 4) '' {i | cexPLDeg4 i = a})) =
        cexPreLie4Grading K := by
      funext a; simp only [cexPreLie4Grading]; congr 1; ext v
      simp [_root_.Pi.basisFun_apply, cexPreLieStdVec]
    rwa [hfam] at h
  let h𝒱 : DirectSum.Decomposition (cexPreLie4Grading K) := hIntV.chooseDecomposition
  let _ : DirectSum.Decomposition (cexPreLie4Grading K) := h𝒱
  have hid_symm : ∀ s : Fin 4 → K,
      (LinearEquiv.ofBijective (LinearMap.id : (Fin 4 → K) →ₗ[K] (Fin 4 → K))
        Function.bijective_id).symm s = s := fun s ↦
    (LinearEquiv.ofBijective (LinearMap.id : (Fin 4 → K) →ₗ[K] (Fin 4 → K))
      Function.bijective_id).apply_symm_apply s
  have hcomm_zero : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ cexPreLie4Grading K a → y ∈ cexPreLie4Grading K b → z ∈ cexPreLie4Grading K c →
      preLie3Commutator (cexPreLie4Grading K) ε (cexPLBrace K) LinearMap.id LinearMap.id
        Function.bijective_id Function.bijective_id x y z = 0 := by
    intro a b c x y z hx hy hz
    refine Submodule.span_induction
      (p := fun x' _ ↦ preLie3Commutator (cexPreLie4Grading K) ε (cexPLBrace K)
        LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id x' y z = 0)
      ?_ (by simp only [map_zero, LinearMap.zero_apply])
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2, add_zero])
      (fun r _ _ h1 ↦ by simp only [map_smul, LinearMap.smul_apply, h1, smul_zero]) hx
    rintro _ ⟨i, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun y' _ ↦ preLie3Commutator (cexPreLie4Grading K) ε (cexPLBrace K)
        LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id
        (cexPreLieStdVec i) y' z = 0)
      ?_ (by simp only [map_zero, LinearMap.zero_apply])
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2, add_zero])
      (fun r _ _ h1 ↦ by simp only [map_smul, LinearMap.smul_apply, h1, smul_zero]) hy
    rintro _ ⟨j, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun z' _ ↦ preLie3Commutator (cexPreLie4Grading K) ε (cexPLBrace K)
        LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id
        (cexPreLieStdVec i) (cexPreLieStdVec j) z' = 0)
      ?_ (by simp only [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, h1, h2, add_zero])
      (fun r _ _ h1 ↦ by simp only [map_smul, h1, smul_zero]) hz
    rintro _ ⟨k, rfl, rfl⟩
    rw [preLie3Commutator_of_mem (cexPreLie4Grading K) ε (cexPLBrace K) LinearMap.id LinearMap.id
      Function.bijective_id Function.bijective_id
      (stdVecPL_mem i) (stdVecPL_mem j) (stdVecPL_mem k)]
    simp only [LinearMap.id_apply, hid_symm, Units.smul_def, ε,
      CommutationFactor.skewExpIntProd_apply, Units.val_zpow_eq_zpow_val]
    exact cexPLBrace_stdVecPL_comm_zero i j k
  let A : BiHomLie3ColorAlg (cexPLGGrading K) ε :=
    { bracket := 0
      alpha := LinearMap.id
      beta := LinearMap.id
      bracket_even := fun _ _ _ _ _ _ _ _ _ ↦ Submodule.zero_mem _
      alpha_even := isEvenLinear_id _
      beta_even := isEvenLinear_id _
      skew_12 := fun _ _ _ _ _ _ _ _ _ ↦ by simp
      skew_23 := fun _ _ _ _ _ _ _ _ _ ↦ by simp
      bihom_jacobi := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp }
  have hA_reg : A.IsRegular := BiHomLie3ColorAlg.IsLie3Color.isRegular ⟨rfl, rfl⟩
  let M : BiHomLie3Rep A (cexPreLie4Grading K) :=
    { rho := ((cexPLBrace K).comp (cexPLLift3To4 K)).compl₂ (cexPLLift3To4 K)
      alphaV := LinearMap.id
      betaV := LinearMap.id
      comm := rfl
      alphaV_even := isEvenLinear_id _
      betaV_even := isEvenLinear_id _
      rho_even := fun _ _ _ _ _ _ hx hy hz ↦
        cexPLBrace_isEven K (cexPLLift3To4_mem hx) (cexPLLift3To4_mem hy) hz
      rho_skew := fun _ _ u v hu hv ↦ LinearMap.ext fun z ↦
        cexPLBrace_skew_all c2 hc2_val z (cexPLLift3To4_mem hu) (cexPLLift3To4_mem hv)
      rho_alpha := fun _ _ _ _ _ _ ↦ rfl
      rho_beta := fun _ _ _ _ _ _ ↦ rfl
      rho_comp := fun _ _ _ _ u v x y hu hv hx hy ↦ LinearMap.ext fun z ↦ by
        simp only [A, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, map_zero, smul_zero,
          add_zero]
        exact cexPLBrace_id1_all c2 hc2_val z (cexPLLift3To4_mem hx) (cexPLLift3To4_mem hy)
          (cexPLLift3To4_mem hu) (cexPLLift3To4_mem hv)
      rho_bracket := fun _ _ _ _ u v x y hu hv hx hy ↦ LinearMap.ext fun z ↦ by
        simp only [A, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, map_zero]
        exact (cexPLBrace_id2_all c2 hc2_val z (cexPLLift3To4_mem hx) (cexPLLift3To4_mem hy)
          (cexPLLift3To4_mem hu) (cexPLLift3To4_mem hv)).symm }
  have hT : IsBiHomLie3Kupershmidt A M Function.bijective_id Function.bijective_id
      (cexPLProj4To3 K) :=
    { even := cexPLProj4To3_even K
      comm_alpha := rfl
      comm_beta := rfl
      kupershmidt := fun a b c u v w hu hv hw ↦ by
        simp only [A, LinearMap.zero_apply]
        symm
        have heq :
            (M.rho (cexPLProj4To3 K u) (cexPLProj4To3 K v) w -
              ε b c • M.rho (cexPLProj4To3 K u)
                  (cexPLProj4To3 K
                    ((LinearEquiv.ofBijective M.alphaV Function.bijective_id).symm
                      (M.betaV w)))
                  (M.alphaV ((LinearEquiv.ofBijective M.betaV Function.bijective_id).symm v)) +
              ε a (b + c) • M.rho (cexPLProj4To3 K v)
                  (cexPLProj4To3 K
                    ((LinearEquiv.ofBijective M.alphaV Function.bijective_id).symm
                      (M.betaV w)))
                  (M.alphaV ((LinearEquiv.ofBijective M.betaV Function.bijective_id).symm u))) =
              preLie3Commutator (cexPreLie4Grading K) ε (cexPLBrace K) LinearMap.id LinearMap.id
                Function.bijective_id Function.bijective_id u v w := by
          rw [preLie3Commutator_of_mem (cexPreLie4Grading K) ε (cexPLBrace K)
            LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id hu hv hw]
          simp only [M, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.id_apply,
            hid_symm, cexPLBrace_lift_proj]
        rw [heq, hcomm_zero hu hv hw, map_zero] }
  have hT_ne : cexPLProj4To3 K ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f ↦ f (cexPreLieStdVec 0) 0) h
    norm_num [cexPLProj4To3, cexPreLieStdVec, Pi.single_apply] at h0
  have hT_ninj : ¬ Function.Injective (cexPLProj4To3 K) := fun h ↦ by
    have h0 : cexPLProj4To3 K (cexPreLieStdVec 3) = cexPLProj4To3 K 0 := by
      funext l; fin_cases l <;> simp [cexPLProj4To3, cexPreLieStdVec]
    have hne : (cexPreLieStdVec 3 : Fin 4 → K) ≠ 0 := fun h3 ↦ by
      have hh := congrArg (· 3) h3
      norm_num [cexPreLieStdVec, Pi.single_apply] at hh
    exact hne (h h0)
  have hc2_sq : c2 ^ 2 ≠ 1 := fun h ↦ by
    have hval : (2 : K) ^ 2 = 1 := by simpa [c2] using congrArg Units.val h
    norm_num at hval
  let B := BiHomPreLie3ColorAlg.ofKupershmidt A M Function.bijective_id Function.bijective_id
    (cexPLProj4To3 K) hT
  have hB_alpha : B.alpha = LinearMap.id := rfl
  have hB_beta : B.beta = LinearMap.id := rfl
  have hB_brace : ∀ x y z : Fin 4 → K, B.brace x y z = cexPLBrace K x y z := fun x y z ↦ by
    simp only [B, BiHomPreLie3ColorAlg.ofKupershmidt_brace, kupershmidtPreLieBrace_apply, M,
      LinearMap.compl₂_apply, LinearMap.comp_apply, cexPLBrace_lift_proj]
  have hB_comm : ∀ ⦃a b c : ℤ × ℤ⦄ ⦃x y z : Fin 4 → K⦄,
      x ∈ cexPreLie4Grading K a → y ∈ cexPreLie4Grading K b → z ∈ cexPreLie4Grading K c →
      B.commutator x y z = 0 := by
    intro a b c x y z hx hy hz
    rw [B.commutator_of_mem hx hy hz]
    have hBα_symm : ∀ s, (LinearEquiv.ofBijective B.alpha B.alpha_bijective).symm s = s :=
      fun s ↦
        (LinearMap.congr_fun hB_alpha _).symm.trans
          ((LinearEquiv.ofBijective B.alpha B.alpha_bijective).apply_symm_apply s)
    have hBβ_symm : ∀ s, (LinearEquiv.ofBijective B.beta B.beta_bijective).symm s = s :=
      fun s ↦
        (LinearMap.congr_fun hB_beta _).symm.trans
          ((LinearEquiv.ofBijective B.beta B.beta_bijective).apply_symm_apply s)
    have hc := hcomm_zero hx hy hz
    rw [preLie3Commutator_of_mem (cexPreLie4Grading K) ε (cexPLBrace K)
      LinearMap.id LinearMap.id Function.bijective_id Function.bijective_id hx hy hz] at hc
    simpa only [hB_alpha, hB_beta, hB_brace, LinearMap.id_apply, hBα_symm, hBβ_symm,
      hid_symm] using hc
  refine ⟨cexPLGGrading K, h𝒱, ε, A, M, Function.bijective_id, Function.bijective_id,
    cexPLProj4To3 K, hT, hIntG, hA_reg.toIsMultiplicative, hA_reg,
    CommutationFactor.not_isSymmetric_skewExpIntProd hc2_sq,
    hT_ne, hT_ninj, ⟨rfl, rfl⟩,
    ⟨(0, 0), (0, 1), (0, 0), (0, 0), (1, 0),
      cexPreLieStdVec 0, cexPreLieStdVec 2, cexPreLieStdVec 0, cexPreLieStdVec 0,
      cexPreLieStdVec 1,
      stdVecPL_mem 0, stdVecPL_mem 2, stdVecPL_mem 0, stdVecPL_mem 0, stdVecPL_mem 1,
      fun h ↦ ?_⟩,
    ⟨(0, 1), (0, 0), (0, 0), (0, 0), (1, 0),
      cexPreLieStdVec 2, cexPreLieStdVec 0, cexPreLieStdVec 0, cexPreLieStdVec 0,
      cexPreLieStdVec 1,
      stdVecPL_mem 2, stdVecPL_mem 0, stdVecPL_mem 0, stdVecPL_mem 0, stdVecPL_mem 1,
      fun h ↦ ?_⟩⟩
  · have h3 := congrArg (· 3) h
    have hc1 := hB_comm (stdVecPL_mem 0) (stdVecPL_mem 1) (stdVecPL_mem 0)
    have hc2 := hB_comm (stdVecPL_mem 0) (stdVecPL_mem 1) (stdVecPL_mem 2)
    rw [hB_alpha, hB_beta] at h3
    simp only [LinearMap.id_apply] at h3
    rw [hc1, hc2] at h3
    simp only [BiHomPreLie3ColorAlg.ofKupershmidt_brace, kupershmidtPreLieBrace_apply,
      M, LinearMap.compl₂_apply, LinearMap.comp_apply, cexPLBrace_lift_proj,
      map_zero, LinearMap.zero_apply, smul_zero, zero_add, Units.smul_def,
      Pi.smul_apply, smul_eq_mul, ε, CommutationFactor.skewExpIntProd_apply] at h3
    norm_num [c2, Units.val_zpow_eq_zpow_val, cexPLBrace_apply, cexPreLieStdVec,
      Pi.single_apply] at h3
  · have h3 := congrArg (· 3) h
    have hc := hB_comm (stdVecPL_mem 0) (stdVecPL_mem 1) (stdVecPL_mem 2)
    rw [hB_alpha, hB_beta] at h3
    simp only [LinearMap.id_apply] at h3
    rw [hc] at h3
    simp only [BiHomPreLie3ColorAlg.ofKupershmidt_brace, kupershmidtPreLieBrace_apply,
      M, LinearMap.compl₂_apply, LinearMap.comp_apply, cexPLBrace_lift_proj,
      map_zero, LinearMap.zero_apply, Pi.add_apply, Pi.smul_apply, Units.smul_def,
      smul_eq_mul, ε, CommutationFactor.skewExpIntProd_apply] at h3
    norm_num [c2, Units.val_zpow_eq_zpow_val, cexPLBrace_apply, cexPreLieStdVec,
      Pi.single_apply] at h3

end Counterexample

end Papers.arxiv_2411_01413
