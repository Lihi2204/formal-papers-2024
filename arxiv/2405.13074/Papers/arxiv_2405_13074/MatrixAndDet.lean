module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "Introduction to
   generalized Leonardo-Alwyn hybrid numbers", arXiv:2405.13074 (v1),
   https://arxiv.org/abs/2405.13074v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13074.Defs
public import PaperLib.LinearAlgebra.Determinant.NoncommHessenberg

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Representations and Cereceda Determinants for Leonardo-Alwyn Hybrid Numbers

This module formalizes Section 3 of Gamaliel Cerda-Morales, *Introduction to generalized
Leonardo-Alwyn hybrid numbers* (`arXiv:2405.13074v1`):

1. **Companion matrix `Q_H` and vector recurrence**: `matrixQH`, `laHVec3`, and the transition
   identities `matrixQH_mulVec_laHVec3` and `matrixQH_mulVec_laHVec3_real`.
2. **`3 × 3` matrix power theorem and Leonardo specialization**: `laGSucc`, `laHMatrix3`, the
   matrix power identity `laHMatrix3_eq_mul_pow` (`laHMatrix3_eq_mul_pow_real`), and the
   explicit hybrid Leonardo specialization (`hleNegOne`, `hleExtended`, `laHMatrix3_leonardo_eq`).
3. **Cereceda determinantal representations, noncommutativity, and erratum disproofs**:
   specializations `cereceda_third_order_ncDet` and `cereceda_third_order_field`, the
   `(n + 1) × (n + 1)` matrix `laHCerecedaMatrix` with sharp noncommutative `Matrix.ncDet`
   representations `ncDet_laHCerecedaMatrix_eq`, `ncDet_laHCerecedaMatrix_real`, and
   `ncDet_cerecedaMatrix_laH_eq_of_isUnit`, disproofs `erratum_cereceda_five_three_printed_ne` (the
   printed `1 / 2` entry) and `erratum_cereceda_colLeibnizDet_ne` (column-ordered determinant
   failure), and the joint non-vacuity witness `leonardo_params_satisfy_all_hypotheses`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_13074

open QuaternionAlgebra

/-! ### 1. Companion matrix `Q_H` and vector recurrence -/

section CompanionMatrix

/-- The `3 × 3` companion matrix `Q_H` associated with the third-order recurrence
`x_{m+3} = (1 + p) x_{m+2} + (q - p) x_{m+1} - q x_m` over a ring `R`. -/
def matrixQH {R : Type*} [Ring R] (p q : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then 1 + p else if (j : ℕ) = 1 then q - p else -q
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 0 then 1 else 0
    else
      if (j : ℕ) = 1 then 1 else 0

/-- Definitional formula for `matrixQH`. -/
theorem matrixQH_def {R : Type*} [Ring R] (p q : R) :
    matrixQH p q =
      Matrix.of fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then 1 + p else if (j : ℕ) = 1 then q - p else -q
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then 1 else 0
        else
          if (j : ℕ) = 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `matrixQH`. -/
@[simp, grind =]
theorem matrixQH_apply {R : Type*} [Ring R] (p q : R) (i j : Fin 3) :
    matrixQH p q i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 + p else if (j : ℕ) = 1 then q - p else -q
      else if (i : ℕ) = 1 then
        if (j : ℕ) = 0 then 1 else 0
      else
        if (j : ℕ) = 1 then 1 else 0 := by rfl

/-- Ring-homomorphism naturality of `matrixQH`. -/
theorem map_matrixQH {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p q : R) :
    (matrixQH p q).map f = matrixQH (f p) (f q) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

/-- The `3`-component column vector `[Laℋ_{m+2}^{(r)}, Laℋ_{m+1}^{(r)}, Laℋ_m^{(r)}]` of
consecutive generalized Leonardo-Alwyn hybrid numbers. -/
def laHVec3 {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) : Fin 3 → HybridNumber R :=
  ![laH a b p q r (m + 2), laH a b p q r (m + 1), laH a b p q r m]

/-- Definitional expansion of `laHVec3`. -/
theorem laHVec3_def {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    laHVec3 a b p q r m = ![laH a b p q r (m + 2), laH a b p q r (m + 1), laH a b p q r m] := by
  rfl

/-- Componentwise evaluation of `laHVec3`. -/
@[simp, grind =]
theorem laHVec3_apply {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) (i : Fin 3) :
    laHVec3 a b p q r m i =
      if (i : ℕ) = 0 then laH a b p q r (m + 2)
      else if (i : ℕ) = 1 then laH a b p q r (m + 1)
      else laH a b p q r m := by
  fin_cases i <;> rfl

/-- Companion-matrix vector recurrence `Q_H · [Laℋ_{m+2}, Laℋ_{m+1}, Laℋ_m]ᵀ =
[Laℋ_{m+3}, Laℋ_{m+2}, Laℋ_{m+1}]ᵀ` over any commutative ring `R`. -/
theorem matrixQH_mulVec_laHVec3 {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    (matrixQH (algebraMap R (HybridNumber R) p) (algebraMap R (HybridNumber R) q)).mulVec
        (laHVec3 a b p q r m) =
      laHVec3 a b p q r (m + 1) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, matrixQH_apply,
      laHVec3_apply, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [← map_one (algebraMap R (HybridNumber R)), ← map_add (algebraMap R (HybridNumber R)),
      HybridNumber.algebraMap_mul_eq_smul, ← map_sub (algebraMap R (HybridNumber R)),
      HybridNumber.algebraMap_mul_eq_smul, ← map_neg (algebraMap R (HybridNumber R)),
      HybridNumber.algebraMap_mul_eq_smul, neg_smul, ← sub_eq_add_neg, ← laH_add_three]
  · simp [matrixQH_apply, laHVec3_apply]
  · simp [matrixQH_apply, laHVec3_apply]

/-- Real specialization of `matrixQH_mulVec_laHVec3` for integer parameters `(p, q, r)`. -/
theorem matrixQH_mulVec_laHVec3_real (a b : ℝ) (p q r : ℤ) (m : ℕ) :
    (matrixQH (algebraMap ℝ (HybridNumber ℝ) p) (algebraMap ℝ (HybridNumber ℝ) q)).mulVec
        (laHVec3 a b (p : ℝ) (q : ℝ) (r : ℝ) m) =
      laHVec3 a b (p : ℝ) (q : ℝ) (r : ℝ) (m + 1) :=
  matrixQH_mulVec_laHVec3 a b (p : ℝ) (q : ℝ) (r : ℝ) m

end CompanionMatrix

/-! ### 2. `3 × 3` matrix power theorem and Leonardo specialization -/

section MatrixPower

/-- Shifted auxiliary hybrid sequence `La𝒢_{m+1}^{(r)} := Laℋ_{m+1}^{(r)} - (1 + p) Laℋ_m^{(r)}`,
indexed by `m : ℕ` to avoid natural-number subtraction. -/
def laGSucc {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) : HybridNumber R :=
  laH a b p q r (m + 1) - (1 + p) • laH a b p q r m

/-- Definitional formula for `laGSucc`. -/
theorem laGSucc_def {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    laGSucc a b p q r m = laH a b p q r (m + 1) - (1 + p) • laH a b p q r m := by rfl

/-- Reduction of `La𝒢_{m+3}^{(r)} = laGSucc ... (m + 2)` in terms of `Laℋ_{m+1}^{(r)}` and
`Laℋ_m^{(r)}`: `(q - p) • Laℋ_{m+1}^{(r)} - q • Laℋ_m^{(r)} = La𝒢_{m+3}^{(r)}`. -/
theorem laGSucc_add_two_eq {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    laGSucc a b p q r (m + 2) =
      (q - p) • laH a b p q r (m + 1) - q • laH a b p q r m := by
  rw [laGSucc_def, laH_add_three]
  abel

/-- Third-order homogeneous linear recurrence satisfied by `laGSucc`. -/
theorem laGSucc_add_three_rec {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    laGSucc a b p q r (m + 3) =
      (1 + p) • laGSucc a b p q r (m + 2) + (q - p) • laGSucc a b p q r (m + 1) -
        q • laGSucc a b p q r m := by
  rw [laGSucc_def, laGSucc_def, laGSucc_def, laGSucc_def,
    laH_add_three a b p q r (m + 1), laH_add_three a b p q r m]
  simp only [smul_sub, smul_add, smul_comm (1 + p) (q - p), smul_comm (1 + p) q]
  abel

/-- The `3 × 3` hybrid matrix `M(m)` appearing on the left-hand side of the matrix power theorem:
rows `[Laℋ_{m+3-i}, La𝒢_{m+4-i}, -q Laℋ_{m+2-i}]` for `i = 0, 1, 2`. -/
def laHMatrix3 {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    Matrix (Fin 3) (Fin 3) (HybridNumber R) :=
  Matrix.of fun i j : Fin 3 ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then laH a b p q r (m + 3)
      else if (j : ℕ) = 1 then laGSucc a b p q r (m + 3)
      else -(q • laH a b p q r (m + 2))
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 0 then laH a b p q r (m + 2)
      else if (j : ℕ) = 1 then laGSucc a b p q r (m + 2)
      else -(q • laH a b p q r (m + 1))
    else
      if (j : ℕ) = 0 then laH a b p q r (m + 1)
      else if (j : ℕ) = 1 then laGSucc a b p q r (m + 1)
      else -(q • laH a b p q r m)

/-- Definitional formula for `laHMatrix3`. -/
theorem laHMatrix3_def {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    laHMatrix3 a b p q r m =
      Matrix.of fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then laH a b p q r (m + 3)
          else if (j : ℕ) = 1 then laGSucc a b p q r (m + 3)
          else -(q • laH a b p q r (m + 2))
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then laH a b p q r (m + 2)
          else if (j : ℕ) = 1 then laGSucc a b p q r (m + 2)
          else -(q • laH a b p q r (m + 1))
        else
          if (j : ℕ) = 0 then laH a b p q r (m + 1)
          else if (j : ℕ) = 1 then laGSucc a b p q r (m + 1)
          else -(q • laH a b p q r m) := by rfl

/-- Entrywise evaluation of `laHMatrix3`. -/
@[simp, grind =]
theorem laHMatrix3_apply {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) (i j : Fin 3) :
    laHMatrix3 a b p q r m i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then laH a b p q r (m + 3)
        else if (j : ℕ) = 1 then laGSucc a b p q r (m + 3)
        else -(q • laH a b p q r (m + 2))
      else if (i : ℕ) = 1 then
        if (j : ℕ) = 0 then laH a b p q r (m + 2)
        else if (j : ℕ) = 1 then laGSucc a b p q r (m + 2)
        else -(q • laH a b p q r (m + 1))
      else
        if (j : ℕ) = 0 then laH a b p q r (m + 1)
        else if (j : ℕ) = 1 then laGSucc a b p q r (m + 1)
        else -(q • laH a b p q r m) := by rfl

private lemma laHMatrix3_step {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    laHMatrix3 a b p q r (m + 1) =
      laHMatrix3 a b p q r m *
        matrixQH (algebraMap R (HybridNumber R) p) (algebraMap R (HybridNumber R) q) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, laHMatrix3_apply,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ, ↓reduceIte, one_ne_zero,
      zero_ne_one, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, matrixQH_apply, mul_one, mul_zero,
      mul_neg, add_zero, neg_inj]
  · rw [← map_one (algebraMap R (HybridNumber R)), ← map_add (algebraMap R (HybridNumber R)),
      HybridNumber.mul_algebraMap_eq_smul, laGSucc_def]
    abel
  · rw [← map_sub (algebraMap R (HybridNumber R)), HybridNumber.mul_algebraMap_eq_smul,
      laGSucc_add_two_eq]
    abel
  · exact (HybridNumber.mul_algebraMap_eq_smul q _).symm
  · rw [← map_one (algebraMap R (HybridNumber R)), ← map_add (algebraMap R (HybridNumber R)),
      HybridNumber.mul_algebraMap_eq_smul, laGSucc_def]
    abel
  · rw [← map_sub (algebraMap R (HybridNumber R)), HybridNumber.mul_algebraMap_eq_smul,
      laGSucc_add_two_eq]
    abel
  · exact (HybridNumber.mul_algebraMap_eq_smul q _).symm
  · rw [← map_one (algebraMap R (HybridNumber R)), ← map_add (algebraMap R (HybridNumber R)),
      HybridNumber.mul_algebraMap_eq_smul, laGSucc_def]
    abel
  · rw [← map_sub (algebraMap R (HybridNumber R)), HybridNumber.mul_algebraMap_eq_smul,
      laGSucc_add_two_eq]
    abel
  · exact (HybridNumber.mul_algebraMap_eq_smul q _).symm

/-- `3 × 3` matrix power representation `M(m) = M(0) * Q_H ^ m` for generalized Leonardo-Alwyn
hybrid numbers over any commutative ring `R`. -/
theorem laHMatrix3_eq_mul_pow {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    laHMatrix3 a b p q r m =
      laHMatrix3 a b p q r 0 *
        matrixQH (algebraMap R (HybridNumber R) p) (algebraMap R (HybridNumber R) q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [laHMatrix3_step, ih, pow_succ, mul_assoc]

/-- Real specialization of `laHMatrix3_eq_mul_pow` for integer parameters `(p, q, r)`. -/
theorem laHMatrix3_eq_mul_pow_real (a b : ℝ) (p q r : ℤ) (m : ℕ) :
    laHMatrix3 a b (p : ℝ) (q : ℝ) (r : ℝ) m =
      laHMatrix3 a b (p : ℝ) (q : ℝ) (r : ℝ) 0 *
        matrixQH (algebraMap ℝ (HybridNumber ℝ) p) (algebraMap ℝ (HybridNumber ℝ) q) ^ m :=
  laHMatrix3_eq_mul_pow a b (p : ℝ) (q : ℝ) (r : ℝ) m

/-- Backward-shifted hybrid Leonardo number `HLe_{-1} = -1 + i + ε + 3 h`. -/
def hleNegOne : HybridNumber ℝ := ⟨-1, 1, 1, 3⟩

/-- Definitional value of `hleNegOne`. -/
theorem hleNegOne_def : hleNegOne = ⟨-1, 1, 1, 3⟩ := by rfl

@[simp] theorem re_hleNegOne : hleNegOne.re = -1 := by rfl
@[simp] theorem imI_hleNegOne : hleNegOne.imI = 1 := by rfl
@[simp] theorem imEps_hleNegOne : hleNegOne.imEps = 1 := by rfl
@[simp] theorem imH_hleNegOne : hleNegOne.imH = 3 := by rfl

/-- Extended hybrid Leonardo sequence `m ↦ HLe_{m - 1}`, sending `0 ↦ HLe_{-1}` and
`k + 1 ↦ laH 1 1 1 1 1 k`. -/
def hleExtended (m : ℕ) : HybridNumber ℝ :=
  match m with
  | 0 => hleNegOne
  | k + 1 => laH 1 1 1 1 1 k

/-- Definitional equation for `hleExtended`. -/
theorem hleExtended_def (m : ℕ) :
    hleExtended m = match m with | 0 => hleNegOne | k + 1 => laH 1 1 1 1 1 k := by rfl

@[simp] theorem hleExtended_zero : hleExtended 0 = hleNegOne := by rfl
@[simp] theorem hleExtended_succ (k : ℕ) : hleExtended (k + 1) = laH 1 1 1 1 1 k := by rfl

/-- In the Leonardo specialization `a = b = p = q = r = 1`,
`La𝒢_{m+2}^{(1)} = laGSucc 1 1 1 1 1 (m + 1) = -HLe_{m-1} = -hleExtended m`. -/
theorem laGSucc_leonardo (m : ℕ) :
    laGSucc (1 : ℝ) 1 1 1 1 (m + 1) = -hleExtended m := by
  cases m with
  | zero =>
    rw [laGSucc_def, hleExtended_zero]
    ext <;> simp [leonardoAlwyn_add_two] <;> norm_num
  | succ k =>
    rw [laGSucc_def, hleExtended_succ, laH_add_three]
    simp

/-- Base identity `La𝒢_2^{(1)} = -HLe_{-1}` for the Leonardo specialization. -/
theorem laGSucc_leonardo_zero : laGSucc (1 : ℝ) 1 1 1 1 1 = -hleNegOne :=
  laGSucc_leonardo 0

/-- Shifted identity `La𝒢_{m+3}^{(1)} = -HLe_m` for the Leonardo specialization. -/
theorem laGSucc_leonardo_succ (m : ℕ) :
    laGSucc (1 : ℝ) 1 1 1 1 (m + 2) = -laH (1 : ℝ) 1 1 1 1 m :=
  laGSucc_leonardo (m + 1)

/-- Matrix power identity for the hybrid Leonardo numbers `HLe_m` (`a = b = p = q = r = 1`) with
companion matrix `[[2, 0, -1], [1, 0, 0], [0, 1, 0]]`. -/
theorem laHMatrix3_leonardo_eq (m : ℕ) :
    Matrix.of (fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 (m + 3)
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 (m + 1)
          else -laH (1 : ℝ) 1 1 1 1 (m + 2)
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 (m + 2)
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 m
          else -laH (1 : ℝ) 1 1 1 1 (m + 1)
        else
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 (m + 1)
          else if (j : ℕ) = 1 then -hleExtended m
          else -laH (1 : ℝ) 1 1 1 1 m) =
      Matrix.of (fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 3
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 1
          else -laH (1 : ℝ) 1 1 1 1 2
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 2
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 0
          else -laH (1 : ℝ) 1 1 1 1 1
        else
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 1
          else if (j : ℕ) = 1 then -hleNegOne
          else -laH (1 : ℝ) 1 1 1 1 0) *
      (Matrix.of fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then (2 : HybridNumber ℝ)
          else if (j : ℕ) = 1 then 0
          else -1
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then 1 else 0
        else
          if (j : ℕ) = 1 then 1 else 0) ^ m := by
  have hlhs (k : ℕ) :
      Matrix.of (fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 (k + 3)
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 (k + 1)
          else -laH (1 : ℝ) 1 1 1 1 (k + 2)
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 (k + 2)
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 k
          else -laH (1 : ℝ) 1 1 1 1 (k + 1)
        else
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 (k + 1)
          else if (j : ℕ) = 1 then -hleExtended k
          else -laH (1 : ℝ) 1 1 1 1 k) =
        laHMatrix3 (1 : ℝ) 1 1 1 1 k := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [laGSucc_leonardo]
  have hQ :
      Matrix.of (fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then (2 : HybridNumber ℝ)
          else if (j : ℕ) = 1 then 0
          else -1
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then 1 else 0
        else
          if (j : ℕ) = 1 then 1 else 0) =
        matrixQH (algebraMap ℝ (HybridNumber ℝ) 1) (algebraMap ℝ (HybridNumber ℝ) 1) := by
    refine Matrix.ext fun i j ↦ ?_
    (fin_cases i <;> fin_cases j <;> simp); norm_num
  have hbase :
      Matrix.of (fun i j : Fin 3 ↦
        if (i : ℕ) = 0 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 3
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 1
          else -laH (1 : ℝ) 1 1 1 1 2
        else if (i : ℕ) = 1 then
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 2
          else if (j : ℕ) = 1 then -laH (1 : ℝ) 1 1 1 1 0
          else -laH (1 : ℝ) 1 1 1 1 1
        else
          if (j : ℕ) = 0 then laH (1 : ℝ) 1 1 1 1 1
          else if (j : ℕ) = 1 then -hleNegOne
          else -laH (1 : ℝ) 1 1 1 1 0) =
        laHMatrix3 (1 : ℝ) 1 1 1 1 0 := by
    simpa using hlhs 0
  rw [hlhs m, hbase, hQ]
  exact laHMatrix3_eq_mul_pow (1 : ℝ) 1 1 1 1 m

end MatrixPower

/-! ### 3. Cereceda determinantal representations and erratum disproofs -/

section CerecedaDeterminants

/-- Noncommutative Cereceda determinantal theorem for third-order linear recurrences
`x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k` over an associative `S`-algebra `R`. -/
theorem cereceda_third_order_ncDet {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) {x : ℕ → R}
    (hx0 : x 0 = A) (hx1 : x 1 = B) (hx2 : x 2 = C)
    (hrec : ∀ k, x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k)
    {n : ℕ} (ha : 2 ≤ n → A * aInv = 1) (hw : 3 ≤ n → w * wInv = 1) :
    (Matrix.cerecedaMatrix u v w A B C aInv wInv (n + 1)).ncDet = x n :=
  Matrix.ncDet_cerecedaMatrix_eq u v w A B C aInv wInv hx0 hx1 hx2 hrec ha hw

/-- Field specialization of Cereceda's determinantal theorem for third-order linear recurrences
over any field `K`. -/
theorem cereceda_third_order_field {K : Type*} [Field K] (u v w A B C : K) {x : ℕ → K}
    (hx0 : x 0 = A) (hx1 : x 1 = B) (hx2 : x 2 = C)
    (hrec : ∀ k, x (k + 3) = u * x (k + 2) + v * x (k + 1) + w * x k)
    {n : ℕ} (ha : 2 ≤ n → A ≠ 0) (hw : 3 ≤ n → w ≠ 0) :
    (Matrix.cerecedaMatrix u v w A B C A⁻¹ w⁻¹ (n + 1)).det = x n :=
  Matrix.det_cerecedaMatrix_field_eq u v w A B C hx0 hx1 hx2 hrec ha hw

/-- The `m × m` lower-Hessenberg Cereceda matrix associated with the generalized Leonardo-Alwyn
hybrid sequence `Laℋ_n^{(r)}` over a field `K`. -/
def laHCerecedaMatrix {K : Type*} [Field K] (a b p q r : K) (m : ℕ) :
    Matrix (Fin m) (Fin m) (HybridNumber K) :=
  Matrix.cerecedaMatrix (1 + p) (q - p) (-q)
    (laH a b p q r 0) (laH a b p q r 1) (laH a b p q r 2)
    (HybridNumber.inv (laH a b p q r 0)) (-q)⁻¹ m

/-- Definitional representation of `laHCerecedaMatrix`. -/
theorem laHCerecedaMatrix_def {K : Type*} [Field K] (a b p q r : K) (m : ℕ) :
    laHCerecedaMatrix a b p q r m =
      Matrix.cerecedaMatrix (1 + p) (q - p) (-q)
        (laH a b p q r 0) (laH a b p q r 1) (laH a b p q r 2)
        (HybridNumber.inv (laH a b p q r 0)) (-q)⁻¹ m := by rfl

/-- Entrywise expansion of `laHCerecedaMatrix` via `Matrix.cerecedaMatrix`. -/
theorem laHCerecedaMatrix_apply {K : Type*} [Field K] (a b p q r : K) {m : ℕ} (i j : Fin m) :
    laHCerecedaMatrix a b p q r m i j =
      Matrix.cerecedaMatrix (1 + p) (q - p) (-q)
        (laH a b p q r 0) (laH a b p q r 1) (laH a b p q r 2)
        (HybridNumber.inv (laH a b p q r 0)) (-q)⁻¹ m i j := by rfl

/-- Sharp Cereceda determinantal formula for `laH` over `HybridNumber K` (`[Field K]`), using
the row-ordered noncommutative determinant `Matrix.ncDet` under `2 ≤ n → normSq (Laℋ_0) ≠ 0`
and `3 ≤ n → q ≠ 0`. -/
theorem ncDet_laHCerecedaMatrix_eq {K : Type*} [Field K] (a b p q r : K) {n : ℕ}
    (ha : 2 ≤ n → HybridNumber.normSq (laH a b p q r 0) ≠ 0) (hq : 3 ≤ n → q ≠ 0) :
    (laHCerecedaMatrix a b p q r (n + 1)).ncDet = laH a b p q r n := by
  rw [laHCerecedaMatrix_def]
  refine Matrix.ncDet_cerecedaMatrix_eq (1 + p) (q - p) (-q)
    (laH a b p q r 0) (laH a b p q r 1) (laH a b p q r 2)
    (HybridNumber.inv (laH a b p q r 0)) (-q)⁻¹ rfl rfl rfl ?_ ?_ ?_
  · intro k
    rw [laH_add_three, sub_eq_add_neg, neg_smul]
  · intro h
    exact HybridNumber.mul_inv_self (ha h)
  · intro h
    exact mul_inv_cancel₀ (neg_ne_zero.mpr (hq h))

/-- Real specialization of `ncDet_laHCerecedaMatrix_eq` for integer `(p, q, r)`. -/
theorem ncDet_laHCerecedaMatrix_real (a b : ℝ) (p q r : ℤ) {n : ℕ}
    (ha : 2 ≤ n → HybridNumber.normSq (laH a b (p : ℝ) (q : ℝ) (r : ℝ) 0) ≠ 0)
    (hq : 3 ≤ n → (q : ℝ) ≠ 0) :
    (laHCerecedaMatrix a b (p : ℝ) (q : ℝ) (r : ℝ) (n + 1)).ncDet =
      laH a b (p : ℝ) (q : ℝ) (r : ℝ) n :=
  ncDet_laHCerecedaMatrix_eq a b (p : ℝ) (q : ℝ) (r : ℝ) ha hq

/-- Algebraic unit generalization of the Cereceda determinantal identity for `laH` over any
commutative ring `R`, using `Ring.inverse` and `HybridNumber.isUnit_iff_normSq_isUnit`. -/
theorem ncDet_cerecedaMatrix_laH_eq_of_isUnit {R : Type*} [CommRing R] (a b p q r : R)
    {n : ℕ} (ha : 2 ≤ n → IsUnit (HybridNumber.normSq (laH a b p q r 0)))
    (hq : 3 ≤ n → IsUnit q) :
    (Matrix.cerecedaMatrix (1 + p) (q - p) (-q)
        (laH a b p q r 0) (laH a b p q r 1) (laH a b p q r 2)
        (Ring.inverse (laH a b p q r 0)) (Ring.inverse (-q)) (n + 1)).ncDet =
      laH a b p q r n := by
  refine Matrix.ncDet_cerecedaMatrix_eq_of_isUnit (1 + p) (q - p) (-q)
    (laH a b p q r 0) (laH a b p q r 1) (laH a b p q r 2) rfl rfl rfl ?_ ?_ ?_
  · intro k
    rw [laH_add_three, sub_eq_add_neg, neg_smul]
  · intro h
    exact (HybridNumber.isUnit_iff_normSq_isUnit (laH a b p q r 0)).mpr (ha h)
  · intro h
    exact (hq h).neg

/-- Disproof of the printed `(5, 3)` entry `1 / 2` (0-indexed `(4, 2)`) in the Cereceda
determinantal identity on the `5 × 5` Leonardo specialization `a = b = p = q = r = 1`, `n = 4`:
`Matrix.ncDet` has real part `21 / 2 ≠ 9 = Le_4`. -/
theorem erratum_cereceda_five_three_printed_ne :
    (Matrix.of fun i j : Fin 5 ↦
        if (i : ℕ) = 4 ∧ (j : ℕ) = 2 then algebraMap ℝ (HybridNumber ℝ) (1 / 2)
        else laHCerecedaMatrix (1 : ℝ) 1 1 1 1 5 i j).ncDet ≠
      laH (1 : ℝ) 1 1 1 1 4 := by
  let M : Matrix (Fin 5) (Fin 5) (HybridNumber ℝ) := Matrix.of fun i j : Fin 5 ↦
    if (i : ℕ) = 4 ∧ (j : ℕ) = 2 then algebraMap ℝ (HybridNumber ℝ) (1 / 2)
    else laHCerecedaMatrix (1 : ℝ) 1 1 1 1 5 i j
  have hM_hess : M.IsLowerHessenberg := by
    rw [Matrix.isLowerHessenberg_iff]
    intro i j hij
    have hnot : ¬ ((i : ℕ) = 4 ∧ (j : ℕ) = 2) := fun ⟨_, hj⟩ ↦ by omega
    simp only [M, Matrix.of_apply, hnot, ↓reduceIte, laHCerecedaMatrix_apply]
    exact (Matrix.isLowerHessenberg_cerecedaMatrix _ _ _ _ _ _ _ _ 5) i j hij
  have hsub2 :
      M.submatrix (Fin.castLE (by omega : 2 ≤ 5)) (Fin.castLE (by omega : 2 ≤ 5)) =
        laHCerecedaMatrix (1 : ℝ) 1 1 1 1 2 := by
    have h1 :
        M.submatrix (Fin.castLE (by omega : 2 ≤ 5)) (Fin.castLE (by omega : 2 ≤ 5)) =
          (laHCerecedaMatrix (1 : ℝ) 1 1 1 1 5).submatrix
            (Fin.castLE (by omega : 2 ≤ 5)) (Fin.castLE (by omega : 2 ≤ 5)) := by
      refine Matrix.ext fun i j ↦ ?_
      have hi : (i : ℕ) ≠ 4 := by have := i.isLt; omega
      simp [M, hi]
    rw [h1, laHCerecedaMatrix_def, laHCerecedaMatrix_def, Matrix.submatrix_castLE_cerecedaMatrix]
  have hsub4 :
      M.submatrix (Fin.castLE (by omega : 4 ≤ 5)) (Fin.castLE (by omega : 4 ≤ 5)) =
        laHCerecedaMatrix (1 : ℝ) 1 1 1 1 4 := by
    have h1 :
        M.submatrix (Fin.castLE (by omega : 4 ≤ 5)) (Fin.castLE (by omega : 4 ≤ 5)) =
          (laHCerecedaMatrix (1 : ℝ) 1 1 1 1 5).submatrix
            (Fin.castLE (by omega : 4 ≤ 5)) (Fin.castLE (by omega : 4 ≤ 5)) := by
      refine Matrix.ext fun i j ↦ ?_
      have hi : (i : ℕ) ≠ 4 := by have := i.isLt; omega
      simp [M, hi]
    rw [h1, laHCerecedaMatrix_def, laHCerecedaMatrix_def, Matrix.submatrix_castLE_cerecedaMatrix]
  have hdet2 : (laHCerecedaMatrix (1 : ℝ) 1 1 1 1 2).ncDet = laH (1 : ℝ) 1 1 1 1 1 :=
    ncDet_laHCerecedaMatrix_eq 1 1 1 1 1 (fun h ↦ absurd h (by omega))
      (fun h ↦ absurd h (by omega))
  have hnorm : HybridNumber.normSq (laH (1 : ℝ) 1 1 1 1 0) ≠ 0 := by
    rw [HybridNumber.normSq_def]
    simp [leonardoAlwyn_add_two]
    norm_num
  have hdet4 : (laHCerecedaMatrix (1 : ℝ) 1 1 1 1 4).ncDet = laH (1 : ℝ) 1 1 1 1 3 :=
    ncDet_laHCerecedaMatrix_eq 1 1 1 1 1 (fun _ ↦ hnorm) (fun _ ↦ by norm_num)
  have h40 : M (Fin.last 4) 0 = 0 := by simp [M, laHCerecedaMatrix_apply]
  have h41 : M (Fin.last 4) 1 = 0 := by simp [M, laHCerecedaMatrix_apply]
  have h42 : M (Fin.last 4) 2 = algebraMap ℝ (HybridNumber ℝ) (1 / 2) := by simp [M]
  have h43 : M (Fin.last 4) 3 = 0 := by simp [M, laHCerecedaMatrix_apply]
  have h44 : M (Fin.last 4) 4 = algebraMap ℝ (HybridNumber ℝ) 2 := by
    simp [M, laHCerecedaMatrix_apply, map_ofNat]
    norm_num
  have hsub2' :
      M.submatrix (Fin.castLE (2 : Fin 5).isLt.le) (Fin.castLE (2 : Fin 5).isLt.le) =
        laHCerecedaMatrix (1 : ℝ) 1 1 1 1 2 := hsub2
  have hsub4' :
      M.submatrix (Fin.castLE (4 : Fin 5).isLt.le) (Fin.castLE (4 : Fin 5).isLt.le) =
        laHCerecedaMatrix (1 : ℝ) 1 1 1 1 4 := hsub4
  have hprod2 :
      (List.ofFn fun t : Fin (4 - ((2 : Fin 5) : ℕ)) ↦
        M ⟨((2 : Fin 5) : ℕ) + (t : ℕ), by have := t.isLt; omega⟩
          ⟨((2 : Fin 5) : ℕ) + (t : ℕ) + 1, by have := t.isLt; omega⟩).prod = 1 := by
    simp [M, List.ofFn_succ, laHCerecedaMatrix_apply]
  have hprod4 :
      (List.ofFn fun t : Fin (4 - ((4 : Fin 5) : ℕ)) ↦
        M ⟨((4 : Fin 5) : ℕ) + (t : ℕ), by have := t.isLt; omega⟩
          ⟨((4 : Fin 5) : ℕ) + (t : ℕ) + 1, by have := t.isLt; omega⟩).prod = 1 := rfl
  have hM_det :
      M.ncDet =
        algebraMap ℝ (HybridNumber ℝ) (1 / 2) * laH (1 : ℝ) 1 1 1 1 1 +
          algebraMap ℝ (HybridNumber ℝ) 2 * laH (1 : ℝ) 1 1 1 1 3 := by
    rw [hM_hess.ncDet_succ, Fin.sum_univ_five]
    rw [h40, h41, h43]
    simp only [mul_zero, smul_zero, zero_add, add_zero]
    rw [hsub2', hsub4', hdet2, hdet4, h42, h44, hprod2, hprod4,
      show (-1 : ℤ) ^ (4 - ((2 : Fin 5) : ℕ)) = 1 by decide,
      show (-1 : ℤ) ^ (4 - ((4 : Fin 5) : ℕ)) = 1 by decide]
    simp only [one_zsmul, one_mul]
    rw [← Algebra.commutes (1 / 2 : ℝ), ← Algebra.commutes (2 : ℝ)]
  intro heq
  have hre := congrArg HybridNumber.re heq
  change M.ncDet.re = (laH (1 : ℝ) 1 1 1 1 4).re at hre
  rw [hM_det] at hre
  simp only [HybridNumber.add_re, HybridNumber.mul_re, HybridNumber.algebraMap_re,
    HybridNumber.algebraMap_imI, HybridNumber.algebraMap_imEps, HybridNumber.algebraMap_imH,
    re_laH, imI_laH, imEps_laH, imH_laH, zero_mul, sub_zero, add_zero, leonardoAlwyn_add_two,
    leonardoAlwyn_zero, leonardoAlwyn_one] at hre
  norm_num at hre

/-- Disproof of using the column-ordered Leibniz determinant `colLeibnizDet` in the Cereceda
determinantal identity on the `3 × 3` Leonardo specialization `a = b = p = q = r = 1`, `n = 2`:
`colLeibnizDet` fails to recover `laH 1 1 1 1 1 2` (`imI` equals `49 / 29 ≠ 5`), demonstrating
that row-ordered determinant multiplication is strictly required over `HybridNumber ℝ`. -/
theorem erratum_cereceda_colLeibnizDet_ne :
    (laHCerecedaMatrix (1 : ℝ) 1 1 1 1 3).colLeibnizDet ≠ laH (1 : ℝ) 1 1 1 1 2 := by
  intro heq
  rw [Matrix.colLeibnizDet_three] at heq
  have himI := congrArg HybridNumber.imI heq
  simp only [laHCerecedaMatrix_apply, Matrix.cerecedaMatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero,
    OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, mul_zero, zero_mul, sub_zero,
    add_zero, mul_one, one_mul, HybridNumber.inv_def, HybridNumber.normSq_def,
    HybridNumber.sub_re, HybridNumber.sub_imI, HybridNumber.sub_imEps, HybridNumber.sub_imH,
    HybridNumber.smul_re, HybridNumber.smul_imI, HybridNumber.smul_imEps, HybridNumber.smul_imH,
    HybridNumber.star_re, HybridNumber.star_imI, HybridNumber.star_imH,
    HybridNumber.mul_re, HybridNumber.mul_imI, HybridNumber.mul_imH,
    HybridNumber.algebraMap_re, HybridNumber.algebraMap_imI, HybridNumber.algebraMap_imEps,
    HybridNumber.algebraMap_imH, re_laH, imI_laH, imEps_laH, imH_laH, leonardoAlwyn_add_two,
    leonardoAlwyn_zero, leonardoAlwyn_one, smul_eq_mul] at himI
  norm_num at himI

/-- Joint non-vacuity witness: the classical Leonardo parameters `(a, b, p, q, r) =
(1, 1, 1, 1, 1)` simultaneously satisfy the real discriminant bound `p^2 + 4 q > 0`, the Binet
denominator condition `1 - p - q ≠ 0`, `q ≠ 0`, and `normSq (Laℋ_0^{(1)}) = -29 ≠ 0`. -/
theorem leonardo_params_satisfy_all_hypotheses :
    (0 : ℝ) < (1 : ℝ) ^ 2 + 4 * (1 : ℝ) ∧
      1 - (1 : ℝ) - (1 : ℝ) ≠ 0 ∧
      (1 : ℝ) ≠ 0 ∧
      HybridNumber.normSq (laH (1 : ℝ) 1 1 1 1 0) = -29 ∧
      HybridNumber.normSq (laH (1 : ℝ) 1 1 1 1 0) ≠ 0 := by
  have hnorm : HybridNumber.normSq (laH (1 : ℝ) 1 1 1 1 0) = -29 := by
    rw [HybridNumber.normSq_def]
    simp [leonardoAlwyn_add_two]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hnorm, by rw [hnorm]; norm_num⟩

end CerecedaDeterminants

end Papers.arxiv_2405_13074
