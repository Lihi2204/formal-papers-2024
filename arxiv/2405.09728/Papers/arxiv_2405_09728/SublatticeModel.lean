/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v3),
   https://arxiv.org/abs/2405.09728v3, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09728.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Sublattice-Symmetric Multiband Model (`arXiv:2405.09728v3`, Section 6)

This module formalizes the core constructions and open-boundary spectral analysis of Section 6
(Eqs. (179) and (190)) of Monkman and Sirker (`arXiv:2405.09728v3`), covering:

1. The `4 × 4` sublattice-symmetric Bloch symbol `sublatticeModelSymbol`, its off-diagonal
   block factorization `sublatticeOffDiagSymbol`, point-gap threshold `x ≠ (9 / 10) * y`, and
   exact block winding numbers `ℐ₁ = 1` and `ℐ₂ ∈ {0, α}`.
2. General sublattice nullity splitting `splittingNullity (sublatticeOffDiagSymbol B C) =
   splittingNullity B + splittingNullity C` and lower bound `|ℐ₁| + |ℐ₂| ≤ splittingNullity`.
3. Exact open-boundary characteristic polynomial `((X - √y)(X + √y)(X - 9i/10)(X + 9i/10))^(m+1)`
   for `α = 1`, eigenvalue characterization, and boundary-localization recurrences and vanishing
   theorems for right and left finite-chain eigenvectors.

Exact semi-infinite kernel dimensions and `splittingNullity` (`K`), absence of line gaps for
`α = 1`, left-boundary localization and the line-188 counterexample/repair, `α = -1` hidden zero
modes and decaying eigenvalues, and the gap-preserving Hermitian adiabatic deformation are
formalized
in `Papers.arxiv_2405_09728.SublatticeDeformation`.

## Source correspondence

Monkman and Sirker (`arXiv:2405.09728v3`, `hidden_arxiv_v4.tex`):
Section 6, lines 176–195, Eqs. (179) and (190).
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory Module Polynomial TauCeti
open scoped BigOperators InnerProductSpace Matrix Topology unitInterval

namespace Papers.arxiv_2405_09728

section ModelAndWinding

/-- Off-diagonal `2k × 2k` block symbol `[[0, B], [C, 0]]` on `UnitAddCircle`. -/
def sublatticeOffDiagSymbol {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    C(UnitAddCircle, Matrix (Fin (k + k)) (Fin (k + k)) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j ↦
    if hi : (i : ℕ) < k then
      if hj : (j : ℕ) < k then 0
      else continuousMatrixEntry B ⟨i, hi⟩ ⟨(j : ℕ) - k, by omega⟩
    else
      if hj : (j : ℕ) < k then continuousMatrixEntry C ⟨(i : ℕ) - k, by omega⟩ ⟨j, hj⟩
      else 0

theorem sublatticeOffDiagSymbol_def {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    sublatticeOffDiagSymbol B C = ofMatrixContinuousMap (Matrix.of fun i j ↦
      if hi : (i : ℕ) < k then
        if hj : (j : ℕ) < k then 0
        else continuousMatrixEntry B ⟨i, hi⟩ ⟨(j : ℕ) - k, by omega⟩
      else
        if hj : (j : ℕ) < k then continuousMatrixEntry C ⟨(i : ℕ) - k, by omega⟩ ⟨j, hj⟩
        else 0) := by simp only [sublatticeOffDiagSymbol]

@[simp]
theorem sublatticeOffDiagSymbol_apply {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (t : UnitAddCircle) (i j : Fin (k + k)) :
    sublatticeOffDiagSymbol B C t i j =
      if hi : (i : ℕ) < k then
        if hj : (j : ℕ) < k then 0
        else B t ⟨i, hi⟩ ⟨(j : ℕ) - k, by omega⟩
      else
        if hj : (j : ℕ) < k then C t ⟨(i : ℕ) - k, by omega⟩ ⟨j, hj⟩
        else 0 := by
  rw [sublatticeOffDiagSymbol_def, ofMatrixContinuousMap_apply, Matrix.of_apply]
  split_ifs <;> simp

@[simp]
theorem reflectedSymbol_sublatticeOffDiagSymbol {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    reflectedSymbol (sublatticeOffDiagSymbol B C) =
      sublatticeOffDiagSymbol (reflectedSymbol B) (reflectedSymbol C) := by
  ext t i j
  simp only [reflectedSymbol_apply, sublatticeOffDiagSymbol_apply]

@[simp]
theorem star_sublatticeOffDiagSymbol {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    star (sublatticeOffDiagSymbol B C) = sublatticeOffDiagSymbol (star C) (star B) := by
  ext t i j
  simp only [ContinuousMap.star_apply, Matrix.star_apply, sublatticeOffDiagSymbol_apply]
  split_ifs with hi hj hj <;> simp

theorem continuous_sublatticeOffDiagSymbol_right {k : ℕ}
    (B : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    Continuous (sublatticeOffDiagSymbol B) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun i ↦ ?_)
  refine continuous_pi fun j ↦ ?_
  have hfn : (fun p : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) × UnitAddCircle ↦
      sublatticeOffDiagSymbol B p.1 p.2 i j) = fun p ↦
        if hi : (i : ℕ) < k then
          if hj : (j : ℕ) < k then (0 : ℂ)
          else B p.2 ⟨i, hi⟩ ⟨(j : ℕ) - k, by omega⟩
        else
          if hj : (j : ℕ) < k then p.1 p.2 ⟨(i : ℕ) - k, by omega⟩ ⟨j, hj⟩
          else 0 := by
    ext p; simp
  rw [show (fun p : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) × UnitAddCircle ↦
      (Function.uncurry fun x y ↦ sublatticeOffDiagSymbol B x y) p i j) =
    fun p ↦ sublatticeOffDiagSymbol B p.1 p.2 i j from rfl, hfn]
  split_ifs with hi hj hj
  · exact continuous_const
  · exact (continuousMatrixEntry B ⟨i, hi⟩ ⟨(j : ℕ) - k, by omega⟩).continuous.comp
      continuous_snd
  · exact ((continuous_apply (⟨j, hj⟩ : Fin k)).comp
      ((continuous_apply (⟨(i : ℕ) - k, by omega⟩ : Fin k)).comp
        (continuous_eval (F := C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)))))
  · exact continuous_const

/-- Upper-right `2 × 2` block `h₁(k) = [[0.9, e^{ik}], [1, 1]]` of Eq. (179). -/
def sublatticeUpperBlock : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (9 / 10 : ℂ)
      else fourier (T := 1) 1
    else 1

theorem sublatticeUpperBlock_def :
    sublatticeUpperBlock = ofMatrixContinuousMap (Matrix.of fun i j : Fin 2 ↦
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (9 / 10 : ℂ)
        else fourier (T := 1) 1
      else 1) := by simp only [sublatticeUpperBlock]

@[simp]
theorem sublatticeUpperBlock_apply (t : UnitAddCircle) (i j : Fin 2) :
    sublatticeUpperBlock t i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then (9 / 10 : ℂ) else fourier (T := 1) 1 t
      else 1 := by
  rw [sublatticeUpperBlock_def, ofMatrixContinuousMap_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Lower-left `2 × 2` block `h₂(k) = [[-0.9, e^{i α k}], [x, y]]` of Eq. (179). -/
def sublatticeLowerBlock (α : ℤ) (x y : ℝ) : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (-(9 / 10 : ℂ))
      else fourier (T := 1) α
    else
      if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (x : ℂ)
      else ContinuousMap.const UnitAddCircle (y : ℂ)

theorem sublatticeLowerBlock_def (α : ℤ) (x y : ℝ) :
    sublatticeLowerBlock α x y = ofMatrixContinuousMap (Matrix.of fun i j : Fin 2 ↦
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (-(9 / 10 : ℂ))
        else fourier (T := 1) α
      else
        if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (x : ℂ)
        else ContinuousMap.const UnitAddCircle (y : ℂ)) := by simp only [sublatticeLowerBlock]

@[simp]
theorem sublatticeLowerBlock_apply (α : ℤ) (x y : ℝ) (t : UnitAddCircle) (i j : Fin 2) :
    sublatticeLowerBlock α x y t i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then -(9 / 10 : ℂ) else fourier (T := 1) α t
      else if (j : ℕ) = 0 then (x : ℂ) else (y : ℂ) := by
  rw [sublatticeLowerBlock_def, ofMatrixContinuousMap_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The `4 × 4` sublattice-symmetric Bloch Hamiltonian `h(k)` of Eq. (179). -/
def sublatticeModelSymbol (α : ℤ) (x y : ℝ) : C(UnitAddCircle, Matrix (Fin 4) (Fin 4) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 2 then ContinuousMap.const UnitAddCircle (9 / 10 : ℂ)
      else if (j : ℕ) = 3 then fourier (T := 1) 1 else 0
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 2 then 1 else if (j : ℕ) = 3 then 1 else 0
    else if (i : ℕ) = 2 then
      if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (-(9 / 10 : ℂ))
      else if (j : ℕ) = 1 then fourier (T := 1) α else 0
    else
      if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (x : ℂ)
      else if (j : ℕ) = 1 then ContinuousMap.const UnitAddCircle (y : ℂ) else 0

theorem sublatticeModelSymbol_def (α : ℤ) (x y : ℝ) :
    sublatticeModelSymbol α x y = ofMatrixContinuousMap (Matrix.of fun i j : Fin 4 ↦
      if (i : ℕ) = 0 then
        if (j : ℕ) = 2 then ContinuousMap.const UnitAddCircle (9 / 10 : ℂ)
        else if (j : ℕ) = 3 then fourier (T := 1) 1 else 0
      else if (i : ℕ) = 1 then
        if (j : ℕ) = 2 then 1 else if (j : ℕ) = 3 then 1 else 0
      else if (i : ℕ) = 2 then
        if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (-(9 / 10 : ℂ))
        else if (j : ℕ) = 1 then fourier (T := 1) α else 0
      else
        if (j : ℕ) = 0 then ContinuousMap.const UnitAddCircle (x : ℂ)
        else if (j : ℕ) = 1 then ContinuousMap.const UnitAddCircle (y : ℂ) else 0) := by
  simp only [sublatticeModelSymbol]

@[simp]
theorem sublatticeModelSymbol_apply (α : ℤ) (x y : ℝ) (t : UnitAddCircle) (i j : Fin 4) :
    sublatticeModelSymbol α x y t i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 2 then (9 / 10 : ℂ)
        else if (j : ℕ) = 3 then fourier (T := 1) 1 t else 0
      else if (i : ℕ) = 1 then
        if (j : ℕ) = 2 then 1 else if (j : ℕ) = 3 then 1 else 0
      else if (i : ℕ) = 2 then
        if (j : ℕ) = 0 then -(9 / 10 : ℂ)
        else if (j : ℕ) = 1 then fourier (T := 1) α t else 0
      else
        if (j : ℕ) = 0 then (x : ℂ) else if (j : ℕ) = 1 then (y : ℂ) else 0 := by
  rw [sublatticeModelSymbol_def, ofMatrixContinuousMap_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem sublatticeModelSymbol_eq_offDiag (α : ℤ) (x y : ℝ) :
    sublatticeModelSymbol α x y =
      sublatticeOffDiagSymbol sublatticeUpperBlock (sublatticeLowerBlock α x y) := by
  ext t i j
  rw [sublatticeModelSymbol_apply, sublatticeOffDiagSymbol_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Block sublattice symmetry matrix `Σ_z = diag(I_k, -I_k)`. -/
def sublatticeSigmaZ (k : ℕ) : Matrix (Fin (k + k)) (Fin (k + k)) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if (i : ℕ) < k then 1 else -1) else 0

theorem sublatticeSigmaZ_def (k : ℕ) :
    sublatticeSigmaZ k = Matrix.of fun i j : Fin (k + k) ↦
      if i = j then (if (i : ℕ) < k then 1 else -1) else 0 := by simp only [sublatticeSigmaZ]

@[simp]
theorem sublatticeSigmaZ_apply (k : ℕ) (i j : Fin (k + k)) :
    sublatticeSigmaZ k i j = if i = j then (if (i : ℕ) < k then 1 else -1) else 0 := by
  simp only [sublatticeSigmaZ, Matrix.of_apply]

@[simp]
theorem sublatticeSigmaZ_mul_self (k : ℕ) : sublatticeSigmaZ k * sublatticeSigmaZ k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [sublatticeSigmaZ_apply, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> norm_num
  · intro m _ hm; simp [sublatticeSigmaZ_apply, hm.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem sublatticeOffDiagSymbol_sublatticeSymmetry {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (t : UnitAddCircle) :
    sublatticeSigmaZ k * sublatticeOffDiagSymbol B C t * sublatticeSigmaZ k =
      -sublatticeOffDiagSymbol B C t := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [sublatticeSigmaZ_apply, ↓reduceIte, Matrix.neg_apply,
        sublatticeOffDiagSymbol_apply]
      split_ifs <;> ring
    · intro m _ hm; simp [sublatticeSigmaZ_apply, hm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro m _ hm; simp [sublatticeSigmaZ_apply, hm.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem sublatticeModelSymbol_sublatticeSymmetry (α : ℤ) (x y : ℝ) (t : UnitAddCircle) :
    sublatticeSigmaZ 2 * sublatticeModelSymbol α x y t * sublatticeSigmaZ 2 =
      -sublatticeModelSymbol α x y t := by
  rw [sublatticeModelSymbol_eq_offDiag]
  exact sublatticeOffDiagSymbol_sublatticeSymmetry _ _ t

private def swapPrefixPerm (k : ℕ) : ∀ m ≤ k, Equiv.Perm (Fin k ⊕ Fin k)
  | 0, _ => 1
  | m + 1, hm =>
      Equiv.swap (Sum.inl (⟨m, hm⟩ : Fin k)) (Sum.inr (⟨m, hm⟩ : Fin k)) *
        swapPrefixPerm k m (Nat.le_of_lt hm)

private lemma swapPrefixPerm_sign (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), Equiv.Perm.sign (swapPrefixPerm k m hm) = (-1 : ℤˣ) ^ m
  | 0, _ => by simp [swapPrefixPerm]
  | m + 1, hm => by
      have hne : (Sum.inl (⟨m, hm⟩ : Fin k) : Fin k ⊕ Fin k) ≠ Sum.inr ⟨m, hm⟩ := by simp
      rw [swapPrefixPerm, map_mul, Equiv.Perm.sign_swap hne,
        swapPrefixPerm_sign k m (Nat.le_of_lt hm), pow_succ']

private lemma swapPrefixPerm_apply (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin k),
      swapPrefixPerm k m hm (Sum.inl j) = (if (j : ℕ) < m then Sum.inr j else Sum.inl j) ∧
      swapPrefixPerm k m hm (Sum.inr j) = (if (j : ℕ) < m then Sum.inl j else Sum.inr j)
  | 0, _, j => by simp [swapPrefixPerm]
  | m + 1, hm, j => by
      have ih := swapPrefixPerm_apply k m (Nat.le_of_lt hm) j
      simp only [swapPrefixPerm, Equiv.Perm.coe_mul, Function.comp_apply, ih.1, ih.2]
      rcases lt_trichotomy (j : ℕ) m with hlt | heq | hgt
      · have hne : j ≠ ⟨m, hm⟩ := fun h ↦ by cases h; exact hlt.ne rfl
        simp [hlt, Nat.lt_succ_of_lt hlt, Equiv.swap_apply_of_ne_of_ne, hne]
      · have hj : j = ⟨m, hm⟩ := Fin.ext heq; subst hj; simp
      · have hne : j ≠ ⟨m, hm⟩ := fun h ↦ by cases h; exact hgt.ne' rfl
        have hn1 : ¬ (j : ℕ) < m := by omega
        have hn2 : ¬ (j : ℕ) < m + 1 := by omega
        simp [hn1, hn2, Equiv.swap_apply_of_ne_of_ne, hne]

private lemma sign_sumComm_fin (k : ℕ) :
    Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) = (-1 : ℤˣ) ^ k := by
  have h : swapPrefixPerm k k le_rfl = Equiv.sumComm (Fin k) (Fin k) := by
    ext (j | j) <;> simp [(swapPrefixPerm_apply k k le_rfl j).1,
      (swapPrefixPerm_apply k k le_rfl j).2, j.isLt]
  rw [← h, swapPrefixPerm_sign]

theorem det_sublatticeOffDiagSymbol {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (t : UnitAddCircle) :
    (sublatticeOffDiagSymbol B C t).det = (-1 : ℂ) ^ k * (B t).det * (C t).det := by
  have heq : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (sublatticeOffDiagSymbol B C t) = Matrix.fromBlocks 0 (B t) (C t) 0 := by
    ext (i | i) (j | j) <;> simp [Matrix.reindex_apply]
  have hperm : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) (B t) (C t) 0).submatrix
      (Equiv.sumComm (Fin k) (Fin k)) id = Matrix.fromBlocks (C t) 0 0 (B t) := by
    ext (i | i) (j | j) <;> simp
  have hdetp := Matrix.det_permute (Equiv.sumComm (Fin k) (Fin k))
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) (B t) (C t) 0)
  rw [hperm, sign_sumComm_fin, Matrix.det_fromBlocks_zero₂₁] at hdetp
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm (sublatticeOffDiagSymbol B C t), heq]
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hstep : (-1 : ℂ) ^ k * ((C t).det * (B t).det) =
      (-1 : ℂ) ^ k * ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : ℂ) *
        (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) (B t) (C t) 0).det := by
    rw [hdetp]; ring
  have hcast : ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ k := by push_cast; simp
  rw [hcast, hsq, one_mul] at hstep
  rw [← hstep]; ring

theorem det_sublatticeOffDiagSymbol_two
    (B C : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ)) (t : UnitAddCircle) :
    (sublatticeOffDiagSymbol B C t).det = (B t).det * (C t).det := by
  rw [det_sublatticeOffDiagSymbol]; norm_num

@[simp]
theorem det_sublatticeUpperBlock (t : UnitAddCircle) :
    (sublatticeUpperBlock t).det = (9 / 10 : ℂ) - fourier (T := 1) 1 t := by
  rw [Matrix.det_fin_two]; simp

@[simp]
theorem det_sublatticeLowerBlock (α : ℤ) (x y : ℝ) (t : UnitAddCircle) :
    (sublatticeLowerBlock α x y t).det =
      -((9 / 10 : ℂ) * (y : ℂ)) - (x : ℂ) * fourier (T := 1) α t := by
  rw [Matrix.det_fin_two]; simp [mul_comm]

theorem det_sublatticeModelSymbol (α : ℤ) (x y : ℝ) (t : UnitAddCircle) :
    (sublatticeModelSymbol α x y t).det =
      (sublatticeUpperBlock t).det * (sublatticeLowerBlock α x y t).det := by
  rw [sublatticeModelSymbol_eq_offDiag, det_sublatticeOffDiagSymbol_two]

private lemma norm_fourier_unit (k : ℤ) (t : UnitAddCircle) :
    ‖(fourier (T := 1) k t : ℂ)‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma sublatticeLowerBlock_det_ne_zero_of_ne (α : ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ (9 / 10 : ℝ) * y) (t : UnitAddCircle) :
    (sublatticeLowerBlock α x y t).det ≠ 0 := by
  intro hd
  rw [det_sublatticeLowerBlock] at hd
  have h1 : (x : ℂ) * fourier (T := 1) α t = -((9 / 10 : ℂ) * (y : ℂ)) := by
    linear_combination -hd
  have hnorm := congrArg norm h1
  rw [norm_mul, norm_fourier_unit, mul_one, norm_neg, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hx, Real.norm_of_nonneg hy,
    show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num] at hnorm
  exact hxy hnorm

theorem sublatticeUpperBlock_det_ne_zero (t : UnitAddCircle) :
    (sublatticeUpperBlock t).det ≠ 0 := by
  rw [det_sublatticeUpperBlock]
  intro h
  have h1 : ‖(fourier (T := 1) 1 t : ℂ)‖ = ‖(9 / 10 : ℂ)‖ := by rw [← sub_eq_zero.mp h]
  rw [norm_fourier_unit] at h1
  norm_num at h1

theorem winding_sublatticeUpperBlock :
    circleWindingNumber (detContinuousMap sublatticeUpperBlock) = 1 := by
  let a : C(UnitAddCircle, ℂ) := -fourier (T := 1) 1
  have hlt : ∀ t : UnitAddCircle, ‖detContinuousMap sublatticeUpperBlock t - a t‖ < ‖a t‖ := by
    intro t
    have hsub : detContinuousMap sublatticeUpperBlock t - a t = (9 / 10 : ℂ) := by
      simp [a, sub_neg_eq_add]
    rw [hsub, show a t = -fourier (T := 1) 1 t from rfl, norm_neg, norm_fourier_unit]
    norm_num
  have hw := (circleWindingNumber_eq_of_norm_sub_lt hlt).2
  have ha : a = ContinuousMap.const UnitAddCircle (-1 : ℂ) * fourier (T := 1) 1 := by
    ext t; simp [a]
  rw [hw, ha, circleWindingNumber_mul (fun _ ↦ by norm_num) (fourier_apply_ne_zero 1),
    circleWindingNumber_const (by norm_num), circleWindingNumber_fourier, zero_add]

theorem sublatticeLowerBlock_det_ne_zero_iff {α : ℤ} (hα : α = 1 ∨ α = -1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∀ t : UnitAddCircle, (sublatticeLowerBlock α x y t).det ≠ 0) ↔
      x ≠ (9 / 10 : ℝ) * y := by
  refine ⟨fun h heq ↦ ?_, fun hne ↦ sublatticeLowerBlock_det_ne_zero_of_ne α hx.le hy.le hne⟩
  let t0 : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have hf : fourier (T := 1) α t0 = -1 := by
    rw [fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    rw [show 2 * ↑Real.pi * Complex.I * ↑α * ↑(1 / 2 : ℝ) = (α : ℂ) * (Real.pi * Complex.I) by
      push_cast; ring]
    rcases hα with rfl | rfl
    · simp [Complex.exp_pi_mul_I]
    · simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  have hd := h t0
  rw [det_sublatticeLowerBlock, hf, heq] at hd
  exact hd (by push_cast; ring)

theorem sublatticeModelSymbol_det_ne_zero_iff {α : ℤ} (hα : α = 1 ∨ α = -1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∀ t : UnitAddCircle, (sublatticeModelSymbol α x y t).det ≠ 0) ↔
      x ≠ (9 / 10 : ℝ) * y := by
  simp_rw [det_sublatticeModelSymbol, mul_ne_zero_iff]
  exact ⟨fun h ↦ (sublatticeLowerBlock_det_ne_zero_iff hα hx hy).mp fun t ↦ (h t).2,
    fun hne t ↦ ⟨sublatticeUpperBlock_det_ne_zero t,
      (sublatticeLowerBlock_det_ne_zero_iff hα hx hy).mpr hne t⟩⟩

theorem winding_sublatticeLowerBlock_gt (α : ℤ) {x y : ℝ} (hy : 0 ≤ y)
    (hxy : (9 / 10 : ℝ) * y < x) :
    circleWindingNumber (detContinuousMap (sublatticeLowerBlock α x y)) = α := by
  let a : C(UnitAddCircle, ℂ) :=
    ContinuousMap.const UnitAddCircle (-(x : ℂ)) * fourier (T := 1) α
  have hxpos : 0 < x := by linarith
  have hlt : ∀ t : UnitAddCircle,
      ‖detContinuousMap (sublatticeLowerBlock α x y) t - a t‖ < ‖a t‖ := fun t ↦ by
    have hsub : detContinuousMap (sublatticeLowerBlock α x y) t - a t =
        -((9 / 10 : ℂ) * (y : ℂ)) := by
      simp only [detContinuousMap_apply, det_sublatticeLowerBlock, ContinuousMap.mul_apply,
        ContinuousMap.const_apply, a]; ring
    rw [hsub, norm_neg, norm_mul, show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg hy,
      show a t = -(x : ℂ) * fourier (T := 1) α t from rfl, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hxpos.le, norm_fourier_unit, mul_one]
    exact hxy
  rw [(circleWindingNumber_eq_of_norm_sub_lt hlt).2,
    circleWindingNumber_mul (fun _ ↦ neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hxpos.ne'))
      (fourier_apply_ne_zero α),
    circleWindingNumber_const (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hxpos.ne')),
    circleWindingNumber_fourier, zero_add]

theorem winding_sublatticeLowerBlock_lt (α : ℤ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < (9 / 10 : ℝ) * y) :
    circleWindingNumber (detContinuousMap (sublatticeLowerBlock α x y)) = 0 := by
  let a : C(UnitAddCircle, ℂ) := ContinuousMap.const UnitAddCircle (-((9 / 10 : ℂ) * (y : ℂ)))
  have hypos : 0 < y := by linarith
  have hlt : ∀ t : UnitAddCircle,
      ‖detContinuousMap (sublatticeLowerBlock α x y) t - a t‖ < ‖a t‖ := fun t ↦ by
    have hsub : detContinuousMap (sublatticeLowerBlock α x y) t - a t =
        -(x : ℂ) * fourier (T := 1) α t := by
      simp only [detContinuousMap_apply, det_sublatticeLowerBlock, ContinuousMap.const_apply, a]
      ring
    rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx, norm_fourier_unit,
      mul_one, show a t = -((9 / 10 : ℂ) * (y : ℂ)) from rfl, norm_neg, norm_mul,
      show ‖(9 / 10 : ℂ)‖ = (9 / 10 : ℝ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg hypos.le]
    exact hxy
  rw [(circleWindingNumber_eq_of_norm_sub_lt hlt).2,
    circleWindingNumber_const (neg_ne_zero.mpr (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr hypos.ne')))]

theorem winding_sublatticeModelSymbol (α : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≠ (9 / 10 : ℝ) * y) :
    circleWindingNumber (detContinuousMap (sublatticeModelSymbol α x y)) =
      1 + (if (9 / 10 : ℝ) * y < x then α else 0) := by
  have hdet_mul : detContinuousMap (sublatticeModelSymbol α x y) =
      detContinuousMap sublatticeUpperBlock * detContinuousMap (sublatticeLowerBlock α x y) := by
    ext t; simp [det_sublatticeModelSymbol]
  rw [hdet_mul, circleWindingNumber_mul sublatticeUpperBlock_det_ne_zero
    (sublatticeLowerBlock_det_ne_zero_of_ne α hx hy hxy), winding_sublatticeUpperBlock]
  split_ifs with hgt
  · rw [winding_sublatticeLowerBlock_gt α hy hgt]
  · rw [winding_sublatticeLowerBlock_lt α hx (lt_of_le_of_ne (not_lt.mp hgt) hxy)]

end ModelAndWinding

section SublatticeNullity

private lemma continuousMatrixEntry_offDiag_castAdd_castAdd {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (a b : Fin k) :
    continuousMatrixEntry (sublatticeOffDiagSymbol B C)
      (Fin.castAdd k a) (Fin.castAdd k b) = 0 := by
  ext t; simp [a.isLt, b.isLt]

private lemma continuousMatrixEntry_offDiag_castAdd_natAdd {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (a b : Fin k) :
    continuousMatrixEntry (sublatticeOffDiagSymbol B C) (Fin.castAdd k a) (Fin.natAdd k b) =
      continuousMatrixEntry B a b := by
  ext t; simp [a.isLt]

private lemma continuousMatrixEntry_offDiag_natAdd_castAdd {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (a b : Fin k) :
    continuousMatrixEntry (sublatticeOffDiagSymbol B C) (Fin.natAdd k a) (Fin.castAdd k b) =
      continuousMatrixEntry C a b := by
  ext t; simp [b.isLt]

private lemma continuousMatrixEntry_offDiag_natAdd_natAdd {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (a b : Fin k) :
    continuousMatrixEntry (sublatticeOffDiagSymbol B C)
      (Fin.natAdd k a) (Fin.natAdd k b) = 0 := by
  ext t; simp

private lemma lp_eval_add {n : ℕ} (u v : lp (fun _ : Fin n ↦ HardySpace) 2) (c : Fin n) :
    (u + v) c = u c + v c := by
  rw [← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) c, map_add]; rfl

private lemma lp_eval_smul {n : ℕ} (z : ℂ) (u : lp (fun _ : Fin n ↦ HardySpace) 2) (c : Fin n) :
    (z • u) c = z • u c := by
  rw [← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) c, map_smul]; rfl

private lemma vecHardyFinEquiv_symm_mk_apply {n : ℕ} (g : Fin n → HardySpace) (c : Fin n) :
    vecHardyFinEquiv n ((vecHardyFinEquiv n).symm ⟨g, Memℓp.all _⟩) c = g c :=
  congrArg (fun x : lp (fun _ : Fin n ↦ HardySpace) 2 ↦ x c)
    ((vecHardyFinEquiv n).apply_symm_apply ⟨g, Memℓp.all _⟩)

private def splitVecHardy (k : ℕ) :
    VecHardySpace (EuclideanSpace ℂ (Fin (k + k))) ≃ₗ[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin k)) × VecHardySpace (EuclideanSpace ℂ (Fin k)) where
  toFun f :=
    ((vecHardyFinEquiv k).symm ⟨fun a ↦ vecHardyFinEquiv (k + k) f (Fin.castAdd k a), Memℓp.all _⟩,
     (vecHardyFinEquiv k).symm ⟨fun a ↦ vecHardyFinEquiv (k + k) f (Fin.natAdd k a), Memℓp.all _⟩)
  invFun p := (vecHardyFinEquiv (k + k)).symm ⟨fun i ↦
    if hi : (i : ℕ) < k then vecHardyFinEquiv k p.1 ⟨i, hi⟩
    else vecHardyFinEquiv k p.2 ⟨(i : ℕ) - k, by omega⟩, Memℓp.all _⟩
  map_add' f g := Prod.ext
    (by apply (vecHardyFinEquiv k).injective; apply lp.ext; funext a
        simp only [Prod.fst_add, vecHardyFinEquiv_symm_mk_apply, map_add, lp_eval_add])
    (by apply (vecHardyFinEquiv k).injective; apply lp.ext; funext a
        simp only [Prod.snd_add, vecHardyFinEquiv_symm_mk_apply, map_add, lp_eval_add])
  map_smul' c f := Prod.ext
    (by apply (vecHardyFinEquiv k).injective; apply lp.ext; funext a
        change vecHardyFinEquiv k ((vecHardyFinEquiv k).symm _) a =
          vecHardyFinEquiv k (c • (vecHardyFinEquiv k).symm _) a
        simp only [vecHardyFinEquiv_symm_mk_apply, map_smul, lp_eval_smul])
    (by apply (vecHardyFinEquiv k).injective; apply lp.ext; funext a
        change vecHardyFinEquiv k ((vecHardyFinEquiv k).symm _) a =
          vecHardyFinEquiv k (c • (vecHardyFinEquiv k).symm _) a
        simp only [vecHardyFinEquiv_symm_mk_apply, map_smul, lp_eval_smul])
  left_inv f := by
    apply (vecHardyFinEquiv (k + k)).injective; apply lp.ext; funext i; dsimp only
    rw [vecHardyFinEquiv_symm_mk_apply]
    split_ifs with hi
    · rw [vecHardyFinEquiv_symm_mk_apply]; rfl
    · rw [vecHardyFinEquiv_symm_mk_apply]
      exact congrArg (fun j ↦ vecHardyFinEquiv (k + k) f j)
        (Fin.ext (by simpa [Fin.natAdd] using Nat.add_sub_of_le (not_lt.mp hi)))
  right_inv p := Prod.ext
    (by apply (vecHardyFinEquiv k).injective; apply lp.ext; funext a; simp)
    (by apply (vecHardyFinEquiv k).injective; apply lp.ext; funext a; simp)

private lemma vecHardyFinEquiv_splitVecHardy_fst {k : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin (k + k)))) (a : Fin k) :
    vecHardyFinEquiv k (splitVecHardy k f).1 a = vecHardyFinEquiv (k + k) f (Fin.castAdd k a) :=
  vecHardyFinEquiv_symm_mk_apply _ a

private lemma vecHardyFinEquiv_splitVecHardy_snd {k : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin (k + k)))) (a : Fin k) :
    vecHardyFinEquiv k (splitVecHardy k f).2 a = vecHardyFinEquiv (k + k) f (Fin.natAdd k a) :=
  vecHardyFinEquiv_symm_mk_apply _ a

private lemma splitVecHardy_continuousBlockToeplitz {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (f : VecHardySpace (EuclideanSpace ℂ (Fin (k + k)))) :
    splitVecHardy k (continuousBlockToeplitz (sublatticeOffDiagSymbol B C) f) =
      (continuousBlockToeplitz B (splitVecHardy k f).2,
       continuousBlockToeplitz C (splitVecHardy k f).1) := by
  ext1 <;> apply (vecHardyFinEquiv k).injective <;> apply lp.ext <;> funext a
  · rw [vecHardyFinEquiv_splitVecHardy_fst, vecHardyFinEquiv_continuousBlockToeplitz_apply,
      vecHardyFinEquiv_continuousBlockToeplitz_apply, Fin.sum_univ_add (a := k) (b := k)]
    have h1 : ∑ b : Fin k, continuousToeplitz (continuousMatrixEntry
        (sublatticeOffDiagSymbol B C) (Fin.castAdd k a) (Fin.castAdd k b))
        (vecHardyFinEquiv (k + k) f (Fin.castAdd k b)) = 0 := Finset.sum_eq_zero fun b _ ↦ by
      rw [continuousMatrixEntry_offDiag_castAdd_castAdd, map_zero, zero_apply]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [continuousMatrixEntry_offDiag_castAdd_natAdd, vecHardyFinEquiv_splitVecHardy_snd]
  · rw [vecHardyFinEquiv_splitVecHardy_snd, vecHardyFinEquiv_continuousBlockToeplitz_apply,
      vecHardyFinEquiv_continuousBlockToeplitz_apply, Fin.sum_univ_add (a := k) (b := k)]
    have h2 : ∑ b : Fin k, continuousToeplitz (continuousMatrixEntry
        (sublatticeOffDiagSymbol B C) (Fin.natAdd k a) (Fin.natAdd k b))
        (vecHardyFinEquiv (k + k) f (Fin.natAdd k b)) = 0 := Finset.sum_eq_zero fun b _ ↦ by
      rw [continuousMatrixEntry_offDiag_natAdd_natAdd, map_zero, zero_apply]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [continuousMatrixEntry_offDiag_natAdd_castAdd, vecHardyFinEquiv_splitVecHardy_fst]

/-- Linear isomorphism `ker T_{[[0, B], [C, 0]]} ≃ ker T_C × ker T_B`. -/
def kerSublatticeOffDiagEquiv {k : ℕ}
    (B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    LinearMap.ker (continuousBlockToeplitz (sublatticeOffDiagSymbol B C) :
      VecHardySpace (EuclideanSpace ℂ (Fin (k + k))) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin (k + k)))) ≃ₗ[ℂ]
      LinearMap.ker (continuousBlockToeplitz C :
        VecHardySpace (EuclideanSpace ℂ (Fin k)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin k))) ×
      LinearMap.ker (continuousBlockToeplitz B :
        VecHardySpace (EuclideanSpace ℂ (Fin k)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin k))) where
  toFun f :=
    (⟨(splitVecHardy k f.1).1, by
      have hf := congrArg Prod.snd (splitVecHardy_continuousBlockToeplitz B C f.1)
      have hf0 : continuousBlockToeplitz (sublatticeOffDiagSymbol B C) f.1 = 0 := f.2
      rw [hf0, map_zero] at hf; exact hf.symm⟩,
     ⟨(splitVecHardy k f.1).2, by
      have hf := congrArg Prod.fst (splitVecHardy_continuousBlockToeplitz B C f.1)
      have hf0 : continuousBlockToeplitz (sublatticeOffDiagSymbol B C) f.1 = 0 := f.2
      rw [hf0, map_zero] at hf; exact hf.symm⟩)
  invFun p :=
    ⟨(splitVecHardy k).symm (p.1.1, p.2.1), by
      change continuousBlockToeplitz (sublatticeOffDiagSymbol B C)
        ((splitVecHardy k).symm (p.1.1, p.2.1)) = 0
      apply (splitVecHardy k).injective
      rw [map_zero, splitVecHardy_continuousBlockToeplitz, (splitVecHardy k).apply_symm_apply]
      exact Prod.ext p.2.2 p.1.2⟩
  map_add' _ _ := Prod.ext (Subtype.ext (congrArg Prod.fst (map_add _ _ _)))
    (Subtype.ext (congrArg Prod.snd (map_add _ _ _)))
  map_smul' _ _ := Prod.ext (Subtype.ext (congrArg Prod.fst (map_smul _ _ _)))
    (Subtype.ext (congrArg Prod.snd (map_smul _ _ _)))
  left_inv f := Subtype.ext ((splitVecHardy k).left_inv f.1)
  right_inv p := Prod.ext
    (Subtype.ext (congrArg Prod.fst ((splitVecHardy k).right_inv (p.1.1, p.2.1))))
    (Subtype.ext (congrArg Prod.snd ((splitVecHardy k).right_inv (p.1.1, p.2.1))))

theorem splittingNullity_sublatticeOffDiagSymbol {k : ℕ}
    {B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)}
    (hB : ∀ t : UnitAddCircle, (B t).det ≠ 0)
    (hC : ∀ t : UnitAddCircle, (C t).det ≠ 0) :
    splittingNullity (sublatticeOffDiagSymbol B C) = splittingNullity B + splittingNullity C := by
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz B :
      VecHardySpace (EuclideanSpace ℂ (Fin k)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin k)))) :=
    (isFredholm_continuousBlockToeplitz_iff.mpr hB).finite_ker
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz C :
      VecHardySpace (EuclideanSpace ℂ (Fin k)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin k)))) :=
    (isFredholm_continuousBlockToeplitz_iff.mpr hC).finite_ker
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol B) :
      VecHardySpace (EuclideanSpace ℂ (Fin k)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin k)))) :=
    (isFredholm_continuousBlockToeplitz_iff.mpr fun t ↦ hB (-t)).finite_ker
  have : FiniteDimensional ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol C) :
      VecHardySpace (EuclideanSpace ℂ (Fin k)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin k)))) :=
    (isFredholm_continuousBlockToeplitz_iff.mpr fun t ↦ hC (-t)).finite_ker
  have h1 := (kerSublatticeOffDiagEquiv B C).finrank_eq
  have h2 := (kerSublatticeOffDiagEquiv (reflectedSymbol B) (reflectedSymbol C)).finrank_eq
  rw [Module.finrank_prod] at h1 h2
  rw [splittingNullity_def, splittingNullity_def, splittingNullity_def,
    reflectedSymbol_sublatticeOffDiagSymbol, h1, h2]
  omega

theorem natAbs_winding_le_splittingNullity_sublatticeOffDiag {k : ℕ}
    {B C : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)}
    (hB : ∀ t : UnitAddCircle, (B t).det ≠ 0)
    (hC : ∀ t : UnitAddCircle, (C t).det ≠ 0) :
    (circleWindingNumber (detContinuousMap B)).natAbs +
      (circleWindingNumber (detContinuousMap C)).natAbs ≤
        splittingNullity (sublatticeOffDiagSymbol B C) := by
  have h1 := natAbs_winding_le_finrank_ker_add_reflected hB
  have h2 := natAbs_winding_le_finrank_ker_add_reflected hC
  rw [← splittingNullity_def] at h1 h2
  rw [splittingNullity_sublatticeOffDiagSymbol hB hC]
  exact Nat.add_le_add h1 h2

theorem two_le_splittingNullity_sublatticeModelSymbol {α : ℤ} (hα : α = 1 ∨ α = -1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : (9 / 10 : ℝ) * y < x) :
    2 ≤ splittingNullity (sublatticeModelSymbol α x y) := by
  have hbd := natAbs_winding_le_splittingNullity_sublatticeOffDiag
    sublatticeUpperBlock_det_ne_zero ((sublatticeLowerBlock_det_ne_zero_iff hα hx hy).mpr hxy.ne')
  rw [← sublatticeModelSymbol_eq_offDiag, winding_sublatticeUpperBlock,
    winding_sublatticeLowerBlock_gt α hy.le hxy] at hbd
  rcases hα with rfl | rfl <;> omega

theorem one_le_splittingNullity_sublatticeModelSymbol {α : ℤ} (hα : α = 1 ∨ α = -1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x < (9 / 10 : ℝ) * y) :
    1 ≤ splittingNullity (sublatticeModelSymbol α x y) := by
  have hbd := natAbs_winding_le_splittingNullity_sublatticeOffDiag
    sublatticeUpperBlock_det_ne_zero ((sublatticeLowerBlock_det_ne_zero_iff hα hx hy).mpr hxy.ne)
  rw [← sublatticeModelSymbol_eq_offDiag, winding_sublatticeUpperBlock] at hbd
  omega

end SublatticeNullity

section AlphaOneSpectrum

/-- On-site hopping matrix `h₀(x, y)` of the `α = 1` sublattice model. -/
def sublatticeH0 (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 2 then (9 / 10 : ℂ) else 0
    else if (i : ℕ) = 1 then if (j : ℕ) = 2 then 1 else if (j : ℕ) = 3 then 1 else 0
    else if (i : ℕ) = 2 then if (j : ℕ) = 0 then -(9 / 10 : ℂ) else 0
    else if (j : ℕ) = 0 then (x : ℂ) else if (j : ℕ) = 1 then (y : ℂ) else 0

theorem sublatticeH0_def (x y : ℝ) :
    sublatticeH0 x y = Matrix.of fun i j : Fin 4 ↦
      if (i : ℕ) = 0 then if (j : ℕ) = 2 then (9 / 10 : ℂ) else 0
      else if (i : ℕ) = 1 then if (j : ℕ) = 2 then 1 else if (j : ℕ) = 3 then 1 else 0
      else if (i : ℕ) = 2 then if (j : ℕ) = 0 then -(9 / 10 : ℂ) else 0
      else if (j : ℕ) = 0 then (x : ℂ) else if (j : ℕ) = 1 then (y : ℂ) else 0 := by
  simp only [sublatticeH0]

@[simp]
theorem sublatticeH0_apply (x y : ℝ) (i j : Fin 4) :
    sublatticeH0 x y i j =
      if (i : ℕ) = 0 then if (j : ℕ) = 2 then (9 / 10 : ℂ) else 0
      else if (i : ℕ) = 1 then if (j : ℕ) = 2 then 1 else if (j : ℕ) = 3 then 1 else 0
      else if (i : ℕ) = 2 then if (j : ℕ) = 0 then -(9 / 10 : ℂ) else 0
      else if (j : ℕ) = 0 then (x : ℂ) else if (j : ℕ) = 1 then (y : ℂ) else 0 := by
  simp only [sublatticeH0, Matrix.of_apply]

/-- Nearest-neighbor hopping matrix `h_{-1}` of the `α = 1` sublattice model. -/
def sublatticeHNeg1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 3 then 1 else 0
    else if (i : ℕ) = 2 then if (j : ℕ) = 1 then 1 else 0
    else 0

theorem sublatticeHNeg1_def :
    sublatticeHNeg1 = Matrix.of fun i j : Fin 4 ↦
      if (i : ℕ) = 0 then if (j : ℕ) = 3 then 1 else 0
      else if (i : ℕ) = 2 then if (j : ℕ) = 1 then 1 else 0
      else 0 := by simp only [sublatticeHNeg1]

@[simp]
theorem sublatticeHNeg1_apply (i j : Fin 4) :
    sublatticeHNeg1 i j =
      if (i : ℕ) = 0 then if (j : ℕ) = 3 then 1 else 0
      else if (i : ℕ) = 2 then if (j : ℕ) = 1 then 1 else 0
      else 0 := by simp only [sublatticeHNeg1, Matrix.of_apply]

private lemma fourierCoeff_const_fn (c : ℂ) (m : ℤ) :
    fourierCoeff (fun _ : UnitAddCircle ↦ c) m = if m = 0 then c else 0 := by
  rw [show (fun _ : UnitAddCircle ↦ c) = c • (fourier (T := 1) 0 : UnitAddCircle → ℂ) from
    funext fun _ ↦ by simp, fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite]
  split_ifs <;> simp

theorem blochFourierCoeff_sublatticeModelSymbol_one (x y : ℝ) (j : ℤ) :
    blochFourierCoeff (sublatticeModelSymbol 1 x y) j =
      if j = 0 then sublatticeH0 x y else if j = -1 then sublatticeHNeg1 else 0 := by
  ext a b; rw [blochFourierCoeff_entry]
  have hf1 : fourierCoeff (fourier (T := 1) 1 : UnitAddCircle → ℂ) (-j) =
      if j = -1 then 1 else 0 := by
    rw [fourierCoeff_fourier_eq_ite]; split_ifs with h1 h2 <;> first | rfl | omega
  have h0 : ∀ c : ℂ, fourierCoeff (fun _ : UnitAddCircle ↦ c) (-j) =
      if j = 0 then c else 0 := fun c ↦ by
    rw [fourierCoeff_const_fn]; split_ifs <;> simp_all
  by_cases h : (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 1)
  · have hfn : (continuousMatrixEntry (sublatticeModelSymbol 1 x y) a b : UnitAddCircle → ℂ) =
        (fourier (T := 1) 1 : UnitAddCircle → ℂ) := funext fun t ↦ by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rw [hfn, hf1]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      by_cases hj0 : j = 0 <;> by_cases hj1 : j = -1 <;> simp [hj0, hj1]
  · have hfn : (continuousMatrixEntry (sublatticeModelSymbol 1 x y) a b : UnitAddCircle → ℂ) =
        fun _ ↦ sublatticeH0 x y a b := funext fun t ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    rw [hfn, h0]
    fin_cases a <;> fin_cases b <;>
      by_cases hj0 : j = 0 <;> by_cases hj1 : j = -1 <;> simp_all

/-- Finite open-boundary matrix `H_m` of `blockFiniteSection (sublatticeModelSymbol 1 x y) m`. -/
def sublatticeFiniteMatrix (x y : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1) × Fin 4) (Fin (m + 1) × Fin 4) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then sublatticeH0 x y p.2 q.2
    else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then sublatticeHNeg1 p.2 q.2
    else 0

theorem sublatticeFiniteMatrix_def (x y : ℝ) (m : ℕ) :
    sublatticeFiniteMatrix x y m = Matrix.of fun p q : Fin (m + 1) × Fin 4 ↦
      if p.1 = q.1 then sublatticeH0 x y p.2 q.2
      else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then sublatticeHNeg1 p.2 q.2
      else 0 := by simp only [sublatticeFiniteMatrix]

@[simp]
theorem sublatticeFiniteMatrix_apply (x y : ℝ) (m : ℕ) (p q : Fin (m + 1) × Fin 4) :
    sublatticeFiniteMatrix x y m p q =
      if p.1 = q.1 then sublatticeH0 x y p.2 q.2
      else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then sublatticeHNeg1 p.2 q.2
      else 0 := by
  simp only [sublatticeFiniteMatrix, Matrix.of_apply]

theorem toEuclideanLin_sublatticeFiniteMatrix (x y : ℝ) (m : ℕ) :
    Matrix.toEuclideanLin (sublatticeFiniteMatrix x y m) =
      (blockFiniteSection (sublatticeModelSymbol 1 x y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) := by
  ext v p
  rcases p with ⟨r, a⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ContinuousLinearMap.coe_coe, blockFiniteSection_apply_coord,
    blochFourierCoeff_sublatticeModelSymbol_one]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (c : ℤ) - r = 0 ↔ r = c := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
  have h2 : (c : ℤ) - r = -1 ↔ (r : ℕ) = (c : ℕ) + 1 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  simp only [sublatticeFiniteMatrix_apply, h1, h2]
  split_ifs <;> simp

theorem blockTriangular_sublatticeFiniteMatrix (x y : ℝ) (m : ℕ) :
    (sublatticeFiniteMatrix x y m).BlockTriangular (OrderDual.toDual ∘ Prod.fst) := fun p q hpq ↦ by
  have hlt : p.1 < q.1 := OrderDual.toDual_lt_toDual.mp hpq
  simp [hlt.ne, show (p.1 : ℕ) ≠ (q.1 : ℕ) + 1 by omega]

theorem charpoly_sublatticeH0 (x y : ℝ) :
    (sublatticeH0 x y).charpoly =
      (X ^ 2 - C (y : ℂ)) * (X ^ 2 + C ((9 / 10 : ℂ) ^ 2)) := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun i ↦
        if i = 0 then Sum.inl 0 else if i = 2 then Sum.inl 1
        else if i = 1 then Sum.inr 0 else Sum.inr 1
      invFun := fun s ↦ match s with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 2
        | Sum.inr 0 => 1
        | Sum.inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by rcases s with (a | a) <;> fin_cases a <;> rfl }
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, (9 / 10 : ℂ); -(9 / 10 : ℂ), 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (1 : ℂ); (y : ℂ), 0]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![0, (1 : ℂ); (x : ℂ), 0]
  have hre : (sublatticeH0 x y).reindex e e = Matrix.fromBlocks A 0 D B := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [e, A, B, D]
  have hch : (Matrix.fromBlocks A 0 D B).charmatrix =
      Matrix.fromBlocks A.charmatrix 0 (-D.map C) B.charmatrix := by
    ext (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [← Matrix.charpoly_reindex e (sublatticeH0 x y), hre, Matrix.charpoly, hch,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, A, B, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  rw [← map_mul, show (9 / 10 : ℂ) * (9 / 10) = 81 / 100 by norm_num]; ring

theorem charpoly_sublatticeH0_of_nonneg (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (sublatticeH0 x y).charpoly =
      (X - C (Real.sqrt y : ℂ)) * (X + C (Real.sqrt y : ℂ)) *
        (X - C ((9 / 10 : ℂ) * Complex.I)) * (X + C ((9 / 10 : ℂ) * Complex.I)) := by
  have hsq : (Real.sqrt y : ℂ) ^ 2 = (y : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hy]
  have hi : ((9 / 10 : ℂ) * Complex.I) ^ 2 = -((9 / 10 : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [charpoly_sublatticeH0, ← hsq, ← neg_neg ((9 / 10 : ℂ) ^ 2), ← hi, map_pow, map_neg, map_pow]
  ring

theorem charpoly_sublatticeFinite (x : ℝ) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    (sublatticeFiniteMatrix x y m).charpoly =
      ((X - C (Real.sqrt y : ℂ)) * (X + C (Real.sqrt y : ℂ)) *
        (X - C ((9 / 10 : ℂ) * Complex.I)) * (X + C ((9 / 10 : ℂ) * Complex.I))) ^ (m + 1) := by
  let b : Fin (m + 1) × Fin 4 → (Fin (m + 1))ᵒᵈ := OrderDual.toDual ∘ Prod.fst
  rw [(blockTriangular_sublatticeFiniteMatrix x y m).charpoly]
  have himg : Finset.image b Finset.univ = Finset.univ := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(OrderDual.ofDual r, 0), rfl⟩
  have hblock (r : (Fin (m + 1))ᵒᵈ) :
      ((sublatticeFiniteMatrix x y m).toSquareBlock b r).charpoly =
        (sublatticeH0 x y).charpoly := by
    let e : Fin 4 ≃ { p : Fin (m + 1) × Fin 4 // b p = r } :=
      { toFun := fun a ↦ ⟨(OrderDual.ofDual r, a), rfl⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨q1, q2⟩, hq⟩ ↦ Subtype.ext (Prod.ext (by
          simpa [b] using congrArg OrderDual.ofDual hq.symm) rfl) }
    rw [← Matrix.charpoly_reindex e.symm]
    congr 1; ext a c; simp [e, Matrix.reindex_apply, Matrix.toSquareBlock_def]
  rw [himg, Finset.prod_congr rfl fun r _ ↦ hblock r, Finset.prod_const, Finset.card_univ,
    Fintype.card_congr OrderDual.ofDual, Fintype.card_fin, charpoly_sublatticeH0_of_nonneg x hy]

theorem sublatticeFinite_eigenvalue_iff (x : ℝ) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) (lam : ℂ) :
    Module.End.HasEigenvalue (blockFiniteSection (sublatticeModelSymbol 1 x y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) lam ↔
      lam = (Real.sqrt y : ℂ) ∨ lam = -(Real.sqrt y : ℂ) ∨
        lam = (9 / 10 : ℂ) * Complex.I ∨ lam = -((9 / 10 : ℂ) * Complex.I) := by
  rw [← toEuclideanLin_sublatticeFiniteMatrix, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    show (Matrix.toEuclideanLin (sublatticeFiniteMatrix x y m)) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (m + 1) × Fin 4) ℂ).toBasis
        (sublatticeFiniteMatrix x y m) from rfl,
    Matrix.charpoly_toLin, charpoly_sublatticeFinite x hy m, Polynomial.IsRoot.def,
    Polynomial.eval_pow, pow_eq_zero_iff (Nat.succ_ne_zero m), Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_mul]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

theorem det_sublatticeFiniteMatrix_ne_zero (x : ℝ) {y : ℝ} (hy : 0 < y) (m : ℕ) :
    (sublatticeFiniteMatrix x y m).det ≠ 0 := by
  intro hd
  have hev : (sublatticeFiniteMatrix x y m).charpoly.eval 0 = 0 := by
    rw [Matrix.eval_charpoly]; simp [Matrix.det_neg, hd]
  rw [charpoly_sublatticeFinite x hy.le m, Polynomial.eval_pow,
    pow_eq_zero_iff (Nat.succ_ne_zero m), Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul] at hev
  have h1 : (Real.sqrt y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  have h2 : (9 / 10 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  simp [h1, h2] at hev

theorem sublatticeFinite_exists_real_and_imag_eigenvalues (x : ℝ) {y : ℝ} (hy : 0 < y) (m : ℕ) :
    ∃ lam1 lam2 : ℂ,
      Module.End.HasEigenvalue (blockFiniteSection (sublatticeModelSymbol 1 x y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) lam1 ∧ lam1.im = 0 ∧ lam1 ≠ 0 ∧
      Module.End.HasEigenvalue (blockFiniteSection (sublatticeModelSymbol 1 x y) m :
        EuclideanSpace ℂ (Fin (m + 1) × Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) lam2 ∧ lam2.re = 0 ∧ lam2 ≠ 0 := by
  refine ⟨(Real.sqrt y : ℂ), (9 / 10 : ℂ) * Complex.I,
    (sublatticeFinite_eigenvalue_iff x hy.le m _).mpr (Or.inl rfl), by simp,
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne',
    (sublatticeFinite_eigenvalue_iff x hy.le m _).mpr (Or.inr (Or.inr (Or.inl rfl))),
    by simp, mul_ne_zero (by norm_num) Complex.I_ne_zero⟩

private lemma h0_eig {x y : ℝ} {u : Fin 4 → ℂ} {lam : ℂ} (h : sublatticeH0 x y *ᵥ u = lam • u) :
    (9 / 10 : ℂ) * u 2 = lam * u 0 ∧ u 2 + u 3 = lam * u 1 ∧
    -(9 / 10 : ℂ) * u 0 = lam * u 2 ∧ (x : ℂ) * u 0 + (y : ℂ) * u 1 = lam * u 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [have hc := congrFun h 0; have hc := congrFun h 1;
    have hc := congrFun h 2; have hc := congrFun h 3] <;>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hc

private lemma h0_step {x y : ℝ} {w u : Fin 4 → ℂ} {lam : ℂ}
    (h : sublatticeH0 x y *ᵥ w - lam • w = -(sublatticeHNeg1 *ᵥ u)) :
    (9 / 10 : ℂ) * w 2 - lam * w 0 = -u 3 ∧ w 2 + w 3 - lam * w 1 = 0 ∧
    -(9 / 10 : ℂ) * w 0 - lam * w 2 = -u 1 ∧ (x : ℂ) * w 0 + (y : ℂ) * w 1 - lam * w 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [have hc := congrFun h 0; have hc := congrFun h 1;
    have hc := congrFun h 2; have hc := congrFun h 3] <;>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hc

private lemma h0t_eig {x y : ℝ} {u : Fin 4 → ℂ} {lam : ℂ}
    (h : (sublatticeH0 x y)ᵀ *ᵥ u = lam • u) :
    -(9 / 10 : ℂ) * u 2 + (x : ℂ) * u 3 = lam * u 0 ∧ (y : ℂ) * u 3 = lam * u 1 ∧
    (9 / 10 : ℂ) * u 0 + u 1 = lam * u 2 ∧ u 1 = lam * u 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [have hc := congrFun h 0; have hc := congrFun h 1;
    have hc := congrFun h 2; have hc := congrFun h 3] <;>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hc

private lemma h0t_step {x y : ℝ} {w u : Fin 4 → ℂ} {lam : ℂ}
    (h : (sublatticeH0 x y)ᵀ *ᵥ w - lam • w = -(sublatticeHNeg1ᵀ *ᵥ u)) :
    -(9 / 10 : ℂ) * w 2 + (x : ℂ) * w 3 - lam * w 0 = 0 ∧ (y : ℂ) * w 3 - lam * w 1 = -u 2 ∧
    (9 / 10 : ℂ) * w 0 + w 1 - lam * w 2 = 0 ∧ w 1 - lam * w 3 = -u 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [have hc := congrFun h 0; have hc := congrFun h 1;
    have hc := congrFun h 2; have hc := congrFun h 3] <;>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hc

private lemma sublatticeH0_step_absurd {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {lam : ℂ}
    {u w : Fin 4 → ℂ} (hu_ne : u ≠ 0) (hu : sublatticeH0 x y *ᵥ u = lam • u)
    (hw : sublatticeH0 x y *ᵥ w - lam • w = -(sublatticeHNeg1 *ᵥ u)) :
    lam ^ 2 = -((9 / 10 : ℂ) ^ 2) ∧ x = 9 + 10 * y ∧
      (∀ z : Fin 4 → ℂ, sublatticeH0 x y *ᵥ z - lam • z ≠ -(sublatticeHNeg1 *ᵥ w)) := by
  rcases h0_eig hu with ⟨hlu0, hlu1, hlu2, hlu3⟩
  rcases h0_step hw with ⟨hw0, hw1, hw2, hw3⟩
  have hquad0 : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * u 0 = 0 := by
    linear_combination -lam * hlu0 - (9 / 10 : ℂ) * hlu2
  have hquad_y : ((y : ℂ) - lam ^ 2) * u 1 = -(x : ℂ) * u 0 - lam * u 2 := by
    linear_combination hlu3 + lam * hlu1
  by_cases h0 : lam ^ 2 + (9 / 10 : ℂ) ^ 2 = 0
  · have hlam_sq : lam ^ 2 = -((9 / 10 : ℂ) ^ 2) := eq_neg_of_add_eq_zero_left h0
    have hw_comb : 0 = lam * u 3 + (9 / 10 : ℂ) * u 1 := by
      have hc : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * w 0 = lam * u 3 + (9 / 10 : ℂ) * u 1 := by
        linear_combination -lam * hw0 - (9 / 10 : ℂ) * hw2
      rwa [h0, zero_mul] at hc
    have hEqA : ((x : ℂ) - 9 / 10) * u 0 + ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * u 1 = 0 := by
      linear_combination hlu3 + hlu2 + lam * hlu1 + u 1 * h0
    have hEqB : (x : ℂ) * u 0 + ((y : ℂ) + 9 / 10) * u 1 = 0 := by
      linear_combination hlu3 - hw_comb
    have hdetu : (9 / 100 : ℂ) * ((x : ℂ) - 9 - 10 * (y : ℂ)) * u 0 = 0 := by
      linear_combination ((y : ℂ) + 9 / 10) * hEqA - ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * hEqB
    have hy9_c : ((y : ℂ) + 9 / 10) ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr; linarith
    have hx_eq : x = 9 + 10 * y := by
      by_contra hne
      have hne_c : (9 / 100 : ℂ) * ((x : ℂ) - 9 - 10 * (y : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
        fun h ↦ hne <| Complex.ofReal_injective <| by push_cast; linear_combination h
      have hu0 : u 0 = 0 := (mul_eq_zero.mp hdetu).resolve_left hne_c
      have hu1 : u 1 = 0 := (mul_eq_zero.mp (by simpa [hu0] using hEqB)).resolve_left hy9_c
      have hu2 : u 2 = 0 := by simpa [hu0] using hlu0
      have hu3 : u 3 = 0 := by simpa [hu1, hu2] using hlu1
      exact absurd (by ext a; fin_cases a <;> simp [hu0, hu1, hu2, hu3]) hu_ne
    refine ⟨hlam_sq, hx_eq, fun z hz ↦ ?_⟩
    rcases h0_step hz with ⟨hz0, -, hz2, -⟩
    have hz_comb : 0 = lam * w 3 + (9 / 10 : ℂ) * w 1 := by
      have hc : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * z 0 = lam * w 3 + (9 / 10 : ℂ) * w 1 := by
        linear_combination -lam * hz0 - (9 / 10 : ℂ) * hz2
      rwa [h0, zero_mul] at hc
    have hwEqA : ((x : ℂ) - 9 / 10) * w 0 + ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * w 1 = -u 1 := by
      linear_combination hw3 + hw2 + lam * hw1 + w 1 * h0
    have hwEqB : (x : ℂ) * w 0 + ((y : ℂ) + 9 / 10) * w 1 = 0 := by
      linear_combination hw3 - hz_comb
    have hc_u1 : ((y : ℂ) + 9 / 10) * u 1 = 0 := by
      have hsub : ((y : ℂ) + 9 / 10) * (((x : ℂ) - 9 / 10) * w 0 +
          ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * w 1) -
          ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * ((x : ℂ) * w 0 + ((y : ℂ) + 9 / 10) * w 1) =
          (9 / 100 : ℂ) * ((x : ℂ) - 9 - 10 * (y : ℂ)) * w 0 := by ring
      rw [hwEqA, hwEqB, hx_eq] at hsub; push_cast at hsub; linear_combination -hsub
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hc_u1).resolve_left hy9_c
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by simpa [hu1] using hEqB)).resolve_left
      (Complex.ofReal_ne_zero.mpr hx.ne')
    have hu2 : u 2 = 0 := by simpa [hu0] using hlu0
    have hu3 : u 3 = 0 := by simpa [hu1, hu2] using hlu1
    exact absurd (by ext a; fin_cases a <;> simp [hu0, hu1, hu2, hu3]) hu_ne
  · exfalso
    have hu0 : u 0 = 0 := (mul_eq_zero.mp hquad0).resolve_left h0
    have hu2 : u 2 = 0 := by simpa [hu0] using hlu0
    have hlam_sq : lam ^ 2 = (y : ℂ) := by
      by_contra hne
      have hu1 : u 1 = 0 := (mul_eq_zero.mp (by simpa [hu0, hu2] using hquad_y)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hne))
      have hu3 : u 3 = 0 := by simpa [hu1, hu2] using hlu1
      exact absurd (by ext a; fin_cases a <;> simp [hu0, hu1, hu2, hu3]) hu_ne
    have hw02 : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * w 0 = lam * u 3 + (9 / 10 : ℂ) * u 1 := by
      linear_combination -lam * hw0 - (9 / 10 : ℂ) * hw2
    have hw22 : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * w 2 = -(9 / 10 : ℂ) * u 3 + lam * u 1 := by
      linear_combination (9 / 10 : ℂ) * hw0 - lam * hw2
    have hu3 : u 3 = lam * u 1 := by simpa [hu2] using hlu1
    have hcompat : (x : ℂ) * w 0 + lam * w 2 = 0 := by
      linear_combination hw3 + lam * hw1 + w 1 * hlam_sq
    have hval : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * ((x : ℂ) * w 0 + lam * w 2) =
        ((x : ℂ) * ((y : ℂ) + 9 / 10) + (y : ℂ) / 10) * u 1 := by
      linear_combination (x : ℂ) * hw02 + lam * hw22 +
        ((x : ℂ) * lam - (9 / 10 : ℂ) * lam) * hu3 +
        ((x : ℂ) * u 1 + (1 / 10 : ℂ) * u 1) * hlam_sq
    rw [hcompat, mul_zero] at hval
    have hne_c : ((x : ℂ) * ((y : ℂ) + 9 / 10) + (y : ℂ) / 10) ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr; nlinarith
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hval.symm).resolve_left hne_c
    have hu3' : u 3 = 0 := by simp [hu3, hu1]
    exact absurd (by ext a; fin_cases a <;> simp [hu0, hu1, hu2, hu3']) hu_ne

private lemma sublatticeH0_transpose_step_absurd {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {lam : ℂ}
    {u w : Fin 4 → ℂ} (hu_ne : u ≠ 0) (hu : (sublatticeH0 x y)ᵀ *ᵥ u = lam • u)
    (hw : (sublatticeH0 x y)ᵀ *ᵥ w - lam • w = -(sublatticeHNeg1ᵀ *ᵥ u)) :
    lam ^ 2 = -((9 / 10 : ℂ) ^ 2) ∧ x = 9 + 10 * y ∧
      (∀ z : Fin 4 → ℂ, (sublatticeH0 x y)ᵀ *ᵥ z - lam • z ≠ -(sublatticeHNeg1ᵀ *ᵥ w)) := by
  rcases h0t_eig hu with ⟨hlu0, hlu1, hlu2, hlu3⟩
  rcases h0t_step hw with ⟨hw0, hw1, hw2, hw3⟩
  have hquad3 : (lam ^ 2 - (y : ℂ)) * u 3 = 0 := by linear_combination -hlu1 - lam * hlu3
  by_cases hy_eq : lam ^ 2 - (y : ℂ) = 0
  · exfalso
    have hlam_sq : lam ^ 2 = (y : ℂ) := sub_eq_zero.mp hy_eq
    have hu0 : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * u 0 = lam * ((x : ℂ) - 9 / 10) * u 3 := by
      linear_combination -lam * hlu0 + (9 / 10 : ℂ) * hlu2 - (9 / 10 : ℂ) * hlu3
    have hu2 : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * u 2 = ((y : ℂ) + 9 / 10 * (x : ℂ)) * u 3 := by
      linear_combination -(9 / 10 : ℂ) * hlu0 - lam * hlu2 - hlu1
    have hw13 : -u 2 - lam * u 0 = 0 := by linear_combination -hw1 - lam * hw3 - w 3 * hy_eq
    have hval : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * (-u 2 - lam * u 0) =
        -((x : ℂ) * ((y : ℂ) + 9 / 10) + (y : ℂ) / 10) * u 3 := by
      linear_combination -hu2 - lam * hu0 - ((x : ℂ) - 9 / 10) * u 3 * hlam_sq
    rw [hw13, mul_zero] at hval
    have hne_c : ((x : ℂ) * ((y : ℂ) + 9 / 10) + (y : ℂ) / 10) ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr; nlinarith
    have hval' : ((x : ℂ) * ((y : ℂ) + 9 / 10) + (y : ℂ) / 10) * u 3 = 0 := by
      linear_combination hval
    have hu3 : u 3 = 0 := (mul_eq_zero.mp hval').resolve_left hne_c
    have hu1 : u 1 = 0 := by simpa [hu3] using hlu3
    have hyn : ((y : ℂ) + (9 / 10 : ℂ) ^ 2) ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; norm_num at hr; linarith
    have hu0z : u 0 = 0 := (mul_eq_zero.mp (by simpa [hlam_sq, hu3] using hu0)).resolve_left hyn
    have hu2z : u 2 = 0 := (mul_eq_zero.mp (by simpa [hlam_sq, hu3] using hu2)).resolve_left hyn
    exact absurd (by ext a; fin_cases a <;> simp [hu0z, hu1, hu2z, hu3]) hu_ne
  · have hu3 : u 3 = 0 := (mul_eq_zero.mp hquad3).resolve_left hy_eq
    have hu1 : u 1 = 0 := by simpa [hu3] using hlu3
    have hquad0 : (lam ^ 2 + (9 / 10 : ℂ) ^ 2) * u 0 = 0 := by
      linear_combination -lam * hlu0 + (9 / 10 : ℂ) * hlu2 - (9 / 10 : ℂ) * hu1 +
        lam * (x : ℂ) * hu3
    have h0 : lam ^ 2 + (9 / 10 : ℂ) ^ 2 = 0 := by
      by_contra h0ne
      have hu0z : u 0 = 0 := (mul_eq_zero.mp hquad0).resolve_left h0ne
      have hu2z : u 2 = 0 := by simpa [hu0z, hu3] using hlu0
      exact absurd (by ext a; fin_cases a <;> simp [hu0z, hu1, hu2z, hu3]) hu_ne
    have hlam_sq : lam ^ 2 = -((9 / 10 : ℂ) ^ 2) := eq_neg_of_add_eq_zero_left h0
    have hw_3 : ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * w 3 = -(1 / 10 : ℂ) * u 2 := by
      linear_combination hw1 + lam * hw3 + w 3 * h0 + hlu0 - (x : ℂ) * hu3
    have hw_1 : (9 / 10 : ℂ) * (x : ℂ) * w 3 + lam * w 1 = 0 := by
      linear_combination (9 / 10 : ℂ) * hw0 + lam * hw2 + w 2 * h0
    have hcompat : (9 / 100 : ℂ) * ((x : ℂ) - 9 - 10 * (y : ℂ)) * u 2 = 0 := by
      linear_combination (9 / 10 : ℂ) * ((x : ℂ) - 9 / 10) * hw_3 -
        ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * (hw_1 - lam * hw3 - w 3 * h0 - hlu0 + (x : ℂ) * hu3)
    have hlam0 : lam ≠ 0 := fun hl0 ↦ by rw [hl0] at hlam_sq; norm_num at hlam_sq
    have hx_eq : x = 9 + 10 * y := by
      by_contra hne
      have hne_c : (9 / 100 : ℂ) * ((x : ℂ) - 9 - 10 * (y : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
        fun h ↦ hne <| Complex.ofReal_injective <| by push_cast; linear_combination h
      have hu2z : u 2 = 0 := (mul_eq_zero.mp hcompat).resolve_left hne_c
      have hu0z : u 0 = 0 := (mul_eq_zero.mp
        (by linear_combination -hlu0 - (9 / 10 : ℂ) * hu2z + (x : ℂ) * hu3)).resolve_left hlam0
      exact absurd (by ext a; fin_cases a <;> simp [hu0z, hu1, hu2z, hu3]) hu_ne
    refine ⟨hlam_sq, hx_eq, fun z hz ↦ ?_⟩
    rcases h0t_step hz with ⟨hz0, hz1, hz2, hz3⟩
    have hz_3 : ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * z 3 = -w 2 - lam * w 0 := by
      linear_combination hz1 + lam * hz3 + z 3 * h0
    have hz_1 : (9 / 10 : ℂ) * (x : ℂ) * z 3 + lam * z 1 = 0 := by
      linear_combination (9 / 10 : ℂ) * hz0 + lam * hz2 + z 2 * h0
    have hw_rel : ((x : ℂ) - 9 / 10) * (x : ℂ) * w 3 = 0 := by
      have hcomb : (9 / 10 : ℂ) * ((x : ℂ) - 9 / 10) * (-w 2 - lam * w 0) +
          ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * (-lam * w 0) = -((x : ℂ) - 9 / 10) * (x : ℂ) * w 3 +
            ((1 / 10 : ℂ) * ((x : ℂ) - 9 - 10 * (y : ℂ))) * (lam * w 0) := by
        linear_combination ((x : ℂ) - 9 / 10) * hw0
      have hz_rhs : (9 / 10 : ℂ) * ((x : ℂ) - 9 / 10) * (-w 2 - lam * w 0) +
          ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * (-lam * w 0) = 0 := by
        linear_combination -(9 / 10 : ℂ) * ((x : ℂ) - 9 / 10) * hz_3 +
          ((y : ℂ) + (9 / 10 : ℂ) ^ 2) * (hz_1 - lam * hz3 - z 3 * h0)
      rw [hz_rhs, hx_eq] at hcomb; push_cast at hcomb
      rw [hx_eq]; push_cast; linear_combination hcomb
    have hcoeff_ne : ((x : ℂ) - 9 / 10) * (x : ℂ) ≠ 0 := mul_ne_zero
      (fun h ↦ by have hr := congrArg Complex.re h; simp at hr; linarith)
      (Complex.ofReal_ne_zero.mpr hx.ne')
    have hw3z : w 3 = 0 := (mul_eq_zero.mp hw_rel).resolve_left hcoeff_ne
    have hu2z : u 2 = 0 := by simpa [hw3z] using hw_3.symm
    have hu0z : u 0 = 0 := (mul_eq_zero.mp
      (by linear_combination -hlu0 - (9 / 10 : ℂ) * hu2z + (x : ℂ) * hu3)).resolve_left hlam0
    exact absurd (by ext a; fin_cases a <;> simp [hu0z, hu1, hu2z, hu3]) hu_ne

private lemma sublatticeFinite_right_recurrence (x y : ℝ) (m : ℕ) (lam : ℂ)
    {v : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)}
    (hv : blockFiniteSection (sublatticeModelSymbol 1 x y) m v = lam • v) (r : Fin (m + 1)) :
    sublatticeH0 x y *ᵥ (fun a ↦ v (r, a)) - lam • (fun a ↦ v (r, a)) =
      if hr : (r : ℕ) = 0 then 0
      else -(sublatticeHNeg1 *ᵥ (fun a ↦ v (⟨(r : ℕ) - 1, by omega⟩, a))) := by
  ext a
  have hv' := congrFun (congrArg WithLp.ofLp hv) (r, a)
  rw [← ContinuousLinearMap.coe_coe, ← toEuclideanLin_sublatticeFiniteMatrix] at hv'
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, PiLp.smul_apply, smul_eq_mul, sublatticeFiniteMatrix_apply] at hv'
  have hdec : ∀ c : Fin (m + 1), ∑ b : Fin 4, ((if r = c then sublatticeH0 x y a b else
      if (r : ℕ) = (c : ℕ) + 1 then sublatticeHNeg1 a b else 0) * v (c, b)) =
      (if r = c then ∑ b : Fin 4, sublatticeH0 x y a b * v (c, b) else 0) +
      if (r : ℕ) = (c : ℕ) + 1 then ∑ b : Fin 4, sublatticeHNeg1 a b * v (c, b) else 0 := by
    intro c; by_cases hrc : r = c
    · subst hrc; simp
    · by_cases h1 : (r : ℕ) = (c : ℕ) + 1 <;> simp [hrc, h1]
  simp_rw [hdec, Finset.sum_add_distrib, Finset.sum_ite_eq] at hv'
  simp only [Finset.mem_univ, ↓reduceIte] at hv'
  split_ifs with hr
  · have hsum0 : (∑ c : Fin (m + 1), if (r : ℕ) = (c : ℕ) + 1 then
        ∑ b : Fin 4, sublatticeHNeg1 a b * v (c, b) else 0) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hsum0, add_zero] at hv'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.zero_apply]
    linear_combination hv'
  · let rp : Fin (m + 1) := ⟨(r : ℕ) - 1, by omega⟩
    have hsum1 : (∑ c : Fin (m + 1), if (r : ℕ) = (c : ℕ) + 1 then
        ∑ b : Fin 4, sublatticeHNeg1 a b * v (c, b) else 0) =
        ∑ b : Fin 4, sublatticeHNeg1 a b * v (rp, b) := by
      rw [Finset.sum_eq_single rp]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [rp]; omega) h
      · exact fun c _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [rp]; omega)) hc
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hsum1] at hv'; dsimp only [rp] at hv'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.mulVec, dotProduct]
    linear_combination hv'

private lemma sublatticeFinite_right_induction (m N : ℕ) (lam : ℂ) {x y : ℝ}
    {v : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)}
    (hv : blockFiniteSection (sublatticeModelSymbol 1 x y) m v = lam • v)
    (hstep : ∀ k, k < N → ∀ (hk : k < m + 1) (hk1 : k + 1 < m + 1),
      (fun b ↦ v (⟨k, hk⟩, b)) ≠ 0 →
      sublatticeH0 x y *ᵥ (fun b ↦ v (⟨k, hk⟩, b)) = lam • (fun b ↦ v (⟨k, hk⟩, b)) →
      sublatticeH0 x y *ᵥ (fun b ↦ v (⟨k + 1, hk1⟩, b)) - lam • (fun b ↦ v (⟨k + 1, hk1⟩, b)) =
        -(sublatticeHNeg1 *ᵥ (fun b ↦ v (⟨k, hk⟩, b))) → False)
    (k : ℕ) (hkN : k < N) (hk : k < m + 1) (hN : N ≤ m) :
    (fun b ↦ v (⟨k, hk⟩, b)) = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hne
    have hu : sublatticeH0 x y *ᵥ (fun b ↦ v (⟨k, hk⟩, b)) = lam • (fun b ↦ v (⟨k, hk⟩, b)) := by
      have hrec := sublatticeFinite_right_recurrence x y m lam hv ⟨k, hk⟩
      by_cases hk0 : k = 0
      · rw [dite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)] at hrec; exact sub_eq_zero.mp hrec
      · have hprev := ih (k - 1) (by omega) (by omega) (by omega)
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hk0), hprev, Matrix.mulVec_zero, neg_zero]
          at hrec
        exact sub_eq_zero.mp hrec
    have hw : sublatticeH0 x y *ᵥ (fun b ↦ v (⟨k + 1, by omega⟩, b)) -
        lam • (fun b ↦ v (⟨k + 1, by omega⟩, b)) =
        -(sublatticeHNeg1 *ᵥ (fun b ↦ v (⟨k, hk⟩, b))) := by
      have hrec := sublatticeFinite_right_recurrence x y m lam hv ⟨k + 1, by omega⟩
      rw [dite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)] at hrec; exact hrec
    exact hstep k hkN hk (by omega) hne hu hw

theorem sublatticeFinite_rightEigenvector_eq_zero_of_lt_pred {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (m : ℕ) (lam : ℂ) (v : EuclideanSpace ℂ (Fin (m + 1) × Fin 4))
    (hv : blockFiniteSection (sublatticeModelSymbol 1 x y) m v = lam • v)
    (r : Fin (m + 1)) (hr : (r : ℕ) + 1 < m) (a : Fin 4) : v (r, a) = 0 :=
  congrFun (sublatticeFinite_right_induction m (m - 1) lam hv
    (fun k hk1 hk _ hne hu hw ↦ by
      have hz := sublatticeFinite_right_recurrence x y m lam hv ⟨k + 2, by omega⟩
      rw [dite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)] at hz
      exact (sublatticeH0_step_absurd hx hy hne hu hw).2.2 _ hz)
    r.1 (by omega) r.isLt (by omega)) a

theorem sublatticeFinite_rightEigenvector_eq_zero_of_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ 9 + 10 * y) (m : ℕ) (lam : ℂ) (v : EuclideanSpace ℂ (Fin (m + 1) × Fin 4))
    (hv : blockFiniteSection (sublatticeModelSymbol 1 x y) m v = lam • v)
    (r : Fin (m + 1)) (hr : (r : ℕ) < m) (a : Fin 4) : v (r, a) = 0 :=
  congrFun (sublatticeFinite_right_induction m m lam hv
    (fun _ _ _ _ hne_u hu hw ↦ hne (sublatticeH0_step_absurd hx hy hne_u hu hw).2.1)
    r.1 hr r.isLt le_rfl) a

private lemma euclideanSpace_inner_single_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) (p : ι) : ⟪PiLp.single 2 p (1 : ℂ), x⟫_ℂ = x p := by
  rw [PiLp.inner_apply, Finset.sum_eq_single p] <;> simp +contextual

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) : x = ∑ p : ι, x p • PiLp.single 2 p (1 : ℂ) := by
  ext p; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p] <;>
    simp +contextual [PiLp.smul_apply, eq_comm]

/-- Cell recurrence satisfied by complex-conjugated left eigenvectors of the `α = 1` finite
chain `H_m`. -/
theorem sublatticeFinite_left_recurrence (x y : ℝ) (m : ℕ) (lam : ℂ)
    {w : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)}
    (hw : (blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint w = lam • w)
    (r : Fin (m + 1)) :
    (sublatticeH0 x y)ᵀ *ᵥ (fun a ↦ star (w (r, a))) - star lam • (fun a ↦ star (w (r, a))) =
      if hr : (r : ℕ) = m then 0
      else -(sublatticeHNeg1ᵀ *ᵥ (fun a ↦ star (w (⟨(r : ℕ) + 1, by omega⟩, a)))) := by
  ext a
  have hinner (q : Fin (m + 1) × Fin 4) :
      star (((blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint w) q) =
        ∑ p : Fin (m + 1) × Fin 4, sublatticeFiniteMatrix x y m p q * star (w p) := by
    rw [← euclideanSpace_inner_single_left ((blockFiniteSection _ m).adjoint w) q,
      ContinuousLinearMap.adjoint_inner_right, RCLike.star_def, inner_conj_symm]
    conv_lhs => rw [euclideanSpace_eq_sum_single w]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_smul_left, euclideanSpace_inner_single_left, ← ContinuousLinearMap.coe_coe,
      ← toEuclideanLin_sublatticeFiniteMatrix]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    have hsingle : ∑ k : Fin (m + 1) × Fin 4, sublatticeFiniteMatrix x y m p k *
        (PiLp.single 2 q (1 : ℂ) : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)) k =
        sublatticeFiniteMatrix x y m p q := by rw [Finset.sum_eq_single q] <;> simp +contextual
    rw [hsingle, starRingEnd_apply, mul_comm]
  have hw' := hinner (r, a)
  rw [hw, PiLp.smul_apply, smul_eq_mul, star_mul', Fintype.sum_prod_type] at hw'
  simp only [sublatticeFiniteMatrix_apply] at hw'
  have hdec : ∀ c : Fin (m + 1), ∑ b : Fin 4, ((if c = r then sublatticeH0 x y b a else
      if (c : ℕ) = (r : ℕ) + 1 then sublatticeHNeg1 b a else 0) * star (w (c, b))) =
      (if c = r then ∑ b : Fin 4, sublatticeH0 x y b a * star (w (c, b)) else 0) +
      if (c : ℕ) = (r : ℕ) + 1 then ∑ b : Fin 4, sublatticeHNeg1 b a * star (w (c, b))
      else 0 := by
    intro c; by_cases hcr : c = r
    · subst hcr; simp
    · by_cases h1 : (c : ℕ) = (r : ℕ) + 1 <;> simp [hcr, h1]
  simp_rw [hdec, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hw'
  simp only [Finset.mem_univ, ↓reduceIte] at hw'
  split_ifs with hr
  · have hsum0 : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then
        ∑ b : Fin 4, sublatticeHNeg1 b a * star (w (c, b)) else 0) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by have hc := c.isLt; omega
    rw [hsum0, add_zero] at hw'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply]
    linear_combination -hw'
  · let rs : Fin (m + 1) := ⟨(r : ℕ) + 1, by omega⟩
    have hsum1 : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then
        ∑ b : Fin 4, sublatticeHNeg1 b a * star (w (c, b)) else 0) =
        ∑ b : Fin 4, sublatticeHNeg1 b a * star (w (rs, b)) := by
      rw [Finset.sum_eq_single rs]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · exact fun c _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [rs]; omega)) hc
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hsum1] at hw'; dsimp only [rs] at hw'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    linear_combination -hw'

private lemma sublatticeFinite_left_induction (m N : ℕ) (lam : ℂ) {x y : ℝ}
    {w : EuclideanSpace ℂ (Fin (m + 1) × Fin 4)}
    (hw : (blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint w = lam • w)
    (hstep : ∀ d ≤ m, N < m - d → (fun b ↦ star (w (⟨m - d, by omega⟩, b))) ≠ 0 →
      (sublatticeH0 x y)ᵀ *ᵥ (fun b ↦ star (w (⟨m - d, by omega⟩, b))) =
        star lam • (fun b ↦ star (w (⟨m - d, by omega⟩, b))) →
      (sublatticeH0 x y)ᵀ *ᵥ (fun b ↦ star (w (⟨m - d - 1, by omega⟩, b))) -
        star lam • (fun b ↦ star (w (⟨m - d - 1, by omega⟩, b))) =
        -(sublatticeHNeg1ᵀ *ᵥ (fun b ↦ star (w (⟨m - d, by omega⟩, b)))) → False)
    (d : ℕ) (hdm : d ≤ m) (hgt : N < m - d) : (fun b ↦ star (w (⟨m - d, by omega⟩, b))) = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_contra hne
    have hu : (sublatticeH0 x y)ᵀ *ᵥ (fun b ↦ star (w (⟨m - d, by omega⟩, b))) =
        star lam • (fun b ↦ star (w (⟨m - d, by omega⟩, b))) := by
      have hrec := sublatticeFinite_left_recurrence x y m lam hw ⟨m - d, by omega⟩
      split_ifs at hrec with hrm
      · exact sub_eq_zero.mp hrec
      · dsimp at hrm
        have hprev := ih (d - 1) (by omega) (by omega) (by omega)
        rw [show (⟨m - d + 1, by omega⟩ : Fin (m + 1)) = ⟨m - (d - 1), by omega⟩ from
          Fin.ext (by dsimp; omega), hprev, Matrix.mulVec_zero, neg_zero] at hrec
        exact sub_eq_zero.mp hrec
    have hw1 : (sublatticeH0 x y)ᵀ *ᵥ (fun b ↦ star (w (⟨m - d - 1, by omega⟩, b))) -
        star lam • (fun b ↦ star (w (⟨m - d - 1, by omega⟩, b))) =
        -(sublatticeHNeg1ᵀ *ᵥ (fun b ↦ star (w (⟨m - d, by omega⟩, b)))) := by
      have hrec := sublatticeFinite_left_recurrence x y m lam hw ⟨m - d - 1, by omega⟩
      split_ifs at hrec with hrm
      · exfalso; dsimp at hrm; omega
      · rw [show (⟨m - d - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m - d, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hrec
        exact hrec
    exact hstep d hdm hgt hne hu hw1

/-- Every left eigenvector of `H_m` (`α = 1`) vanishes unconditionally on all unit cells
`r > 1`. -/
theorem sublatticeFinite_leftEigenvector_eq_zero_of_gt_succ {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (m : ℕ) (lam : ℂ) (w : EuclideanSpace ℂ (Fin (m + 1) × Fin 4))
    (hw : (blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint w = lam • w)
    (r : Fin (m + 1)) (hr : 1 < (r : ℕ)) (a : Fin 4) : w (r, a) = 0 := by
  have hcell := sublatticeFinite_left_induction m 1 lam hw
    (fun d hdm hgt hne hu hw1 ↦ by
      have hz := sublatticeFinite_left_recurrence x y m lam hw ⟨m - d - 2, by omega⟩
      split_ifs at hz with hrm
      · exfalso; dsimp at hrm; omega
      · rw [show (⟨m - d - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨m - d - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hz
        exact (sublatticeH0_transpose_step_absurd hx hy hne hu hw1).2.2 _ hz)
    (m - r.1) (by omega) (by omega)
  exact star_eq_zero.mp <| by
    simpa [show (⟨m - (m - r.1), by omega⟩ : Fin (m + 1)) = r from Fin.ext (by dsimp; omega)]
      using congrFun hcell a

/-- For `x ≠ 9 + 10 * y`, every left eigenvector of `H_m` (`α = 1`) vanishes on all unit cells
`r > 0`, so left eigenvectors are strictly localized at `r = 0`. -/
theorem sublatticeFinite_leftEigenvector_eq_zero_of_gt {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ 9 + 10 * y) (m : ℕ) (lam : ℂ) (w : EuclideanSpace ℂ (Fin (m + 1) × Fin 4))
    (hw : (blockFiniteSection (sublatticeModelSymbol 1 x y) m).adjoint w = lam • w)
    (r : Fin (m + 1)) (hr : 0 < (r : ℕ)) (a : Fin 4) : w (r, a) = 0 := by
  have hcell := sublatticeFinite_left_induction m 0 lam hw
    (fun _ _ _ hne_u hu hw1 ↦ hne (sublatticeH0_transpose_step_absurd hx hy hne_u hu hw1).2.1)
    (m - r.1) (by omega) (by omega)
  exact star_eq_zero.mp <| by
    simpa [show (⟨m - (m - r.1), by omega⟩ : Fin (m + 1)) = r from Fin.ext (by dsimp; omega)]
      using congrFun hcell a

end AlphaOneSpectrum

end Papers.arxiv_2405_09728

end
end
