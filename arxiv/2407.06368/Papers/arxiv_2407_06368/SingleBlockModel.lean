/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06368.CoordCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Basic

/-!
# Single Jordan Block Canonical `F`-Manifold

The canonical single-Jordan-block `F`-manifold of dimension `n` on an open Euclidean domain
`U ⊆ ℝ^n`, its multiplicative unit `e = ∂_0`, canonical linear Euler vector field
`E = ∑ i, u^i ∂_i`, explicit smooth lower-triangular Toeplitz inverse `X⁻¹`, and exact pointwise,
open-locus, and generic regularity characterizations.

## Main declarations

* `Papers.arxiv_2407_06368.singleBlockFManifold`: canonical single-block `F`-manifold on
  `U ⊆ ℝ^n`.
* `Papers.arxiv_2407_06368.singleBlockUnit`,
  `Papers.arxiv_2407_06368.singleBlockUnit_isIdentitySection`:
  multiplicative identity section `∂_0`.
* `Papers.arxiv_2407_06368.singleBlockEuler`,
  `Papers.arxiv_2407_06368.singleBlockEuler_isEulerField`:
  canonical linear Euler vector field `∑ i, u^i ∂_i`.
* `Papers.arxiv_2407_06368.singleBlockInv`,
  `Papers.arxiv_2407_06368.singleBlock_exists_inv_iff`:
  explicit smooth Toeplitz inverse and exact invertibility criterion `(X_0)(x) ≠ 0`.
* `Papers.arxiv_2407_06368.singleBlock_isRegularAt_iff`,
  `Papers.arxiv_2407_06368.singleBlock_isGenericallyRegular`,
  `Papers.arxiv_2407_06368.singleBlockRegularLocus`:
  pointwise (`x_1 ≠ 0`), open-locus, and generic regularity characterizations.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 1 (`$F$-manifolds`,
  lines 110–196): single-block case `m = 1` of the generalized canonical coordinates model.

## Formalization Notes

None.
-/

public section
noncomputable section

open Bundle FiberBundle Manifold Polynomial TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

namespace Papers.arxiv_2407_06368

section SingleBlockFManifold

local notation "EuclFin" n => EuclideanSpace ℝ (Fin n)
local notation "IEuclFin" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

private def singleBlockMulAux (n : ℕ) (U : Opens (EuclFin n))
    (X Y : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) :
    Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯ :=
  ∑ i : Fin n,
    (∑ j : Fin n, ∑ k : Fin n,
      if j.1 + k.1 = i.1 then compFun X j * compFun Y k else 0) • coordField U i

private theorem compFun_singleBlockMulAux {n : ℕ} {U : Opens (EuclFin n)}
    (X Y : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) (i : Fin n) :
    compFun (singleBlockMulAux n U X Y) i =
      ∑ j : Fin n, ∑ k : Fin n, if j.1 + k.1 = i.1 then compFun X j * compFun Y k else 0 := by
  dsimp only [singleBlockMulAux]
  rw [compFun_sum, Finset.sum_eq_single i]
  · rw [compFun_smul, compFun_coordField_self, mul_one]
  · intro a _ ha; rw [compFun_smul, compFun_coordField_of_ne U ha.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def singleBlockCommAssoc (n : ℕ) (U : Opens (EuclFin n)) :
    CommAssocAlgebroid (IEuclFin n) (EuclFin n) (TangentSpace (IEuclFin n) : U → Type _) where
  mul := LinearMap.mk₂ C^∞⟮IEuclFin n, U; ℝ⟯ (singleBlockMulAux n U)
    (fun X₁ X₂ Y ↦ by
      rw [coordSection_ext_iff]; intro i
      simp only [compFun_singleBlockMulAux, compFun_add, add_mul]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring)
    (fun f X Y ↦ by
      rw [coordSection_ext_iff]; intro i
      simp only [compFun_singleBlockMulAux, compFun_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring)
    (fun X Y₁ Y₂ ↦ by
      rw [coordSection_ext_iff]; intro i
      simp only [compFun_singleBlockMulAux, compFun_add, mul_add]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring)
    (fun f X Y ↦ by
      rw [coordSection_ext_iff]; intro i
      simp only [compFun_singleBlockMulAux, compFun_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring)
  mul_comm X Y := by
    rw [coordSection_ext_iff]; intro i
    simp only [LinearMap.mk₂_apply, compFun_singleBlockMulAux]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.add_comm j.1 k.1, mul_comm]
  mul_assoc X Y Z := by
    rw [coordSection_ext_iff]; intro i
    simp only [LinearMap.mk₂_apply, compFun_singleBlockMulAux]
    have htriple (A B C : Fin n → C^∞⟮IEuclFin n, U; ℝ⟯) :
        (∑ j : Fin n, ∑ k : Fin n,
          if j.1 + k.1 = i.1 then (∑ a : Fin n, ∑ b : Fin n,
            if a.1 + b.1 = j.1 then A a * B b else 0) * C k else 0) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
            if a.1 + b.1 + k.1 = i.1 then A a * B b * C k else 0 := by
      have hexp (j k : Fin n) :
          (if j.1 + k.1 = i.1 then (∑ a : Fin n, ∑ b : Fin n,
              if a.1 + b.1 = j.1 then A a * B b else 0) * C k else 0) =
            ∑ a : Fin n, ∑ b : Fin n,
              if a.1 + b.1 = j.1 ∧ j.1 + k.1 = i.1 then A a * B b * C k else 0 := by
        split_ifs with hjk
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : a.1 + b.1 = j.1
          · rw [ite_eq_left hab, ite_eq_left ⟨hab, hjk⟩]
          · rw [ite_eq_right hab, zero_mul, ite_eq_right (fun h ↦ hab h.1)]
        · simp [hjk]
      simp_rw [hexp]; rw [Finset.sum_comm]
      calc (∑ k : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              if a.1 + b.1 = j.1 ∧ j.1 + k.1 = i.1 then A a * B b * C k else 0)
        _ = ∑ k : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
              if a.1 + b.1 = j.1 ∧ j.1 + k.1 = i.1 then A a * B b * C k else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n,
              if a.1 + b.1 = j.1 ∧ j.1 + k.1 = i.1 then A a * B b * C k else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              if a.1 + b.1 = j.1 ∧ j.1 + k.1 = i.1 then A a * B b * C k else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
              if a.1 + b.1 + k.1 = i.1 then A a * B b * C k else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hsum : a.1 + b.1 + k.1 = i.1
          · let j₀ : Fin n := ⟨a.1 + b.1, by omega⟩
            rw [Finset.sum_eq_single j₀]
            · simp [j₀, hsum]
            · intro j _ hj; rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.1.symm) hj
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hsum)]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [ite_eq_right_iff]; intro h; exact absurd (by omega : a.1 + b.1 + k.1 = i.1) hsum
    have hlhs := htriple (compFun X) (compFun Y) (compFun Z)
    have hrhs_swap :
        (∑ a : Fin n, ∑ j : Fin n,
          if a.1 + j.1 = i.1 then compFun X a * (∑ b : Fin n, ∑ k : Fin n,
            if b.1 + k.1 = j.1 then compFun Y b * compFun Z k else 0) else 0) =
          ∑ j : Fin n, ∑ a : Fin n,
            if j.1 + a.1 = i.1 then (∑ b : Fin n, ∑ k : Fin n,
              if b.1 + k.1 = j.1 then compFun Y b * compFun Z k else 0) * compFun X a else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Nat.add_comm a.1 j.1, mul_comm (compFun X a)]
    rw [hlhs, hrhs_swap.trans (htriple (compFun Y) (compFun Z) (compFun X))]
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
          (if a.1 + b.1 + k.1 = i.1 then compFun X a * compFun Y b * compFun Z k else 0)
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
          (if b.1 + k.1 + a.1 = i.1 then compFun Y b * compFun Z k * compFun X a else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : a.1 + b.1 + k.1 = b.1 + k.1 + a.1 := by omega
        rw [h1]; split_ifs <;> ring
      _ = ∑ b : Fin n, ∑ k : Fin n, ∑ a : Fin n,
          (if b.1 + k.1 + a.1 = i.1 then compFun Y b * compFun Z k * compFun X a else 0) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The canonical single-Jordan-block `F`-manifold of dimension `n` on an open subset
`U ⊆ EuclideanSpace ℝ (Fin n)`, with product `∂_j ∘ ∂_k = ∂_{j+k}` (`0` if `j + k ≥ n`). -/
def singleBlockFManifold (n : ℕ) (U : Opens (EuclFin n)) : FManifold (IEuclFin n) U where
  toCommAssocAlgebroid := singleBlockCommAssoc n U
  hertlingManin X Y Z W := fManifold_hertlingManin_of_const_coordField (singleBlockCommAssoc n U)
    (fun j k ↦ ⟨fun i ↦ if j.1 + k.1 = i.1 then 1 else 0, by
      rw [coordSection_ext_iff]; intro i
      change compFun (singleBlockMulAux n U (coordField U j) (coordField U k)) i = _
      rw [compFun_singleBlockMulAux, compFun_sum]
      have hL :
          (∑ j' : Fin n, ∑ k' : Fin n,
            if j'.1 + k'.1 = i.1 then compFun (coordField U j) j' * compFun (coordField U k) k'
            else 0) = if j.1 + k.1 = i.1 then 1 else 0 := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'; simp [hk']
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro j' _ hj'; refine Finset.sum_eq_zero fun k' _ ↦ ?_; split_ifs <;> simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hR :
          (∑ a : Fin n,
            compFun ((if j.1 + k.1 = a.1 then (1 : ℝ) else 0) • coordField U a) i) =
            if j.1 + k.1 = i.1 then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · rw [compFun_const_smul, compFun_coordField_self]; split_ifs <;> ext x <;> simp
        · intro a _ ha; rw [compFun_const_smul, compFun_coordField_of_ne U ha.symm, smul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hL.trans hR.symm⟩) X Y Z W

/-- Coordinate component formula for multiplication in `singleBlockFManifold`. -/
theorem compFun_singleBlock_mul (n : ℕ) (U : Opens (EuclFin n))
    (X Y : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) (i : Fin n) :
    compFun ((singleBlockFManifold n U).mul X Y) i =
      ∑ j : Fin n, ∑ k : Fin n, if j.1 + k.1 = i.1 then compFun X j * compFun Y k else 0 :=
  compFun_singleBlockMulAux X Y i

/-- Lower-triangular Cauchy convolution formula for `(X ∘ Y)_i` in `singleBlockFManifold`. -/
theorem compFun_singleBlock_mul_eq_sum_range (n : ℕ) (U : Opens (EuclFin n))
    (X Y : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) (i : Fin n) :
    compFun ((singleBlockFManifold n U).mul X Y) i =
      ∑ s : Fin (i.1 + 1),
        compFun X ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) i.2⟩ *
          compFun Y ⟨i.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 s.1) i.2⟩ := by
  rw [compFun_singleBlock_mul]
  have hinner (j : Fin n) :
      (∑ k : Fin n, if j.1 + k.1 = i.1 then compFun X j * compFun Y k else 0) =
        if hj : j.1 ≤ i.1 then
          compFun X j * compFun Y ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩
        else 0 := by
    split_ifs with hj
    · let k₀ : Fin n := ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀, hj]
      · intro k _ hk; rw [ite_eq_right_iff]; intro heq
        exact absurd (Fin.ext (by dsimp [k₀]; omega)) hk
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff]; intro heq; exact absurd (by omega) hj
  simp_rw [hinner]
  have hfilt :
      (∑ j : Fin n, if hj : j.1 ≤ i.1 then
        compFun X j * compFun Y ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩ else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1),
          compFun X j * compFun Y ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 ≤ i.1)]
    have h0 :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j.1 ≤ i.1),
          if hj : j.1 ≤ i.1 then
            compFun X j * compFun Y ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩
          else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ dite_eq_right (Finset.mem_filter.1 hj).2
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ dite_eq_left (Finset.mem_filter.1 hj).2
  rw [hfilt]; symm
  refine Finset.sum_bij (fun s _ ↦ ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) i.2⟩)
    (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ s.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

/-- Multiplication of coordinate vector fields in `singleBlockFManifold`. -/
theorem singleBlockFManifold_mul_coordField (n : ℕ) (U : Opens (EuclFin n)) (j k : Fin n) :
    (singleBlockFManifold n U).mul (coordField U j) (coordField U k) =
      if h : j.1 + k.1 < n then coordField U ⟨j.1 + k.1, h⟩ else 0 := by
  rw [coordSection_ext_iff]; intro i; rw [compFun_singleBlock_mul]
  have hL :
      (∑ j' : Fin n, ∑ k' : Fin n,
        if j'.1 + k'.1 = i.1 then compFun (coordField U j) j' * compFun (coordField U k) k'
        else 0) = if j.1 + k.1 = i.1 then 1 else 0 := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j' _ hj'; refine Finset.sum_eq_zero fun k' _ ↦ ?_; split_ifs <;> simp [hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hL]
  by_cases hlt : j.1 + k.1 < n
  · rw [dite_eq_left hlt]
    by_cases heq : j.1 + k.1 = i.1
    · have hi : (⟨j.1 + k.1, hlt⟩ : Fin n) = i := Fin.ext heq
      rw [ite_eq_left heq, hi, compFun_coordField_self]
    · have hi : i ≠ (⟨j.1 + k.1, hlt⟩ : Fin n) := fun h ↦ heq (congrArg Fin.val h).symm
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h heq), compFun_coordField_of_ne U hi]
  · rw [dite_eq_right hlt, compFun_zero, ite_eq_right_iff]; intro h; exact absurd (h ▸ i.2) hlt

/-- Open restriction preserves the `singleBlockFManifold` multiplication. -/
@[simp]
theorem restrictVectorField_singleBlock_mul {n : ℕ} {V U : Opens (EuclFin n)} (hVU : V ≤ U)
    (X Y : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) :
    restrictVectorField hVU ((singleBlockFManifold n U).mul X Y) =
      (singleBlockFManifold n V).mul (restrictVectorField hVU X) (restrictVectorField hVU Y) := by
  rw [coordSection_ext_iff]; intro i
  simp only [compFun_restrictVectorField, compFun_singleBlock_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Identity vector field `e = ∂_0` (`0`-indexed) of `singleBlockFManifold n U`. -/
def singleBlockUnit (n : ℕ) (U : Opens (EuclFin n)) :
    Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯ :=
  ∑ i : Fin n, if i.1 = 0 then coordField U i else 0

/-- Definitional unfolding of `singleBlockUnit`. -/
theorem singleBlockUnit_def (n : ℕ) (U : Opens (EuclFin n)) :
    singleBlockUnit n U = ∑ i : Fin n, if i.1 = 0 then coordField U i else 0 := (rfl)

/-- For `0 < n`, `singleBlockUnit n U` equals `coordField U ⟨0, hn⟩`. -/
@[simp]
theorem singleBlockUnit_eq_coordField {n : ℕ} (hn : 0 < n) (U : Opens (EuclFin n)) :
    singleBlockUnit n U = coordField U ⟨0, hn⟩ := by
  dsimp only [singleBlockUnit]; rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
  · intro h; exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) h

/-- Coordinate components of `singleBlockUnit n U`. -/
@[simp]
theorem compFun_singleBlockUnit (n : ℕ) (U : Opens (EuclFin n)) (i : Fin n) :
    compFun (singleBlockUnit n U) i = if i.1 = 0 then 1 else 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  rw [singleBlockUnit_eq_coordField hn, compFun_coordField]
  by_cases h : i.1 = 0
  · have hi : i = ⟨0, hn⟩ := Fin.ext h; simp [hi]
  · have hi : i ≠ ⟨0, hn⟩ := fun heq ↦ h (congrArg Fin.val heq); simp [h, hi]

@[simp]
theorem restrictVectorField_singleBlockUnit {n : ℕ} {V U : Opens (EuclFin n)} (hVU : V ≤ U) :
    restrictVectorField hVU (singleBlockUnit n U) = singleBlockUnit n V := by
  rw [coordSection_ext_iff]; intro i; simp

/-- `singleBlockUnit n U` is the multiplicative unit of `singleBlockFManifold n U`. -/
theorem singleBlockUnit_isIdentitySection (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).IsIdentitySection (singleBlockUnit n U) := by
  rw [CommAssocAlgebroid.isIdentitySection_iff]; intro X
  rw [coordSection_ext_iff]; intro i
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  rw [compFun_singleBlock_mul, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp only [compFun_singleBlockUnit, ↓reduceIte, one_mul, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [hj0]
  · intro h; exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) h

/-- Canonical Euler vector field `E = ∑ i, u^i ∂_i` of `singleBlockFManifold n U`. -/
def singleBlockEuler (n : ℕ) (U : Opens (EuclFin n)) :
    Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯ :=
  ∑ i : Fin n, coordFun U i • coordField U i

/-- Definitional unfolding of `singleBlockEuler`. -/
theorem singleBlockEuler_def (n : ℕ) (U : Opens (EuclFin n)) :
    singleBlockEuler n U = ∑ i : Fin n, coordFun U i • coordField U i := (rfl)

/-- Coordinate components of `singleBlockEuler n U` are the coordinate functions `coordFun U i`. -/
@[simp]
theorem compFun_singleBlockEuler (n : ℕ) (U : Opens (EuclFin n)) (i : Fin n) :
    compFun (singleBlockEuler n U) i = coordFun U i := by
  dsimp only [singleBlockEuler]; rw [compFun_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [compFun_smul, compFun_coordField_of_ne U hj.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
theorem restrictVectorField_singleBlockEuler {n : ℕ} {V U : Opens (EuclFin n)} (hVU : V ≤ U) :
    restrictVectorField hVU (singleBlockEuler n U) = singleBlockEuler n V := by
  rw [coordSection_ext_iff]; intro i; simp

/-- `singleBlockEuler n U` is an Euler vector field of `singleBlockFManifold n U`. -/
theorem singleBlockEuler_isEulerField (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).IsEulerField (singleBlockEuler n U) :=
  isEulerField_coordEuler_of_const_coordField (singleBlockFManifold n U) fun j k ↦
    ⟨fun i ↦ if j.1 + k.1 = i.1 then 1 else 0, by
      rw [singleBlockFManifold_mul_coordField]
      split_ifs with hlt
      · rw [Finset.sum_eq_single (⟨j.1 + k.1, hlt⟩ : Fin n)]
        · simp
        · intro i _ hi; have hne : j.1 + k.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        have hne : j.1 + k.1 ≠ i.1 := fun h ↦ hlt (h ▸ i.2); simp [hne]⟩

/-- `[e, E] = e` on `singleBlockFManifold n U`. -/
theorem bracket_singleBlockUnit_euler (n : ℕ) (U : Opens (EuclFin n)) :
    (LieAlgebroid.tangent (IEuclFin n) U).bracket (singleBlockUnit n U) (singleBlockEuler n U) =
      singleBlockUnit n U :=
  (singleBlockEuler_isEulerField n U).bracket_identity (singleBlockUnit_isIdentitySection n U)

/-! #### Explicit Smooth Lower-Triangular Toeplitz Inverse on a Single Block -/

private def singleBlockInv0 {n : ℕ} {U : Opens (EuclFin n)}
    (X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯)
    (hn : 0 < n) (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) : C^∞⟮IEuclFin n, U; ℝ⟯ :=
  ⟨fun x ↦ (compFun X ⟨0, hn⟩ x)⁻¹, (compFun X ⟨0, hn⟩).contMDiff.inv₀ hX⟩

private def singleBlockInvComp {n : ℕ} {U : Opens (EuclFin n)}
    (X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯)
    (hn : 0 < n) (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) : ℕ → C^∞⟮IEuclFin n, U; ℝ⟯
  | 0 => singleBlockInv0 X hn hX
  | k + 1 =>
    (-singleBlockInv0 X hn hX) *
      Finset.sum (Finset.Icc 1 (k + 1)).attach fun s ↦
        if hs : s.1 < n then
          compFun X ⟨s.1, hs⟩ * singleBlockInvComp X hn hX (k + 1 - s.1)
        else 0
termination_by m => m
decreasing_by
  have hs_ge : 1 ≤ s.1 := (Finset.mem_Icc.1 s.2).1
  omega

private theorem singleBlockInvComp_zero_eq {n : ℕ} {U : Opens (EuclFin n)}
    (X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯)
    (hn : 0 < n) (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) :
    singleBlockInvComp X hn hX 0 = singleBlockInv0 X hn hX := by
  rw [singleBlockInvComp]

private theorem singleBlockInvComp_succ_eq {n : ℕ} {U : Opens (EuclFin n)}
    (X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯)
    (hn : 0 < n) (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) (k : ℕ) :
    singleBlockInvComp X hn hX (k + 1) =
      (-singleBlockInv0 X hn hX) *
        ∑ s ∈ Finset.Icc 1 (k + 1),
          if hs : s < n then compFun X ⟨s, hs⟩ * singleBlockInvComp X hn hX (k + 1 - s) else 0 := by
  conv_lhs => rw [singleBlockInvComp]
  rw [Finset.sum_attach (Finset.Icc 1 (k + 1)) (fun s : ℕ ↦
    if hs : s < n then compFun X ⟨s, hs⟩ * singleBlockInvComp X hn hX (k + 1 - s) else 0)]

private theorem singleBlockInvComp_zero_mul {n : ℕ} {U : Opens (EuclFin n)}
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hn : 0 < n) (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) :
    compFun X ⟨0, hn⟩ * singleBlockInvComp X hn hX 0 = 1 := by
  rw [singleBlockInvComp_zero_eq]
  ext x; rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_one, Pi.one_apply]
  exact mul_inv_cancel₀ (hX x)

private theorem singleBlockInvComp_recurrence {n : ℕ} {U : Opens (EuclFin n)}
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hn : 0 < n) (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) (k : ℕ) :
    compFun X ⟨0, hn⟩ * singleBlockInvComp X hn hX (k + 1) +
      ∑ s ∈ Finset.Icc 1 (k + 1),
        (if hs : s < n then compFun X ⟨s, hs⟩ * singleBlockInvComp X hn hX (k + 1 - s) else 0) =
      0 := by
  have hinv0 : compFun X ⟨0, hn⟩ * singleBlockInv0 X hn hX = 1 := by
    rw [← singleBlockInvComp_zero_eq]; exact singleBlockInvComp_zero_mul hn hX
  rw [singleBlockInvComp_succ_eq, neg_mul, mul_neg, ← mul_assoc, hinv0, one_mul, neg_add_cancel]

/-- Explicit smooth Toeplitz inverse `X⁻¹` in `singleBlockFManifold n U` whenever the leading
component `(X_0)(x)` vanishes nowhere on `U`. -/
def singleBlockInv {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) :
    Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯ :=
  ∑ i : Fin n, singleBlockInvComp X hn hX i.1 • coordField U i

private theorem compFun_singleBlockInv_eq {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) (i : Fin n) :
    compFun (singleBlockInv hn hX) i = singleBlockInvComp X hn hX i.1 := by
  dsimp only [singleBlockInv]; rw [compFun_sum, Finset.sum_eq_single i]
  · rw [compFun_smul, compFun_coordField_self, mul_one]
  · intro j _ hj; rw [compFun_smul, compFun_coordField_of_ne U hj.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Leading (`0`-th) component of `singleBlockInv`. -/
theorem compFun_singleBlockInv_zero {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) (x : U) :
    compFun (singleBlockInv hn hX) ⟨0, hn⟩ x = (compFun X ⟨0, hn⟩ x)⁻¹ := by
  rw [compFun_singleBlockInv_eq, Fin.val_mk, singleBlockInvComp_zero_eq]; rfl

/-- Recursive positive-index (`k + 1`) component formula for `singleBlockInv`. -/
theorem compFun_singleBlockInv_pos {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) {k : ℕ} (hk : k + 1 < n) :
    compFun (singleBlockInv hn hX) ⟨k + 1, hk⟩ =
      -compFun (singleBlockInv hn hX) ⟨0, hn⟩ *
        ∑ s ∈ Finset.Icc 1 (k + 1),
          if hs : s ≤ k + 1 then
            compFun X ⟨s, lt_of_le_of_lt hs hk⟩ *
              compFun (singleBlockInv hn hX) ⟨k + 1 - s, lt_of_le_of_lt (Nat.sub_le _ _) hk⟩
          else 0 := by
  rw [compFun_singleBlockInv_eq, compFun_singleBlockInv_eq, Fin.val_mk, Fin.val_mk,
    singleBlockInvComp_zero_eq, singleBlockInvComp_succ_eq]
  congr 1; refine Finset.sum_congr rfl fun s hs_mem ↦ ?_
  have hs_le : s ≤ k + 1 := (Finset.mem_Icc.1 hs_mem).2
  have hs_n : s < n := lt_of_le_of_lt hs_le hk
  rw [dite_eq_left hs_n, dite_eq_left hs_le, compFun_singleBlockInv_eq]

/-- Right inverse identity `X ∘ X⁻¹ = singleBlockUnit n U` in `singleBlockFManifold n U`. -/
@[simp]
theorem mul_singleBlockInv {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) :
    (singleBlockFManifold n U).mul X (singleBlockInv hn hX) = singleBlockUnit n U := by
  rw [coordSection_ext_iff]; intro i
  rw [compFun_singleBlock_mul_eq_sum_range, compFun_singleBlockUnit]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hieq : i = ⟨0, hn⟩ := Fin.ext hi0
    subst hieq; rw [ite_eq_left rfl, Fin.sum_univ_one]
    change compFun X ⟨0, hn⟩ * compFun (singleBlockInv hn hX) ⟨0, hn⟩ = 1
    rw [compFun_singleBlockInv_eq]; exact singleBlockInvComp_zero_mul hn hX
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hki : k + 1 = i.1 := hk.symm
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hipos.ne')]
    let f_term : Fin (i.1 + 1) → C^∞⟮IEuclFin n, U; ℝ⟯ := fun s ↦
      compFun X ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) i.2⟩ *
        compFun (singleBlockInv hn hX) ⟨i.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    change ∑ s : Fin (i.1 + 1), f_term s = 0
    rw [Fin.sum_univ_succ]
    have hfirst : f_term 0 = compFun X ⟨0, hn⟩ * singleBlockInvComp X hn hX (k + 1) := by
      dsimp [f_term]; rw [compFun_singleBlockInv_eq]
      change compFun X ⟨0, _⟩ * singleBlockInvComp X hn hX (i.1 - 0) = _
      have hi0 : i.1 - 0 = k + 1 := by omega
      rw [hi0]
    have htail :
        (∑ s : Fin i.1, f_term s.succ) =
          ∑ s ∈ Finset.Icc 1 (k + 1),
            if hs : s < n then
              compFun X ⟨s, hs⟩ * singleBlockInvComp X hn hX (k + 1 - s)
            else 0 := by
      refine Finset.sum_bij (fun s _ ↦ s.1 + 1)
        (fun s _ ↦ Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun s hs ↦ ?_) fun s _ ↦ ?_
      · have h1 := (Finset.mem_Icc.1 hs).1; have h2 := (Finset.mem_Icc.1 hs).2
        refine ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · dsimp [f_term]
        have hs_n : s.1 + 1 < n := by omega
        rw [dite_eq_left hs_n, compFun_singleBlockInv_eq]
        change compFun X ⟨s.1 + 1, _⟩ * singleBlockInvComp X hn hX (i.1 - (s.1 + 1)) = _
        have his : i.1 - (s.1 + 1) = k + 1 - (s.1 + 1) := by omega
        rw [his]
    rw [hfirst, htail]; exact singleBlockInvComp_recurrence hn hX k

/-- Left inverse identity `X⁻¹ ∘ X = singleBlockUnit n U` in `singleBlockFManifold n U`. -/
@[simp]
theorem singleBlockInv_mul {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hX : ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0) :
    (singleBlockFManifold n U).mul (singleBlockInv hn hX) X = singleBlockUnit n U := by
  rw [(singleBlockFManifold n U).mul_comm, mul_singleBlockInv hn hX]

/-- Exact multiplicative invertibility criterion on `singleBlockFManifold n U` (`0 < n`):
`X` is invertible iff its unit-direction component `(X_0)(x)` vanishes nowhere on `U`. -/
theorem singleBlock_exists_inv_iff {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    (X : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) :
    (∃ Y, (singleBlockFManifold n U).mul Y X = singleBlockUnit n U) ↔
      ∀ x : U, compFun X ⟨0, hn⟩ x ≠ 0 := by
  refine ⟨fun ⟨Y, hY⟩ x hx ↦ ?_, fun hX ↦ ⟨singleBlockInv hn hX, singleBlockInv_mul hn hX⟩⟩
  have h0 := congrArg (fun Z ↦ compFun Z ⟨0, hn⟩ x) hY
  rw [compFun_singleBlock_mul_eq_sum_range, compFun_singleBlockUnit] at h0
  rw [Fin.sum_univ_one] at h0
  simp only [Fin.val_zero, tsub_zero, ↓reduceIte, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_one, Pi.one_apply] at h0
  change compFun Y ⟨0, _⟩ x * compFun X ⟨0, hn⟩ x = 1 at h0
  rw [hx, mul_zero] at h0; exact zero_ne_one h0

/-! #### Pointwise, Open-Locus, and Generic Regularity on a Single Block -/

private theorem singleBlock_bundleMul_conj_apply {n : ℕ} {U : Opens (EuclFin n)} (x : U)
    (A B : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) (i : Fin n) :
    tangentOpenEuclEquiv x ((singleBlockFManifold n U).bundleMul x (A x) (B x)) i =
      ∑ j : Fin n, ∑ k : Fin n,
        if j.1 + k.1 = i.1 then compFun A j x * compFun B k x else 0 := by
  rw [(singleBlockFManifold n U).bundleMul_apply A B x, tangentOpenEuclEquiv_apply,
    ← compFun_apply ((singleBlockFManifold n U).mul A B) i x, compFun_singleBlock_mul]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, apply_ite, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_zero]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

/-- Linear Jordan-shift operator associated with a single block `(x₀, x₁, …, x_{n-1})`. -/
def singleBlockShiftOp (n : ℕ) (u : EuclFin n) : Module.End ℝ (EuclFin n) where
  toFun v := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    ∑ j : Fin n, ∑ k : Fin n, if j.1 + k.1 = i.1 then u j * v k else 0
  map_add' v w := by
    ext i; simp only [WithLp.equiv_symm_apply, PiLp.add_apply, mul_add]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  map_smul' r v := by
    ext i; simp only [WithLp.equiv_symm_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring

/-- Coordinate formula for `singleBlockShiftOp`. -/
theorem singleBlockShiftOp_apply (n : ℕ) (u v : EuclFin n) (i : Fin n) :
    singleBlockShiftOp n u v i =
      ∑ j : Fin n, ∑ k : Fin n, if j.1 + k.1 = i.1 then u j * v k else 0 := by
  dsimp [singleBlockShiftOp]; rfl

private theorem singleBlockShiftOp_sub_smul_apply (n : ℕ) (hn : 0 < n) (u v : EuclFin n)
    (i : Fin n) :
    (singleBlockShiftOp n u - u ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n))) v i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1), ∑ k : Fin n,
        if j.1 + k.1 = i.1 then u j * v k else 0 := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, singleBlockShiftOp_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ 0 < j.1)]
  have hzero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ 0 < j.1), ∑ k : Fin n,
        if j.1 + k.1 = i.1 then u j * v k else 0) = u ⟨0, hn⟩ * v i := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp only [zero_add]; rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Fin.ext_iff.not.1 hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j hj1 hj2; exfalso
      exact hj2 (Fin.ext (Nat.eq_zero_of_le_zero (Nat.not_lt.1 (Finset.mem_filter.1 hj1).2)))
    · intro h0; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩) h0
  rw [hzero, add_sub_cancel_right]

/-- Strict upper-shift nilpotency estimate for `(singleBlockShiftOp n u - u₀ I)^m`. -/
theorem singleBlockShiftOp_sub_smul_pow_coord (n : ℕ) (hn : 0 < n) (u v : EuclFin n) :
    ∀ (m : ℕ) (i : Fin n),
      i.1 < m → ((singleBlockShiftOp n u - u ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n))) ^ m) v i = 0
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hi => by
    rw [pow_succ', mul_apply_eq_comp, singleBlockShiftOp_sub_smul_apply n hn]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hjk
    · have hjpos : 0 < j.1 := (Finset.mem_filter.1 hj).2
      have hkm : k.1 < m := by omega
      rw [singleBlockShiftOp_sub_smul_pow_coord n hn u v m k hkm, mul_zero]
    · rfl

/-- `(singleBlockShiftOp n u - u₀ I)^n = 0`. -/
theorem singleBlockShiftOp_sub_smul_pow_eq_zero (n : ℕ) (hn : 0 < n) (u : EuclFin n) :
    (singleBlockShiftOp n u - u ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n))) ^ n = 0 := by
  ext v i; exact singleBlockShiftOp_sub_smul_pow_coord n hn u v n i i.2

/-- Leading diagonal entry `((singleBlockShiftOp n u - u₀ I)^m e₀)_i` equals `u₁^m` when `i = m`. -/
theorem singleBlockShiftOp_sub_smul_pow_basis_zero (n : ℕ) (hn : 0 < n) (u : EuclFin n)
    (h2 : 1 < n) (e₀ : EuclFin n) (he₀ : ∀ i : Fin n, e₀ i = if i.1 = 0 then 1 else 0) :
    ∀ (m : ℕ) (i : Fin n), m < n →
      (((singleBlockShiftOp n u - u ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n))) ^ m) e₀) i =
        if i.1 = m then u ⟨1, h2⟩ ^ m else if i.1 < m then 0 else
          (((singleBlockShiftOp n u - u ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n))) ^ m) e₀) i := by
  intro m i hm; split_ifs with him hlt
  · induction m generalizing i with
    | zero => rw [pow_zero, one_apply_eq_self, pow_zero, he₀, ite_eq_left him]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, singleBlockShiftOp_sub_smul_apply n hn]
      have h1_mem : (⟨1, h2⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1) := by simp
      rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin n)]
      · have hm_lt : m < n := Nat.lt_of_succ_lt hm
        let k₀ : Fin n := ⟨m, hm_lt⟩
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left (by dsimp [k₀]; omega), ih k₀ hm_lt rfl, pow_succ']
        · intro k _ hk; split_ifs with h1k
          · exfalso; exact hk (Fin.ext (by
              have h1 : (⟨1, h2⟩ : Fin n).1 = 1 := rfl; have hk0 : k₀.1 = m := rfl; omega))
          · rfl
        · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
      · intro j hj hj1; refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hjk
        · have hjpos : 0 < j.1 := (Finset.mem_filter.1 hj).2
          have hjne : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
          have hkm : k.1 < m := by
            have h1 : j.1 + k.1 = i.1 := hjk; have h2 : i.1 = m + 1 := him; omega
          rw [singleBlockShiftOp_sub_smul_pow_coord n hn u e₀ m k hkm, mul_zero]
        · rfl
      · intro h; exact absurd h1_mem h
  · exact singleBlockShiftOp_sub_smul_pow_coord n hn u e₀ m i hlt
  · rfl

private theorem singleBlock_bundleMul_eq_conj {n : ℕ} {U : Opens (EuclFin n)} (x : U) :
    (tangentOpenEuclEquiv x).conj
        ((singleBlockFManifold n U).bundleMul x (singleBlockEuler n U x)).toLinearMap =
      singleBlockShiftOp n (x : EuclFin n) := by
  ext v i
  let B : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯ :=
    ∑ k : Fin n, (ContMDiffMap.const (v k) : C^∞⟮IEuclFin n, U; ℝ⟯) • coordField U k
  have hBx : tangentOpenEuclEquiv x (B x) = v := by
    ext k; rw [tangentOpenEuclEquiv_apply, ← compFun_apply B k x]; dsimp [B]
    rw [compFun_sum, Finset.sum_eq_single k]
    · rw [compFun_smul, compFun_coordField_self, mul_one]; rfl
    · intro j _ hj; rw [compFun_smul, compFun_coordField_of_ne U hj.symm, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hLHS :
      ((tangentOpenEuclEquiv x).conj
          ((singleBlockFManifold n U).bundleMul x (singleBlockEuler n U x)).toLinearMap) v i =
        ∑ j : Fin n, ∑ k : Fin n,
          if j.1 + k.1 = i.1 then compFun (singleBlockEuler n U) j x * compFun B k x else 0 := by
    change tangentOpenEuclEquiv x
        ((singleBlockFManifold n U).bundleMul x (singleBlockEuler n U x)
          ((tangentOpenEuclEquiv x).symm v)) i = _
    rw [← hBx, LinearEquiv.symm_apply_apply]
    exact singleBlock_bundleMul_conj_apply x (singleBlockEuler n U) B i
  rw [hLHS, singleBlockShiftOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hBk : compFun B k x = v k := by
    have h' := congrArg (fun w : EuclFin n ↦ w k) hBx
    rw [tangentOpenEuclEquiv_apply, ← compFun_apply B k x] at h'; exact h'
  rw [compFun_singleBlockEuler, coordFun_apply, hBk]

/-- Exact Krylov annihilator of `singleBlockShiftOp n u` on `e₀` when `u₁ ≠ 0`. -/
theorem singleBlockShiftOp_krylovAnnihilator {n : ℕ} (hn : 0 < n) (u e₀ : EuclFin n)
    (he₀ : ∀ i : Fin n, e₀ i = if i.1 = 0 then 1 else 0)
    (hu : ∀ h2 : 1 < n, u ⟨1, h2⟩ ≠ 0) :
    (singleBlockShiftOp n u).krylovAnnihilator e₀ = Ideal.span {(X - C (u ⟨0, hn⟩)) ^ n} := by
  let S := singleBlockShiftOp n u; let mu : ℝ := u ⟨0, hn⟩
  let q : ℝ[X] := (X - C mu) ^ n
  let T : Module.End ℝ (EuclFin n) := S - mu • (1 : Module.End ℝ (EuclFin n))
  have hT_nilp : T ^ n = 0 := singleBlockShiftOp_sub_smul_pow_eq_zero n hn u
  have hS_ann : aeval S q = 0 := by
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]; exact hT_nilp
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [Module.End.mem_krylovAnnihilator_iff] at hp; rw [Ideal.mem_span_singleton]
    have hq_mon : q.Monic := (monic_X_sub_C mu).pow n
    have hq_ne_one : q ≠ 1 := fun h1 ↦ by
      have hdeg := congrArg natDegree h1
      rw [natDegree_pow, natDegree_X_sub_C, mul_one, natDegree_one] at hdeg; omega
    have hdiv : p = p %ₘ q + (p /ₘ q) * q := by
      rw [mul_comm (p /ₘ q) q, modByMonic_eq_sub_mul_div, sub_add_cancel]
    have hr_ann : aeval S (p %ₘ q) e₀ = 0 := by
      have hp' := hp; conv_lhs at hp' => rw [hdiv]
      rw [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hS_ann,
        LinearMap.zero_apply, map_zero, add_zero] at hp'
      exact hp'
    let r : ℝ[X] := (p %ₘ q).comp (X + C mu)
    have hT_aeval : aeval T r = aeval S (p %ₘ q) := by
      dsimp only [r]; rw [aeval_comp, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      have hST : T + mu • (1 : Module.End ℝ (EuclFin n)) = S := by dsimp [T]; abel
      rw [hST]
    have hr_T : aeval T r e₀ = 0 := hT_aeval.symm ▸ hr_ann
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hdeg_lt : r.natDegree < n := by
        have hcomp : r.natDegree = (p %ₘ q).natDegree := by
          dsimp [r]; rw [natDegree_comp, natDegree_X_add_C, mul_one]
        have hlt := Polynomial.natDegree_modByMonic_lt p hq_mon hq_ne_one
        rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hlt; exact hcomp ▸ hlt
      have hr_coeff_zero : ∀ m < n, (∀ j < m, r.coeff j = 0) → r.coeff m = 0 := by
        intro m hm hprev
        have heval := congrArg (fun v : EuclFin n ↦ v ⟨m, hm⟩) hr_T
        rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, WithLp.ofLp_sum,
          Finset.sum_apply] at heval
        have hsum_eval :
            (∑ i ∈ Finset.range (r.natDegree + 1), (r.coeff i • (T ^ i)) e₀ ⟨m, hm⟩) =
              ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i * ((T ^ i) e₀ ⟨m, hm⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
        have heval' :
            (∑ i ∈ Finset.range (r.natDegree + 1), (r.coeff i • (T ^ i)) e₀ ⟨m, hm⟩) = 0 := heval
        rw [hsum_eval] at heval'
        have hsum_split :
            (∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i * ((T ^ i) e₀ ⟨m, hm⟩)) =
              r.coeff m * ((T ^ m) e₀ ⟨m, hm⟩) := by
          by_cases hm_le : m ≤ r.natDegree
          · rw [Finset.sum_eq_single m]
            · intro i _ him
              rcases Nat.lt_trichotomy i m with hlt | heq | hgt
              · rw [hprev i hlt, zero_mul]
              · exact absurd heq him
              · rw [singleBlockShiftOp_sub_smul_pow_coord n hn u e₀ i ⟨m, hm⟩ hgt, mul_zero]
            · intro hm_mem; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm_le)) hm_mem
          · have hm_gt : r.natDegree < m := Nat.lt_of_not_le hm_le
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt, zero_mul]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hi_lt : i < r.natDegree + 1 := Finset.mem_range.1 hi
            rw [hprev i (lt_of_lt_of_le hi_lt (Nat.succ_le_of_lt hm_gt)), zero_mul]
        rw [hsum_split] at heval'
        have hdiag_ne : (T ^ m) e₀ ⟨m, hm⟩ ≠ 0 := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · subst hm0; simp [he₀]
          · have h2 : 1 < n := lt_of_le_of_lt hmpos hm
            have hval := singleBlockShiftOp_sub_smul_pow_basis_zero n hn u h2 e₀ he₀ m ⟨m, hm⟩ hm
            rw [ite_eq_left rfl] at hval
            change (T ^ m) e₀ ⟨m, hm⟩ = u ⟨1, h2⟩ ^ m at hval
            rw [hval]; exact pow_ne_zero m (hu h2)
        exact (mul_eq_zero.1 heval').resolve_right hdiag_ne
      have hr_all_zero : ∀ m < n, r.coeff m = 0 := fun m ↦
        Nat.strong_induction_on m fun m ih hm ↦ hr_coeff_zero m hm fun j hj ↦ ih j hj (hj.trans hm)
      exact hr_ne (by
        ext k
        exact if hk : k < n then hr_all_zero k hk else
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_lt (Nat.not_lt.1 hk)))
    have hrem_zero : p %ₘ q = 0 := by
      have h0 := congrArg (fun s : ℝ[X] ↦ s.comp (X - C mu)) hr_zero
      dsimp only [r] at h0
      rw [Polynomial.comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at h0
      exact h0
    rw [hdiv, hrem_zero, zero_add]; exact dvd_mul_left q (p /ₘ q)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Module.End.mem_krylovAnnihilator_iff, hS_ann, LinearMap.zero_apply]

/-- **Pointwise regularity characterization on `singleBlockFManifold n U`**: for `0 < n`,
`singleBlockEuler n U` is regular at `x` iff the subdiagonal coordinate `x₁` (when `1 < n`) is
nonzero. -/
theorem singleBlock_isRegularAt_iff {n : ℕ} (hn : 0 < n) (U : Opens (EuclFin n)) (x : U) :
    (singleBlockFManifold n U).IsRegularAt (singleBlockEuler n U) x ↔
      ∀ h2 : 1 < n, (x : EuclFin n) ⟨1, h2⟩ ≠ 0 := by
  rw [(singleBlockFManifold n U).isRegularAt_iff_isCyclicVector
      (singleBlockUnit_isIdentitySection n U)]
  let eqv := tangentOpenEuclEquiv x
  let L := ((singleBlockFManifold n U).bundleMul x (singleBlockEuler n U x)).toLinearMap
  have hconj : eqv.conj L = singleBlockShiftOp n (x : EuclFin n) := singleBlock_bundleMul_eq_conj x
  rw [← eqv.isCyclicVector_conj_iff (f := L) (v := singleBlockUnit n U x), hconj]
  let e₀ : EuclFin n := eqv (singleBlockUnit n U x)
  have he₀ : ∀ i : Fin n, e₀ i = if i.1 = 0 then 1 else 0 := fun i ↦ by
    rw [show e₀ = eqv (singleBlockUnit n U x) from rfl, tangentOpenEuclEquiv_apply,
      ← compFun_apply (singleBlockUnit n U) i x, compFun_singleBlockUnit]
    split_ifs <;> rfl
  let S := singleBlockShiftOp n (x : EuclFin n)
  let T : Module.End ℝ (EuclFin n) := S - (x : EuclFin n) ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n))
  refine ⟨fun hCyc h2 hx1 ↦ ?_, fun hx1 ↦ ?_⟩
  · have hsub :
        S.krylovSubmodule e₀ ≤ LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨1, h2⟩ : Fin n)) := by
      have hT_sub : T.krylovSubmodule e₀ ≤
          LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨1, h2⟩ : Fin n)) := by
        rw [Module.End.krylovSubmodule_def, Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]; change (((T ^ m) e₀) (⟨1, h2⟩ : Fin n)) = 0
        rcases m with _ | m
        · simp [he₀]
        · rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · subst hm0
            have h := singleBlockShiftOp_sub_smul_pow_basis_zero n hn (x : EuclFin n) h2 e₀ he₀
              1 ⟨1, h2⟩ h2
            rw [ite_eq_left rfl, hx1, zero_pow one_ne_zero] at h; simpa [T, S] using h
          · exact singleBlockShiftOp_sub_smul_pow_coord n hn (x : EuclFin n) e₀ (m + 1) ⟨1, h2⟩
              (by dsimp; omega)
      have hS_le : S.krylovSubmodule e₀ ≤ T.krylovSubmodule e₀ := by
        rw [Module.End.krylovSubmodule_def, Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        have hcomm : Commute T ((x : EuclFin n) ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n))) := by
          rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right _ _
        have hS_eq : S = T + (x : EuclFin n) ⟨0, hn⟩ • (1 : Module.End ℝ (EuclFin n)) := by
          dsimp [T]; abel
        change (S ^ m) e₀ ∈ T.krylovSubmodule e₀
        rw [hS_eq, hcomm.add_pow, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        rw [mul_apply_eq_comp, mul_apply_eq_comp, _root_.smul_pow, one_pow, LinearMap.smul_apply,
          one_apply_eq_self, map_smul]
        refine Submodule.smul_mem _ _ ?_
        rw [natCast_apply_eq_smul, map_nsmul]
        exact nsmul_mem (Module.End.pow_apply_mem_krylovSubmodule _ _ _) _
      exact hS_le.trans hT_sub
    rw [(Module.End.isCyclicVector_def S e₀).1 hCyc] at hsub
    have hmem : EuclideanSpace.basisFun (Fin n) ℝ ⟨1, h2⟩ ∈
        LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨1, h2⟩ : Fin n)) := hsub Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change (EuclideanSpace.basisFun (Fin n) ℝ ⟨1, h2⟩) (⟨1, h2⟩ : Fin n) = 0 at hmem
    rw [EuclideanSpace.basisFun_apply, PiLp.single_eq_same] at hmem; exact one_ne_zero hmem
  · have hann := singleBlockShiftOp_krylovAnnihilator hn (x : EuclFin n) e₀ he₀ hx1
    have hfin : Module.finrank ℝ (S.krylovSubmodule e₀) = Module.finrank ℝ (EuclFin n) := by
      rw [← (S.krylovQuotientEquiv e₀).finrank_eq,
        ((Submodule.quotEquivOfEq _ _ hann).restrictScalars ℝ).finrank_eq,
        _root_.finrank_quotient_span_eq_natDegree, natDegree_pow, natDegree_X_sub_C, mul_one,
        finrank_euclideanSpace_fin]
    exact (Module.End.isCyclicVector_def S e₀).2 (Submodule.eq_top_of_finrank_eq hfin)

/-- On `singleBlockFManifold 0 U`, every point is trivially regular (`T_x U = 0`). -/
theorem singleBlock_isRegularAt_zero (U : Opens (EuclFin 0)) (x : U) :
    (singleBlockFManifold 0 U).IsRegularAt (singleBlockEuler 0 U) x := by
  rw [(singleBlockFManifold 0 U).isRegularAt_iff_isCyclicVector
    (singleBlockUnit_isIdentitySection 0 U)]
  rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]; intro v _
  have hsub : Subsingleton (TangentSpace (IEuclFin 0) x) :=
    inferInstanceAs (Subsingleton (EuclFin 0))
  rw [hsub.elim v (singleBlockUnit 0 U x)]; exact Submodule.subset_span ⟨0, by simp⟩

/-- Open regularity locus inside `U ⊆ EuclideanSpace ℝ (Fin n)` where the subdiagonal coordinate
`x₁` (when `1 < n`) is nonzero. -/
def singleBlockRegularLocus (n : ℕ) (U : Opens (EuclFin n)) : Opens (EuclFin n) where
  carrier := {x ∈ (U : Set (EuclFin n)) | ∀ h2 : 1 < n, x ⟨1, h2⟩ ≠ 0}
  is_open' := by
    by_cases h2 : 1 < n
    · have heq : {x ∈ (U : Set (EuclFin n)) | ∀ h2 : 1 < n, x ⟨1, h2⟩ ≠ 0} =
          (U : Set (EuclFin n)) ∩ {x : EuclFin n | x ⟨1, h2⟩ ≠ 0} := by ext x; simp [h2]
      rw [heq]; exact U.isOpen.inter
        (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, h2⟩ : Fin n)).continuous)
    · have heq : {x ∈ (U : Set (EuclFin n)) | ∀ h2 : 1 < n, x ⟨1, h2⟩ ≠ 0} =
          (U : Set (EuclFin n)) := by ext x; simp [h2]
      rw [heq]; exact U.isOpen

/-- If the subdiagonal coordinate `x₁` (for `1 < n`) vanishes nowhere on `U`, then
`(singleBlockFManifold n U, singleBlockEuler n U)` is everywhere regular on `U`. -/
theorem singleBlock_isRegular_of_ne_zero {n : ℕ} (U : Opens (EuclFin n))
    (hU : ∀ x : U, ∀ h2 : 1 < n, (x : EuclFin n) ⟨1, h2⟩ ≠ 0) :
    (singleBlockFManifold n U).IsRegular (singleBlockEuler n U) := by
  rw [FManifold.isRegular_iff]; intro x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact singleBlock_isRegularAt_zero U x
  · exact (singleBlock_isRegularAt_iff hn U x).2 (hU x)

/-- On every open domain `U ⊆ EuclideanSpace ℝ (Fin n)`, `(singleBlockFManifold n U,
singleBlockEuler n U)` is generically regular. -/
theorem singleBlock_isGenericallyRegular (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).IsGenericallyRegular (singleBlockEuler n U) := by
  rw [isGenericallyRegular_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : {x : U | (singleBlockFManifold 0 U).IsRegularAt (singleBlockEuler 0 U) x} =
        Set.univ := Set.eq_univ_of_forall (singleBlock_isRegularAt_zero U)
    rw [huniv, interior_univ]; exact dense_univ
  · have hset : {x : U | (singleBlockFManifold n U).IsRegularAt (singleBlockEuler n U) x} =
        {x : U | ∀ h2 : 1 < n, (x : EuclFin n) ⟨1, h2⟩ ≠ 0} :=
      Set.ext (singleBlock_isRegularAt_iff hn U)
    rw [hset]
    by_cases h2 : 1 < n
    · have hopen : IsOpen {x : U | (x : EuclFin n) ⟨1, h2⟩ ≠ 0} := isOpen_ne.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) (⟨1, h2⟩ : Fin n)).continuous.comp continuous_subtype_val)
      have heq : {x : U | ∀ h2 : 1 < n, (x : EuclFin n) ⟨1, h2⟩ ≠ 0} =
          {x : U | (x : EuclFin n) ⟨1, h2⟩ ≠ 0} := by ext x; simp [h2]
      rw [heq, hopen.interior_eq, Metric.dense_iff]; intro x ε hε
      by_cases hx : (x : EuclFin n) ⟨1, h2⟩ ≠ 0
      · exact ⟨x, Metric.mem_ball_self hε, hx⟩
      · push Not at hx
        obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.1 U.isOpen (x : EuclFin n) x.2
        let r := min (ε / 2) (δ / 2); have hrpos : 0 < r := lt_min (half_pos hε) (half_pos hδpos)
        let y_vec : EuclFin n := (x : EuclFin n) + r • EuclideanSpace.single (⟨1, h2⟩ : Fin n) 1
        have hdist_y : dist y_vec (x : EuclFin n) = r := by
          dsimp [y_vec]; rw [add_comm, dist_add_self_left, norm_smul,
            Real.norm_of_nonneg hrpos.le, PiLp.norm_single, norm_one, mul_one]
        have hyU : y_vec ∈ U := hδU (by
          rw [Metric.mem_ball, hdist_y]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδpos))
        refine ⟨⟨y_vec, hyU⟩, ?_, ?_⟩
        · change dist y_vec (x : EuclFin n) < ε
          rw [hdist_y]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        · have hy_val : y_vec ⟨1, h2⟩ = r := by
            dsimp [y_vec]
            change (x : EuclFin n) ⟨1, h2⟩ +
              r * (Pi.single (⟨1, h2⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) ⟨1, h2⟩ = r
            rw [Pi.single_eq_same, hx, zero_add, mul_one]
          change y_vec ⟨1, h2⟩ ≠ 0; rw [hy_val]; exact hrpos.ne'
    · have heq : {x : U | ∀ h2 : 1 < n, (x : EuclFin n) ⟨1, h2⟩ ≠ 0} = Set.univ := by
        ext x; simp [h2]
      rw [heq, interior_univ]; exact dense_univ

end SingleBlockFManifold

end Papers.arxiv_2407_06368
