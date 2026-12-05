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

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2407_06368.SingleBlockModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Dual Multiplication Basis, Weak-Eventual Identities, and Nijenhuis Brackets

Dual multiplication structure constants in canonical coordinates, the Krylov vector field sequence
`v_i = E_sec ∘ α^i` (`0`-indexed) and its `v_2`-parametrized dual frame, weak-eventual identities
on a single Jordan block, vanishing Nijenhuis torsion of `α ∘ -`, and the two-parameter Nijenhuis
power-bracket formulas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.compFun_singleBlock_dualMul_coordField`,
  `Papers.arxiv_2407_06368.singleBlock_dualMul_coordField`:
  explicit dual multiplication `(∂_j * ∂_k)^i = (E_sec⁻¹)^{i - j - k}` in canonical coordinates.
* `Papers.arxiv_2407_06368.singleBlockKrylovField`,
  `Papers.arxiv_2407_06368.singleBlockDualFrame`,
  `Papers.arxiv_2407_06368.singleBlockKrylovField_dualUnit`,
  `Papers.arxiv_2407_06368.singleBlockKrylovField_dualMul`:
  Krylov fields `E_sec ∘ α^i`, dual frame parametrized by `v_2`, and dual multiplication law
  `v_i * v_j = v_{i + j}`.
* `Papers.arxiv_2407_06368.compFun_singleBlockKrylovField_eq_zero_of_lt`,
  `Papers.arxiv_2407_06368.compFun_singleBlockKrylovField_diag`,
  `Papers.arxiv_2407_06368.singleBlockKrylovField_eq_zero_of_ge`:
  lower-triangular support, diagonal entries `E_sec^0 · (α^1)^i`, and nilpotency for `i ≥ n`.
* `Papers.arxiv_2407_06368.singleBlockRegPosDomain3`,
  `Papers.arxiv_2407_06368.lemma2_6_basis_counterexample`,
  `Papers.arxiv_2407_06368.singleBlockKrylovField_linearIndependent_iff`,
  `Papers.arxiv_2407_06368.singleBlockKrylovField_span_eq_top_iff`,
  `Papers.arxiv_2407_06368.singleBlockKrylovBasis`:
  3D regular counterexample when the subdiagonal component `α^1` vanishes and sharp repaired
  pointwise basis criterion `α^1(x) ≠ 0` (for `1 < n`).
* `Papers.arxiv_2407_06368.IsSingleBlockWeakEventualIdentity`,
  `Papers.arxiv_2407_06368.singleBlock_nijenhuisTorsion_mulEnd_eq_zero`,
  `Papers.arxiv_2407_06368.singleBlock_bracket_mul_powSection`,
  `Papers.arxiv_2407_06368.singleBlock_bracket_krylovField`,
  `Papers.arxiv_2407_06368.singleBlock_mlieBracket_krylovField_eq_zero`:
  weak-eventual identities, Nijenhuis endomorphism theorem, power-bracket formula, and commuting
  Krylov frames.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 2.2 (`Vector fields
  preserving the dual structure`, lines 440–480, Lemma 2.6 `\label{alphaprop1}`) and Section 2.3
  (`Coordinates preserving the dual structure`, lines 483–544, Definition 2.7, Proposition 2.8,
  Proposition 2.9, and Krylov commutator corollary).

## Formalization Notes

* In `arXiv:2407.06368v1`, Section 2.2, Lemma 2.6 (`main.tex` lines 463–469), the statement that
  `α = ∑_{i ≥ 2} α^i ∂_i` (`compFun α 0 = 0` in `0`-based coordinates) suffices for
  `{v_i}_{i=1,…,n}` to form a basis of the Jordan block omits the nonvanishing condition on the
  subdiagonal component (`α^2 ≠ 0` in `1`-based coordinates, i.e. `compFun α 1 x ≠ 0` when
  `1 < n`). `lemma2_6_basis_counterexample` exhibits a nonzero `α = ∂_2` (`0`-based) on the
  nonempty everywhere-regular `3`-dimensional domain `{x | 0 < x_0 ∧ 0 < x_1}` with Manin eventual
  identity `singleBlockEuler 3` for which `v_2 = 0`, and
  `singleBlockKrylovField_linearIndependent_iff` proves the sharp necessary and sufficient
  condition.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_06368

open Bundle FiberBundle Manifold TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

local notation "EuclFin" n => EuclideanSpace ℝ (Fin n)
local notation "IEuclFin" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "VF(" n ", " U ")" =>
  Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯
local notation "sbPow(" n ", " U ", " α ", " k ")" =>
  CommAssocAlgebroid.powSection (FManifold.toCommAssocAlgebroid (singleBlockFManifold n U))
    (singleBlockUnit n U) α k
local notation "sbBr(" n ", " U ")" => LieAlgebroid.bracket (LieAlgebroid.tangent (IEuclFin n) U)

/-! ### Dual Multiplication Structure Constants in Canonical Coordinates -/

section DualStructureConstants

/-- Explicit coordinate component formula for the dual product `∂_j * ∂_k` twisted by
`singleBlockInv hn hE` on `singleBlockFManifold n U`. -/
theorem compFun_singleBlock_dualMul_coordField {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (j k i : Fin n) :
    compFun (((singleBlockFManifold n U).toCommAssocAlgebroid.twist (singleBlockInv hn hE)).mul
      (coordField U j) (coordField U k)) i =
      if h : j.1 + k.1 ≤ i.1 then
        compFun (singleBlockInv hn hE) ⟨i.1 - j.1 - k.1, by omega⟩
      else 0 := by
  rw [CommAssocAlgebroid.twist_mul, singleBlockFManifold_mul_coordField]
  split_ifs with hlt hle hle'
  · rw [compFun_singleBlock_mul, Finset.sum_eq_single (⟨j.1 + k.1, hlt⟩ : Fin n)]
    · rw [Finset.sum_eq_single (⟨i.1 - j.1 - k.1, by omega⟩ : Fin n)]
      · have hsum : (⟨j.1 + k.1, hlt⟩ : Fin n).1 +
            (⟨i.1 - j.1 - k.1, by omega⟩ : Fin n).1 = i.1 := by dsimp; omega
        rw [ite_eq_left_iff.2 fun h ↦ absurd hsum h, compFun_coordField_self, one_mul]
      · intro t _ ht
        exact ite_eq_right_iff.2 fun hsum ↦ absurd (Fin.ext (by dsimp at hsum ⊢; omega)) ht
      · intro ht; exact absurd (Finset.mem_univ _) ht
    · intro s _ hs; refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [compFun_coordField_of_ne U hs, zero_mul, ite_self]
    · intro hs; exact absurd (Finset.mem_univ _) hs
  · rw [compFun_singleBlock_mul]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦
      ite_eq_right_iff.2 fun hsum ↦ ?_
    have hs_ne : s ≠ ⟨j.1 + k.1, hlt⟩ := fun hs_eq ↦
      hle (by have hval := congrArg Fin.val hs_eq; dsimp at hval; omega)
    rw [compFun_coordField_of_ne U hs_ne, zero_mul]
  · exact absurd (lt_of_le_of_lt hle' i.2) hlt
  · rw [map_zero, LinearMap.zero_apply, compFun_zero]

/-- Coordinate frame expansion of the dual product `∂_j * ∂_k` twisted by `singleBlockInv hn hE`
on `singleBlockFManifold n U`. -/
theorem singleBlock_dualMul_coordField {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (j k : Fin n) :
    ((singleBlockFManifold n U).toCommAssocAlgebroid.twist (singleBlockInv hn hE)).mul
        (coordField U j) (coordField U k) =
      ∑ i : Fin n,
        (if h : j.1 + k.1 ≤ i.1 then compFun (singleBlockInv hn hE) ⟨i.1 - j.1 - k.1, by omega⟩
        else 0) • coordField U i := by
  conv_lhs => rw [← sum_compFun_smul_coordField
    (((singleBlockFManifold n U).toCommAssocAlgebroid.twist (singleBlockInv hn hE)).mul
      (coordField U j) (coordField U k))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [compFun_singleBlock_dualMul_coordField hn hE j k i]

/-- Coordinate component formula for `∂_j * ∂_k` on the dual `F`-manifold associated to an
eventual identity `E_sec` on `singleBlockFManifold n U`. -/
theorem compFun_singleBlock_dualFManifold_mul_coordField {n : ℕ} {U : Opens (EuclFin n)}
    (hn : 0 < n) {E_sec : VF(n, U)}
    (hPs : (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U) E_sec)
    (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (j k i : Fin n) :
    compFun (((singleBlockFManifold n U).dualFManifold (singleBlockUnit_isIdentitySection n U) hPs
      (singleBlockInv_mul hn hE)).mul (coordField U j) (coordField U k)) i =
      if h : j.1 + k.1 ≤ i.1 then compFun (singleBlockInv hn hE) ⟨i.1 - j.1 - k.1, by omega⟩
      else 0 :=
  (congrArg (fun C ↦ compFun (C.mul (coordField U j) (coordField U k)) i)
    ((singleBlockFManifold n U).dualFManifold_toCommAssocAlgebroid
      (singleBlockUnit_isIdentitySection n U) hPs (singleBlockInv_mul hn hE))).trans
    (compFun_singleBlock_dualMul_coordField hn hE j k i)

end DualStructureConstants

/-! ### Krylov Vector Fields, Dual Frame, Triangularity, and Repaired Basis Criterion -/

section KrylovBasis

/-- The `i`-th Krylov vector field `v_i = E_sec ∘ α^i` (`0`-indexed) on `singleBlockFManifold n U`.
-/
def singleBlockKrylovField {n : ℕ} {U : Opens (EuclFin n)} (E_sec α : VF(n, U)) (i : ℕ) :
    VF(n, U) :=
  (singleBlockFManifold n U).mul E_sec sbPow(n, U, α, i)

/-- Definitional unfolding of `singleBlockKrylovField`. -/
theorem singleBlockKrylovField_def {n : ℕ} {U : Opens (EuclFin n)} (E_sec α : VF(n, U)) (i : ℕ) :
    singleBlockKrylovField E_sec α i = (singleBlockFManifold n U).mul E_sec sbPow(n, U, α, i) :=
  (rfl)

/-- Zeroth Krylov vector field `v_0 = E_sec`. -/
@[simp]
theorem singleBlockKrylovField_zero {n : ℕ} {U : Opens (EuclFin n)} (E_sec α : VF(n, U)) :
    singleBlockKrylovField E_sec α 0 = E_sec := by
  rw [singleBlockKrylovField_def, CommAssocAlgebroid.powSection_zero,
    (singleBlockUnit_isIdentitySection n U).mul_right]

/-- First Krylov vector field `v_1 = E_sec ∘ α`. -/
@[simp]
theorem singleBlockKrylovField_one {n : ℕ} {U : Opens (EuclFin n)} (E_sec α : VF(n, U)) :
    singleBlockKrylovField E_sec α 1 = (singleBlockFManifold n U).mul E_sec α := by
  rw [singleBlockKrylovField_def, (singleBlockUnit_isIdentitySection n U).powSection_one]

/-- Multiplicative step `v_{i + 1} = v_i ∘ α` for `singleBlockKrylovField`. -/
theorem singleBlockKrylovField_succ {n : ℕ} {U : Opens (EuclFin n)} (E_sec α : VF(n, U)) (i : ℕ) :
    singleBlockKrylovField E_sec α (i + 1) =
      (singleBlockFManifold n U).mul (singleBlockKrylovField E_sec α i) α := by
  rw [singleBlockKrylovField_def, singleBlockKrylovField_def, CommAssocAlgebroid.powSection_succ,
    ← (singleBlockFManifold n U).mul_assoc]

private theorem restrictVectorField_singleBlock_powSection {n : ℕ} {V U : Opens (EuclFin n)}
    (hVU : V ≤ U) (α : VF(n, U)) (i : ℕ) :
    restrictVectorField hVU sbPow(n, U, α, i) = sbPow(n, V, restrictVectorField hVU α, i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [CommAssocAlgebroid.powSection_succ, CommAssocAlgebroid.powSection_succ, ← ih]
    exact restrictVectorField_singleBlock_mul hVU _ α

/-- Open-domain restriction commutes with `singleBlockKrylovField`. -/
@[simp]
theorem restrictVectorField_singleBlockKrylovField {n : ℕ} {V U : Opens (EuclFin n)} (hVU : V ≤ U)
    (E_sec α : VF(n, U)) (i : ℕ) :
    restrictVectorField hVU (singleBlockKrylovField E_sec α i) =
      singleBlockKrylovField (restrictVectorField hVU E_sec) (restrictVectorField hVU α) i := by
  rw [singleBlockKrylovField_def, singleBlockKrylovField_def, restrictVectorField_singleBlock_mul,
    restrictVectorField_singleBlock_powSection]

/-- Dual Krylov frame `v_i = E_sec ∘ (E_sec⁻¹ ∘ v₂)^i` (`i : Fin n`) parametrized by an invertible
section `E_sec` and second frame vector `v₂`. -/
def singleBlockDualFrame {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n) {E_sec : VF(n, U)}
    (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (v₂ : VF(n, U)) (i : Fin n) : VF(n, U) :=
  singleBlockKrylovField E_sec ((singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂) i.1

/-- Definitional unfolding of `singleBlockDualFrame`. -/
theorem singleBlockDualFrame_def {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n) {E_sec : VF(n, U)}
    (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (v₂ : VF(n, U)) (i : Fin n) :
    singleBlockDualFrame hn hE v₂ i =
      singleBlockKrylovField E_sec ((singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂) i.1 :=
  (rfl)

/-- Initial element `i = 0` of `singleBlockDualFrame` equals `E_sec`. -/
@[simp]
theorem singleBlockDualFrame_zero {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n) {E_sec : VF(n, U)}
    (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (v₂ : VF(n, U)) :
    singleBlockDualFrame hn hE v₂ ⟨0, hn⟩ = E_sec := by
  rw [singleBlockDualFrame_def, Fin.val_mk, singleBlockKrylovField_zero]

/-- Subdiagonal element `i = 1` (`1 < n`) of `singleBlockDualFrame` recovers `v₂`. -/
@[simp]
theorem singleBlockDualFrame_one {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n) (h2 : 1 < n)
    {E_sec : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (v₂ : VF(n, U)) :
    singleBlockDualFrame hn hE v₂ ⟨1, h2⟩ = v₂ := by
  rw [singleBlockDualFrame_def, Fin.val_mk, singleBlockKrylovField_one,
    ← (singleBlockFManifold n U).mul_assoc, mul_singleBlockInv hn hE,
    (singleBlockUnit_isIdentitySection n U).mul_left]

/-- `singleBlockKrylovField E_sec α 0` (`= E_sec`) is the multiplicative unit of the dual product
twisted by `singleBlockInv hn hE`. -/
theorem singleBlockKrylovField_dualUnit {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (α : VF(n, U)) :
    ((singleBlockFManifold n U).toCommAssocAlgebroid.twist
      (singleBlockInv hn hE)).IsIdentitySection (singleBlockKrylovField E_sec α 0) := by
  rw [singleBlockKrylovField_zero]
  exact (singleBlockUnit_isIdentitySection n U).twist_inv_isIdentitySection
    (singleBlockInv_mul hn hE)

/-- Dual multiplication law `v_i * v_j = v_{i + j}` (`0`-indexed) for `singleBlockKrylovField`. -/
theorem singleBlockKrylovField_dualMul {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (α : VF(n, U)) (i j : ℕ) :
    ((singleBlockFManifold n U).toCommAssocAlgebroid.twist (singleBlockInv hn hE)).mul
        (singleBlockKrylovField E_sec α i) (singleBlockKrylovField E_sec α j) =
      singleBlockKrylovField E_sec α (i + j) :=
  (singleBlockUnit_isIdentitySection n U).twist_mul_powSection (singleBlockInv_mul hn hE) α i j

private theorem compFun_powSection_eq_zero_of_lt {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {α : VF(n, U)} (hα0 : compFun α ⟨0, hn⟩ = 0) :
    ∀ (i : ℕ) (r : Fin n), r.1 < i → compFun sbPow(n, U, α, i) r = 0
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | i + 1, r, hr => by
    rw [CommAssocAlgebroid.powSection_succ, compFun_singleBlock_mul]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun hs ↦ ?_
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hk : k = ⟨0, hn⟩ := Fin.ext hk0; rw [hk, hα0, mul_zero]
    · rw [compFun_powSection_eq_zero_of_lt hn hα0 i j (by omega), zero_mul]

/-- Lower-triangular support of `singleBlockKrylovField`: when `compFun α 0 = 0`, the `r`-th
component of `v_i = E_sec ∘ α^i` vanishes for all `r < i`. -/
theorem compFun_singleBlockKrylovField_eq_zero_of_lt {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {α : VF(n, U)} (hα0 : compFun α ⟨0, hn⟩ = 0) (E_sec : VF(n, U)) (i : ℕ) (r : Fin n)
    (hr : r.1 < i) : compFun (singleBlockKrylovField E_sec α i) r = 0 := by
  rw [singleBlockKrylovField_def, compFun_singleBlock_mul]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun hsum ↦ ?_
  rw [compFun_powSection_eq_zero_of_lt hn hα0 i k (by omega), mul_zero]

private theorem compFun_powSection_diag {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n) (h2 : 1 < n)
    {α : VF(n, U)} (hα0 : compFun α ⟨0, hn⟩ = 0) :
    ∀ (k : ℕ) (hk : k < n), compFun sbPow(n, U, α, k) ⟨k, hk⟩ = (compFun α ⟨1, h2⟩) ^ k
  | 0, _ => by rw [CommAssocAlgebroid.powSection_zero, compFun_singleBlockUnit, pow_zero]; simp
  | k + 1, hk => by
    rw [CommAssocAlgebroid.powSection_succ, compFun_singleBlock_mul,
      Finset.sum_eq_single (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n)]
    · rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin n)]
      · simp only [↓reduceIte, pow_succ]
        rw [compFun_powSection_diag hn h2 hα0 k (Nat.lt_of_succ_lt hk)]
      · intro m _ hm
        refine ite_eq_right_iff.2 fun hsum ↦ absurd (Fin.ext ?_) hm
        have hsum' : k + m.1 = k + 1 := hsum; dsimp; omega
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro j _ hj
      refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.2 fun hsum ↦ ?_
      have hsum' : j.1 + m.1 = k + 1 := hsum
      rcases lt_or_gt_of_ne (fun h : j.1 = k ↦ hj (Fin.ext h)) with hjlt | hjgt
      · rw [compFun_powSection_eq_zero_of_lt hn hα0 k j hjlt, zero_mul]
      · have hm0 : m = ⟨0, hn⟩ := Fin.ext (by dsimp; omega); rw [hm0, hα0, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ _) hj

private theorem compFun_singleBlockKrylovField_diag_aux {n : ℕ} {U : Opens (EuclFin n)}
    (hn : 0 < n) {α : VF(n, U)} (hα0 : compFun α ⟨0, hn⟩ = 0) (E_sec : VF(n, U)) (i : Fin n) :
    compFun (singleBlockKrylovField E_sec α i.1) i =
      compFun E_sec ⟨0, hn⟩ * compFun sbPow(n, U, α, i.1) i := by
  rw [singleBlockKrylovField_def, compFun_singleBlock_mul, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      refine ite_eq_right_iff.2 fun hsum ↦ absurd (Fin.ext ?_) hk
      have hsum' : 0 + k.1 = i.1 := hsum; omega
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun hsum ↦ ?_
    have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
    rw [compFun_powSection_eq_zero_of_lt hn hα0 i.1 k (by omega), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ _) hj

/-- Diagonal entry formula `(v_i)^i = E_sec^0 · (α^1)^i` (`1 < n`) for `singleBlockKrylovField`
when `compFun α 0 = 0`. -/
theorem compFun_singleBlockKrylovField_diag {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    (h2 : 1 < n) {α : VF(n, U)} (hα0 : compFun α ⟨0, hn⟩ = 0) (E_sec : VF(n, U)) (i : Fin n) :
    compFun (singleBlockKrylovField E_sec α i.1) i =
      compFun E_sec ⟨0, hn⟩ * (compFun α ⟨1, h2⟩) ^ i.1 := by
  rw [compFun_singleBlockKrylovField_diag_aux hn hα0 E_sec i,
    compFun_powSection_diag hn h2 hα0 i.1 i.2]

/-- Nilpotency of `singleBlockKrylovField`: when `compFun α 0 = 0`, `v_i = 0` for all `i ≥ n`. -/
theorem singleBlockKrylovField_eq_zero_of_ge {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {α : VF(n, U)} (hα0 : compFun α ⟨0, hn⟩ = 0) (E_sec : VF(n, U)) {i : ℕ} (hi : n ≤ i) :
    singleBlockKrylovField E_sec α i = 0 := by
  rw [coordSection_ext_iff]; intro r; rw [compFun_zero]
  exact compFun_singleBlockKrylovField_eq_zero_of_lt hn hα0 E_sec i r (lt_of_lt_of_le r.2 hi)

/-- Open positive-leading-and-subdiagonal domain `{x ∈ ℝ^3 | 0 < x_0 ∧ 0 < x_1}` on which the
`3`-dimensional single-block `F`-manifold is everywhere regular and `singleBlockEuler 3` is a
Manin eventual identity. -/
def singleBlockRegPosDomain3 : Opens (EuclFin 3) where
  carrier := {x : EuclFin 3 | 0 < x 0 ∧ 0 < x 1}
  is_open' :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)

/-- Concrete `3`-dimensional counterexample on `singleBlockRegPosDomain3`: `singleBlockEuler 3` is
everywhere regular and a Manin eventual identity, and `α = ∂_2` (`0`-indexed) is nonzero with
`compFun α 0 = 0`, yet `v_2 = E ∘ α^2 = 0`, so `{v_0(x), v_1(x), v_2(x)}` is linearly dependent at
every point `x`. -/
theorem lemma2_6_basis_counterexample :
    let U₃ := singleBlockRegPosDomain3
    let E₃ := singleBlockEuler 3 U₃
    let α := coordField U₃ (2 : Fin 3)
    Nonempty U₃ ∧ (singleBlockFManifold 3 U₃).IsRegular E₃ ∧
      (singleBlockFManifold 3 U₃).IsManinEventualIdentity (singleBlockUnit 3 U₃) E₃ ∧
      α ≠ 0 ∧ compFun α (0 : Fin 3) = 0 ∧ singleBlockKrylovField E₃ α 2 = 0 ∧
      ∀ x : U₃, ¬ LinearIndependent ℝ (fun i : Fin 3 ↦ singleBlockKrylovField E₃ α i.1 x) := by
  let U₃ := singleBlockRegPosDomain3
  let E₃ := singleBlockEuler 3 U₃
  let α := coordField U₃ (2 : Fin 3)
  let p₀ : EuclFin 3 := EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (1 : Fin 3) 1
  have hp₀_mem : p₀ ∈ U₃ := by
    change 0 < p₀ 0 ∧ 0 < p₀ 1
    have h0 : p₀ 0 = 1 := by
      change (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 +
        (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = 1; simp
    have h1 : p₀ 1 = 1 := by
      change (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 +
        (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 1; simp
    rw [h0, h1]; exact ⟨zero_lt_one, zero_lt_one⟩
  have hInv : ∃ E_inv, (singleBlockFManifold 3 U₃).mul E_inv E₃ = singleBlockUnit 3 U₃ :=
    (singleBlock_exists_inv_iff (by decide : 0 < 3) E₃).2 fun x ↦ by
      rw [compFun_singleBlockEuler, coordFun_apply]; exact x.2.1.ne'
  have hManin : (singleBlockFManifold 3 U₃).IsManinEventualIdentity (singleBlockUnit 3 U₃) E₃ :=
    ((singleBlockFManifold 3 U₃).isManinEventualIdentity_iff_isEventualIdentity
      (singleBlockUnit_isIdentitySection 3 U₃)).2
      ((singleBlockEuler_isEulerField 3 U₃).isEventualIdentity
        (singleBlockUnit_isIdentitySection 3 U₃) hInv)
  have hα_ne : α ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 := congrArg (fun X ↦ compFun X (2 : Fin 3) ⟨p₀, hp₀_mem⟩) h0
    rwa [compFun_coordField_self, compFun_zero] at h1)
  have hv2 : singleBlockKrylovField E₃ α 2 = 0 := by
    rw [singleBlockKrylovField_succ E₃ α 1, singleBlockKrylovField_one,
      (singleBlockFManifold 3 U₃).mul_assoc, singleBlockFManifold_mul_coordField]
    split_ifs with hlt
    · exact absurd hlt (by decide)
    · rw [map_zero]
  refine ⟨⟨⟨p₀, hp₀_mem⟩⟩, singleBlock_isRegular_of_ne_zero U₃ fun x _ ↦ x.2.2.ne', hManin,
    hα_ne, compFun_coordField_of_ne U₃ (by decide), hv2, fun x hli ↦ ?_⟩
  have hne2 := hli.ne_zero (2 : Fin 3)
  change singleBlockKrylovField E₃ α 2 x ≠ 0 at hne2
  rw [hv2] at hne2; exact hne2 rfl

private theorem compFun_powSection_apply_eq_zero_of_lt_two_mul {n : ℕ} {U : Opens (EuclFin n)}
    (hn : 0 < n) (h2 : 1 < n) {α : VF(n, U)} (hα0 : compFun α ⟨0, hn⟩ = 0) {x : U}
    (hα1 : compFun α ⟨1, h2⟩ x = 0) :
    ∀ (i : ℕ) (r : Fin n), r.1 < 2 * i → compFun sbPow(n, U, α, i) r x = 0
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | i + 1, r, hr => by
    rw [CommAssocAlgebroid.powSection_succ, compFun_singleBlock_mul]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hsum : j.1 + k.1 = r.1
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hsum h, ContMDiffMap.coe_mul, Pi.mul_apply]
      by_cases hk2 : k.1 < 2
      · interval_cases hk_val : k.1
        · have hk : k = ⟨0, hn⟩ := Fin.ext hk_val; rw [hk, hα0]; simp
        · have hk : k = ⟨1, h2⟩ := Fin.ext hk_val; rw [hk, hα1, mul_zero]
      · rw [compFun_powSection_apply_eq_zero_of_lt_two_mul hn h2 hα0 hα1 i j (by omega), zero_mul]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hsum]; rfl

/-- Sharp pointwise linear independence criterion for the Krylov fields `v_i = E_sec ∘ α^i`
(`i : Fin n`) when `E_sec` is invertible and `compFun α 0 = 0`: `{v_i(x)}_{i < n}` is linearly
independent iff the subdiagonal component `compFun α 1 x` is nonzero (vacuously true when `n = 1`).
-/
theorem singleBlockKrylovField_linearIndependent_iff {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec α : VF(n, U)} (hE : ∀ y : U, compFun E_sec ⟨0, hn⟩ y ≠ 0)
    (hα0 : compFun α ⟨0, hn⟩ = 0) (x : U) :
    LinearIndependent ℝ (fun i : Fin n ↦ singleBlockKrylovField E_sec α i.1 x) ↔
      ∀ h2 : 1 < n, compFun α ⟨1, h2⟩ x ≠ 0 := by
  refine ⟨fun hli h2 hα1 ↦ ?_, fun hα1 ↦ ?_⟩
  · let i₀ : Fin n := ⟨n - 1, by omega⟩
    refine hli.ne_zero i₀ ((tangentOpenEuclEquiv x).injective ?_)
    rw [map_zero]; ext r
    rw [tangentOpenEuclEquiv_apply, ← compFun_apply, singleBlockKrylovField_def,
      compFun_singleBlock_mul]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hsum : j.1 + k.1 = r.1
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hsum h, ContMDiffMap.coe_mul, Pi.mul_apply]
      have hk : k.1 < 2 * i₀.1 := by dsimp [i₀]; omega
      rw [compFun_powSection_apply_eq_zero_of_lt_two_mul hn h2 hα0 hα1 i₀.1 k hk, mul_zero]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hsum]; rfl
  · rw [Fintype.linearIndependent_iff]; intro c hc
    have hcoord (r : Fin n) :
        ∑ i : Fin n, c i * compFun (singleBlockKrylovField E_sec α i.1) r x = 0 := by
      let φ : TangentSpace (IEuclFin n) x →ₗ[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) r).toLinearMap.comp (tangentOpenEuclEquiv x).toLinearMap
      have hφ (X : VF(n, U)) : φ (X x) = compFun X r x := by
        dsimp [φ]; rw [tangentOpenEuclEquiv_apply, ← compFun_apply]
      simpa only [map_sum, map_smul, map_zero, smul_eq_mul, hφ] using congrArg φ hc
    have hdiag_ne (r : Fin n) : compFun (singleBlockKrylovField E_sec α r.1) r x ≠ 0 := by
      by_cases h2 : 1 < n
      · rw [compFun_singleBlockKrylovField_diag hn h2 hα0 E_sec r, ContMDiffMap.coe_mul,
          Pi.mul_apply, ContMDiffMap.coe_pow, Pi.pow_apply]
        exact mul_ne_zero (hE x) (pow_ne_zero r.1 (hα1 h2))
      · have hr : r = ⟨0, hn⟩ := Fin.ext (by omega)
        subst hr; rw [Fin.val_mk, singleBlockKrylovField_zero]; exact hE x
    have hstrong : ∀ m : ℕ, ∀ r : Fin n, r.1 = m → c r = 0 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro r hrm
        have hsum := hcoord r
        rw [Finset.sum_eq_single r] at hsum
        · exact (mul_eq_zero.1 hsum).resolve_right (hdiag_ne r)
        · intro i _ hir
          rcases lt_or_gt_of_ne (fun h : i.1 = r.1 ↦ hir (Fin.ext h)) with hilt | higt
          · rw [ih i.1 (hrm ▸ hilt) i rfl, zero_mul]
          · rw [compFun_singleBlockKrylovField_eq_zero_of_lt hn hα0 E_sec i.1 r higt]; simp
        · intro hr; exact absurd (Finset.mem_univ r) hr
    exact fun i ↦ hstrong i.1 i rfl

/-- Pointwise spanning criterion for the Krylov fields `v_i = E_sec ∘ α^i` (`i : Fin n`) when
`E_sec` is invertible and `compFun α 0 = 0`: `{v_i(x)}_{i < n}` spans `TangentSpace (IEuclFin n) x`
iff `compFun α 1 x ≠ 0` (for `1 < n`). -/
theorem singleBlockKrylovField_span_eq_top_iff {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec α : VF(n, U)} (hE : ∀ y : U, compFun E_sec ⟨0, hn⟩ y ≠ 0)
    (hα0 : compFun α ⟨0, hn⟩ = 0) (x : U) :
    Submodule.span ℝ (Set.range fun i : Fin n ↦ singleBlockKrylovField E_sec α i.1 x) = ⊤ ↔
      ∀ h2 : 1 < n, compFun α ⟨1, h2⟩ x ≠ 0 := by
  have hfin : Module.finrank ℝ (TangentSpace (IEuclFin n) x) = n :=
    (tangentOpenEuclEquiv x).finrank_eq.trans finrank_euclideanSpace_fin
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (IEuclFin n) x) :=
    (Fintype.card_fin n).trans hfin.symm
  rw [← singleBlockKrylovField_linearIndependent_iff hn hE hα0 x]
  refine ⟨fun hsp ↦ linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge hcard, fun hli ↦ ?_⟩
  have : FiniteDimensional ℝ (TangentSpace (IEuclFin n) x) :=
    (tangentOpenEuclEquiv x).symm.finiteDimensional
  exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hcard)

/-- Explicit `ℝ`-linear basis of `TangentSpace (IEuclFin n) x` formed by the Krylov vectors
`v_i(x) = (E_sec ∘ α^i)(x)` (`i : Fin n`) when `E_sec^0(x) ≠ 0`, `α^0 = 0`, and `α^1(x) ≠ 0`. -/
def singleBlockKrylovBasis {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n) {E_sec α : VF(n, U)}
    (hE : ∀ y : U, compFun E_sec ⟨0, hn⟩ y ≠ 0) (hα0 : compFun α ⟨0, hn⟩ = 0) (x : U)
    (hα1 : ∀ h2 : 1 < n, compFun α ⟨1, h2⟩ x ≠ 0) :
    Module.Basis (Fin n) ℝ (TangentSpace (IEuclFin n) x) :=
  Module.Basis.mk
    ((singleBlockKrylovField_linearIndependent_iff hn hE hα0 x).2 hα1)
    ((singleBlockKrylovField_span_eq_top_iff hn hE hα0 x).2 hα1).ge

/-- Evaluation of `singleBlockKrylovBasis` on index `i : Fin n`. -/
@[simp]
theorem singleBlockKrylovBasis_apply {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec α : VF(n, U)} (hE : ∀ y : U, compFun E_sec ⟨0, hn⟩ y ≠ 0)
    (hα0 : compFun α ⟨0, hn⟩ = 0) (x : U) (hα1 : ∀ h2 : 1 < n, compFun α ⟨1, h2⟩ x ≠ 0)
    (i : Fin n) :
    singleBlockKrylovBasis hn hE hα0 x hα1 i = singleBlockKrylovField E_sec α i.1 x :=
  Module.Basis.mk_apply _ _ i

end KrylovBasis

/-! ### Weak-Eventual Identities, Nijenhuis Endomorphisms, and Power-Bracket Identities -/

section WeakEventualAndBrackets

/-- Weak-eventual identity vector field on `singleBlockFManifold n U`: a smooth vector field
satisfying the David–Strachan Lie-derivative compatibility equation without requiring
invertibility. -/
def IsSingleBlockWeakEventualIdentity {n : ℕ} {U : Opens (EuclFin n)} (E_sec : VF(n, U)) : Prop :=
  (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U) E_sec

/-- Definitional unfolding of `IsSingleBlockWeakEventualIdentity`. -/
theorem isSingleBlockWeakEventualIdentity_def {n : ℕ} {U : Opens (EuclFin n)} (E_sec : VF(n, U)) :
    IsSingleBlockWeakEventualIdentity E_sec =
      (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U) E_sec :=
  (rfl)

/-- Logical characterization of `IsSingleBlockWeakEventualIdentity`. -/
@[simp, grind =]
theorem isSingleBlockWeakEventualIdentity_iff {n : ℕ} {U : Opens (EuclFin n)} (E_sec : VF(n, U)) :
    IsSingleBlockWeakEventualIdentity E_sec ↔
      (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U) E_sec :=
  Iff.rfl

private theorem isWeak_iff_tangent {n : ℕ} {U : Opens (EuclFin n)} (X : VF(n, U)) :
    IsSingleBlockWeakEventualIdentity X ↔
      (singleBlockFManifold n U).tangentFAlgebroid.IsPseudoeventualIdentity
        (singleBlockUnit n U) X :=
  (isSingleBlockWeakEventualIdentity_iff X).trans
    ((singleBlockFManifold n U).isPseudoeventualIdentity_iff _ X)

private theorem tangent_mul_eq (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).tangentFAlgebroid.mul = (singleBlockFManifold n U).mul :=
  congrArg CommAssocAlgebroid.mul (singleBlockFManifold n U).tangentFAlgebroid_toCommAssocAlgebroid

private theorem tangent_bracket_eq (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).tangentFAlgebroid.bracket = sbBr(n, U) :=
  congrArg LieAlgebroid.bracket (singleBlockFManifold n U).tangentFAlgebroid_toLieAlgebroid

private theorem tangent_powSection_eq (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).tangentFAlgebroid.powSection =
      (singleBlockFManifold n U).toCommAssocAlgebroid.powSection :=
  congrArg CommAssocAlgebroid.powSection
    (singleBlockFManifold n U).tangentFAlgebroid_toCommAssocAlgebroid

private theorem tangent_mulEnd_eq (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).tangentFAlgebroid.mulEnd =
      (singleBlockFManifold n U).toCommAssocAlgebroid.mulEnd :=
  congrArg CommAssocAlgebroid.mulEnd
    (singleBlockFManifold n U).tangentFAlgebroid_toCommAssocAlgebroid

private theorem singleBlockUnit_tangent_isIdentitySection (n : ℕ) (U : Opens (EuclFin n)) :
    (singleBlockFManifold n U).tangentFAlgebroid.IsIdentitySection (singleBlockUnit n U) := by
  rw [CommAssocAlgebroid.isIdentitySection_iff,
    (singleBlockFManifold n U).tangentFAlgebroid_toCommAssocAlgebroid]
  exact (singleBlockUnit_isIdentitySection n U).mul_left

/-- On `singleBlockFManifold n U` (`0 < n`), `E_sec` is an eventual identity iff it is a
weak-eventual identity and its leading component `compFun E_sec 0` vanishes nowhere on `U`. -/
theorem isEventualIdentity_iff_weak_and_inv {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    (E_sec : VF(n, U)) :
    (singleBlockFManifold n U).IsEventualIdentity (singleBlockUnit n U) E_sec ↔
      IsSingleBlockWeakEventualIdentity E_sec ∧ ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0 := by
  rw [FManifold.isEventualIdentity_iff, FAlgebroid.isEventualIdentity_iff,
    ← isWeak_iff_tangent, tangent_mul_eq]
  exact and_congr_right' (singleBlock_exists_inv_iff hn E_sec)

/-- The unit section `singleBlockUnit n U` is a weak-eventual identity. -/
theorem isSingleBlockWeakEventualIdentity_unit (n : ℕ) (U : Opens (EuclFin n)) :
    IsSingleBlockWeakEventualIdentity (singleBlockUnit n U) :=
  (isWeak_iff_tangent _).2 (singleBlockUnit_tangent_isIdentitySection n U).isPseudoeventualIdentity

/-- The Euler vector field `singleBlockEuler n U` is a weak-eventual identity. -/
theorem isSingleBlockWeakEventualIdentity_euler (n : ℕ) (U : Opens (EuclFin n)) :
    IsSingleBlockWeakEventualIdentity (singleBlockEuler n U) :=
  (singleBlockEuler_isEulerField n U).isPseudoeventualIdentity
    (singleBlockUnit_isIdentitySection n U)

/-- Closure of `IsSingleBlockWeakEventualIdentity` under addition. -/
theorem IsSingleBlockWeakEventualIdentity.add {n : ℕ} {U : Opens (EuclFin n)} {X Y : VF(n, U)}
    (hX : IsSingleBlockWeakEventualIdentity X) (hY : IsSingleBlockWeakEventualIdentity Y) :
    IsSingleBlockWeakEventualIdentity (X + Y) :=
  (isWeak_iff_tangent _).2 (((isWeak_iff_tangent _).1 hX).add ((isWeak_iff_tangent _).1 hY))

/-- Closure of `IsSingleBlockWeakEventualIdentity` under real scalar multiplication. -/
theorem IsSingleBlockWeakEventualIdentity.const_smul {n : ℕ} {U : Opens (EuclFin n)}
    {X : VF(n, U)} (hX : IsSingleBlockWeakEventualIdentity X) (c : ℝ) :
    IsSingleBlockWeakEventualIdentity (c • X) :=
  (isWeak_iff_tangent _).2 (((isWeak_iff_tangent _).1 hX).const_smul c)

/-- Closure of `IsSingleBlockWeakEventualIdentity` under `singleBlockFManifold` multiplication. -/
theorem IsSingleBlockWeakEventualIdentity.mul {n : ℕ} {U : Opens (EuclFin n)} {X Y : VF(n, U)}
    (hX : IsSingleBlockWeakEventualIdentity X) (hY : IsSingleBlockWeakEventualIdentity Y) :
    IsSingleBlockWeakEventualIdentity ((singleBlockFManifold n U).mul X Y) := by
  rw [isWeak_iff_tangent, ← tangent_mul_eq]
  exact ((isWeak_iff_tangent _).1 hX).mul (singleBlockUnit_tangent_isIdentitySection n U)
    ((isWeak_iff_tangent _).1 hY)

/-- Closure of `IsSingleBlockWeakEventualIdentity` under `powSection`. -/
theorem IsSingleBlockWeakEventualIdentity.powSection {n : ℕ} {U : Opens (EuclFin n)}
    {X : VF(n, U)} (hX : IsSingleBlockWeakEventualIdentity X) (k : ℕ) :
    IsSingleBlockWeakEventualIdentity sbPow(n, U, X, k) := by
  rw [isWeak_iff_tangent, ← tangent_powSection_eq]
  exact ((isWeak_iff_tangent _).1 hX).powSection (singleBlockUnit_tangent_isIdentitySection n U) k

/-- Closure of `IsSingleBlockWeakEventualIdentity` under Lie brackets of smooth vector fields. -/
theorem IsSingleBlockWeakEventualIdentity.bracket {n : ℕ} {U : Opens (EuclFin n)} {X Y : VF(n, U)}
    (hX : IsSingleBlockWeakEventualIdentity X) (hY : IsSingleBlockWeakEventualIdentity Y) :
    IsSingleBlockWeakEventualIdentity (sbBr(n, U) X Y) := by
  rw [isWeak_iff_tangent, ← tangent_bracket_eq]
  exact ((isWeak_iff_tangent _).1 hX).bracket (singleBlockUnit_tangent_isIdentitySection n U)
    ((isWeak_iff_tangent _).1 hY)

/-- If `E_sec` is an invertible weak-eventual identity (`E_sec^0(x) ≠ 0`) and `v₂` is a
weak-eventual identity, then `α = E_sec⁻¹ ∘ v₂` is a weak-eventual identity. -/
theorem isSingleBlockWeakEventualIdentity_inv_mul {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec)
    (hv₂ : IsSingleBlockWeakEventualIdentity v₂) :
    IsSingleBlockWeakEventualIdentity
      ((singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂) := by
  have hinv : (singleBlockFManifold n U).tangentFAlgebroid.mul (singleBlockInv hn hE) E_sec =
      singleBlockUnit n U := by rw [tangent_mul_eq]; exact singleBlockInv_mul hn hE
  have hinv_w : IsSingleBlockWeakEventualIdentity (singleBlockInv hn hE) :=
    (isWeak_iff_tangent _).2
      (((singleBlockFManifold n U).tangentFAlgebroid.isPseudoeventualIdentity_inv_iff
        (singleBlockUnit_tangent_isIdentitySection n U) hinv).2 ((isWeak_iff_tangent _).1 hEw))
  exact hinv_w.mul hv₂

/-- Equivalence between `v₂ = E_sec ∘ α` being a weak-eventual identity and `α` being a
weak-eventual identity when `E_sec` is an eventual identity. -/
theorem isSingleBlockWeakEventualIdentity_mul_iff {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec α : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec) :
    IsSingleBlockWeakEventualIdentity ((singleBlockFManifold n U).mul E_sec α) ↔
      IsSingleBlockWeakEventualIdentity α := by
  have hinv : (singleBlockFManifold n U).tangentFAlgebroid.mul (singleBlockInv hn hE) E_sec =
      singleBlockUnit n U := by rw [tangent_mul_eq]; exact singleBlockInv_mul hn hE
  rw [isWeak_iff_tangent, isWeak_iff_tangent, ← tangent_mul_eq]
  exact (singleBlockFManifold n U).tangentFAlgebroid.isPseudoeventualIdentity_mul_iff_of_inv
    (singleBlockUnit_tangent_isIdentitySection n U) hinv ((isWeak_iff_tangent _).1 hEw)

/-- Multiplication by any weak-eventual identity `α` on `singleBlockFManifold n U` has vanishing
Nijenhuis torsion with respect to the tangent Lie bracket. -/
theorem singleBlock_nijenhuisTorsion_mulEnd_eq_zero {n : ℕ} {U : Opens (EuclFin n)} {α : VF(n, U)}
    (hα : IsSingleBlockWeakEventualIdentity α) :
    LinearMap.nijenhuisTorsion sbBr(n, U)
      ((singleBlockFManifold n U).toCommAssocAlgebroid.mulEnd α) = 0 := by
  rw [← tangent_bracket_eq, ← tangent_mulEnd_eq]
  exact ((isWeak_iff_tangent _).1 hα).nijenhuisTorsion_mulEnd_eq_zero

/-- Single-power Lie bracket identity `[β₀, α^m] = (m - 1) [e, β₀] ∘ α^m + m [β₀, α] ∘ α^(m - 1)`
for a weak-eventual identity `β₀` on `singleBlockFManifold n U`. -/
theorem singleBlock_bracket_powSection_right {n : ℕ} {U : Opens (EuclFin n)} {β₀ : VF(n, U)}
    (hβ₀ : IsSingleBlockWeakEventualIdentity β₀) (α : VF(n, U)) (m : ℕ) :
    sbBr(n, U) β₀ sbPow(n, U, α, m) =
      ((m : ℝ) - 1) • (singleBlockFManifold n U).mul
          (sbBr(n, U) (singleBlockUnit n U) β₀) sbPow(n, U, α, m) +
        (m : ℝ) • (singleBlockFManifold n U).mul (sbBr(n, U) β₀ α) sbPow(n, U, α, m - 1) := by
  have he := singleBlockUnit_isIdentitySection n U
  have h1 := ((isWeak_iff_tangent _).1 hβ₀).bracket_mul_powSection_right
    (singleBlockUnit_tangent_isIdentitySection n U) (singleBlockUnit n U) α m
  simp only [tangent_mul_eq, tangent_bracket_eq, tangent_powSection_eq] at h1
  rw [he.mul_left, he.mul_right, he.mul_right,
    (LieAlgebroid.tangent (IEuclFin n) U).bracket_swap β₀ (singleBlockUnit n U)] at h1
  let B := sbBr(n, U) (singleBlockUnit n U) β₀
  let P := sbPow(n, U, α, m)
  have hneg : (singleBlockFManifold n U).mul (-B) P = -(singleBlockFManifold n U).mul B P := by
    rw [(singleBlockFManifold n U).mul_comm (-B) P, (singleBlockFManifold n U).mul_comm B P,
      ← CommAssocAlgebroid.mulEnd_apply, ← CommAssocAlgebroid.mulEnd_apply, map_neg]
  let T₁ := (m : ℝ) • (singleBlockFManifold n U).mul B P
  let T₂ := (m : ℝ) • (singleBlockFManifold n U).mul (sbBr(n, U) β₀ α) sbPow(n, U, α, m - 1)
  have h2 : sbBr(n, U) β₀ P = T₁ + T₂ + -(singleBlockFManifold n U).mul B P :=
    h1.trans (congrArg (T₁ + T₂ + ·) hneg)
  have hlin {G : Type} [AddCommGroup G] [Module ℝ G] (Z W : G) :
      (m : ℝ) • Z + W + -Z = ((m : ℝ) - 1) • Z + W := by rw [sub_smul, one_smul]; abel
  exact h2.trans (hlin ((singleBlockFManifold n U).mul B P) T₂)

/-- Product-power Lie bracket identity
`[β₀, β₁ ∘ α^m] = m ([e, β₀] ∘ β₁) ∘ α^m + m ([β₀, α] ∘ β₁) ∘ α^(m - 1) + [β₀, β₁] ∘ α^m`
for a weak-eventual identity `β₀` on `singleBlockFManifold n U`. -/
theorem singleBlock_bracket_mul_powSection_right {n : ℕ} {U : Opens (EuclFin n)} {β₀ : VF(n, U)}
    (hβ₀ : IsSingleBlockWeakEventualIdentity β₀) (β₁ α : VF(n, U)) (m : ℕ) :
    sbBr(n, U) β₀ ((singleBlockFManifold n U).mul β₁ sbPow(n, U, α, m)) =
      m • (singleBlockFManifold n U).mul
          ((singleBlockFManifold n U).mul (sbBr(n, U) (singleBlockUnit n U) β₀) β₁)
          sbPow(n, U, α, m) +
        m • (singleBlockFManifold n U).mul ((singleBlockFManifold n U).mul (sbBr(n, U) β₀ α) β₁)
          sbPow(n, U, α, m - 1) +
        (singleBlockFManifold n U).mul (sbBr(n, U) β₀ β₁) sbPow(n, U, α, m) := by
  have h1 := ((isWeak_iff_tangent _).1 hβ₀).bracket_mul_powSection_right
    (singleBlockUnit_tangent_isIdentitySection n U) β₁ α m
  simp only [tangent_mul_eq, tangent_bracket_eq, tangent_powSection_eq] at h1
  simpa only [← Nat.cast_smul_eq_nsmul ℝ] using h1

/-- Two-parameter Lie bracket formula for products of weak-eventual identities `α, β₀, β₁` on
`singleBlockFManifold n U` (`1 ≤ k + m`): `[β₀ ∘ α^k, β₁ ∘ α^m] =
α^(k+m-1) ∘ (m • [β₀, β₁ ∘ α] + k • [β₀ ∘ α, β₁]) - (k+m-1) • α^(k+m) ∘ [β₀, β₁]`. -/
theorem singleBlock_bracket_mul_powSection {n : ℕ} {U : Opens (EuclFin n)} {α β₀ β₁ : VF(n, U)}
    (hα : IsSingleBlockWeakEventualIdentity α) (hβ₀ : IsSingleBlockWeakEventualIdentity β₀)
    (hβ₁ : IsSingleBlockWeakEventualIdentity β₁) {k m : ℕ} (hkm : 1 ≤ k + m) :
    sbBr(n, U) ((singleBlockFManifold n U).mul β₀ sbPow(n, U, α, k))
        ((singleBlockFManifold n U).mul β₁ sbPow(n, U, α, m)) =
      (singleBlockFManifold n U).mul sbPow(n, U, α, k + m - 1)
          (m • sbBr(n, U) β₀ ((singleBlockFManifold n U).mul β₁ α) +
            k • sbBr(n, U) ((singleBlockFManifold n U).mul β₀ α) β₁) -
        (k + m - 1) • (singleBlockFManifold n U).mul sbPow(n, U, α, k + m) (sbBr(n, U) β₀ β₁) := by
  have h1 := ((isWeak_iff_tangent _).1 hα).bracket_mul_powSection
    (singleBlockUnit_tangent_isIdentitySection n U) ((isWeak_iff_tangent _).1 hβ₀)
    ((isWeak_iff_tangent _).1 hβ₁) hkm
  simp only [tangent_mul_eq, tangent_bracket_eq, tangent_powSection_eq] at h1
  simpa only [← Nat.cast_smul_eq_nsmul ℝ] using h1

/-- Lie bracket identity `[v_i, v_j] = (j - i) • (α^(i + j - 1) ∘ [E_sec, v₂])` (`1 ≤ i + j`) for
the Krylov sequence generated by an eventual identity `E_sec` and weak-eventual identity `v₂`. -/
theorem singleBlock_bracket_krylovField {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec) (hv₂ : IsSingleBlockWeakEventualIdentity v₂)
    {i j : ℕ} (hij : 1 ≤ i + j) :
    let α := (singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂
    sbBr(n, U) (singleBlockKrylovField E_sec α i) (singleBlockKrylovField E_sec α j) =
      ((j : ℤ) - (i : ℤ)) • (singleBlockFManifold n U).mul sbPow(n, U, α, i + j - 1)
        (sbBr(n, U) E_sec v₂) := by
  intro α
  have hα : IsSingleBlockWeakEventualIdentity α :=
    isSingleBlockWeakEventualIdentity_inv_mul hn hE hEw hv₂
  have hmul : (singleBlockFManifold n U).mul E_sec α = v₂ := by
    dsimp [α]; rw [← (singleBlockFManifold n U).mul_assoc, mul_singleBlockInv hn hE,
      (singleBlockUnit_isIdentitySection n U).mul_left]
  have h1 := ((isWeak_iff_tangent _).1 hEw).bracket_krylov_mul_powSection
    (singleBlockUnit_tangent_isIdentitySection n U) ((isWeak_iff_tangent _).1 hα) hij
  simp only [tangent_mul_eq, tangent_bracket_eq, tangent_powSection_eq] at h1
  rwa [singleBlockKrylovField_def, singleBlockKrylovField_def, ← hmul]

/-- If an eventual identity `E_sec` commutes with a weak-eventual identity `v₂`, then all Krylov
fields `v_i = E_sec ∘ (E_sec⁻¹ ∘ v₂)^i` (`i : ℕ`) pairwise commute in
`(LieAlgebroid.tangent (IEuclFin n) U).bracket`. -/
theorem singleBlock_bracket_krylovField_eq_zero {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec) (hv₂ : IsSingleBlockWeakEventualIdentity v₂)
    (hcomm : sbBr(n, U) E_sec v₂ = 0) (i j : ℕ) :
    let α := (singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂
    sbBr(n, U) (singleBlockKrylovField E_sec α i) (singleBlockKrylovField E_sec α j) = 0 := by
  intro α
  have hα : IsSingleBlockWeakEventualIdentity α :=
    isSingleBlockWeakEventualIdentity_inv_mul hn hE hEw hv₂
  have hcomm' : (singleBlockFManifold n U).tangentFAlgebroid.bracket E_sec
      ((singleBlockFManifold n U).tangentFAlgebroid.mul E_sec α) = 0 := by
    rw [tangent_bracket_eq, tangent_mul_eq]; dsimp [α]
    rw [← (singleBlockFManifold n U).mul_assoc, mul_singleBlockInv hn hE,
      (singleBlockUnit_isIdentitySection n U).mul_left, hcomm]
  have h1 := ((isWeak_iff_tangent _).1 hEw).bracket_krylov_mul_powSection_eq_zero
    (singleBlockUnit_tangent_isIdentitySection n U) ((isWeak_iff_tangent _).1 hα) hcomm' i j
  simpa only [tangent_mul_eq, tangent_bracket_eq, tangent_powSection_eq,
    singleBlockKrylovField_def] using h1

/-- Pointwise `VectorField.mlieBracket` vanishing for all Krylov fields
`v_i = E_sec ∘ (E_sec⁻¹ ∘ v₂)^i` (`i, j : ℕ`) whenever `[E_sec, v₂] = 0`. -/
theorem singleBlock_mlieBracket_krylovField_eq_zero {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec) (hv₂ : IsSingleBlockWeakEventualIdentity v₂)
    (hcomm : sbBr(n, U) E_sec v₂ = 0) (i j : ℕ) :
    let α := (singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂
    VectorField.mlieBracket (IEuclFin n)
      (singleBlockKrylovField E_sec α i) (singleBlockKrylovField E_sec α j) = 0 := by
  intro α; funext x
  rw [← LieAlgebroid.tangent_bracket_apply,
    singleBlock_bracket_krylovField_eq_zero hn hE hEw hv₂ hcomm i j]; rfl

/-- Pairwise commutativity `[v_i, v_j] = 0` of `singleBlockDualFrame hn hE v₂` (`i, j : Fin n`)
both in `(LieAlgebroid.tangent (IEuclFin n) U).bracket` and pointwise in `VectorField.mlieBracket`
whenever `[E_sec, v₂] = 0`. -/
theorem singleBlockDualFrame_commute {n : ℕ} {U : Opens (EuclFin n)} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec) (hv₂ : IsSingleBlockWeakEventualIdentity v₂)
    (hcomm : sbBr(n, U) E_sec v₂ = 0) (i j : Fin n) :
    sbBr(n, U) (singleBlockDualFrame hn hE v₂ i) (singleBlockDualFrame hn hE v₂ j) = 0 ∧
      VectorField.mlieBracket (IEuclFin n)
        (singleBlockDualFrame hn hE v₂ i) (singleBlockDualFrame hn hE v₂ j) = 0 :=
  ⟨singleBlock_bracket_krylovField_eq_zero hn hE hEw hv₂ hcomm i.1 j.1,
    singleBlock_mlieBracket_krylovField_eq_zero hn hE hEw hv₂ hcomm i.1 j.1⟩

end WeakEventualAndBrackets

end Papers.arxiv_2407_06368
