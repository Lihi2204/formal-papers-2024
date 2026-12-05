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


public import Papers.arxiv_2407_06368.SingleBlockAtlas
public import Papers.arxiv_2407_06368.SingleBlockDualAlgebra

/-!
# Dual Frame Recurrences and Commutation PDEs on a Single Jordan Block

Component recurrences, diagonal nonvanishing, weak-eventual closure, and triangular coordinate
support for the dual Krylov frame `v_j = E_sec ∘ (E_sec⁻¹ ∘ v₂)^j` (Proposition 2.10), together
with the explicit coordinate PDE characterization of `[E_sec, v₂] = 0` (`\label{D1am}` and
`\label{Q}`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.compFun_singleBlockDualFrame_ffsim`,
  `Papers.arxiv_2407_06368.compFun_singleBlockDualFrame_ffhat`,
  `Papers.arxiv_2407_06368.compFun_singleBlockDualFrame_diag`,
  `Papers.arxiv_2407_06368.singleBlockDualFrame_linearIndependent_iff`:
  Proposition 2.10(a) component recurrences, diagonal formula, and pointwise linear independence
  criterion.
* `Papers.arxiv_2407_06368.singleBlockDualFrame_isWeakEventualIdentity`,
  `Papers.arxiv_2407_06368.singleBlockDualFrame_isSingleBlockAtlas`,
  `Papers.arxiv_2407_06368.coordDeriv_compFun_singleBlockDualFrame_eq_zero`:
  Proposition 2.10(b) weak-eventual closure and coordinate support (`∂_k v_j^J = 0` for
  `J - j + 1 < k`).
* `Papers.arxiv_2407_06368.singleBlock_bracket_v2_eq_zero_iff`,
  `Papers.arxiv_2407_06368.singleBlock_bracket_v2_lead_eq`:
  explicit component PDE system and planar lead equation for
  `[E_sec, v₂] = 0`.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 2.3 (lines 571–640):
  Proposition 2.10 and commutation PDEs.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_06368

open Bundle FiberBundle Filter Manifold Set TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

local notation "EuclFin(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "IEuclFin(" n ")" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "VF(" n ", " U ")" =>
  Cₛ^∞⟮IEuclFin(n); EuclFin(n), (TangentSpace (IEuclFin(n)) : U → Type _)⟯
local notation "sbBr(" n ", " U ")" => LieAlgebroid.bracket (LieAlgebroid.tangent (IEuclFin(n)) U)


/-! ### 1. Component Recurrences, Diagonal Formula, and Coordinate Support of the Dual Frame -/

section DualFrameProperties

/-- Zeroth coordinate of `E_sec⁻¹ ∘ v₂` vanishes when `v₂^0 = 0`. -/
theorem compFun_singleBlockInv_mul_zero {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) :
    compFun ((singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂) ⟨0, hn⟩ = 0 := by
  rw [compFun_singleBlock_mul_eq_sum_range, Fin.sum_univ_one]
  change compFun (singleBlockInv hn hE) ⟨0, hn⟩ * compFun v₂ ⟨0, hn⟩ = 0; rw [hv₂0, mul_zero]

/-- Subdiagonal coordinate `(E_sec⁻¹ ∘ v₂)^1` equals `(E_sec⁻¹)^0 * v₂^1` when `v₂^0 = 0`. -/
theorem compFun_singleBlockInv_mul_one {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n) (h2 : 1 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) :
    compFun ((singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂) ⟨1, h2⟩ =
      compFun (singleBlockInv hn hE) ⟨0, hn⟩ * compFun v₂ ⟨1, h2⟩ := by
  rw [compFun_singleBlock_mul_eq_sum_range, Fin.sum_univ_two]
  change compFun (singleBlockInv hn hE) ⟨0, hn⟩ * compFun v₂ ⟨1, h2⟩ +
      compFun (singleBlockInv hn hE) ⟨1, h2⟩ * compFun v₂ ⟨0, hn⟩ = _; rw [hv₂0, mul_zero, add_zero]

private theorem compFun_singleBlockDualFrame_eq_zero_of_lt {n : ℕ} {U : Opens (EuclFin(n))}
    (hn : 0 < n) {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) (j r : Fin n) (hr : r.1 < j.1) :
    compFun (singleBlockDualFrame hn hE v₂ j) r = 0 := by
  rw [singleBlockDualFrame_def]
  exact compFun_singleBlockKrylovField_eq_zero_of_lt hn (compFun_singleBlockInv_mul_zero hn hE hv₂0)
    E_sec j.1 r hr

private theorem mul_singleBlockDualFrame_pred {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0) (v₂ : VF(n, U))
    {j : Fin n} (hj : 1 ≤ j.1) :
    (singleBlockFManifold n U).mul E_sec (singleBlockDualFrame hn hE v₂ j) =
      (singleBlockFManifold n U).mul (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) v₂ := by
  have hj_eq : j.1 = (j.1 - 1) + 1 := by omega
  have hv_succ : singleBlockDualFrame hn hE v₂ j =
      (singleBlockFManifold n U).mul (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩)
        ((singleBlockFManifold n U).mul (singleBlockInv hn hE) v₂) := by
    conv_lhs => rw [singleBlockDualFrame_def, hj_eq, singleBlockKrylovField_succ]
    rw [singleBlockDualFrame_def]
  rw [hv_succ, (singleBlockFManifold n U).mul_left_comm E_sec,
    ← (singleBlockFManifold n U).mul_assoc E_sec (singleBlockInv hn hE) v₂,
    mul_singleBlockInv hn hE, (singleBlockUnit_isIdentitySection n U).mul_left]

private theorem mul_compFun_singleBlockDualFrame_ffsim {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) {j J : Fin n} (hj : 2 ≤ j.1) (hjJ : j.1 ≤ J.1) :
    compFun E_sec ⟨0, hn⟩ * compFun (singleBlockDualFrame hn hE v₂ j) J +
      ∑ s : Fin (J.1 - j.1), compFun (singleBlockDualFrame hn hE v₂ j) ⟨J.1 - (s.1 + 1), by omega⟩ *
        compFun E_sec ⟨s.1 + 1, by omega⟩ =
      ∑ s : Fin J.1, compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨s.1, by omega⟩ *
        compFun v₂ ⟨J.1 - s.1, by omega⟩ := by
  have hrel := congrArg (fun X ↦ compFun X J)
    (mul_singleBlockDualFrame_pred hn hE v₂ (j := j) (by omega))
  rw [compFun_singleBlock_mul_eq_sum_range, compFun_singleBlock_mul_eq_sum_range] at hrel
  have hLHS : (∑ s : Fin (J.1 + 1),
        compFun E_sec ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) J.2⟩ *
          compFun (singleBlockDualFrame hn hE v₂ j)
            ⟨J.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le J.1 s.1) J.2⟩) =
      compFun E_sec ⟨0, hn⟩ * compFun (singleBlockDualFrame hn hE v₂ j) J +
        ∑ s : Fin (J.1 - j.1), compFun (singleBlockDualFrame hn hE v₂ j)
          ⟨J.1 - (s.1 + 1), by omega⟩ * compFun E_sec ⟨s.1 + 1, by omega⟩ := by
    rw [Fin.sum_univ_succ]; congr 1
    let emb := Fin.castLEEmb (by omega : J.1 - j.1 ≤ J.1)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
    · exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    · intro s _ hs_not
      have hs_ge : J.1 - j.1 ≤ s.1 := by
        by_contra hlt; exact hs_not (Finset.mem_map.2 ⟨⟨s.1, Nat.lt_of_not_le hlt⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
      rw [compFun_singleBlockDualFrame_eq_zero_of_lt hn hE hv₂0 j _ (by dsimp; omega), mul_zero]
  have hRHS : (∑ s : Fin (J.1 + 1),
        compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩)
          ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) J.2⟩ *
          compFun v₂ ⟨J.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le J.1 s.1) J.2⟩) =
      ∑ s : Fin J.1, compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨s.1, by omega⟩ *
        compFun v₂ ⟨J.1 - s.1, by omega⟩ := by
    rw [Fin.sum_univ_castSucc, show (⟨J.1 - (Fin.last J.1).1,
        Nat.lt_of_le_of_lt (Nat.sub_le J.1 (Fin.last J.1).1) J.2⟩ : Fin n) = ⟨0, hn⟩ from
      Fin.ext (by simp), hv₂0, mul_zero, add_zero]; rfl
  exact hLHS.symm.trans (hrel.trans hRHS)

private theorem mul_compFun_singleBlockDualFrame_ffhat {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) {j J : Fin n} (hj : 2 ≤ j.1) (hjJ : j.1 ≤ J.1) :
    compFun E_sec ⟨0, hn⟩ * compFun (singleBlockDualFrame hn hE v₂ j) J =
      compFun v₂ ⟨1, by omega⟩ *
          compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨J.1 - 1, by omega⟩ -
        ∑ s : Fin (J.1 - j.1),
          (compFun (singleBlockDualFrame hn hE v₂ j) ⟨J.1 - (s.1 + 1), by omega⟩ *
              compFun E_sec ⟨s.1 + 1, by omega⟩ -
            compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩)
                ⟨J.1 - 1 - (s.1 + 1), by omega⟩ * compFun v₂ ⟨s.1 + 2, by omega⟩) := by
  have hsim := mul_compFun_singleBlockDualFrame_ffsim hn hE hv₂0 hj hjJ
  let g : Fin (J.1 - j.1 + 1) → C^∞⟮IEuclFin(n), U; ℝ⟯ := fun t ↦
    compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨J.1 - 1 - t.1, by omega⟩ *
      compFun v₂ ⟨t.1 + 1, by omega⟩
  have hRHS : (∑ s : Fin J.1,
      compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨s.1, by omega⟩ *
        compFun v₂ ⟨J.1 - s.1, by omega⟩) = ∑ t : Fin (J.1 - j.1 + 1), g t := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin J.1 ↦ j.1 - 1 ≤ s.1)]
    have hzero : (∑ s ∈ Finset.univ.filter (fun s : Fin J.1 ↦ ¬ j.1 - 1 ≤ s.1),
        compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨s.1, by omega⟩ *
          compFun v₂ ⟨J.1 - s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [compFun_singleBlockDualFrame_eq_zero_of_lt hn hE hv₂0 ⟨j.1 - 1, by omega⟩
          ⟨s.1, by omega⟩ (Nat.lt_of_not_le (Finset.mem_filter.1 hs).2), zero_mul]
    rw [hzero, add_zero]; symm
    refine Finset.sum_bij (fun t _ ↦ ⟨J.1 - 1 - t.1, by omega⟩)
      (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun s hs ↦ ⟨⟨J.1 - 1 - s.1, by have := (Finset.mem_filter.1 hs).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.1 hs).2; dsimp; omega)⟩)
      fun t _ ↦ by
        dsimp [g]; rw [show (⟨t.1 + 1, by omega⟩ : Fin n) = ⟨J.1 - (J.1 - 1 - t.1), by omega⟩ from
          Fin.ext (by dsimp; omega)]
  rw [hRHS, Fin.sum_univ_succ] at hsim
  have hg0 : g 0 = compFun v₂ ⟨1, by omega⟩ *
      compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨J.1 - 1, by omega⟩ := by
    dsimp [g]; rw [mul_comm]
  rw [hg0] at hsim; rw [Finset.sum_sub_distrib]; dsimp [g] at hsim; linear_combination hsim

/-- First component recurrence for `singleBlockDualFrame` (`2 ≤ j.1 ≤ J.1`). -/
theorem compFun_singleBlockDualFrame_ffsim {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) {j J : Fin n} (hj : 2 ≤ j.1) (hjJ : j.1 ≤ J.1) (x : U) :
    compFun (singleBlockDualFrame hn hE v₂ j) J x =
      -(compFun E_sec ⟨0, hn⟩ x)⁻¹ * (∑ s : Fin (J.1 - j.1),
        compFun (singleBlockDualFrame hn hE v₂ j) ⟨J.1 - (s.1 + 1), by omega⟩ x *
          compFun E_sec ⟨s.1 + 1, by omega⟩ x) +
      (compFun E_sec ⟨0, hn⟩ x)⁻¹ * ∑ s : Fin J.1,
        compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨s.1, by omega⟩ x *
          compFun v₂ ⟨J.1 - s.1, by omega⟩ x := by
  have hx := congrArg (· x) (mul_compFun_singleBlockDualFrame_ffsim hn hE hv₂0 hj hjJ)
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sum, Pi.add_apply,
    Pi.mul_apply, Finset.sum_apply] at hx
  calc compFun (singleBlockDualFrame hn hE v₂ j) J x
    _ = (compFun E_sec ⟨0, hn⟩ x)⁻¹ *
          (compFun E_sec ⟨0, hn⟩ x * compFun (singleBlockDualFrame hn hE v₂ j) J x) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hE x), one_mul]
    _ = _ := by
        rw [show compFun E_sec ⟨0, hn⟩ x * compFun (singleBlockDualFrame hn hE v₂ j) J x = _ from
          eq_sub_of_add_eq hx]; ring

/-- Second component recurrence for `singleBlockDualFrame` (`2 ≤ j.1 ≤ J.1`). -/
theorem compFun_singleBlockDualFrame_ffhat {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) {j J : Fin n} (hj : 2 ≤ j.1) (hjJ : j.1 ≤ J.1) (x : U) :
    compFun (singleBlockDualFrame hn hE v₂ j) J x =
      (compFun v₂ ⟨1, by omega⟩ x * (compFun E_sec ⟨0, hn⟩ x)⁻¹) *
        compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩) ⟨J.1 - 1, by omega⟩ x -
      (compFun E_sec ⟨0, hn⟩ x)⁻¹ * ∑ s : Fin (J.1 - j.1),
        (compFun (singleBlockDualFrame hn hE v₂ j) ⟨J.1 - (s.1 + 1), by omega⟩ x *
            compFun E_sec ⟨s.1 + 1, by omega⟩ x -
          compFun (singleBlockDualFrame hn hE v₂ ⟨j.1 - 1, by omega⟩)
            ⟨J.1 - 1 - (s.1 + 1), by omega⟩ x * compFun v₂ ⟨s.1 + 2, by omega⟩ x) := by
  have hx := congrArg (· x) (mul_compFun_singleBlockDualFrame_ffhat hn hE hv₂0 hj hjJ)
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_sum, Pi.sub_apply,
    Pi.mul_apply, Finset.sum_apply] at hx
  calc compFun (singleBlockDualFrame hn hE v₂ j) J x
    _ = (compFun E_sec ⟨0, hn⟩ x)⁻¹ *
          (compFun E_sec ⟨0, hn⟩ x * compFun (singleBlockDualFrame hn hE v₂ j) J x) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hE x), one_mul]
    _ = _ := by rw [hx]; ring

/-- Diagonal component formula `(v_j)^j = (v₂^1)^j · ((E_sec^0)^(j - 1))⁻¹` (`1 ≤ j.1`). -/
theorem compFun_singleBlockDualFrame_diag {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) {j : Fin n} (hj : 1 ≤ j.1) (x : U) :
    compFun (singleBlockDualFrame hn hE v₂ j) j x =
      (compFun v₂ ⟨1, by omega⟩ x) ^ j.1 * ((compFun E_sec ⟨0, hn⟩ x) ^ (j.1 - 1))⁻¹ := by
  have h2 : 1 < n := lt_of_le_of_lt hj j.2
  rw [singleBlockDualFrame_def,
    compFun_singleBlockKrylovField_diag hn h2 (compFun_singleBlockInv_mul_zero hn hE hv₂0) E_sec j,
    compFun_singleBlockInv_mul_one hn h2 hE hv₂0]
  simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_pow, Pi.mul_apply, Pi.pow_apply,
    compFun_singleBlockInv_zero hn hE x]
  have hj_eq : j.1 = (j.1 - 1) + 1 := by omega
  conv_lhs => rw [mul_pow, inv_pow, hj_eq, pow_succ, mul_inv]
  calc compFun E_sec ⟨0, hn⟩ x *
        ((((compFun E_sec ⟨0, hn⟩ x) ^ (j.1 - 1))⁻¹ * (compFun E_sec ⟨0, hn⟩ x)⁻¹) *
          (compFun v₂ ⟨1, h2⟩ x) ^ ((j.1 - 1) + 1))
    _ = (compFun E_sec ⟨0, hn⟩ x * (compFun E_sec ⟨0, hn⟩ x)⁻¹) *
          (((compFun E_sec ⟨0, hn⟩ x) ^ (j.1 - 1))⁻¹ * (compFun v₂ ⟨1, h2⟩ x) ^ j.1) := by
        rw [← hj_eq]; ring
    _ = _ := by rw [mul_inv_cancel₀ (hE x), one_mul, mul_comm]

/-- Pointwise linear independence criterion for `singleBlockDualFrame`. -/
theorem singleBlockDualFrame_linearIndependent_iff {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ y : U, compFun E_sec ⟨0, hn⟩ y ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) (x : U) :
    LinearIndependent ℝ (fun j : Fin n ↦ singleBlockDualFrame hn hE v₂ j x) ↔
      ∀ h2 : 1 < n, compFun v₂ ⟨1, h2⟩ x ≠ 0 := by
  simp only [singleBlockDualFrame_def]
  rw [singleBlockKrylovField_linearIndependent_iff hn hE
    (compFun_singleBlockInv_mul_zero hn hE hv₂0) x]
  refine forall_congr' fun h2 ↦ ?_
  rw [compFun_singleBlockInv_mul_one hn h2 hE hv₂0, ContMDiffMap.coe_mul, Pi.mul_apply,
    compFun_singleBlockInv_zero hn hE x]
  exact mul_ne_zero_iff_left (inv_ne_zero (hE x))

/-- Weak-eventual identity closure for `singleBlockDualFrame`. -/
theorem singleBlockDualFrame_isWeakEventualIdentity {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec)
    (hv₂w : IsSingleBlockWeakEventualIdentity v₂) (j : Fin n) :
    IsSingleBlockWeakEventualIdentity (singleBlockDualFrame hn hE v₂ j) := by
  rw [singleBlockDualFrame_def, singleBlockKrylovField_def]
  exact hEw.mul ((isSingleBlockWeakEventualIdentity_inv_mul hn hE hEw hv₂w).powSection j.1)

/-- Triangular PDE (`IsSingleBlockAtlas`) closure for `singleBlockDualFrame`. -/
theorem singleBlockDualFrame_isSingleBlockAtlas {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec)
    (hv₂w : IsSingleBlockWeakEventualIdentity v₂) (j : Fin n) :
    IsSingleBlockAtlas (singleBlockDualFrame hn hE v₂ j) :=
  (singleBlock_isPseudoeventualIdentity_iff_atlas U _).1
    ((isSingleBlockWeakEventualIdentity_iff _).1
      (singleBlockDualFrame_isWeakEventualIdentity hn hE hEw hv₂w j))

/-- Coordinate-support bound for `singleBlockDualFrame`: `compFun (v_j) J` (`j.1 ≤ J.1`) depends
only on the first `J.1 - j.1 + 2` coordinates. -/
theorem coordDeriv_compFun_singleBlockDualFrame_eq_zero {n : ℕ} {U : Opens (EuclFin(n))}
    (hn : 0 < n) {E_sec v₂ : VF(n, U)} (hE : ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0)
    (hEw : IsSingleBlockWeakEventualIdentity E_sec)
    (hv₂w : IsSingleBlockWeakEventualIdentity v₂) (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0)
    {j J k : Fin n} (hjJ : j.1 ≤ J.1) (hk : J.1 - j.1 + 1 < k.1) :
    coordDeriv k (compFun (singleBlockDualFrame hn hE v₂ j) J) = 0 := by
  have hE_at := (singleBlock_isPseudoeventualIdentity_iff_atlas U E_sec).1
    ((isSingleBlockWeakEventualIdentity_iff E_sec).1 hEw)
  have hv₂_at := (singleBlock_isPseudoeventualIdentity_iff_atlas U v₂).1
    ((isSingleBlockWeakEventualIdentity_iff v₂).1 hv₂w)
  suffices hmain : ∀ (jv : ℕ) (hj_lt : jv < n) (Jv : ℕ) (hJ_lt : Jv < n),
      jv ≤ Jv → Jv - jv + 1 < k.1 →
        coordDeriv k (compFun (singleBlockDualFrame hn hE v₂ ⟨jv, hj_lt⟩) ⟨Jv, hJ_lt⟩) = 0 from
    hmain j.1 j.2 J.1 J.2 hjJ hk
  intro jv; induction jv using Nat.strong_induction_on with
  | ind jv ih_j =>
    intro hj_lt Jv; induction Jv using Nat.strong_induction_on with
    | ind Jv ih_J =>
      intro hJ_lt hjJ' hk'
      by_cases hj0 : jv = 0
      · subst hj0; rw [singleBlockDualFrame_zero]
        exact hE_at.coordDeriv_eq_zero_of_lt (by dsimp; omega)
      · by_cases hj1 : jv = 1
        · subst hj1; rw [singleBlockDualFrame_one hn hj_lt hE v₂]
          exact hv₂_at.coordDeriv_eq_zero_of_lt (by dsimp; omega)
        · have hj2 : 2 ≤ jv := by omega
          have hff := congrArg (coordDeriv k) (mul_compFun_singleBlockDualFrame_ffhat hn hE hv₂0
            (j := ⟨jv, hj_lt⟩) (J := ⟨Jv, hJ_lt⟩) hj2 hjJ')
          have hd0 := ih_j (jv - 1) (by omega) (by omega) (Jv - 1) (by omega) (by omega) (by omega)
          have hsum : coordDeriv k (∑ s : Fin (Jv - jv),
              (compFun (singleBlockDualFrame hn hE v₂ ⟨jv, hj_lt⟩) ⟨Jv - (s.1 + 1), by omega⟩ *
                  compFun E_sec ⟨s.1 + 1, by omega⟩ -
                compFun (singleBlockDualFrame hn hE v₂ ⟨jv - 1, by omega⟩)
                  ⟨Jv - 1 - (s.1 + 1), by omega⟩ * compFun v₂ ⟨s.1 + 2, by omega⟩)) = 0 := by
            rw [map_sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hd1 := ih_J (Jv - (s.1 + 1)) (by omega) (by omega) (by omega) (by omega)
            have hd3 := ih_j (jv - 1) (by omega) (by omega) (Jv - 1 - (s.1 + 1)) (by omega)
              (by omega) (by omega)
            rw [map_sub, (coordDeriv (U := U) k).leibniz, (coordDeriv (U := U) k).leibniz,
              hd1, hE_at.coordDeriv_eq_zero_of_lt (by dsimp; omega),
              hd3, hv₂_at.coordDeriv_eq_zero_of_lt (by dsimp; omega),
              smul_zero, smul_zero, smul_zero, smul_zero, add_zero, sub_self]
          rw [(coordDeriv (U := U) k).leibniz, hE_at.coordDeriv_eq_zero_of_lt (by dsimp; omega),
            smul_zero, add_zero, smul_eq_mul, map_sub, (coordDeriv (U := U) k).leibniz,
            hv₂_at.coordDeriv_eq_zero_of_lt (by dsimp; omega), hd0, smul_zero, smul_zero, add_zero,
            hsum, sub_self] at hff
          ext x; have hx := congrArg (· x) hff
          simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_zero, Pi.mul_apply, Pi.zero_apply] at hx
          exact (mul_eq_zero.1 hx).resolve_left (hE x)

end DualFrameProperties

/-! ### 2. Commutation PDE System `[E_sec, v₂] = 0` and Constructive Local Smooth Solver -/

section CommutationEquations

/-- Explicit coordinate PDE characterization of `[E_sec, v₂] = 0`. -/
theorem singleBlock_bracket_v2_eq_zero_iff {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n)
    {E_sec v₂ : VF(n, U)} (hE_atlas : IsSingleBlockAtlas E_sec)
    (hv₂_atlas : IsSingleBlockAtlas v₂) (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) :
    sbBr(n, U) E_sec v₂ = 0 ↔
      ∀ m : Fin n, 1 ≤ m.1 →
        compFun E_sec ⟨0, hn⟩ * coordDeriv ⟨0, hn⟩ (compFun v₂ m) +
          ∑ t : Fin n, (if 1 ≤ t.1 ∧ t.1 ≤ m.1 then
            compFun E_sec t * coordDeriv t (compFun v₂ m) -
              compFun v₂ t * coordDeriv t (compFun E_sec m) else 0) = 0 := by
  have hcomp0 : compFun (sbBr(n, U) E_sec v₂) ⟨0, hn⟩ = 0 := by
    rw [compFun_bracket]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [hv₂0, map_zero, mul_zero, zero_sub, neg_eq_zero]
    rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
    · rw [show t = ⟨0, hn⟩ from Fin.ext ht0, hv₂0, zero_mul]
    · rw [hE_atlas.coordDeriv_eq_zero_of_lt (by dsimp; exact htpos), mul_zero]
  have hcomp_pos (m : Fin n) (hm : 1 ≤ m.1) : compFun (sbBr(n, U) E_sec v₂) m =
      compFun E_sec ⟨0, hn⟩ * coordDeriv ⟨0, hn⟩ (compFun v₂ m) +
        ∑ t : Fin n, (if 1 ≤ t.1 ∧ t.1 ≤ m.1 then
          compFun E_sec t * coordDeriv t (compFun v₂ m) -
            compFun v₂ t * coordDeriv t (compFun E_sec m) else 0) := by
    rw [compFun_bracket, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    congr 1
    · rw [hv₂0, zero_mul, sub_zero]
    · symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_pos : 1 ≤ t.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.1 ht).1 (Fin.ext h)
      by_cases htm : t.1 ≤ m.1
      · rw [ite_eq_left ⟨ht_pos, htm⟩]
      · rw [ite_eq_right (fun h ↦ htm h.2),
          hv₂_atlas.coordDeriv_eq_zero_of_lt (Nat.lt_of_not_le htm),
          hE_atlas.coordDeriv_eq_zero_of_lt (Nat.lt_of_not_le htm), mul_zero, mul_zero, sub_self]
  rw [coordSection_ext_iff]
  refine ⟨fun h m hm ↦ by rw [← hcomp_pos m hm, h m, compFun_zero], fun h m ↦ ?_⟩
  rw [compFun_zero]; rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
  · rwa [show m = ⟨0, hn⟩ from Fin.ext hm0]
  · rw [hcomp_pos m hmpos]; exact h m hmpos

/-- Specialization of `[E_sec, v₂]^1 = 0` (`1 < n`) to the planar lead transport PDE. -/
theorem singleBlock_bracket_v2_lead_eq {n : ℕ} {U : Opens (EuclFin(n))} (hn : 0 < n) (h2 : 1 < n)
    {E_sec v₂ : VF(n, U)} (hE_atlas : IsSingleBlockAtlas E_sec)
    (hv₂_atlas : IsSingleBlockAtlas v₂) (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0)
    (hbr : sbBr(n, U) E_sec v₂ = 0) :
    compFun E_sec ⟨0, hn⟩ * coordDeriv ⟨0, hn⟩ (compFun v₂ ⟨1, h2⟩) +
      compFun E_sec ⟨1, h2⟩ * coordDeriv ⟨1, h2⟩ (compFun v₂ ⟨1, h2⟩) -
      compFun v₂ ⟨1, h2⟩ * coordDeriv ⟨1, h2⟩ (compFun E_sec ⟨1, h2⟩) = 0 := by
  have hm1 := (singleBlock_bracket_v2_eq_zero_iff hn hE_atlas hv₂_atlas hv₂0).1 hbr ⟨1, h2⟩ le_rfl
  rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin n)
    (fun t _ ht ↦ ite_eq_right fun h ↦ ht (Fin.ext (by
      have h1 : 1 ≤ t.1 := h.1; have h2' : t.1 ≤ 1 := h.2; dsimp; omega)))
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hm1
  simpa [← add_sub_assoc] using hm1

end CommutationEquations

end Papers.arxiv_2407_06368
