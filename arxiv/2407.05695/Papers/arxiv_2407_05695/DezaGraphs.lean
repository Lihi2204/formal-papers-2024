module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Keita Ishizuka, Hadi
   Kharaghani, Sho Suda, Andrea Švob, "Constructions of self-orthogonal and LCD subspace codes",
   arXiv:2407.05695v1, https://arxiv.org/abs/2407.05695v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115066. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2407_05695.Defs
public import Papers.arxiv_2407_05695.DezaAuxiliary
public import Papers.arxiv_2407_05695.DezaShift
public import Papers.arxiv_2407_05695.MatrixConstructions

import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite-Field Deza Graphs, Commutativity, and Example 6 Subspace Codes

This module formalizes the product formula for `N_α N_β`, Theorem 3, Proposition 1, and Example 6
from Dean Crnković, Keita Ishizuka, Hadi Kharaghani, Sho Suda, and Andrea Švob, *Constructions of
self-orthogonal and LCD subspace codes* (`arXiv:2407.05695`), under standard Lean axioms.

## Main Definitions

- `matM`: the auxiliary symmetric `(0, 1)`-matrix `∑ a, (V^{2φ(a)} + V^{-2φ(a)}) ⊗ D_{a,γ}`.
- `dezaGraph`: the simple graph with adjacency matrix `matN e φ α` on
  `ZMod (2 * q + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))`.

## Main Results

- `matN_mul_matN`, `matN_sq`: general product formula `N_α N_β` and square formula `N_α^2`.
- `theorem_3_isDezaGraphWith`: Theorem 3, Part 1 — each `dezaGraph e φ α` is a Deza graph with
  parameters `(q^2(2q + 3), 2q(q + 1), 3q, 2q)`.
- `theorem_3_sum_matN`, `theorem_3_decomposition`, `theorem_3_disjoint_edges`,
  `theorem_3_complete_multipartite_iff`: Theorem 3, Part 2 (repaired) — the `q` edge-disjoint Deza
  graphs partition the edges of the complete `(2q + 3)`-partite graph with parts of size `q^2`.
- `theorem_3_not_complete_graph_decomp`, `theorem_3_not_pairwise_isomorphic`: counterexamples
  witnessing that the graphs do not decompose `K_{q^2(2q+3)}` into `q - 1` graphs and are not
  pairwise isomorphic for `q = 2` (distinguished by `trace (A^7)` over `ZMod 3`).
- `proposition_1_commute_iff`, `proposition_1_commute_iff_card_eq_two_pow`: Proposition 1 —
  `N_α N_β = N_β N_α` for all `α, β ∈ F` iff `p = 2` (equivalently `q = 2^m`).
- `matN_mul_transpose_dvd_card`, `example_6_deza_graph_selfOrthogonal`,
  `example_6_deza_graph_lcd`, `example_6_deza_digraph_selfOrthogonal`,
  `example_6_deza_digraph_lcd`: Example 6 self-orthogonal and LCD subspace codes.
-/

namespace Papers.arxiv_2407_05695

open scoped Matrix Kronecker

public section

/-! ### Auxiliary Matrix `matM` and Product Formula `matN_mul_matN` -/

/-- The auxiliary matrix `M_γ = ∑ a, (V^{2φ(a)} + V^{-2φ(a)}) ⊗ D_{a,γ}` appearing in `N_α N_β`. -/
def matM {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (γ : F) :
    Matrix (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p)))
      (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) ℤ :=
  ∑ a : Option F,
    (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
      shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) ⊗ₖ
    matD e (DezaIndex.ofOption a) γ

/-- Definitional unfolding of `matM`. -/
lemma matM_def {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (γ : F) :
    matM e φ γ =
      ∑ a : Option F,
        (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
          shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) ⊗ₖ
        matD e (DezaIndex.ofOption a) γ := by
  rfl

private lemma two_mul_injective_zmod (q : ℕ) :
    Function.Injective fun x : ZMod (2 * q + 3) ↦ (2 : ZMod (2 * q + 3)) * x := by
  have hcop : Nat.Coprime 2 (2 * q + 3) := by
    rw [Nat.coprime_two_left]
    exact ⟨q + 1, by omega⟩
  rcases (ZMod.isUnit_iff_coprime 2 (2 * q + 3)).mpr hcop with ⟨u, hu⟩
  intro x y h
  have hu2 : (↑u : ZMod (2 * q + 3)) = 2 := by simpa using hu
  have h' := congrArg (fun z ↦ (↑u⁻¹ : ZMod (2 * q + 3)) * z) h
  dsimp only at h'
  rw [← hu2, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at h'
  exact h'

private lemma two_mul_phiShift_ne_zero {F : Type*} [Fintype F]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F) :
    2 * phiShift φ a ≠ 0 := by
  intro h
  have h0 : (2 : ZMod (2 * Fintype.card F + 3)) * phiShift φ a = 2 * 0 := by simpa using h
  exact phiShift_ne_zero φ a (two_mul_injective_zmod (Fintype.card F) h0)

private lemma two_mul_phiShift_ne_neg {F : Type*} [Fintype F]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (a b : Option F) :
    2 * phiShift φ a ≠ -(2 * phiShift φ b) := by
  intro h
  have h' : (2 : ZMod (2 * Fintype.card F + 3)) * phiShift φ a = 2 * -(phiShift φ b) := by
    simpa [mul_neg] using h
  exact phiShift_ne_neg φ a b (two_mul_injective_zmod (Fintype.card F) h')

private lemma two_mul_phiShift_injective {F : Type*} [Fintype F]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    Function.Injective fun a : Option F ↦ 2 * phiShift φ a := by
  intro a b h
  exact phiShift_injective φ (two_mul_injective_zmod (Fintype.card F) h)

private lemma doubleShift_isZeroOne {F : Type*} [Fintype F]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F)
    (i j : ZMod (2 * Fintype.card F + 3)) :
    (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
      shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) i j = 0 ∨
    (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
      shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) i j = 1 := by
  rw [Matrix.add_apply, shiftMat_zmodPow_apply, shiftMat_zmodPow_apply]
  have hne : 2 * phiShift φ a ≠ -(2 * phiShift φ a) := two_mul_phiShift_ne_neg φ a a
  by_cases h₁ : j = i + 2 * phiShift φ a
  · simp [h₁, hne]
  · by_cases h₂ : j = i + -(2 * phiShift φ a)
    · simp [h₂, hne.symm]
    · simp [h₁, h₂]

private lemma doubleShift_diag_zero {F : Type*} [Fintype F]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F)
    (i : ZMod (2 * Fintype.card F + 3)) :
    (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
      shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) i i = 0 := by
  rw [Matrix.add_apply, shiftMat_zmodPow_apply, shiftMat_zmodPow_apply]
  have h₁ : i ≠ i + 2 * phiShift φ a := by
    intro h
    exact two_mul_phiShift_ne_zero φ a (by simpa using (eq_sub_of_add_eq' h.symm))
  have h₂ : i ≠ i + -(2 * phiShift φ a) := by
    intro h
    exact neg_ne_zero.mpr (two_mul_phiShift_ne_zero φ a)
      (by simpa using (eq_sub_of_add_eq' h.symm))
  simp [h₁, h₂]

private lemma doubleShift_disjoint_support {F : Type*} [Fintype F]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) {a b : Option F} (hab : a ≠ b)
    (i j : ZMod (2 * Fintype.card F + 3)) :
    (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
      shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) i j = 0 ∨
    (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ b) +
      shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ b))) i j = 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨ha, hb⟩
  rw [Matrix.add_apply, shiftMat_zmodPow_apply, shiftMat_zmodPow_apply] at ha hb
  have ha' : j = i + 2 * phiShift φ a ∨ j = i + -(2 * phiShift φ a) := by
    by_contra h'
    push Not at h'
    exact ha (by simp [h'.1, h'.2])
  have hb' : j = i + 2 * phiShift φ b ∨ j = i + -(2 * phiShift φ b) := by
    by_contra h'
    push Not at h'
    exact hb (by simp [h'.1, h'.2])
  rcases ha' with ha₁ | ha₂ <;> rcases hb' with hb₁ | hb₂
  · exact hab (two_mul_phiShift_injective φ (add_left_cancel (ha₁.symm.trans hb₁)))
  · exact two_mul_phiShift_ne_neg φ a b (add_left_cancel (ha₁.symm.trans hb₂))
  · exact two_mul_phiShift_ne_neg φ b a (add_left_cancel (hb₁.symm.trans ha₂))
  · exact hab (two_mul_phiShift_injective φ (neg_injective (add_left_cancel (ha₂.symm.trans hb₂))))

/-- Every entry of `matM e φ γ` is `0` or `1`. -/
lemma matM_isZeroOne {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (γ : F)
    (u v : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    matM e φ γ u v = 0 ∨ matM e φ γ u v = 1 := by
  classical
  rw [matM_def, Matrix.sum_apply]
  by_cases hex :
      ∃ a : Option F,
        (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
          shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) u.1 v.1 ≠ 0
  · rcases hex with ⟨a₀, ha₀⟩
    have hsum :
        ∑ a : Option F,
          ((shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
            shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) ⊗ₖ
            matD e (DezaIndex.ofOption a) γ) u v =
          ((shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a₀) +
            shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a₀))) ⊗ₖ
            matD e (DezaIndex.ofOption a₀) γ) u v := by
      refine Finset.sum_eq_single a₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ a₀)))
      intro b _ hba
      rcases doubleShift_disjoint_support φ hba u.1 v.1 with hb0 | ha0
      · rw [Matrix.kroneckerMap_apply, hb0, zero_mul]
      · exact False.elim (ha₀ ha0)
    rw [hsum, Matrix.kroneckerMap_apply]
    rcases doubleShift_isZeroOne φ a₀ u.1 v.1 with hp | hp
    · exact False.elim (ha₀ hp)
    · rw [hp, one_mul]
      exact matD_isZeroOne e (DezaIndex.ofOption a₀) γ u.2 v.2
  · push Not at hex
    left
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Matrix.kroneckerMap_apply, hex a, zero_mul]

/-- Every entry of `matM e φ 0` is `0` or `1`. -/
lemma matM_zero_isZeroOne {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1))
    (u v : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    matM e φ 0 u v = 0 ∨ matM e φ 0 u v = 1 :=
  matM_isZeroOne e φ 0 u v

/-- The diagonal blocks of `matM e φ γ` vanish identically. -/
lemma matM_block_diag_zero {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (γ : F)
    (i : ZMod (2 * Fintype.card F + 3))
    (x y : (Fin m → ZMod p) × (Fin m → ZMod p)) :
    matM e φ γ (i, x) (i, y) = 0 := by
  rw [matM_def, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.kroneckerMap_apply, doubleShift_diag_zero, zero_mul]

/-- The diagonal entries of `matM e φ 0` vanish. -/
lemma matM_zero_diag_zero {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1))
    (u : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    matM e φ 0 u u = 0 :=
  matM_block_diag_zero e φ 0 u.1 u.2 u.2

/-- `matM e φ 0` is symmetric. -/
lemma matM_zero_transpose {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    (matM e φ 0)ᵀ = matM e φ 0 := by
  rw [matM_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [kronecker_transpose, Matrix.transpose_add, shiftMat_zmodPow_transpose,
    shiftMat_zmodPow_transpose, neg_neg, lemma_CD_transpose_D, neg_zero]
  congr 1
  exact add_comm _ _

/-- General product formula for `N_α N_β` (Appendix A). -/
theorem matN_mul_matN {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α β : F) :
    matN e φ α * matN e φ β =
      (2 * (Fintype.card F : ℤ)) •
        ((1 : Matrix (ZMod (2 * Fintype.card F + 3)) (ZMod (2 * Fintype.card F + 3)) ℤ) ⊗ₖ
          ∑ a : Option F, matD e (DezaIndex.ofOption a) (α - β)) +
      (2 * (Fintype.card F : ℤ)) •
        ((allOnes (ZMod (2 * Fintype.card F + 3)) - 1) ⊗ₖ
          allOnes ((Fin m → ZMod p) × (Fin m → ZMod p))) +
      (Fintype.card F : ℤ) • matM e φ (α - β) := by
  classical
  have hprod :
      matN e φ α * matN e φ β =
        (∑ a : Option F,
          (matP φ a * matP φ a) ⊗ₖ (matC e (DezaIndex.ofOption a) α *
            matC e (DezaIndex.ofOption a) β)) +
        ∑ a : Option F, ∑ b ∈ Finset.univ.erase a,
          (matP φ a * matP φ b) ⊗ₖ (matC e (DezaIndex.ofOption a) α *
            matC e (DezaIndex.ofOption b) β) := by
    rw [matN_def, matN_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp_rw [← Matrix.mul_kronecker_mul]
  have hdiag :
      ∑ a : Option F,
          (matP φ a * matP φ a) ⊗ₖ (matC e (DezaIndex.ofOption a) α *
            matC e (DezaIndex.ofOption a) β) =
        (2 * (Fintype.card F : ℤ)) •
          ((1 : Matrix (ZMod (2 * Fintype.card F + 3)) (ZMod (2 * Fintype.card F + 3)) ℤ) ⊗ₖ
            ∑ a : Option F, matD e (DezaIndex.ofOption a) (α - β)) +
        (Fintype.card F : ℤ) • matM e φ (α - β) := by
    have hterm :
        ∀ a : Option F,
          (matP φ a * matP φ a) ⊗ₖ (matC e (DezaIndex.ofOption a) α *
            matC e (DezaIndex.ofOption a) β) =
          (2 * (Fintype.card F : ℤ)) •
            ((1 : Matrix (ZMod (2 * Fintype.card F + 3)) (ZMod (2 * Fintype.card F + 3)) ℤ) ⊗ₖ
              matD e (DezaIndex.ofOption a) (α - β)) +
          (Fintype.card F : ℤ) •
            ((shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
              shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) ⊗ₖ
              matD e (DezaIndex.ofOption a) (α - β)) := by
      intro a
      rw [lemma_CD_mul e a a α β, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, matP_sq, add_assoc,
        Matrix.add_kronecker, Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.smul_kronecker,
        smul_smul]
      congr 2
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← kronecker_sum, ← matM_def]
  have hoff :
      ∑ a : Option F, ∑ b ∈ Finset.univ.erase a,
          (matP φ a * matP φ b) ⊗ₖ (matC e (DezaIndex.ofOption a) α *
            matC e (DezaIndex.ofOption b) β) =
        (2 * (Fintype.card F : ℤ)) •
          ((allOnes (ZMod (2 * Fintype.card F + 3)) - 1) ⊗ₖ
            allOnes ((Fin m → ZMod p) × (Fin m → ZMod p))) := by
    have hterm :
        ∀ a : Option F,
          ∑ b ∈ Finset.univ.erase a,
            (matP φ a * matP φ b) ⊗ₖ (matC e (DezaIndex.ofOption a) α *
              matC e (DezaIndex.ofOption b) β) =
          (∑ b ∈ Finset.univ.erase a, matP φ a * matP φ b) ⊗ₖ
            allOnes ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
      intro a
      rw [sum_kronecker]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      rw [lemma_CD_mul e a b α β, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp_rw [hterm]
    rw [← sum_kronecker, lemma_CD_sum_P_mul_P, Matrix.smul_kronecker]
  rw [hprod, hdiag, hoff]
  abel

/-- Square formula for `N_α^2` (Theorem 3, Part 1). -/
theorem matN_sq {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    matN e φ α * matN e φ α =
      ((2 * Fintype.card F * (Fintype.card F + 1) : ℕ) : ℤ) • 1 +
      ((3 * Fintype.card F : ℕ) : ℤ) • matM e φ 0 +
      ((2 * Fintype.card F : ℕ) : ℤ) •
        (allOnes (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) - 1 -
          matM e φ 0) := by
  rw [matN_mul_matN, sub_self, lemma_CD_sum_D, kronShift_zero, Matrix.one_kronecker_one,
    sub_add_cancel, allOnes_kronecker_allOnes]
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    allOnes_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases huv : u = v <;> simp [hij, huv] <;> ring

/-! ### Theorem 3: Deza Graph Parameters, Repaired Decomposition, and Counterexamples -/

/-- The simple graph `D_α` with adjacency matrix `matN e φ α`. -/
def dezaGraph {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    SimpleGraph (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) where
  Adj u v := matN e φ α u v = 1
  symm := ⟨fun u v h ↦ by
    have ht := congr_fun (congr_fun (matN_transpose e φ α) v) u
    simpa [Matrix.transpose_apply, h] using ht.symm⟩
  loopless := ⟨fun u h ↦ by
    rw [matN_diag_zero] at h
    exact zero_ne_one h⟩

/-- Adjacency characterization for `dezaGraph`. -/
@[simp]
lemma dezaGraph_adj {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F)
    (u v : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    (dezaGraph e φ α).Adj u v ↔ matN e φ α u v = 1 :=
  Iff.rfl

/-- Decidability of adjacency for `dezaGraph`. -/
instance instDecidableRelDezaGraphAdj {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    DecidableRel (dezaGraph e φ α).Adj :=
  fun u v ↦ decidable_of_iff (matN e φ α u v = 1) (dezaGraph_adj e φ α u v).symm

/-- The integer adjacency matrix of `dezaGraph e φ α` equals `matN e φ α`. -/
lemma dezaGraph_adjMatrix_eq_matN {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    (dezaGraph e φ α).adjMatrix ℤ = matN e φ α := by
  ext u v
  simp only [SimpleGraph.adjMatrix_apply, dezaGraph_adj]
  rcases matN_isZeroOne e φ α u v with h | h <;> simp [h]

private lemma adjMatrix_mul_adjMatrix_apply_eq_card_commonNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) u v = (Fintype.card (G.commonNeighbors u v) : ℤ) := by
  classical
  rw [Matrix.mul_apply]
  have hsum :
      ∑ w : V, G.adjMatrix ℤ u w * G.adjMatrix ℤ w v =
        ∑ w : V, if w ∈ G.commonNeighbors u v then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_commonNeighbors]
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w
    · simp [h1, h2, (G.adj_comm v w).mp h2]
    · have h2' : ¬ G.Adj w v := fun h ↦ h2 ((G.adj_comm w v).mp h)
      simp [h1, h2, h2']
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsum]
  simp [Finset.sum_boole, Fintype.card_ofFinset]

private lemma adjMatrix_mul_adjMatrix_diag_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) u u = (G.degree u : ℤ) := by
  rw [adjMatrix_mul_adjMatrix_apply_eq_card_commonNeighbors]
  congr 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, by simpa [SimpleGraph.mem_neighborFinset] using hw.1⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨w, by
          have h : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
          exact ⟨h, h⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- A `k`-regular simple graph on `n` vertices is a Deza graph with parameters `(n, k, b, a)` if
`a ≤ b` and any two distinct vertices have either `b` or `a` common neighbors (Appendix A). -/
structure IsDezaGraphWith {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n k b a : ℕ) : Prop where
  card : Fintype.card V = n
  a_le_b : a ≤ b
  regular : ∀ u : V, G.degree u = k
  commonNeighbors_eq_or : ∀ u v : V, u ≠ v →
    Fintype.card (G.commonNeighbors u v) = b ∨ Fintype.card (G.commonNeighbors u v) = a

/-- **Theorem 3, Part 1**: For every `α ∈ F`, `dezaGraph e φ α` is a Deza graph with parameters
`(q^2(2q + 3), 2q(q + 1), 3q, 2q)` where `q = Fintype.card F`. -/
theorem theorem_3_isDezaGraphWith {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    IsDezaGraphWith (dezaGraph e φ α)
      (Fintype.card F ^ 2 * (2 * Fintype.card F + 3))
      (2 * Fintype.card F * (Fintype.card F + 1))
      (3 * Fintype.card F)
      (2 * Fintype.card F) := by
  refine
    { card := ?_
      a_le_b := by omega
      regular := ?_
      commonNeighbors_eq_or := ?_ }
  · rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ← Fintype.card_congr e.toEquiv]
    ring
  · intro u
    have hdeg := adjMatrix_mul_adjMatrix_diag_eq_degree (dezaGraph e φ α) u
    rw [dezaGraph_adjMatrix_eq_matN, matN_sq] at hdeg
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      allOnes_apply, matM_zero_diag_zero, smul_eq_mul, mul_one, sub_self, mul_zero,
      add_zero] at hdeg
    exact Int.ofNat.inj hdeg.symm
  · intro u v huv
    have hcn := adjMatrix_mul_adjMatrix_apply_eq_card_commonNeighbors (dezaGraph e φ α) u v
    rw [dezaGraph_adjMatrix_eq_matN, matN_sq] at hcn
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
      allOnes_apply, smul_eq_mul, mul_zero, zero_add, sub_zero] at hcn
    rcases matM_zero_isZeroOne e φ u v with hm | hm
    · right
      rw [hm] at hcn
      simp only [mul_zero, zero_add, sub_zero, mul_one] at hcn
      exact Int.ofNat.inj hcn.symm
    · left
      rw [hm] at hcn
      simp only [mul_one, sub_self, mul_zero, add_zero] at hcn
      exact Int.ofNat.inj hcn.symm

/-- **Theorem 3, Part 2 (Sum Identity)**: Summing `matN e φ α` over `α ∈ F` yields the adjacency
matrix `(J_{2q+3} - I_{2q+3}) ⊗ J_{q^2}` of the complete `(2q + 3)`-partite graph with parts of
size `q^2`. -/
theorem theorem_3_sum_matN {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    ∑ α : F, matN e φ α =
      (allOnes (ZMod (2 * Fintype.card F + 3)) - 1) ⊗ₖ
        allOnes ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
  simp_rw [matN_def]
  rw [Finset.sum_comm]
  simp_rw [← kronecker_sum, lemma_CD_sum_alpha]
  rw [← sum_kronecker, sum_matP]

/-- **Theorem 3, Part 2 (Repaired Matrix Decomposition)**:
`∑ α, N_α + I_{2q+3} ⊗ J_{q^2} = J_{q^2(2q+3)}`. -/
theorem theorem_3_decomposition {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    ∑ α : F, matN e φ α +
      (1 : Matrix (ZMod (2 * Fintype.card F + 3)) (ZMod (2 * Fintype.card F + 3)) ℤ) ⊗ₖ
        allOnes ((Fin m → ZMod p) × (Fin m → ZMod p)) =
      allOnes (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) := by
  rw [theorem_3_sum_matN, ← Matrix.add_kronecker, sub_add_cancel, allOnes_kronecker_allOnes]

/-- **Theorem 3, Part 2 (Edge-Disjointness)**: Distinct graphs `dezaGraph e φ α` and
`dezaGraph e φ β` (`α ≠ β`) share no edges. -/
theorem theorem_3_disjoint_edges {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) {α β : F} (hαβ : α ≠ β)
    (u v : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    ¬ ((dezaGraph e φ α).Adj u v ∧ (dezaGraph e φ β).Adj u v) := by
  classical
  rintro ⟨hα, hβ⟩
  rw [dezaGraph_adj] at hα hβ
  have hnonneg : ∀ γ : F, 0 ≤ matN e φ γ u v := by
    intro γ
    rcases matN_isZeroOne e φ γ u v with h | h <;> omega
  have hsub : ({α, β} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
  have hge :
      matN e φ α u v + matN e φ β u v ≤ ∑ γ : F, matN e φ γ u v := by
    calc
      matN e φ α u v + matN e φ β u v
          = ∑ γ ∈ ({α, β} : Finset F), matN e φ γ u v := by
              rw [Finset.sum_pair hαβ]
      _ ≤ ∑ γ : F, matN e φ γ u v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ ↦ hnonneg γ
  have hsum : (∑ γ : F, matN e φ γ u v) = ((∑ γ : F, matN e φ γ) u v) := by
    rw [Matrix.sum_apply]
  rw [hsum, theorem_3_sum_matN, Matrix.kroneckerMap_apply, Matrix.sub_apply, allOnes_apply,
    allOnes_apply, mul_one, Matrix.one_apply, hα, hβ] at hge
  by_cases huv : u.1 = v.1
  · simp [huv] at hge
  · simp [huv] at hge

/-- **Theorem 3, Part 2 (Complete Multipartite Edge Cover)**: Two vertices are adjacent in at least
one (hence uniquely one) `dezaGraph e φ α` iff they lie in distinct `ZMod (2q + 3)`-parts. -/
theorem theorem_3_complete_multipartite_iff {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1))
    (u v : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    (∃ α : F, (dezaGraph e φ α).Adj u v) ↔ u.1 ≠ v.1 := by
  have hsum : (∑ α : F, matN e φ α u v) = if u.1 = v.1 then 0 else 1 := by
    rw [← Matrix.sum_apply, theorem_3_sum_matN, Matrix.kroneckerMap_apply, Matrix.sub_apply,
      allOnes_apply, allOnes_apply, mul_one, Matrix.one_apply]
    split_ifs <;> norm_num
  have hnonneg : ∀ α : F, 0 ≤ matN e φ α u v := fun α ↦ by
    rcases matN_isZeroOne e φ α u v with h | h <;> omega
  constructor
  · rintro ⟨α, hα⟩ heq
    rw [dezaGraph_adj] at hα
    simp only [heq, ↓reduceIte] at hsum
    have hle : matN e φ α u v ≤ ∑ γ : F, matN e φ γ u v :=
      Finset.single_le_sum (fun γ _ ↦ hnonneg γ) (Finset.mem_univ α)
    omega
  · intro hne
    simp only [hne, ↓reduceIte] at hsum
    by_contra hno
    push Not at hno
    have hzero : ∑ α : F, matN e φ α u v = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hna : matN e φ α u v ≠ 1 := by simpa [dezaGraph_adj] using hno α
      rcases matN_isZeroOne e φ α u v with h | h
      · exact h
      · exact False.elim (hna h)
    omega

/-- **Theorem 3, Erratum Counterexample 1**: For every finite field `F`, the sum `∑ α, N_α` is
strictly distinct from the adjacency matrix `J - I` of the complete graph `K_{q^2(2q+3)}`, and the
family has `q` graphs rather than `q - 1`. -/
theorem theorem_3_not_complete_graph_decomp {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    (∑ α : F, matN e φ α ≠
      allOnes (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) - 1) ∧
    Fintype.card F ≠ Fintype.card F - 1 := by
  constructor
  · intro h
    let u₁ : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p)) := (0, (0, 0))
    let u₂ : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p)) := (0, (0, e 1))
    have hu : u₁ ≠ u₂ := by
      intro heq
      have h2 : (0 : Fin m → ZMod p) = e 1 := by
        simpa [u₁, u₂] using congrArg (fun x ↦ x.2.2) heq
      have h10 : (0 : F) = 1 := e.injective (by simpa using h2)
      exact zero_ne_one h10
    have hEntry := congr_fun (congr_fun h u₁) u₂
    rw [theorem_3_sum_matN] at hEntry
    simp [u₁, u₂, Matrix.one_apply_ne hu] at hEntry
  · have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    omega

/-! ### Theorem 3, Erratum Counterexample 2: Non-Isomorphism for `q = 2` -/

private lemma trace_reindex_eq {V W R : Type*} [Fintype V] [Fintype W] [AddCommMonoid R]
    (e : V ≃ W) (M : Matrix V V R) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma trace_adjMatrix_pow_eq_of_iso {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [CommRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ψ : G ≃g H) (k : ℕ) :
    Matrix.trace ((G.adjMatrix R) ^ k) = Matrix.trace ((H.adjMatrix R) ^ k) := by
  have hreind : H.adjMatrix R = Matrix.reindexAlgEquiv R R ψ.toEquiv (G.adjMatrix R) := by
    ext w₁ w₂
    rw [congrFun (Matrix.coe_reindexAlgEquiv R R ψ.toEquiv) _]
    simp only [SimpleGraph.adjMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (ψ.symm.map_adj_iff.mpr h1))
    · exact False.elim (h1 (ψ.symm.map_adj_iff.mp h2))
    · rfl
  rw [hreind, ← map_pow, congrFun (Matrix.coe_reindexAlgEquiv R R ψ.toEquiv) _]
  exact (trace_reindex_eq ψ.toEquiv _).symm

private def blockCircMat (B : ZMod 7 → Matrix (Fin 4) (Fin 4) (ZMod 3)) :
    Matrix (ZMod 7 × Fin 4) (ZMod 7 × Fin 4) (ZMod 3) :=
  Matrix.of fun p q ↦ B (q.1 - p.1) p.2 q.2

private def blockCircConv (A B : ZMod 7 → Matrix (Fin 4) (Fin 4) (ZMod 3)) (k : ZMod 7) :
    Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  ∑ r : ZMod 7, A r * B (k - r)

private lemma blockCircMat_mul (A B : ZMod 7 → Matrix (Fin 4) (Fin 4) (ZMod 3)) :
    blockCircMat A * blockCircMat B = blockCircMat (blockCircConv A B) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Matrix.mul_apply, blockCircMat, Matrix.of_apply, blockCircConv, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun t ↦ ?_
  simp only [Equiv.subRight_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsub : j - t = j - i - (t - i) := by abel
  rw [hsub]

private lemma blockCircMat_trace (B : ZMod 7 → Matrix (Fin 4) (Fin 4) (ZMod 3)) :
    Matrix.trace (blockCircMat B) = Matrix.trace (B 0) := by
  simp only [Matrix.trace, Matrix.diag, blockCircMat, Matrix.of_apply, sub_self]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h71 : ((7 : ℕ) : ZMod 3) = 1 := by decide
  rw [h71, one_mul]

/-- The canonical `ZMod 2`-linear equivalence `ZMod 2 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2)`. -/
def zmod2LinearEquiv : ZMod 2 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) where
  toFun x _ := x
  invFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i; rfl

/-- The bijection `Option (ZMod 2) ≃ Fin 3` mapping `none ↦ 0`, `some 0 ↦ 1`, `some 1 ↦ 2`. -/
def zmod2OptionEquiv : Option (ZMod 2) ≃ Fin (Fintype.card (ZMod 2) + 1) where
  toFun
    | none => 0
    | some 0 => 1
    | some 1 => 2
  invFun
    | 0 => none
    | 1 => some 0
    | 2 => some 1
  left_inv a := by
    rcases a with _ | x
    · rfl
    · fin_cases x <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private def fin4Equiv : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) ≃ Fin 4 where
  toFun p := ⟨2 * (p.1 0).val + (p.2 0).val, by
    have h1 : (p.1 0).val < 2 := ZMod.val_lt (p.1 0)
    have h2 : (p.2 0).val < 2 := ZMod.val_lt (p.2 0)
    omega⟩
  invFun k := (fun _ ↦ ((k.val / 2 : ℕ) : ZMod 2), fun _ ↦ ((k.val % 2 : ℕ) : ZMod 2))
  left_inv p := by
    rcases p with ⟨f, g⟩
    have hf : f = fun _ ↦ f 0 := funext fun i ↦ by fin_cases i; rfl
    have hg : g = fun _ ↦ g 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hf, hg]
    ext i <;> fin_cases i
    · change (((2 * (f 0).val + (g 0).val) / 2 : ℕ) : ZMod 2) = f 0
      have h1 : (f 0).val < 2 := ZMod.val_lt (f 0)
      have h2 : (g 0).val < 2 := ZMod.val_lt (g 0)
      have hdiv : (2 * (f 0).val + (g 0).val) / 2 = (f 0).val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · change (((2 * (f 0).val + (g 0).val) % 2 : ℕ) : ZMod 2) = g 0
      have h2 : (g 0).val < 2 := ZMod.val_lt (g 0)
      have hmod : (2 * (f 0).val + (g 0).val) % 2 = (g 0).val := by omega
      rw [hmod, ZMod.natCast_zmod_val]
  right_inv k := by
    fin_cases k <;> decide

private def blockB0 : ZMod 7 → Matrix (Fin 4) (Fin 4) (ZMod 3)
  | 1 => !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0]
  | 6 => !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0]
  | 2 => !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]
  | 5 => !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]
  | 3 => !![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, 1, 0; 1, 0, 0, 1]
  | 4 => !![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, 1, 0; 1, 0, 0, 1]
  | 0 => 0

private def blockB1 : ZMod 7 → Matrix (Fin 4) (Fin 4) (ZMod 3)
  | 1 => !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1]
  | 6 => !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1]
  | 2 => !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1]
  | 5 => !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1]
  | 3 => !![0, 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0]
  | 4 => !![0, 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0]
  | 0 => 0

private def zmod7Equiv : ZMod (2 * Fintype.card (ZMod 2) + 3) ≃+* ZMod 7 :=
  ZMod.ringEquivCongr (by rw [ZMod.card])

private lemma zmod2_kron_apply (x y : Fin 1 → ZMod 2) (γ : ZMod 2) :
    (kronShift zmod2LinearEquiv γ * kronBackId 2 1) x y =
      if x 0 + γ + y 0 = 1 then 1 else 0 := by
  rw [kronShift_mul_kronBackId_apply_eq_ite]
  have hiff : (x + zmod2LinearEquiv γ + y = fun _ ↦ (-1 : ZMod 2)) ↔ x 0 + γ + y 0 = 1 := by
    constructor
    · intro h
      have h0 := congrFun h 0
      change x 0 + γ + y 0 = (-1 : ZMod 2) at h0
      simpa using h0
    · intro h
      funext i
      fin_cases i
      change x 0 + γ + y 0 = (-1 : ZMod 2)
      simpa using h
  simp only [hiff]

private lemma zmod2_matC_eval (a : Option (ZMod 2)) (α : ZMod 2)
    (u v : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :
    matC zmod2LinearEquiv (DezaIndex.ofOption a) α u v =
      match a with
      | none => if u.1 0 + α + v.1 0 = 1 then 1 else 0
      | some 0 => if u.2 0 + α + v.2 0 = 1 then 1 else 0
      | some 1 => if u.1 0 + v.1 0 + α = u.2 0 + v.2 0 then 1 else 0 := by
  rcases a with _ | a
  · simp only [DezaIndex.ofOption_none, matC_y, Matrix.kroneckerMap_apply, allOnes_apply, mul_one,
      zmod2_kron_apply]
  · simp only [DezaIndex.ofOption_some, matC_field, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      zmod2_kron_apply]
    have hsum2 : ∀ f : ZMod 2 → ℤ, ∑ c : ZMod 2, f c = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
    rw [hsum2]
    generalize u.1 0 = x1, v.1 0 = x2, u.2 0 = y1, v.2 0 = y2
    fin_cases a <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
      fin_cases α <;> decide

private lemma zmod2_matN_eq_blockCirc (α : ZMod 2)
    (i j : ZMod 7) (u v : Fin 4) :
    ((dezaGraph zmod2LinearEquiv zmod2OptionEquiv α).adjMatrix (ZMod 3))
      (zmod7Equiv.symm i, fin4Equiv.symm u) (zmod7Equiv.symm j, fin4Equiv.symm v) =
    (if α = 0 then blockB0 else blockB1) (j - i) u v := by
  simp only [SimpleGraph.adjMatrix_apply, dezaGraph_adj]
  rw [matN_def, Matrix.sum_apply, Fintype.sum_option]
  have hsum2 : ∀ f : ZMod 2 → ℤ, ∑ a : ZMod 2, f a = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  rw [hsum2]
  simp only [Matrix.kroneckerMap_apply, matP_apply, phiShift_def, zmod2_matC_eval]
  have h0 : (zmod2OptionEquiv none).val + 1 = 1 := rfl
  have h1 : (zmod2OptionEquiv (some 0)).val + 1 = 2 := rfl
  have h2 : (zmod2OptionEquiv (some 1)).val + 1 = 3 := rfl
  have hshift_pos : ∀ (n : ℕ),
      (zmod7Equiv.symm j = zmod7Equiv.symm i + (n : ZMod (2 * Fintype.card (ZMod 2) + 3))) ↔
        j - i = (n : ZMod 7) := by
    intro n
    constructor
    · intro h
      have h' := congrArg zmod7Equiv h
      simp only [map_add, map_natCast, RingEquiv.apply_symm_apply] at h'
      rw [h']
      abel
    · intro h
      apply zmod7Equiv.injective
      simp only [map_add, map_natCast, RingEquiv.apply_symm_apply]
      calc
        j = i + (j - i) := by abel
        _ = i + (n : ZMod 7) := by rw [h]
  have hshift_neg : ∀ (n : ℕ),
      (zmod7Equiv.symm j = zmod7Equiv.symm i + -(n : ZMod (2 * Fintype.card (ZMod 2) + 3))) ↔
        j - i = -(n : ZMod 7) := by
    intro n
    constructor
    · intro h
      have h' := congrArg zmod7Equiv h
      simp only [map_add, map_neg, map_natCast, RingEquiv.apply_symm_apply] at h'
      rw [h']
      abel
    · intro h
      apply zmod7Equiv.injective
      simp only [map_add, map_neg, map_natCast, RingEquiv.apply_symm_apply]
      calc
        j = i + (j - i) := by abel
        _ = i + -(n : ZMod 7) := by rw [h]
  simp only [h0, h1, h2, hshift_pos, hshift_neg]
  generalize j - i = k
  fin_cases α <;> fin_cases k <;> fin_cases u <;> fin_cases v <;> decide

private lemma dezaGraph_zmod2_trace_pow7 (α : ZMod 2) :
    Matrix.trace (((dezaGraph zmod2LinearEquiv zmod2OptionEquiv α).adjMatrix (ZMod 3)) ^ 7) =
      let B := if α = 0 then blockB0 else blockB1
      let B2 := blockCircConv B B
      let B4 := blockCircConv B2 B2
      let B3 := blockCircConv B2 B
      Matrix.trace (blockCircConv B4 B3 0) := by
  let eProd :
      ZMod (2 * Fintype.card (ZMod 2) + 3) × ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) ≃
        ZMod 7 × Fin 4 :=
    Equiv.prodCongr zmod7Equiv.toEquiv fin4Equiv
  let B := if α = 0 then blockB0 else blockB1
  have hreind :
      Matrix.reindexAlgEquiv (ZMod 3) (ZMod 3) eProd
        ((dezaGraph zmod2LinearEquiv zmod2OptionEquiv α).adjMatrix (ZMod 3)) =
      blockCircMat B := by
    ext ⟨i, u⟩ ⟨j, v⟩
    rw [congrFun (Matrix.coe_reindexAlgEquiv (ZMod 3) (ZMod 3) eProd) _]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eProd, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, blockCircMat, Matrix.of_apply]
    exact zmod2_matN_eq_blockCirc α i j u v
  have htrace :
      Matrix.trace (((dezaGraph zmod2LinearEquiv zmod2OptionEquiv α).adjMatrix (ZMod 3)) ^ 7) =
        Matrix.trace ((blockCircMat B) ^ 7) := by
    rw [← hreind, ← map_pow, congrFun (Matrix.coe_reindexAlgEquiv (ZMod 3) (ZMod 3) eProd) _]
    exact (trace_reindex_eq eProd _).symm
  rw [htrace]
  have hpow :
      (blockCircMat B) ^ 7 =
        blockCircMat (blockCircConv (blockCircConv (blockCircConv B B) (blockCircConv B B))
          (blockCircConv (blockCircConv B B) B)) := by
    have h2 : (blockCircMat B) ^ 2 = blockCircMat (blockCircConv B B) := by
      rw [sq, blockCircMat_mul]
    have h4 : (blockCircMat B) ^ 4 =
        blockCircMat (blockCircConv (blockCircConv B B) (blockCircConv B B)) := by
      calc
        (blockCircMat B) ^ 4 = (blockCircMat B) ^ (2 + 2) := rfl
        _ = (blockCircMat B) ^ 2 * (blockCircMat B) ^ 2 := pow_add _ 2 2
        _ = blockCircMat (blockCircConv (blockCircConv B B) (blockCircConv B B)) := by
              rw [h2, blockCircMat_mul]
    have h3 : (blockCircMat B) ^ 3 = blockCircMat (blockCircConv (blockCircConv B B) B) := by
      calc
        (blockCircMat B) ^ 3 = (blockCircMat B) ^ (2 + 1) := rfl
        _ = (blockCircMat B) ^ 2 * (blockCircMat B) ^ 1 := pow_add _ 2 1
        _ = blockCircMat (blockCircConv (blockCircConv B B) B) := by
              rw [pow_one, h2, blockCircMat_mul]
    calc
      (blockCircMat B) ^ 7 = (blockCircMat B) ^ (4 + 3) := rfl
      _ = (blockCircMat B) ^ 4 * (blockCircMat B) ^ 3 := pow_add _ 4 3
      _ = blockCircMat (blockCircConv (blockCircConv (blockCircConv B B) (blockCircConv B B))
            (blockCircConv (blockCircConv B B) B)) := by
            rw [h4, h3, blockCircMat_mul]
  rw [hpow, blockCircMat_trace]

private lemma trace_blockB0_pow7 :
    (let B2 := blockCircConv blockB0 blockB0
     let B4 := blockCircConv B2 B2
     let B3 := blockCircConv B2 blockB0
     Matrix.trace (blockCircConv B4 B3 0)) = 2 := by
  decide

private lemma trace_blockB1_pow7 :
    (let B2 := blockCircConv blockB1 blockB1
     let B4 := blockCircConv B2 B2
     let B3 := blockCircConv B2 blockB1
     Matrix.trace (blockCircConv B4 B3 0)) = 1 := by
  decide

/-- **Theorem 3, Erratum Counterexample 2**: For `F = ZMod 2` (`q = 2`), the two Deza graphs
`dezaGraph zmod2LinearEquiv zmod2OptionEquiv 0` and `dezaGraph zmod2LinearEquiv zmod2OptionEquiv 1`
are non-isomorphic, separated by `trace (A^7)` modulo `3` (`2` vs. `1`). -/
theorem theorem_3_not_pairwise_isomorphic :
    IsEmpty (dezaGraph zmod2LinearEquiv zmod2OptionEquiv 0 ≃g
      dezaGraph zmod2LinearEquiv zmod2OptionEquiv 1) := by
  refine ⟨fun ψ ↦ ?_⟩
  have htr := trace_adjMatrix_pow_eq_of_iso (R := ZMod 3) ψ 7
  rw [dezaGraph_zmod2_trace_pow7 0, dezaGraph_zmod2_trace_pow7 1] at htr
  simp only [↓reduceIte, one_ne_zero, trace_blockB0_pow7, trace_blockB1_pow7] at htr
  exact absurd htr (by decide)

/-! ### Proposition 1: Commutativity Criterion -/

/-- **Proposition 1**: The adjacency matrices `N_α` (`α ∈ F`) pairwise commute if and only if the
characteristic `p` of `F` equals `2`. -/
theorem proposition_1_commute_iff {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Fact p.Prime] [CharP F p] [Module (ZMod p) F]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    (∀ α β : F, matN e φ α * matN e φ β = matN e φ β * matN e φ α) ↔ p = 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constructor
  · intro hcomm
    by_contra hp
    have hEntry :=
      congr_fun
        (congr_fun (hcomm 1 0) ((0 : ZMod (2 * Fintype.card F + 3)), (0, 0)))
        ((0 : ZMod (2 * Fintype.card F + 3)), (0, e 1))
    have heval :
        ∀ (α β : F), α - β ≠ 0 →
          (matN e φ α * matN e φ β)
            ((0 : ZMod (2 * Fintype.card F + 3)), (0, 0))
            ((0 : ZMod (2 * Fintype.card F + 3)), (0, e 1)) =
          2 * (Fintype.card F : ℤ) * (Fintype.card F : ℤ) *
            kronShift e (α - β) 0 (e 1) := by
      intro α β hne
      rw [matN_mul_matN, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply,
        allOnes_apply, allOnes_apply, Matrix.one_apply_eq, matM_block_diag_zero, lemma_CD_sum_D,
        Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
        Matrix.add_apply, Matrix.sub_apply, allOnes_apply, allOnes_apply, Matrix.one_apply_eq]
      have h00 : kronShift e (α - β) 0 0 = 0 := by
        rw [kronShift_apply_eq_ite]
        refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
        have he0 : e (α - β) = e 0 := by simpa using h.symm
        exact hne (e.injective he0)
      rw [h00]
      simp only [smul_eq_mul, one_mul, sub_self, mul_zero, add_zero, mul_one]
      ring
    have h10 : (1 : F) - 0 ≠ 0 := by simp
    have h01 : (0 : F) - 1 ≠ 0 := by simp
    rw [heval 1 0 h10, heval 0 1 h01] at hEntry
    have hk1 : kronShift e (1 - 0) 0 (e 1) = 1 := by
      simp [kronShift_apply_eq_ite]
    have hk2 : kronShift e (0 - 1) 0 (e 1) = 0 := by
      rw [kronShift_apply_eq_ite]
      refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
      have h1 : (1 : F) = -1 := e.injective (by simpa using h)
      have h2 : ((2 : ℕ) : F) = 0 := by
        calc
          ((2 : ℕ) : F) = 1 + 1 := by norm_num
          _ = 1 + (-1) := by rw [← h1]
          _ = 0 := add_neg_cancel 1
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h2
      have hpeq : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
        (Fact.out : p.Prime).ne_one
      exact hp hpeq
    rw [hk1, hk2, mul_one, mul_zero] at hEntry
    have hq : (0 : ℤ) < (Fintype.card F : ℤ) := Int.natCast_pos.mpr Fintype.card_pos
    nlinarith
  · rintro rfl α β
    have hsub : α - β = β - α := by
      have h2 : (2 : F) = 0 := by
        simpa using (CharP.cast_eq_zero F 2)
      have hadd : (α - β) + (α - β) = 0 := by
        calc
          (α - β) + (α - β) = (2 : F) * (α - β) := by ring
          _ = 0 := by rw [h2, zero_mul]
      have hneg_eq : α - β = -(α - β) := eq_neg_of_add_eq_zero_left hadd
      calc
        α - β = -(α - β) := hneg_eq
        _ = β - α := by ring
    rw [matN_mul_matN, matN_mul_matN, hsub]

/-- **Proposition 1 (Cardinality Form)**: The adjacency matrices `N_α` (`α ∈ F`) pairwise commute
if and only if `Fintype.card F = 2 ^ m`. -/
theorem proposition_1_commute_iff_card_eq_two_pow {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Fact p.Prime] [CharP F p] [Module (ZMod p) F]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    (∀ α β : F, matN e φ α * matN e φ β = matN e φ β * matN e φ α) ↔
      Fintype.card F = 2 ^ m := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcard : Fintype.card F = p ^ m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hm : m ≠ 0 := by
    intro hm0
    rw [hm0, pow_zero] at hcard
    have hlt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  rw [proposition_1_commute_iff e φ, hcard]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.pow_left_injective hm h⟩

/-! ### Example 6: Subspace Codes from Deza Graphs and Deza Digraphs of Type II -/

/-- Every entry of `matN e φ α * (matN e φ β)ᵀ` is divisible by `q = Fintype.card F`. -/
theorem matN_mul_transpose_dvd_card {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (α β : F)
    (u v : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    (Fintype.card F : ℤ) ∣ (matN e φ α * (matN e φ β)ᵀ) u v := by
  rw [matN_transpose, matN_mul_matN]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine dvd_add (dvd_add ?_ ?_) (dvd_mul_right _ _)
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private lemma char_dvd_card_of_finite_field {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [CharP F p] :
    (p : ℤ) ∣ (Fintype.card F : ℤ) := by
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  rw [hn]
  exact_mod_cast dvd_pow_self p n.ne_zero

/-- **Example 6 (Deza Digraphs of Type II, Self-Orthogonal)**: Any family `N : F → Matrix n n ℤ`
whose pairwise Gram products `N α * (N β)ᵀ` have all entries divisible by `q = Fintype.card F`
yields a self-orthogonal subspace code over `F`. -/
theorem example_6_deza_digraph_selfOrthogonal {F n : Type*} [Field F] [Fintype F] [Fintype n]
    (N : F → Matrix n n ℤ)
    (hdvd : ∀ α β x y, (Fintype.card F : ℤ) ∣ (N α * (N β)ᵀ) x y) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F N) := by
  refine theorem_1_selfOrthogonal (p := ringChar F) N fun α β x y ↦ ?_
  exact dvd_trans (char_dvd_card_of_finite_field (F := F) (p := ringChar F)) (hdvd α β x y)

/-- **Example 6 (Deza Digraphs of Type II, LCD)**: Any family `N : F → Matrix n n ℤ` whose
pairwise Gram products `N α * (N β)ᵀ` have all entries divisible by `q = Fintype.card F` yields
an LCD subspace code over `F`. -/
theorem example_6_deza_digraph_lcd {F n : Type*} [Field F] [Fintype F] [Fintype n] [DecidableEq n]
    (N : F → Matrix n n ℤ)
    (hdvd : ∀ α β x y, (Fintype.card F : ℤ) ∣ (N α * (N β)ᵀ) x y) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F N) := by
  refine theorem_1_lcd (p := ringChar F) N fun α β x y ↦ ?_
  exact dvd_trans (char_dvd_card_of_finite_field (F := F) (p := ringChar F)) (hdvd α β x y)

/-- **Example 6 (Deza Graphs, Self-Orthogonal)**: The row spaces of nonzero elements in the
`F`-linear span of `{matN e φ α | α ∈ F}` form a self-orthogonal subspace code. -/
theorem example_6_deza_graph_selfOrthogonal {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F (matN e φ)) :=
  example_6_deza_digraph_selfOrthogonal (matN e φ) (matN_mul_transpose_dvd_card e φ)

/-- **Example 6 (Deza Graphs, LCD)**: The row spaces of `[X | γ I]` for nonzero `X` in the
`F`-linear span of `{matN e φ α | α ∈ F}` and nonzero `γ ∈ F` form an LCD subspace code. -/
theorem example_6_deza_graph_lcd {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    IsLCDSubspaceCode (augmentedRowSpaceCode F (matN e φ)) :=
  example_6_deza_digraph_lcd (matN e φ) (matN_mul_transpose_dvd_card e φ)

end

end Papers.arxiv_2407_05695
