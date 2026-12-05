module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi
   Lai, "Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via
   Reliable Subset Reduction", arXiv:2412.21118 (v4), https://arxiv.org/abs/2412.21118v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Ordered Statistics Decoding (OSD-0, OSD-w, DFS Enumeration, and Complexity)

This module formalizes the binary ordered statistics decoding (OSD) framework for an arbitrary
binary parity-check matrix `M : Matrix ρ κ (ZMod 2)` under standard Lean axioms.

## Main declarations

- `OSDDecomposition`, `exists_osdDecomposition`: systematic row-reduced `[I_r A; 0 0]` block
  decomposition of rank `M.rank` (`OSDDecomposition.rank_eq`).
- `greedyPivotSet`, `card_greedyPivotSet`, `greedyPivotPerm`, `greedyOSDDecomposition`:
  left-to-right greedy Gaussian-elimination column pivot selection along any reliability order
  `π`, with upper-echelon vanishing (`greedyOSDDecomposition_rightBlock_eq_zero_of_lt`),
  reliability-order preservation (`greedyOSDDecomposition_reliable_order`), and order
  factorization (`exists_osdDecomposition_respecting_order`,
  `exists_greedy_osdDecomposition_respecting_order`).
- `OSDDecomposition.modifiedSyndrome`, `OSDDecomposition.unreliablePart`,
  `OSDDecomposition.reliablePart`, `OSDDecomposition.reassemble`,
  `OSDDecomposition.osd0Output`: order-0 OSD reconstruction, syndrome validity
  (`OSDDecomposition.osd0Output_valid`), and uniqueness (`OSDDecomposition.osd0Output_unique`).
- `OSDDecomposition.flipBasisVec`, `OSDDecomposition.osdCandidate`, `flipUpdateCost`:
  reliable-bit flip basis vectors, candidate bijection
  (`OSDDecomposition.osdCandidate_surjective_solutions`), single-bit update
  (`OSDDecomposition.osdCandidate_add_single`), and `O(n)` update cost (`flipUpdateCost_isBigO`).
- `flipPatternsLe`, `OSDDecomposition.osdCandidates`, `dfsSubtree`, `dfsFlipList`,
  `gaussianElimOps`, `osdWCandidateCount`, `osdWTotalOps`: order-`w` candidate set, duplicate-free
  DFS enumeration (`dfsFlipList_nodup`, `length_dfsFlipList`, `dfs_child_flip_spec`), and
  complexity bounds (`osdWCandidateCount_isBigO`, `osdWCandidateCount_add_isBigO`,
  `gaussianElimOps_isBigO_cube`, `osdWTotalOps_isBigO`, `osdWTotalOps_isBigO_cube_of_le_two`).

## Source correspondence

Kung, Kuo, and Lai, `arXiv:2412.21118v4` (`BPOSD_TIT_v4.4.tex`):
, , ,
, , ,
, , , and
.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

/-! ### Private `ZMod 2` and Matrix Utilities -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_vec_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 := by
  ext i; exact zmod2_add_self (u i)

private theorem zmod2_vec_add_cancel_right {α : Type*} (u v : α → ZMod 2) : u + v + v = u := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

private theorem zmod2_vec_add_cancel_left {α : Type*} (u v : α → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private theorem zmod2_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

private theorem submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α α (ZMod 2)) (e : β ≃ α) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j
  simpa [Matrix.mul_apply] using Equiv.sum_comp e (fun a ↦ A (e i) a * B a (e j))

private theorem isUnit_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α (ZMod 2)} (hA : IsUnit A) (e : β ≃ α) :
    IsUnit (A.submatrix e e) := by
  obtain ⟨u, hu⟩ := hA
  let Ainv : Matrix α α (ZMod 2) := ↑(u⁻¹)
  refine ⟨⟨A.submatrix e e, Ainv.submatrix e e, ?_, ?_⟩, rfl⟩
  · rw [submatrix_mul_equiv, ← hu]; simp [Ainv]
  · rw [submatrix_mul_equiv, ← hu]; simp [Ainv]

/-! ### Section 1: Systematic Row-Reduced Decomposition (`eq:s'`, `alg:OSD0` Steps 1–2) -/

/-- A systematic row-reduced block decomposition of a binary matrix `M : Matrix ρ κ (ZMod 2)`
of rank `r`, bringing `rowOp * M` via row/column equivalences into block form `[I_r A; 0 0]`. -/
@[ext]
structure OSDDecomposition {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2)) (r : ℕ) where
  /-- Invertible row-operation matrix representing Gaussian elimination. -/
  rowOp : Matrix ρ ρ (ZMod 2)
  /-- Invertibility of the row-operation matrix. -/
  rowOp_isUnit : IsUnit rowOp
  /-- Partition of row indices into `r` pivot rows and `|ρ| - r` zero rows. -/
  rowEquiv : Fin r ⊕ Fin (Fintype.card ρ - r) ≃ ρ
  /-- Column permutation splitting into `r` independent unreliable columns and `|κ| - r`
  reliable columns. -/
  colEquiv : Fin r ⊕ Fin (Fintype.card κ - r) ≃ κ
  /-- The `r × (|κ| - r)` non-systematic block `A` on the reliable columns. -/
  rightBlock : Matrix (Fin r) (Fin (Fintype.card κ - r)) (ZMod 2)
  /-- Systematic block normal form `(rowOp * M).submatrix rowEquiv colEquiv = [I A; 0 0]`. -/
  eq_fromBlocks :
    (rowOp * M).submatrix rowEquiv colEquiv =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) (ZMod 2)) rightBlock 0 0

namespace OSDDecomposition

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
variable {M : Matrix ρ κ (ZMod 2)} {r : ℕ}

/-- The decomposition rank cannot exceed the number of rows. -/
theorem card_le_rows (D : OSDDecomposition M r) : r ≤ Fintype.card ρ := by
  have h := Fintype.card_congr D.rowEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at h; omega

/-- The decomposition rank cannot exceed the number of columns. -/
theorem card_le_cols (D : OSDDecomposition M r) : r ≤ Fintype.card κ := by
  have h := Fintype.card_congr D.colEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at h; omega

private theorem rank_fromBlocks_one_right_zero_zero {r m c : ℕ}
    (A : Matrix (Fin r) (Fin c) (ZMod 2)) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) (ZMod 2)) A
      (0 : Matrix (Fin m) (Fin r) (ZMod 2)) (0 : Matrix (Fin m) (Fin c) (ZMod 2))).rank = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin c) (ZMod 2) := Matrix.fromBlocks 1 A 0 0
  have hmem : ∀ y : Fin r ⊕ Fin m → ZMod 2,
      y ∈ LinearMap.range B.mulVecLin ↔ ∀ j : Fin m, y (Sum.inr j) = 0 := by
    intro y; constructor
    · rintro ⟨x, rfl⟩ j; change (B *ᵥ x) (Sum.inr j) = 0; simp [B, Matrix.fromBlocks_mulVec]
    · intro hy; refine ⟨Sum.elim (y ∘ Sum.inl) 0, ?_⟩
      change B *ᵥ Sum.elim (y ∘ Sum.inl) 0 = y
      ext (i | j) <;> simp [B, Matrix.fromBlocks_mulVec, hy]
  let e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] LinearMap.range B.mulVecLin :=
    { toFun := fun u ↦ ⟨Sum.elim u 0, (hmem _).mpr fun _ ↦ rfl⟩
      invFun := fun y ↦ (y : Fin r ⊕ Fin m → ZMod 2) ∘ Sum.inl
      map_add' := fun _ _ ↦ Subtype.ext (by ext (i | j) <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext (i | j) <;> simp)
      left_inv := fun _ ↦ by ext i; simp
      right_inv := fun y ↦ Subtype.ext (by ext (i | j) <;> simp [(hmem y.1).mp y.2]) }
  rw [Matrix.rank]
  change Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) = r
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Any systematic row-reduced decomposition of `M` has parameter `r` equal to `M.rank`. -/
theorem rank_eq (D : OSDDecomposition M r) : M.rank = r := by
  have hdet : IsUnit D.rowOp.det := (Matrix.isUnit_iff_isUnit_det _).mp D.rowOp_isUnit
  calc
    M.rank = (D.rowOp * M).rank := (Matrix.rank_mul_eq_right_of_isUnit_det D.rowOp M hdet).symm
    _ = ((D.rowOp * M).submatrix D.rowEquiv D.colEquiv).rank :=
      (Matrix.rank_submatrix (D.rowOp * M) D.rowEquiv D.colEquiv).symm
    _ = (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) (ZMod 2)) D.rightBlock 0 0).rank := by
      rw [D.eq_fromBlocks]
    _ = r := rank_fromBlocks_one_right_zero_zero D.rightBlock

end OSDDecomposition

private theorem card_compl_of_card_eq {α : Type*} [Fintype α] (p : α → Prop)
    [Fintype {x : α // p x}] [Fintype {x : α // ¬ p x}] {r : ℕ}
    (h : Fintype.card {x : α // p x} = r) :
    Fintype.card {x : α // ¬ p x} = Fintype.card α - r := by
  classical
  have hsum : Fintype.card {x : α // p x} + Fintype.card {x : α // ¬ p x} = Fintype.card α := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl p)
  omega

/-- Left-to-right greedy pivot positions along column ordering `π`: indices `k` whose column
is linearly independent of all strictly earlier columns `j < k`. -/
noncomputable def greedyPivotSet {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) : Finset (Fin (Fintype.card κ)) :=
  @Finset.filter (Fin (Fintype.card κ))
    (fun k ↦ (fun r ↦ M r (π k)) ∉
      Submodule.span (ZMod 2) ((fun j r ↦ M r (π j)) '' {j : Fin (Fintype.card κ) | j < k}))
    (Classical.decPred _) Finset.univ

theorem greedyPivotSet_def {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    greedyPivotSet M π =
      @Finset.filter (Fin (Fintype.card κ))
        (fun k ↦ (fun r ↦ M r (π k)) ∉
          Submodule.span (ZMod 2) ((fun j r ↦ M r (π j)) '' {j : Fin (Fintype.card κ) | j < k}))
        (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_greedyPivotSet_iff {ρ κ : Type*} [Fintype κ]
    {M : Matrix ρ κ (ZMod 2)} {π : Fin (Fintype.card κ) ≃ κ} {k : Fin (Fintype.card κ)} :
    k ∈ greedyPivotSet M π ↔
      (fun r ↦ M r (π k)) ∉
        Submodule.span (ZMod 2) ((fun j r ↦ M r (π j)) '' {j : Fin (Fintype.card κ) | j < k}) := by
  simp [greedyPivotSet]

/-- Every column `fun r ↦ M r (π k)` lies in the span of the greedy pivot columns at positions
`j ≤ k`. -/
theorem col_mem_span_greedyPivotSet_le {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) (k : Fin (Fintype.card κ)) :
    (fun r ↦ M r (π k)) ∈ Submodule.span (ZMod 2)
      ((fun j r ↦ M r (π j)) '' {j : Fin (Fintype.card κ) | j ∈ greedyPivotSet M π ∧ j ≤ k}) := by
  suffices ∀ n (k : Fin (Fintype.card κ)), k.1 = n →
      (fun r ↦ M r (π k)) ∈ Submodule.span (ZMod 2)
        ((fun j r ↦ M r (π j)) '' {j : Fin (Fintype.card κ) | j ∈ greedyPivotSet M π ∧ j ≤ k}) from
    this k.1 k rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    by_cases hmem : k ∈ greedyPivotSet M π
    · exact Submodule.subset_span ⟨k, ⟨hmem, le_rfl⟩, rfl⟩
    · refine Submodule.span_le.mpr ?_ (by simpa using hmem)
      rintro _ ⟨j, hjlt : j < k, rfl⟩
      exact Submodule.span_mono
        (by rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨i, ⟨hi1, hi2.trans hjlt.le⟩, rfl⟩)
        (ih j.1 (hk ▸ hjlt) j rfl)

private theorem col_mem_span_greedyPivotSet_lt_of_notMem {ρ κ : Type*} [Fintype κ]
    {M : Matrix ρ κ (ZMod 2)} {π : Fin (Fintype.card κ) ≃ κ} {k : Fin (Fintype.card κ)}
    (hk : k ∉ greedyPivotSet M π) :
    (fun r ↦ M r (π k)) ∈ Submodule.span (ZMod 2)
      ((fun j r ↦ M r (π j)) '' {j : Fin (Fintype.card κ) | j ∈ greedyPivotSet M π ∧ j < k}) := by
  refine Submodule.span_le.mpr ?_ (by simpa using hk)
  rintro _ ⟨j, hjlt : j < k, rfl⟩
  exact Submodule.span_mono
    (by rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨i, ⟨hi1, lt_of_le_of_lt hi2 hjlt⟩, rfl⟩)
    (col_mem_span_greedyPivotSet_le M π j)

/-- The greedy pivot columns of `M` along `π` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_greedyPivotSet {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    LinearIndependent (ZMod 2) (fun j : greedyPivotSet M π ↦ fun r ↦ M r (π j.1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j₀; by_contra hj₀
  let S : Finset (greedyPivotSet M π) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  let m : greedyPivotSet M π := S.max' hS
  have hmS : m ∈ S := Finset.max'_mem S hS
  have hcm : c m = 1 := zmod2_ne_zero_iff.mp (Finset.mem_filter.mp hmS).2
  have hsumS : ∑ j ∈ S, c j • (fun r ↦ M r (π j.1)) = 0 := by
    rw [← hc]; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    simp [S] at hj; simp [hj]
  rw [← Finset.add_sum_erase S _ hmS, hcm, one_smul] at hsumS
  have hm_eq : (fun r ↦ M r (π m.1)) = ∑ j ∈ S.erase m, c j • (fun r ↦ M r (π j.1)) := by
    simpa [zmod2_vec_add_cancel_left] using (congrArg ((fun r ↦ M r (π m.1)) + ·) hsumS).symm
  refine (mem_greedyPivotSet_iff.mp m.2) (hm_eq ▸ Submodule.sum_mem _ fun j hj ↦ ?_)
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
  exact lt_of_le_of_ne (Finset.le_max' S j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1

/-- The greedy pivot columns of `M` along `π` span `LinearMap.range M.mulVecLin`. -/
theorem span_greedyPivotSet_eq_range {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    Submodule.span (ZMod 2) (Set.range fun j : greedyPivotSet M π ↦ fun r ↦ M r (π j.1)) =
      LinearMap.range M.mulVecLin := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, h⟩ ↦ h ▸ ⟨Pi.single (π j.1) 1, by ext; simp⟩)
    fun _ ⟨x, hx⟩ ↦ hx ▸ ?_
  have hsum : M.mulVecLin x = ∑ k : Fin (Fintype.card κ), x (π k) • (fun r ↦ M r (π k)) := by
    ext r; simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      using (Equiv.sum_comp π fun c ↦ M r c * x c).symm
  rw [hsum]; refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.span_mono (by rintro _ ⟨j, ⟨hj, _⟩, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩)
    (col_mem_span_greedyPivotSet_le M π k)

/-- The number of greedy pivot columns along any ordering `π` equals `M.rank`. -/
theorem card_greedyPivotSet {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    (greedyPivotSet M π).card = M.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Matrix.rank, ← span_greedyPivotSet_eq_range M π,
    finrank_span_eq_card (linearIndependent_greedyPivotSet M π), Fintype.card_coe]

/-- Order-preserving partition of `Fin |κ|` into the `M.rank` greedy pivot positions (`Sum.inl`)
and `|κ| - M.rank` non-pivot reliable positions (`Sum.inr`). -/
noncomputable def greedyPivotPerm {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    Fin M.rank ⊕ Fin (Fintype.card κ - M.rank) ≃ Fin (Fintype.card κ) :=
  let hP : (greedyPivotSet M π).card = M.rank := card_greedyPivotSet M π
  let hPc : (greedyPivotSet M π)ᶜ.card = Fintype.card κ - M.rank := by
    rw [Finset.card_compl, Fintype.card_fin, hP]
  let e₁ := ((greedyPivotSet M π).orderIsoOfFin hP).toEquiv
  let e₂ := (((greedyPivotSet M π)ᶜ.orderIsoOfFin hPc).toEquiv).trans
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ greedyPivotSet M π))

theorem greedyPivotPerm_def {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    greedyPivotPerm M π =
      (Equiv.sumCongr
        (((greedyPivotSet M π).orderIsoOfFin (card_greedyPivotSet M π)).toEquiv)
        ((((greedyPivotSet M π)ᶜ.orderIsoOfFin
            (by rw [Finset.card_compl, Fintype.card_fin, card_greedyPivotSet M π])).toEquiv).trans
          (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
        (Equiv.sumCompl (· ∈ greedyPivotSet M π)) := by rfl

/-- Unreliable index `Sum.inl i` maps under `greedyPivotPerm M π` into `greedyPivotSet M π`. -/
theorem greedyPivotPerm_inl_mem {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) (i : Fin M.rank) :
    greedyPivotPerm M π (Sum.inl i) ∈ greedyPivotSet M π :=
  (((greedyPivotSet M π).orderIsoOfFin (card_greedyPivotSet M π)) i).2

/-- Reliable index `Sum.inr j` maps under `greedyPivotPerm M π` outside `greedyPivotSet M π`. -/
theorem greedyPivotPerm_inr_notMem {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ)
    (j : Fin (Fintype.card κ - M.rank)) :
    greedyPivotPerm M π (Sum.inr j) ∉ greedyPivotSet M π :=
  Finset.mem_compl.mp ((((greedyPivotSet M π)ᶜ.orderIsoOfFin
    (by rw [Finset.card_compl, Fintype.card_fin, card_greedyPivotSet M π])) j).2)

/-- `greedyPivotPerm M π` is strictly increasing on unreliable indices `Sum.inl`. -/
theorem greedyPivotPerm_inl_strictMono {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    StrictMono (fun i ↦ greedyPivotPerm M π (Sum.inl i)) :=
  fun _ _ h ↦ ((greedyPivotSet M π).orderIsoOfFin (card_greedyPivotSet M π)).strictMono h

/-- `greedyPivotPerm M π` is strictly increasing on reliable indices `Sum.inr`. -/
theorem greedyPivotPerm_inr_strictMono {ρ κ : Type*} [Fintype κ]
    (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    StrictMono (fun j ↦ greedyPivotPerm M π (Sum.inr j)) :=
  fun _ _ h ↦ ((greedyPivotSet M π)ᶜ.orderIsoOfFin
    (by rw [Finset.card_compl, Fintype.card_fin, card_greedyPivotSet M π])).strictMono h

/-- Systematic row-reduced decomposition obtained by left-to-right greedy column pivot selection
along `π`. -/
noncomputable def greedyOSDDecomposition {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2))
    (π : Fin (Fintype.card κ) ≃ κ) : OSDDecomposition M M.rank :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r : ℕ := M.rank
  let hR_ex := Matrix.exists_linearIndependent_generatedBy_submatrix M
  let R₀ : Finset ρ := Classical.choose hR_ex
  have hR_li := (Classical.choose_spec hR_ex).1
  have hR_gen := (Classical.choose_spec hR_ex).2
  have hR_isGen : M.generatedBy.IsGeneratorMatrix (M.submatrix ((↑) : R₀ → ρ) id) :=
    (TauCeti.LinearCode.isGeneratorMatrix_def M.generatedBy _).mpr hR_gen
  have hR_card : Fintype.card {x : ρ // x ∈ R₀} = r := by
    have h1 := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      hR_isGen hR_li
    rwa [Matrix.finrank_generatedBy] at h1
  let eR₁ : Fin r ≃ {x : ρ // x ∈ R₀} := (Fintype.equivFinOfCardEq hR_card).symm
  let eR₂ : Fin (Fintype.card ρ - r) ≃ {x : ρ // x ∉ R₀} :=
    (Fintype.equivFinOfCardEq (card_compl_of_card_eq (· ∈ R₀) hR_card)).symm
  let rowEquiv : Fin r ⊕ Fin (Fintype.card ρ - r) ≃ ρ :=
    (Equiv.sumCongr eR₁ eR₂).trans (Equiv.sumCompl (· ∈ R₀))
  let colEquiv : Fin r ⊕ Fin (Fintype.card κ - r) ≃ κ := (greedyPivotPerm M π).trans π
  let G₁ : Matrix (Fin r) κ (ZMod 2) := M.submatrix (fun i ↦ (eR₁ i : ρ)) id
  have hG₁_gen : G₁.generatedBy = M.generatedBy := by
    have hsub : G₁ = (M.submatrix ((↑) : R₀ → ρ) id).submatrix eR₁ id := rfl
    rw [hsub, Matrix.generatedBy_submatrix_rows_eq_of_surjective _ eR₁ eR₁.surjective, hR_gen]
  let M' := M.submatrix rowEquiv colEquiv
  let P : Matrix (Fin r) (Fin r) (ZMod 2) := M'.toBlocks₁₁
  let B : Matrix (Fin r) (Fin (Fintype.card κ - r)) (ZMod 2) := M'.toBlocks₁₂
  let C : Matrix (Fin (Fintype.card ρ - r)) (Fin r) (ZMod 2) := M'.toBlocks₂₁
  let E : Matrix (Fin (Fintype.card ρ - r)) (Fin (Fintype.card κ - r)) (ZMod 2) := M'.toBlocks₂₂
  have hP_unit : IsUnit P := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro u w huw
    suffices hzero : u - w = 0 from sub_eq_zero.mp hzero
    have hPv : P *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
    set v := u - w
    let x : κ → ZMod 2 := fun c ↦ Sum.elim v 0 (colEquiv.symm c)
    have hG₁x : G₁ *ᵥ x = 0 := by
      ext i; rw [← hPv]
      simpa [x, G₁, P, M', rowEquiv, colEquiv, Matrix.toBlocks₁₁, Matrix.mulVec, dotProduct] using
        (Equiv.sum_comp colEquiv fun c ↦ G₁ i c * x c).symm
    have hMx : M *ᵥ x = 0 := by
      ext r₀
      obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (hG₁_gen ▸ Matrix.row_mem_generatedBy M r₀)
      have hrow : ∀ c, M r₀ c = (a ᵥ* G₁) c := fun c ↦ (congrFun ha c).symm
      calc (M *ᵥ x) r₀ = ∑ c, (∑ i, a i * G₁ i c) * x c := by
            simp [Matrix.mulVec, dotProduct, hrow, Matrix.vecMul]
        _ = ∑ i, a i * (G₁ *ᵥ x) i := by
            simp only [Finset.sum_mul, mul_assoc, Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_comm
        _ = 0 := by simp [hG₁x]
    let eP : Fin r ≃ greedyPivotSet M π :=
      ((greedyPivotSet M π).orderIsoOfFin (card_greedyPivotSet M π)).toEquiv
    have hlin : ∑ j : greedyPivotSet M π, v (eP.symm j) • (fun r₀ ↦ M r₀ (π j.1)) = 0 := by
      ext r₀
      have h1 : (∑ k : Fin r, v k * M r₀ (colEquiv (Sum.inl k))) = (M *ᵥ x) r₀ := by
        simpa [x, Matrix.mulVec, dotProduct, mul_comm] using
          Equiv.sum_comp colEquiv fun c ↦ M r₀ c * x c
      have h2 : ∑ j : greedyPivotSet M π, v (eP.symm j) * M r₀ (π j.1) =
          ∑ k : Fin r, v k * M r₀ (colEquiv (Sum.inl k)) := by
        rw [← Equiv.sum_comp eP]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [eP, colEquiv, greedyPivotPerm]
      simpa [Finset.sum_apply, hMx] using h2.trans h1
    ext k; simpa using Fintype.linearIndependent_iff.mp (linearIndependent_greedyPivotSet M π)
      (fun j ↦ v (eP.symm j)) hlin (eP k)
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hdep : ∀ j : Fin (Fintype.card ρ - r),
      ∃ a : Fin r → ZMod 2, a ᵥ* G₁ = M.row (rowEquiv (Sum.inr j)) := fun j ↦
    Matrix.mem_generatedBy_iff.mp (hG₁_gen ▸ Matrix.row_mem_generatedBy M (rowEquiv (Sum.inr j)))
  let Q : Matrix (Fin (Fintype.card ρ - r)) (Fin r) (ZMod 2) :=
    Matrix.of fun j ↦ Classical.choose (hdep j)
  have hQP : Q * P = C := Matrix.ext fun j k ↦
    congrFun (Classical.choose_spec (hdep j)) (colEquiv (Sum.inl k))
  have hQB : Q * B = E := Matrix.ext fun j l ↦
    congrFun (Classical.choose_spec (hdep j)) (colEquiv (Sum.inr l))
  let L : Matrix (Fin r ⊕ Fin (Fintype.card ρ - r)) (Fin r ⊕ Fin (Fintype.card ρ - r)) (ZMod 2) :=
    Matrix.fromBlocks P⁻¹ 0 (-Q) 1
  let Linv : Matrix (Fin r ⊕ Fin (Fintype.card ρ - r))
      (Fin r ⊕ Fin (Fintype.card ρ - r)) (ZMod 2) := Matrix.fromBlocks P 0 (Q * P) 1
  have hL_unit : IsUnit L :=
    ⟨⟨L, Linv,
      by simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul P hP_det,
        ← Matrix.fromBlocks_one],
      by simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv P hP_det,
        Matrix.mul_assoc, ← Matrix.fromBlocks_one]⟩, rfl⟩
  let rowOp : Matrix ρ ρ (ZMod 2) := L.submatrix rowEquiv.symm rowEquiv.symm
  { rowOp := rowOp
    rowOp_isUnit := isUnit_submatrix_equiv hL_unit rowEquiv.symm
    rowEquiv := rowEquiv
    colEquiv := colEquiv
    rightBlock := P⁻¹ * B
    eq_fromBlocks := by
      have hmul_sub : (rowOp * M).submatrix rowEquiv colEquiv = L * M' := Matrix.ext fun a b ↦ by
        simpa [rowOp, M', Matrix.mul_apply] using
          (Equiv.sum_comp rowEquiv (fun z ↦ L a (rowEquiv.symm z) * M z (colEquiv b))).symm
      rw [hmul_sub, ← Matrix.fromBlocks_toBlocks M']
      change L * Matrix.fromBlocks P B C E = Matrix.fromBlocks 1 (P⁻¹ * B) 0 0
      simp [L, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul P hP_det, hQP, hQB] }

@[simp] theorem greedyOSDDecomposition_colEquiv {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    (greedyOSDDecomposition M π).colEquiv = (greedyPivotPerm M π).trans π := by rfl

/-- Upper-echelon property of greedy Gaussian elimination: if reliable column `j` precedes
unreliable pivot column `i` in the reliability order `π`, then the `(i, j)` entry of
`rightBlock` vanishes. -/
theorem greedyOSDDecomposition_rightBlock_eq_zero_of_lt {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ)
    {i : Fin M.rank} {j : Fin (Fintype.card κ - M.rank)}
    (hlt : greedyPivotPerm M π (Sum.inr j) < greedyPivotPerm M π (Sum.inl i)) :
    (greedyOSDDecomposition M π).rightBlock i j = 0 := by
  let D := greedyOSDDecomposition M π
  let μ := greedyPivotPerm M π
  let T : Finset (Fin M.rank) := Finset.univ.filter fun i' ↦ μ (Sum.inl i') < μ (Sum.inr j)
  have hset : ((fun p r ↦ M r (π p)) ''
        {p : Fin (Fintype.card κ) | p ∈ greedyPivotSet M π ∧ p < μ (Sum.inr j)}) =
      ((fun i' r ↦ M r (D.colEquiv (Sum.inl i'))) '' (T : Set (Fin M.rank))) := by
    ext v; constructor
    · rintro ⟨p, ⟨hpP, hp_lt⟩, rfl⟩
      rcases hμ : μ.symm p with i' | j'
      · have hp_eq : μ (Sum.inl i') = p := by simpa [hμ] using μ.apply_symm_apply p
        exact ⟨i', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq ▸ hp_lt⟩),
          by simp [D, μ, hp_eq]⟩
      · have hp_eq : μ (Sum.inr j') = p := by simpa [hμ] using μ.apply_symm_apply p
        exact False.elim (greedyPivotPerm_inr_notMem M π j' (hp_eq.symm ▸ hpP))
    · rintro ⟨i', hi'T, rfl⟩
      exact ⟨μ (Sum.inl i'), ⟨greedyPivotPerm_inl_mem M π i', (Finset.mem_filter.mp hi'T).2⟩,
        by simp [D, μ]⟩
  have hspan : (fun r ↦ M r (D.colEquiv (Sum.inr j))) ∈
      Submodule.span (ZMod 2)
        ((fun i' r ↦ M r (D.colEquiv (Sum.inl i'))) '' (T : Set (Fin M.rank))) := by
    rw [← hset]
    simpa [D, μ] using col_mem_span_greedyPivotSet_lt_of_notMem (greedyPivotPerm_inr_notMem M π j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun (ZMod 2)).mp hspan
  have hrow := congrFun (congrArg D.rowOp.mulVecLin hc) (D.rowEquiv (Sum.inl i))
  have hentry : ∀ b, (D.rowOp.mulVecLin fun r ↦ M r (D.colEquiv b)) (D.rowEquiv (Sum.inl i)) =
      (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) (ZMod 2)) D.rightBlock
        (0 : Matrix (Fin (Fintype.card ρ - M.rank)) (Fin M.rank) (ZMod 2)) 0)
        (Sum.inl i) b := fun b ↦ by rw [← D.eq_fromBlocks]; rfl
  rw [map_sum, hentry (Sum.inr j), Matrix.fromBlocks_apply₁₂, Finset.sum_apply] at hrow
  change D.rightBlock i j = 0; rw [← hrow]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [map_smul, Pi.smul_apply, hentry (Sum.inl t.1), Matrix.fromBlocks_apply₁₁]
  have hne : i ≠ t.1 := fun h ↦ lt_irrefl _ (h ▸ ((Finset.mem_filter.mp t.2).2).trans hlt)
  rw [Matrix.one_apply_ne hne, smul_zero]

/-- Greedy Gaussian elimination preserves any column reliability preorder `R` across all
reliable coordinates `Sum.inr j`. -/
theorem greedyOSDDecomposition_reliable_order {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ)
    {R : κ → κ → Prop} (hπ : ∀ a b : Fin (Fintype.card κ), a ≤ b → R (π b) (π a))
    {j₁ j₂ : Fin (Fintype.card κ - M.rank)} (hj : j₁ ≤ j₂) :
    R ((greedyOSDDecomposition M π).colEquiv (Sum.inr j₂))
      ((greedyOSDDecomposition M π).colEquiv (Sum.inr j₁)) := by
  simpa [greedyOSDDecomposition_colEquiv] using
    hπ _ _ ((greedyPivotPerm_inr_strictMono M π).monotone hj)

/-- Every binary matrix `M : Matrix ρ κ (ZMod 2)` admits a systematic row-reduced
decomposition of rank `M.rank`. -/
theorem exists_osdDecomposition {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2)) :
    Nonempty (OSDDecomposition M M.rank) :=
  ⟨greedyOSDDecomposition M (Fintype.equivFin κ).symm⟩

/-- Given any reliability column ordering `π : Fin |κ| ≃ κ`, there exists a systematic
row-reduced decomposition whose column equivalence factors as `μ.trans π`. -/
theorem exists_osdDecomposition_respecting_order {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    ∃ (D : OSDDecomposition M M.rank)
      (μ : Fin M.rank ⊕ Fin (Fintype.card κ - M.rank) ≃ Fin (Fintype.card κ)),
      D.colEquiv = μ.trans π :=
  ⟨greedyOSDDecomposition M π, greedyPivotPerm M π, greedyOSDDecomposition_colEquiv M π⟩

/-- Given any reliability column ordering `π : Fin |κ| ≃ κ`, greedy Gaussian elimination yields
an `OSDDecomposition M M.rank` whose column permutation `μ` selects `greedyPivotSet M π`, is
strictly monotone on both unreliable and reliable coordinates, and satisfies upper-echelon
vanishing on `rightBlock`. -/
theorem exists_greedy_osdDecomposition_respecting_order {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] (M : Matrix ρ κ (ZMod 2)) (π : Fin (Fintype.card κ) ≃ κ) :
    ∃ (D : OSDDecomposition M M.rank)
      (μ : Fin M.rank ⊕ Fin (Fintype.card κ - M.rank) ≃ Fin (Fintype.card κ)),
      D.colEquiv = μ.trans π ∧
      StrictMono (fun i ↦ μ (Sum.inl i)) ∧
      StrictMono (fun j ↦ μ (Sum.inr j)) ∧
      (∀ i, μ (Sum.inl i) ∈ greedyPivotSet M π) ∧
      (∀ j, μ (Sum.inr j) ∉ greedyPivotSet M π) ∧
      (∀ i j, μ (Sum.inr j) < μ (Sum.inl i) → D.rightBlock i j = 0) :=
  ⟨greedyOSDDecomposition M π, greedyPivotPerm M π, greedyOSDDecomposition_colEquiv M π,
    greedyPivotPerm_inl_strictMono M π, greedyPivotPerm_inr_strictMono M π,
    greedyPivotPerm_inl_mem M π, greedyPivotPerm_inr_notMem M π,
    fun _ _ hlt ↦ greedyOSDDecomposition_rightBlock_eq_zero_of_lt M π hlt⟩

/-! ### Section 2: Order-0 OSD (`alg:OSD0`, `eq:modified_syndrome`, `eq:unreliable_subset`,
`eq:osd0`) -/

namespace OSDDecomposition

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
variable {M : Matrix ρ κ (ZMod 2)} {r : ℕ}

/-- Truncated modified syndrome obtained by applying `D.rowOp` and taking the `r` pivot rows. -/
def modifiedSyndrome (D : OSDDecomposition M r) (s : ρ → ZMod 2) : Fin r → ZMod 2 :=
  fun i ↦ (D.rowOp *ᵥ s) (D.rowEquiv (Sum.inl i))

theorem modifiedSyndrome_def (D : OSDDecomposition M r) (s : ρ → ZMod 2) :
    D.modifiedSyndrome s = fun i ↦ (D.rowOp *ᵥ s) (D.rowEquiv (Sum.inl i)) := by rfl

@[simp] theorem modifiedSyndrome_apply (D : OSDDecomposition M r) (s : ρ → ZMod 2) (i : Fin r) :
    D.modifiedSyndrome s i = (D.rowOp *ᵥ s) (D.rowEquiv (Sum.inl i)) := by rfl

@[simp] theorem modifiedSyndrome_zero (D : OSDDecomposition M r) : D.modifiedSyndrome 0 = 0 := by
  ext i; simp

@[simp] theorem modifiedSyndrome_add (D : OSDDecomposition M r) (s₁ s₂ : ρ → ZMod 2) :
    D.modifiedSyndrome (s₁ + s₂) = D.modifiedSyndrome s₁ + D.modifiedSyndrome s₂ := by
  ext i; simp [Matrix.mulVec_add]

/-- Projection of an error vector onto the `r` independent unreliable coordinates. -/
def unreliablePart (D : OSDDecomposition M r) (e : κ → ZMod 2) : Fin r → ZMod 2 :=
  fun i ↦ e (D.colEquiv (Sum.inl i))

theorem unreliablePart_def (D : OSDDecomposition M r) (e : κ → ZMod 2) :
    D.unreliablePart e = fun i ↦ e (D.colEquiv (Sum.inl i)) := by rfl

@[simp] theorem unreliablePart_apply (D : OSDDecomposition M r) (e : κ → ZMod 2) (i : Fin r) :
    D.unreliablePart e i = e (D.colEquiv (Sum.inl i)) := by rfl

@[simp] theorem unreliablePart_zero (D : OSDDecomposition M r) : D.unreliablePart 0 = 0 := by rfl

@[simp] theorem unreliablePart_add (D : OSDDecomposition M r) (e₁ e₂ : κ → ZMod 2) :
    D.unreliablePart (e₁ + e₂) = D.unreliablePart e₁ + D.unreliablePart e₂ := by rfl

/-- Projection of an error vector onto the `|κ| - r` reliable coordinates. -/
def reliablePart (D : OSDDecomposition M r) (e : κ → ZMod 2) :
    Fin (Fintype.card κ - r) → ZMod 2 :=
  fun j ↦ e (D.colEquiv (Sum.inr j))

theorem reliablePart_def (D : OSDDecomposition M r) (e : κ → ZMod 2) :
    D.reliablePart e = fun j ↦ e (D.colEquiv (Sum.inr j)) := by rfl

@[simp] theorem reliablePart_apply (D : OSDDecomposition M r) (e : κ → ZMod 2)
    (j : Fin (Fintype.card κ - r)) :
    D.reliablePart e j = e (D.colEquiv (Sum.inr j)) := by rfl

@[simp] theorem reliablePart_zero (D : OSDDecomposition M r) : D.reliablePart 0 = 0 := by rfl

@[simp] theorem reliablePart_add (D : OSDDecomposition M r) (e₁ e₂ : κ → ZMod 2) :
    D.reliablePart (e₁ + e₂) = D.reliablePart e₁ + D.reliablePart e₂ := by rfl

/-- Reassembles an unreliable part `eU` and reliable part `eR` into a vector on `κ` via
`D.colEquiv.symm`. -/
def reassemble (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) : κ → ZMod 2 :=
  fun c ↦ Sum.elim eU eR (D.colEquiv.symm c)

theorem reassemble_def (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) :
    D.reassemble eU eR = fun c ↦ Sum.elim eU eR (D.colEquiv.symm c) := by rfl

@[simp] theorem reassemble_apply (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) (c : κ) :
    D.reassemble eU eR c = Sum.elim eU eR (D.colEquiv.symm c) := by rfl

@[simp] theorem unreliablePart_reassemble (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) : D.unreliablePart (D.reassemble eU eR) = eU := by
  ext i; simp

@[simp] theorem reliablePart_reassemble (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) : D.reliablePart (D.reassemble eU eR) = eR := by
  ext j; simp

@[simp] theorem reassemble_unreliable_reliable (D : OSDDecomposition M r) (e : κ → ZMod 2) :
    D.reassemble (D.unreliablePart e) (D.reliablePart e) = e := by
  ext c; rw [reassemble_apply]
  rcases h : D.colEquiv.symm c with i | j
  · have hc : D.colEquiv (Sum.inl i) = c := by simpa [h] using D.colEquiv.apply_symm_apply c
    simp [hc]
  · have hc : D.colEquiv (Sum.inr j) = c := by simpa [h] using D.colEquiv.apply_symm_apply c
    simp [hc]

@[simp] theorem reassemble_add (D : OSDDecomposition M r) (eU₁ eU₂ : Fin r → ZMod 2)
    (eR₁ eR₂ : Fin (Fintype.card κ - r) → ZMod 2) :
    D.reassemble (eU₁ + eU₂) (eR₁ + eR₂) = D.reassemble eU₁ eR₁ + D.reassemble eU₂ eR₂ := by
  ext c; rw [Pi.add_apply, reassemble_apply, reassemble_apply, reassemble_apply]
  cases D.colEquiv.symm c <;> rfl

@[simp] theorem reassemble_zero (D : OSDDecomposition M r) : D.reassemble 0 0 = 0 := by
  ext c; rw [reassemble_apply]; cases D.colEquiv.symm c <;> rfl

@[simp] theorem reassemble_smul (D : OSDDecomposition M r) (a : ZMod 2) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) :
    D.reassemble (a • eU) (a • eR) = a • D.reassemble eU eR := by
  ext c; rw [Pi.smul_apply, reassemble_apply, reassemble_apply]
  cases D.colEquiv.symm c <;> rfl

/-- Reassembly is injective as a function of the pair `(eU, eR)`. -/
theorem reassemble_injective (D : OSDDecomposition M r) :
    Function.Injective (Function.uncurry D.reassemble) := by
  rintro ⟨eU₁, eR₁⟩ ⟨eU₂, eR₂⟩ h
  exact Prod.ext
    (by simpa only [Function.uncurry, unreliablePart_reassemble] using congrArg D.unreliablePart h)
    (by simpa only [Function.uncurry, reliablePart_reassemble] using congrArg D.reliablePart h)

/-- The Hamming weight of a reassembled vector is the sum of the weights of its two parts. -/
@[simp] theorem hammingNorm_reassemble (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) :
    hammingNorm (D.reassemble eU eR) = hammingNorm eU + hammingNorm eR := by
  simp only [hammingNorm, Finset.card_filter, reassemble_apply]
  rw [← Equiv.sum_comp D.colEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

/-- Order-0 OSD output vector obtained by keeping the reliable part of `eTilde` and solving
the systematic system for the unreliable part. -/
def osd0Output (D : OSDDecomposition M r) (s : ρ → ZMod 2) (eTilde : κ → ZMod 2) :
    κ → ZMod 2 :=
  D.reassemble (D.modifiedSyndrome s + D.rightBlock *ᵥ D.reliablePart eTilde)
    (D.reliablePart eTilde)

theorem osd0Output_def (D : OSDDecomposition M r) (s : ρ → ZMod 2) (eTilde : κ → ZMod 2) :
    D.osd0Output s eTilde =
      D.reassemble (D.modifiedSyndrome s + D.rightBlock *ᵥ D.reliablePart eTilde)
        (D.reliablePart eTilde) := by rfl

@[simp] theorem unreliablePart_osd0Output (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) :
    D.unreliablePart (D.osd0Output s eTilde) =
      D.modifiedSyndrome s + D.rightBlock *ᵥ D.reliablePart eTilde := by
  rw [osd0Output_def, unreliablePart_reassemble]

@[simp] theorem osd0Output_reliablePart (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) : D.reliablePart (D.osd0Output s eTilde) = D.reliablePart eTilde := by
  rw [osd0Output_def, reliablePart_reassemble]

private theorem rowOp_mul_mulVec_reassemble (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) (a : Fin r ⊕ Fin (Fintype.card ρ - r)) :
    ((D.rowOp * M) *ᵥ D.reassemble eU eR) (D.rowEquiv a) =
      Sum.elim (eU + D.rightBlock *ᵥ eR) 0 a := by
  calc
    ((D.rowOp * M) *ᵥ D.reassemble eU eR) (D.rowEquiv a)
        = ∑ b : Fin r ⊕ Fin (Fintype.card κ - r),
            ((D.rowOp * M).submatrix D.rowEquiv D.colEquiv) a b * Sum.elim eU eR b := by
          simpa [Matrix.mulVec, dotProduct] using
            (Equiv.sum_comp D.colEquiv
              (fun c ↦ (D.rowOp * M) (D.rowEquiv a) c * D.reassemble eU eR c)).symm
    _ = (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) (ZMod 2)) D.rightBlock 0 0 *ᵥ
          Sum.elim eU eR) a := by rw [D.eq_fromBlocks]; rfl
    _ = Sum.elim (eU + D.rightBlock *ᵥ eR) 0 a := by
        rw [Matrix.fromBlocks_mulVec]
        change Sum.elim (1 *ᵥ eU + D.rightBlock *ᵥ eR) (0 *ᵥ eU + 0 *ᵥ eR) a = _; simp

/-- Characterization of `M *ᵥ D.reassemble eU eR = s` via the modified syndrome and
vanishing of the `|ρ| - r` redundant syndrome rows. -/
theorem mulVec_reassemble_iff (D : OSDDecomposition M r) (eU : Fin r → ZMod 2)
    (eR : Fin (Fintype.card κ - r) → ZMod 2) (s : ρ → ZMod 2) :
    M *ᵥ D.reassemble eU eR = s ↔
      (eU + D.rightBlock *ᵥ eR = D.modifiedSyndrome s) ∧
        (∀ i : Fin (Fintype.card ρ - r), (D.rowOp *ᵥ s) (D.rowEquiv (Sum.inr i)) = 0) := by
  rw [← (Matrix.mulVec_injective_of_isUnit D.rowOp_isUnit).eq_iff, Matrix.mulVec_mulVec]
  constructor
  · intro h
    refine ⟨by ext i; simpa [D.rowOp_mul_mulVec_reassemble] using congrFun h (D.rowEquiv (.inl i)),
      fun i ↦ ?_⟩
    have hi := congrFun h (D.rowEquiv (Sum.inr i))
    rw [D.rowOp_mul_mulVec_reassemble eU eR (Sum.inr i)] at hi; exact hi.symm
  · rintro ⟨hU, hzero⟩; ext x; rw [← D.rowEquiv.apply_symm_apply x]
    rcases D.rowEquiv.symm x with i | i
    · rw [D.rowOp_mul_mulVec_reassemble eU eR (Sum.inl i)]; simpa using congrFun hU i
    · rw [D.rowOp_mul_mulVec_reassemble eU eR (Sum.inr i)]; exact (hzero i).symm

/-- Whenever `s` is a valid syndrome (`∃ e, M *ᵥ e = s`), the order-0 OSD output satisfies
`M *ᵥ D.osd0Output s eTilde = s`. -/
theorem osd0Output_valid (D : OSDDecomposition M r) {s : ρ → ZMod 2}
    (hs : ∃ e, M *ᵥ e = s) (eTilde : κ → ZMod 2) : M *ᵥ D.osd0Output s eTilde = s := by
  obtain ⟨e, he⟩ := hs
  rw [← D.reassemble_unreliable_reliable e] at he
  rw [osd0Output_def, D.mulVec_reassemble_iff]
  exact ⟨zmod2_vec_add_cancel_right _ _, ((D.mulVec_reassemble_iff _ _ s).mp he).2⟩

/-- Any solution `e` of `M *ᵥ e = s` with the same reliable part as `eTilde` equals
`D.osd0Output s eTilde`. -/
theorem osd0Output_unique (D : OSDDecomposition M r) {s : ρ → ZMod 2} {e eTilde : κ → ZMod 2}
    (he : M *ᵥ e = s) (hR : D.reliablePart e = D.reliablePart eTilde) :
    e = D.osd0Output s eTilde := by
  rw [← D.reassemble_unreliable_reliable e] at he
  have hU := ((D.mulVec_reassemble_iff _ _ s).mp he).1
  have hU' : D.unreliablePart e = D.modifiedSyndrome s + D.rightBlock *ᵥ D.reliablePart eTilde := by
    rw [← hR, ← hU, zmod2_vec_add_cancel_right]
  rw [← D.reassemble_unreliable_reliable e, hU', hR, ← osd0Output_def]

/-! ### Section 3: Flipping a Reliable Bit (`lemma: flip a bit`, `eq:flipping`) -/

/-- Kernel basis vector associated with flipping reliable coordinate `j`: column `j` of
`D.rightBlock` on unreliable coordinates and `Pi.single j 1` on reliable coordinates. -/
def flipBasisVec (D : OSDDecomposition M r) (j : Fin (Fintype.card κ - r)) : κ → ZMod 2 :=
  D.reassemble (fun i ↦ D.rightBlock i j) (Pi.single j 1)

theorem flipBasisVec_def (D : OSDDecomposition M r) (j : Fin (Fintype.card κ - r)) :
    D.flipBasisVec j = D.reassemble (fun i ↦ D.rightBlock i j) (Pi.single j 1) := by rfl

@[simp] theorem unreliablePart_flipBasisVec (D : OSDDecomposition M r)
    (j : Fin (Fintype.card κ - r)) :
    D.unreliablePart (D.flipBasisVec j) = fun i ↦ D.rightBlock i j := by
  rw [flipBasisVec_def, unreliablePart_reassemble]

@[simp] theorem reliablePart_flipBasisVec (D : OSDDecomposition M r)
    (j : Fin (Fintype.card κ - r)) : D.reliablePart (D.flipBasisVec j) = Pi.single j 1 := by
  rw [flipBasisVec_def, reliablePart_reassemble]

/-- Every bit-flip basis vector lies in the kernel of `M`. -/
theorem flipBasisVec_mem_ker (D : OSDDecomposition M r) (j : Fin (Fintype.card κ - r)) :
    M *ᵥ D.flipBasisVec j = 0 := by
  rw [flipBasisVec_def, D.mulVec_reassemble_iff]
  refine ⟨?_, fun _ ↦ by simp⟩
  have hcol : D.rightBlock *ᵥ Pi.single j (1 : ZMod 2) = fun i ↦ D.rightBlock i j := by
    ext i; simp
  rw [hcol, modifiedSyndrome_zero]; exact zmod2_vec_add_self _

/-- OSD candidate obtained by flipping reliable coordinates according to `flip`. -/
def osdCandidate (D : OSDDecomposition M r) (s : ρ → ZMod 2) (eTilde : κ → ZMod 2)
    (flip : Fin (Fintype.card κ - r) → ZMod 2) : κ → ZMod 2 :=
  D.reassemble (D.modifiedSyndrome s + D.rightBlock *ᵥ (D.reliablePart eTilde + flip))
    (D.reliablePart eTilde + flip)

theorem osdCandidate_def (D : OSDDecomposition M r) (s : ρ → ZMod 2) (eTilde : κ → ZMod 2)
    (flip : Fin (Fintype.card κ - r) → ZMod 2) :
    D.osdCandidate s eTilde flip =
      D.reassemble (D.modifiedSyndrome s + D.rightBlock *ᵥ (D.reliablePart eTilde + flip))
        (D.reliablePart eTilde + flip) := by rfl

@[simp] theorem unreliablePart_osdCandidate (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) (flip : Fin (Fintype.card κ - r) → ZMod 2) :
    D.unreliablePart (D.osdCandidate s eTilde flip) =
      D.modifiedSyndrome s + D.rightBlock *ᵥ (D.reliablePart eTilde + flip) := by
  rw [osdCandidate_def, unreliablePart_reassemble]

@[simp] theorem reliablePart_osdCandidate (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) (flip : Fin (Fintype.card κ - r) → ZMod 2) :
    D.reliablePart (D.osdCandidate s eTilde flip) = D.reliablePart eTilde + flip := by
  rw [osdCandidate_def, reliablePart_reassemble]

@[simp] theorem osdCandidate_zero (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) : D.osdCandidate s eTilde 0 = D.osd0Output s eTilde := by
  simp [osdCandidate_def, osd0Output_def]

/-- Every OSD candidate is the sum of the order-0 OSD output and the linear combination of
bit-flip basis vectors indexed by `flip`. -/
theorem osdCandidate_eq_add_sum (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) (flip : Fin (Fintype.card κ - r) → ZMod 2) :
    D.osdCandidate s eTilde flip =
      D.osd0Output s eTilde + ∑ j, flip j • D.flipBasisVec j := by
  have hsum : ∑ j, flip j • D.flipBasisVec j = D.reassemble (D.rightBlock *ᵥ flip) flip := by
    rw [← D.reassemble_unreliable_reliable (∑ j, flip j • D.flipBasisVec j)]
    congr 1
    · ext i; simp [flipBasisVec_def, Matrix.mulVec, dotProduct, mul_comm]
    · ext j; simp [flipBasisVec_def, Pi.single_apply]
  rw [hsum, osdCandidate_def, osd0Output_def, ← reassemble_add, Matrix.mulVec_add, add_assoc]

/-- Flipping reliable bit `j` adds `D.flipBasisVec j` to the current OSD candidate. -/
theorem osdCandidate_add_single (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) (flip : Fin (Fintype.card κ - r) → ZMod 2)
    (j : Fin (Fintype.card κ - r)) :
    D.osdCandidate s eTilde (flip + Pi.single j 1) =
      D.osdCandidate s eTilde flip + D.flipBasisVec j := by
  have hcol : D.rightBlock *ᵥ Pi.single j (1 : ZMod 2) = fun i ↦ D.rightBlock i j := by
    ext i; simp
  rw [osdCandidate_def, osdCandidate_def, flipBasisVec_def, ← reassemble_add,
    ← add_assoc (D.reliablePart eTilde), Matrix.mulVec_add, hcol, ← add_assoc]

/-- Every OSD candidate is a valid solution to `M *ᵥ e = s` whenever `s` is valid. -/
theorem osdCandidate_valid (D : OSDDecomposition M r) {s : ρ → ZMod 2}
    (hs : ∃ e, M *ᵥ e = s) (eTilde : κ → ZMod 2)
    (flip : Fin (Fintype.card κ - r) → ZMod 2) : M *ᵥ D.osdCandidate s eTilde flip = s := by
  have heq : D.osdCandidate s eTilde flip =
      D.osd0Output s (D.reassemble 0 (D.reliablePart eTilde + flip)) := by
    simp [osdCandidate_def, osd0Output_def]
  rw [heq]; exact D.osd0Output_valid hs _

/-- Distinct flip patterns produce distinct OSD candidates. -/
theorem osdCandidate_injective (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) : Function.Injective (D.osdCandidate s eTilde) := by
  intro f₁ f₂ h
  exact add_left_cancel (by simpa only [reliablePart_osdCandidate] using congrArg D.reliablePart h)

/-- The candidate map bijects reliable-bit flip patterns onto all solutions of `M *ᵥ e = s`. -/
theorem osdCandidate_surjective_solutions (D : OSDDecomposition M r) {s : ρ → ZMod 2}
    (eTilde : κ → ZMod 2) {e : κ → ZMod 2} (he : M *ᵥ e = s) :
    ∃! flip, D.osdCandidate s eTilde flip = e := by
  have hcand : D.osdCandidate s eTilde (D.reliablePart eTilde + D.reliablePart e) = e := by
    have hvalid := D.osdCandidate_valid ⟨e, he⟩ eTilde (D.reliablePart eTilde + D.reliablePart e)
    have hR : D.reliablePart (D.osdCandidate s eTilde
        (D.reliablePart eTilde + D.reliablePart e)) = D.reliablePart e := by
      rw [reliablePart_osdCandidate, zmod2_vec_add_cancel_left]
    rw [D.osd0Output_unique hvalid hR, ← D.osd0Output_unique he rfl]
  exact ⟨D.reliablePart eTilde + D.reliablePart e, hcand,
    fun _ hflip ↦ D.osdCandidate_injective s eTilde (hflip.trans hcand.symm)⟩

/-- The Hamming weight of `D.flipBasisVec j` equals the weight of column `j` of
`D.rightBlock` plus one. -/
theorem hammingNorm_flipBasisVec (D : OSDDecomposition M r) (j : Fin (Fintype.card κ - r)) :
    hammingNorm (D.flipBasisVec j) = hammingNorm (fun i ↦ D.rightBlock i j) + 1 := by
  rw [flipBasisVec_def, hammingNorm_reassemble]; congr 1
  have hfilter : (Finset.univ.filter fun k : Fin (Fintype.card κ - r) ↦
      (Pi.single j 1 : Fin (Fintype.card κ - r) → ZMod 2) k ≠ 0) = {j} := by
    ext k; by_cases hk : k = j <;> simp [Pi.single_apply, hk]
  rw [hammingNorm, hfilter, Finset.card_singleton]

end OSDDecomposition

/-- Worst-case number of coordinate updates required when flipping a single reliable bit
for a decomposition of rank `r`: `r` unreliable coordinates plus `1` reliable coordinate. -/
def flipUpdateCost (r : ℕ) : ℕ := r + 1

theorem flipUpdateCost_def : flipUpdateCost = fun r ↦ r + 1 := by rfl

@[simp] theorem flipUpdateCost_apply (r : ℕ) : flipUpdateCost r = r + 1 := by rfl

/-- Each bit-flip basis vector has support of size at most `flipUpdateCost r = r + 1`. -/
theorem OSDDecomposition.flipBasisVec_active_coords_le {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    [DecidableEq ρ] [DecidableEq κ] {M : Matrix ρ κ (ZMod 2)} {r : ℕ}
    (D : OSDDecomposition M r) (j : Fin (Fintype.card κ - r)) :
    hammingNorm (D.flipBasisVec j) ≤ flipUpdateCost r := by
  rw [D.hammingNorm_flipBasisVec j, flipUpdateCost_apply]
  simpa only [Fintype.card_fin] using
    Nat.add_le_add_right (hammingNorm_le_card_fintype (x := fun i ↦ D.rightBlock i j)) 1

/-- Flipping a single reliable bit modifies at most `flipUpdateCost r = r + 1` coordinates of
the candidate vector. -/
theorem OSDDecomposition.hammingDist_osdCandidate_add_single_le {ρ κ : Type*}
    [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ] {M : Matrix ρ κ (ZMod 2)} {r : ℕ}
    (D : OSDDecomposition M r) (s : ρ → ZMod 2) (eTilde : κ → ZMod 2)
    (flip : Fin (Fintype.card κ - r) → ZMod 2) (j : Fin (Fintype.card κ - r)) :
    hammingDist (D.osdCandidate s eTilde (flip + Pi.single j 1))
      (D.osdCandidate s eTilde flip) ≤ flipUpdateCost r := by
  rw [D.osdCandidate_add_single, hammingDist_eq_hammingNorm]
  have hvec : -(D.osdCandidate s eTilde flip + D.flipBasisVec j) +
      D.osdCandidate s eTilde flip = D.flipBasisVec j := by
    ext c
    have hneg : ∀ a : ZMod 2, -a = a := fun a ↦ by fin_cases a <;> rfl
    simp only [Pi.add_apply, Pi.neg_apply, hneg]
    calc
      D.osdCandidate s eTilde flip c + D.flipBasisVec j c + D.osdCandidate s eTilde flip c
          = (D.osdCandidate s eTilde flip c + D.osdCandidate s eTilde flip c) +
              D.flipBasisVec j c := by ring
      _ = D.flipBasisVec j c := by rw [zmod2_add_self, zero_add]
  rw [hvec]; exact D.flipBasisVec_active_coords_le j

/-- The single-bit flip update cost `n + 1` is `O(n)`. -/
theorem flipUpdateCost_isBigO :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (flipUpdateCost n : ℝ))
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [flipUpdateCost_apply, Nat.cast_add, Nat.cast_one,
    Real.norm_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity),
    Real.norm_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  linarith

/-! ### Section 4: Order-w Candidate Set, DFS Tree (`fig:dfs`), and Complexity
(`sec: complexity`) -/

/-- The finite set of all binary flip patterns of length `N` and Hamming weight at most `w`. -/
def flipPatternsLe (N w : ℕ) : Finset (Fin N → ZMod 2) :=
  Finset.univ.filter fun v ↦ hammingNorm v ≤ w

theorem flipPatternsLe_def :
    flipPatternsLe = fun N w ↦ Finset.univ.filter fun v : Fin N → ZMod 2 ↦ hammingNorm v ≤ w := by
  rfl

@[simp] theorem mem_flipPatternsLe_iff {N w : ℕ} {v : Fin N → ZMod 2} :
    v ∈ flipPatternsLe N w ↔ hammingNorm v ≤ w := by simp [flipPatternsLe]

/-- The number of binary vectors of length `N` and Hamming weight at most `w` is
`∑ i ∈ range (w + 1), choose N i`. -/
theorem card_flipPatternsLe (N w : ℕ) :
    (flipPatternsLe N w).card = ∑ i ∈ Finset.range (w + 1), Nat.choose N i := by
  let toSet : (Fin N → ZMod 2) → Finset (Fin N) := fun v ↦ Finset.univ.filter fun j ↦ v j ≠ 0
  let ofSet : Finset (Fin N) → (Fin N → ZMod 2) := fun s j ↦ if j ∈ s then 1 else 0
  have hbij : (flipPatternsLe N w).card =
      ((Finset.range (w + 1)).biUnion fun i ↦
        (Finset.univ : Finset (Fin N)).powersetCard i).card := by
    refine Finset.card_bij (fun v _ ↦ toSet v) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_biUnion.mpr ⟨hammingNorm v,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_flipPatternsLe_iff.mp hv)),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · intro v₁ _ v₂ _ h; ext j
      have hj : j ∈ toSet v₁ ↔ j ∈ toSet v₂ := by rw [h]
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hj
      rcases zmod2_eq_zero_or_one (v₁ j) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v₂ j) with h2 | h2 <;> simp_all
    · intro s hs
      obtain ⟨i, hi, his⟩ := Finset.mem_biUnion.mp hs
      have hto : toSet (ofSet s) = s := by ext j; by_cases hj : j ∈ s <;> simp [toSet, ofSet, hj]
      refine ⟨ofSet s, ?_, hto⟩
      rw [mem_flipPatternsLe_iff]; change (toSet (ofSet s)).card ≤ w
      rw [hto, (Finset.mem_powersetCard.mp his).2]; have := Finset.mem_range.mp hi; omega
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left]; intro s hsi hsj
    exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)

namespace OSDDecomposition

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
variable {M : Matrix ρ κ (ZMod 2)} {r : ℕ}

/-- Finite set of all order-`w` OSD candidates obtained by flipping at most `w` reliable bits. -/
def osdCandidates (D : OSDDecomposition M r) (s : ρ → ZMod 2) (eTilde : κ → ZMod 2)
    (w : ℕ) : Finset (κ → ZMod 2) :=
  (flipPatternsLe (Fintype.card κ - r) w).image (D.osdCandidate s eTilde)

theorem osdCandidates_def (D : OSDDecomposition M r) (s : ρ → ZMod 2) (eTilde : κ → ZMod 2)
    (w : ℕ) :
    D.osdCandidates s eTilde w =
      (flipPatternsLe (Fintype.card κ - r) w).image (D.osdCandidate s eTilde) := by rfl

@[simp] theorem mem_osdCandidates_iff (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) (w : ℕ) {e : κ → ZMod 2} :
    e ∈ D.osdCandidates s eTilde w ↔
      ∃ flip, hammingNorm flip ≤ w ∧ D.osdCandidate s eTilde flip = e := by
  simp [osdCandidates]

/-- The order-`w` OSD candidate set has cardinality
`∑ i ∈ range (w + 1), choose (|κ| - r) i`. -/
theorem card_osdCandidates (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) (w : ℕ) :
    (D.osdCandidates s eTilde w).card =
      ∑ i ∈ Finset.range (w + 1), Nat.choose (Fintype.card κ - r) i := by
  rw [osdCandidates_def, Finset.card_image_of_injective _ (D.osdCandidate_injective s eTilde),
    card_flipPatternsLe]

/-- The order-0 OSD output belongs to `D.osdCandidates s eTilde w` for every order `w`. -/
theorem osd0Output_mem_osdCandidates (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) (w : ℕ) : D.osd0Output s eTilde ∈ D.osdCandidates s eTilde w :=
  (D.mem_osdCandidates_iff s eTilde w).mpr ⟨0, by simp, D.osdCandidate_zero s eTilde⟩

/-- The order-`w` OSD candidate sets are monotone in the decoding order `w`. -/
theorem osdCandidates_mono (D : OSDDecomposition M r) (s : ρ → ZMod 2)
    (eTilde : κ → ZMod 2) {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    D.osdCandidates s eTilde w₁ ⊆ D.osdCandidates s eTilde w₂ := by
  intro e he
  obtain ⟨flip, hflip, rfl⟩ := (D.mem_osdCandidates_iff s eTilde w₁).mp he
  exact (D.mem_osdCandidates_iff s eTilde w₂).mpr ⟨flip, hflip.trans h, rfl⟩

/-- Every candidate in `D.osdCandidates s eTilde w` satisfies `M *ᵥ e = s` when `s` is valid. -/
theorem osdCandidates_valid (D : OSDDecomposition M r) {s : ρ → ZMod 2}
    (hs : ∃ e, M *ᵥ e = s) (eTilde : κ → ZMod 2) (w : ℕ) {e : κ → ZMod 2}
    (he : e ∈ D.osdCandidates s eTilde w) : M *ᵥ e = s := by
  obtain ⟨flip, _, rfl⟩ := (D.mem_osdCandidates_iff s eTilde w).mp he
  exact D.osdCandidate_valid hs eTilde flip

end OSDDecomposition

/-- Depth-first search traversal generating all binary flip patterns obtained from `cur` by
flipping at most `rem` zero bits at positions `≥ start`. -/
def dfsSubtree (N start : ℕ) : ℕ → (Fin N → ZMod 2) → List (Fin N → ZMod 2)
  | 0, cur => [cur]
  | rem + 1, cur =>
      cur :: (((List.finRange N).filter fun j ↦ decide (start ≤ j.1)).flatMap fun j ↦
        dfsSubtree N (j.1 + 1) rem (cur + Pi.single j (1 : ZMod 2)))

@[simp] theorem dfsSubtree_zero (N start : ℕ) (cur : Fin N → ZMod 2) :
    dfsSubtree N start 0 cur = [cur] := by rfl

@[simp] theorem dfsSubtree_succ (N start rem : ℕ) (cur : Fin N → ZMod 2) :
    dfsSubtree N start (rem + 1) cur =
      cur :: (((List.finRange N).filter fun j ↦ decide (start ≤ j.1)).flatMap fun j ↦
        dfsSubtree N (j.1 + 1) rem (cur + Pi.single j (1 : ZMod 2))) := by rfl

/-- Complete DFS enumeration of all binary flip patterns of length `N` and weight at most `w`. -/
def dfsFlipList (N w : ℕ) : List (Fin N → ZMod 2) := dfsSubtree N 0 w 0

theorem dfsFlipList_def (N w : ℕ) : dfsFlipList N w = dfsSubtree N 0 w 0 := by rfl

private theorem dfsChild_zero {N start : ℕ} {cur : Fin N → ZMod 2}
    (hcur : ∀ k : Fin N, start ≤ k.1 → cur k = 0) {j : Fin N} (hj : start ≤ j.1) :
    ∀ k : Fin N, j.1 + 1 ≤ k.1 → (cur + Pi.single j 1 : Fin N → ZMod 2) k = 0 := by
  intro k hk
  have hkj : k ≠ j := fun h ↦ by omega
  rw [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero]; exact hcur k (by omega)

private theorem mem_dfsSubtree_iff {N start rem : ℕ} {cur v : Fin N → ZMod 2}
    (hcur : ∀ j : Fin N, start ≤ j.1 → cur j = 0) :
    v ∈ dfsSubtree N start rem cur ↔
      (∀ j : Fin N, j.1 < start → v j = cur j) ∧
        (Finset.univ.filter fun j : Fin N ↦ start ≤ j.1 ∧ v j ≠ 0).card ≤ rem := by
  induction rem generalizing start cur with
  | zero =>
    simp only [dfsSubtree_zero, List.mem_singleton, Nat.le_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, true_imp_iff, not_and, not_not]
    refine ⟨by rintro rfl; exact ⟨fun _ _ ↦ rfl, fun j hj ↦ hcur j hj⟩, fun ⟨hlt, hge⟩ ↦ ?_⟩
    ext j
    exact if hj : j.1 < start then hlt j hj
      else (hge (x := j) (Nat.le_of_not_lt hj)).trans (hcur j (Nat.le_of_not_lt hj)).symm
  | succ rem ih =>
    rw [dfsSubtree_succ, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨j, hjmem, hv⟩)
      · refine ⟨fun _ _ ↦ rfl, ?_⟩
        have hempty : (Finset.univ.filter fun j : Fin N ↦ start ≤ j.1 ∧ v j ≠ 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ ⟨hk, hne⟩; exact hne (hcur k hk)
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hjmem
        obtain ⟨hlt, hcard⟩ := (ih (dfsChild_zero hcur hjmem)).mp hv
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · have hne : k ≠ j := fun h ↦ by omega
          simpa [Pi.single_eq_of_ne hne] using hlt k (by omega)
        · let S := Finset.univ.filter fun k : Fin N ↦ start ≤ k.1 ∧ v k ≠ 0
          let T := Finset.univ.filter fun k : Fin N ↦ j.1 + 1 ≤ k.1 ∧ v k ≠ 0
          have hST : S = insert j T := by
            ext k; simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hk, hvk⟩
              by_cases hkj : k = j
              · exact Or.inl hkj
              · right; refine ⟨?_, hvk⟩; by_contra hltj
                have hval := hlt k (by omega)
                rw [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero, hcur k hk] at hval
                exact hvk hval
            · rintro (rfl | ⟨hk, hvk⟩)
              · refine ⟨hjmem, ?_⟩
                have hvj := hlt k (Nat.lt_succ_self k.1)
                rw [Pi.add_apply, Pi.single_eq_same, hcur k hjmem, zero_add] at hvj
                rw [hvj]; decide
              · exact ⟨by omega, hvk⟩
          change S.card ≤ rem + 1
          rw [hST, Finset.card_insert_of_notMem (by simp [T])]; exact Nat.add_le_add_right hcard 1
    · rintro ⟨hlt, hcard⟩
      let S := Finset.univ.filter fun k : Fin N ↦ start ≤ k.1 ∧ v k ≠ 0
      by_cases hS : S = ∅
      · left; ext k
        by_cases hk : k.1 < start
        · exact hlt k hk
        · have hle : start ≤ k.1 := Nat.le_of_not_lt hk
          have hvk : v k = 0 := by
            by_contra hne
            exact Finset.notMem_empty k (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hne⟩)
          rw [hvk, hcur k hle]
      · right
        have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        let j : Fin N := S.min' hne
        have hjS : j ∈ S := Finset.min'_mem S hne
        have hj_ge : start ≤ j.1 := (Finset.mem_filter.mp hjS).2.1
        refine ⟨j, by simp [List.mem_filter, hj_ge], (ih (dfsChild_zero hcur hj_ge)).mpr ⟨?_, ?_⟩⟩
        · intro k hk
          by_cases hkj : k = j
          · subst hkj; rw [Pi.add_apply, Pi.single_eq_same, hcur j hj_ge, zero_add]
            exact zmod2_ne_zero_iff.mp (Finset.mem_filter.mp hjS).2.2
          · rw [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero]
            by_cases hks : k.1 < start
            · exact hlt k hks
            · have hkge : start ≤ k.1 := Nat.le_of_not_lt hks
              rw [hcur k hkge]; by_contra hvk
              have hjle := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkge, hvk⟩)
              exact (fun h ↦ hkj (Fin.ext h)) (by omega)
        · let T := Finset.univ.filter fun k : Fin N ↦ j.1 + 1 ≤ k.1 ∧ v k ≠ 0
          have hsub : insert j T ⊆ S := fun k hk ↦ by
            rcases Finset.mem_insert.mp hk with rfl | hkT
            · exact hjS
            · obtain ⟨_, hk1, hvk⟩ := Finset.mem_filter.mp hkT
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hvk⟩
          have hle : T.card + 1 ≤ S.card := by
            simpa [Finset.card_insert_of_notMem (show j ∉ T by simp [T])] using
              Finset.card_le_card hsub
          have hScard : S.card ≤ rem + 1 := hcard
          change T.card ≤ rem; omega

private theorem dfsSubtree_disjoint_of_lt {N start rem : ℕ} {cur : Fin N → ZMod 2}
    (hcur : ∀ j : Fin N, start ≤ j.1 → cur j = 0) {j₁ j₂ : Fin N}
    (hj₁ : start ≤ j₁.1) (hj₂ : start ≤ j₂.1) (hlt : j₁.1 < j₂.1) :
    List.Disjoint (dfsSubtree N (j₁.1 + 1) rem (cur + Pi.single j₁ 1))
      (dfsSubtree N (j₂.1 + 1) rem (cur + Pi.single j₂ 1)) := by
  rw [List.disjoint_left]; intro v hv₁ hv₂
  have h1 := ((mem_dfsSubtree_iff (dfsChild_zero hcur hj₁)).mp hv₁).1 j₁ (Nat.lt_succ_self j₁.1)
  have h2 := ((mem_dfsSubtree_iff (dfsChild_zero hcur hj₂)).mp hv₂).1 j₁ (by omega)
  have hne : j₁ ≠ j₂ := fun h ↦ by omega
  rw [Pi.add_apply, Pi.single_eq_same, hcur j₁ hj₁, zero_add] at h1
  rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero, hcur j₁ hj₁] at h2
  exact (by decide : (1 : ZMod 2) ≠ 0) (h1.symm.trans h2)

private theorem dfsSubtree_nodup {N start rem : ℕ} {cur : Fin N → ZMod 2}
    (hcur : ∀ j : Fin N, start ≤ j.1 → cur j = 0) :
    (dfsSubtree N start rem cur).Nodup := by
  induction rem generalizing start cur with
  | zero => simp
  | succ rem ih =>
    rw [dfsSubtree_succ, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨j, hjmem, hcur_mem⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hjmem
      have hlt := ((mem_dfsSubtree_iff (dfsChild_zero hcur hjmem)).mp hcur_mem).1
        j (Nat.lt_succ_self j.1)
      rw [Pi.add_apply, Pi.single_eq_same, hcur j hjmem, zero_add] at hlt
      exact (by decide : (0 : ZMod 2) ≠ 1) hlt
    · rw [List.nodup_flatMap]
      refine ⟨fun j hjmem ↦ ?_, ?_⟩
      · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hjmem
        exact ih (dfsChild_zero hcur hjmem)
      · refine List.Pairwise.imp_of_mem (R := fun j₁ j₂ : Fin N ↦ j₁ ≠ j₂) ?_
          ((List.nodup_finRange N).filter _)
        intro j₁ j₂ hj₁ hj₂ hne
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj₁ hj₂
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact dfsSubtree_disjoint_of_lt hcur hj₁ hj₂ hlt
        · exact (dfsSubtree_disjoint_of_lt hcur hj₂ hj₁ hgt).symm

/-- The DFS flip-pattern enumeration visits every pattern at most once. -/
theorem dfsFlipList_nodup (N w : ℕ) : (dfsFlipList N w).Nodup :=
  dfsSubtree_nodup fun _ _ ↦ rfl

/-- The DFS flip-pattern enumeration contains precisely all binary vectors of length `N` and
Hamming weight at most `w`. -/
@[simp] theorem mem_dfsFlipList_iff {N w : ℕ} {v : Fin N → ZMod 2} :
    v ∈ dfsFlipList N w ↔ hammingNorm v ≤ w := by
  rw [dfsFlipList_def, mem_dfsSubtree_iff (cur := 0) (fun _ _ ↦ rfl)]; simp [hammingNorm]

/-- The DFS flip-pattern enumeration has length `∑ i ∈ range (w + 1), choose N i`. -/
theorem length_dfsFlipList (N w : ℕ) :
    (dfsFlipList N w).length = ∑ i ∈ Finset.range (w + 1), Nat.choose N i := by
  rw [← List.toFinset_card_of_nodup (dfsFlipList_nodup N w), ← card_flipPatternsLe]
  congr 1; ext v; simp

/-- Each child `cur + Pi.single j 1` expanded by `dfsSubtree` flips a single `0`-bit at an
index `j` strictly after every `1`-bit of `cur`, increases the Hamming weight by `1`, and
preserves the suffix-zero invariant for recursive calls starting at `j + 1`. -/
theorem dfs_child_flip_spec {N start : ℕ} {cur : Fin N → ZMod 2}
    (hcur : ∀ k : Fin N, start ≤ k.1 → cur k = 0)
    {j : Fin N} (hj : j ∈ (List.finRange N).filter fun j ↦ decide (start ≤ j.1)) :
    cur j = 0 ∧
      (cur + Pi.single j 1 : Fin N → ZMod 2) j = 1 ∧
      (∀ k : Fin N, cur k ≠ 0 → k.1 < j.1) ∧
      hammingNorm (cur + Pi.single j 1 : Fin N → ZMod 2) = hammingNorm cur + 1 ∧
      (∀ k : Fin N, j.1 + 1 ≤ k.1 → (cur + Pi.single j 1 : Fin N → ZMod 2) k = 0) := by
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
  have hcurj : cur j = 0 := hcur j hj
  refine ⟨hcurj, ?_, ?_, ?_, dfsChild_zero hcur hj⟩
  · rw [Pi.add_apply, Pi.single_eq_same, hcurj, zero_add]
  · intro k hk; by_contra hle; exact hk (hcur k (by omega))
  · have hfilt : (Finset.univ.filter fun k : Fin N ↦
          (cur + Pi.single j 1 : Fin N → ZMod 2) k ≠ 0) =
        insert j (Finset.univ.filter fun k : Fin N ↦ cur k ≠ 0) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hkj : k = j
      · subst hkj; simp [hcurj]
      · simp [hkj]
    rw [hammingNorm, hfilt, Finset.card_insert_of_notMem (by simp [hcurj]), ← hammingNorm]

/-- Operation-count model `2 n m²` for binary Gaussian elimination on an `m × 2n` matrix. -/
def gaussianElimOps (n m : ℕ) : ℕ := 2 * n * m ^ 2

theorem gaussianElimOps_def : gaussianElimOps = fun n m ↦ 2 * n * m ^ 2 := by rfl

@[simp] theorem gaussianElimOps_apply (n m : ℕ) : gaussianElimOps n m = 2 * n * m ^ 2 := by rfl

/-- Total number of order-`w` OSD candidate patterns for `N_rel` reliable bits. -/
def osdWCandidateCount (N_rel w : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (w + 1), Nat.choose N_rel i

theorem osdWCandidateCount_def :
    osdWCandidateCount = fun N_rel w ↦ ∑ i ∈ Finset.range (w + 1), Nat.choose N_rel i := by rfl

@[simp] theorem osdWCandidateCount_apply (N_rel w : ℕ) :
    osdWCandidateCount N_rel w = ∑ i ∈ Finset.range (w + 1), Nat.choose N_rel i := by rfl

/-- Combined operation-count model for order-`w` OSD with `n` qubits, `k` logical qubits,
`m` parity checks, and DFS bit-flipping updates of cost `n - k + 1` per candidate. -/
def osdWTotalOps (n k m w : ℕ) : ℕ :=
  gaussianElimOps n m + (n - k + 1) * osdWCandidateCount (n + k) w

theorem osdWTotalOps_def :
    osdWTotalOps =
      fun n k m w ↦ gaussianElimOps n m + (n - k + 1) * osdWCandidateCount (n + k) w := by rfl

@[simp] theorem osdWTotalOps_apply (n k m w : ℕ) :
    osdWTotalOps n k m w = gaussianElimOps n m + (n - k + 1) * osdWCandidateCount (n + k) w := by
  rfl

private theorem nat_choose_le_pow (N k : ℕ) : Nat.choose N k ≤ N ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Nat.choose N (k + 1) ≤ Nat.choose N (k + 1) * (k + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      _ = Nat.choose N k * (N - k) := Nat.choose_succ_right_eq N k
      _ ≤ Nat.choose N k * N := Nat.mul_le_mul_left _ (Nat.sub_le N k)
      _ ≤ N ^ k * N := Nat.mul_le_mul_right N ih
      _ = N ^ (k + 1) := (pow_succ N k).symm

/-- Elementary polynomial upper bound `osdWCandidateCount N_rel w ≤ (N_rel + 1) ^ w`. -/
theorem osdWCandidateCount_le_pow (N_rel w : ℕ) :
    osdWCandidateCount N_rel w ≤ (N_rel + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [osdWCandidateCount_apply, Finset.sum_range_succ, ← osdWCandidateCount_apply]
    have hch : Nat.choose N_rel (w + 1) ≤ N_rel * (N_rel + 1) ^ w :=
      calc Nat.choose N_rel (w + 1) ≤ N_rel ^ (w + 1) := nat_choose_le_pow N_rel (w + 1)
        _ = N_rel * N_rel ^ w := pow_succ' N_rel w
        _ ≤ N_rel * (N_rel + 1) ^ w :=
          Nat.mul_le_mul_left N_rel (Nat.pow_le_pow_left (Nat.le_succ N_rel) w)
    calc osdWCandidateCount N_rel w + Nat.choose N_rel (w + 1)
          ≤ (N_rel + 1) ^ w + N_rel * (N_rel + 1) ^ w := Nat.add_le_add ih hch
      _ = (N_rel + 1) ^ (w + 1) := by ring

/-- For fixed decoding order `w`, the candidate count over `2n` reliable bits is `O(n^w)`. -/
theorem osdWCandidateCount_isBigO (w : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (osdWCandidateCount (2 * n) w : ℝ)) (fun n : ℕ ↦ ((n : ℝ) ^ w)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 : ℝ) ^ w, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hnat : osdWCandidateCount (2 * n) w ≤ 3 ^ w * n ^ w :=
    calc osdWCandidateCount (2 * n) w ≤ (2 * n + 1) ^ w := osdWCandidateCount_le_pow (2 * n) w
      _ ≤ (3 * n) ^ w := Nat.pow_le_pow_left (by omega) w
      _ = 3 ^ w * n ^ w := mul_pow 3 n w
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hnat

/-- For fixed decoding order `w` and `k(n) ≤ n`, the candidate count over `n + k(n)` reliable
bits is `O(n^w)`. -/
theorem osdWCandidateCount_add_isBigO (w : ℕ) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (osdWCandidateCount (n + k n) w : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ w) := by
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)).trans
    (osdWCandidateCount_isBigO w)
  have hle : osdWCandidateCount (n + k n) w ≤ osdWCandidateCount (2 * n) w :=
    Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i (by have := hk n; omega)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hle

/-- When `m(n) = O(n)`, binary Gaussian elimination takes `O(n^3)` operations. -/
theorem gaussianElimOps_isBigO_cube {m : ℕ → ℕ}
    (hm : Asymptotics.IsBigO Filter.atTop (fun n ↦ (m n : ℝ)) (fun n ↦ (n : ℝ))) :
    Asymptotics.IsBigO Filter.atTop
      (fun n ↦ (gaussianElimOps n (m n) : ℝ)) (fun n ↦ (n : ℝ) ^ 3) := by
  have h2n : Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ 2 * (n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) Filter.atTop).const_mul_left 2
  simpa only [gaussianElimOps_apply, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    show ∀ n : ℕ, (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 from fun _ ↦ by ring] using
    h2n.mul (hm.pow 2)

/-- When `m(n) = O(n)` and `k(n) ≤ n`, order-`w` OSD with DFS bit flipping runs in
`O(n^3 + n^(w + 1))` operations. -/
theorem osdWTotalOps_isBigO {k m : ℕ → ℕ} (w : ℕ)
    (hm : Asymptotics.IsBigO Filter.atTop (fun n ↦ (m n : ℝ)) (fun n ↦ (n : ℝ)))
    (hk : ∀ n, k n ≤ n) :
    Asymptotics.IsBigO Filter.atTop
      (fun n ↦ (osdWTotalOps n (k n) (m n) w : ℝ))
      (fun n ↦ (n : ℝ) ^ 3 + (n : ℝ) ^ (w + 1)) := by
  have hcost : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((n - k n + 1 : ℕ) : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast show n - k n + 1 ≤ 2 * n by omega
  have h1 : Asymptotics.IsBigO Filter.atTop
      (fun n ↦ (gaussianElimOps n (m n) : ℝ)) (fun n ↦ (n : ℝ) ^ 3 + (n : ℝ) ^ (w + 1)) :=
    (gaussianElimOps_isBigO_cube hm).trans (Asymptotics.IsBigO.of_bound 1
      (Filter.Eventually.of_forall fun n ↦ by
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (w + 1) by positivity]))
  have h2 : Asymptotics.IsBigO Filter.atTop
      (fun n ↦ (((n - k n + 1) * osdWCandidateCount (n + k n) w : ℕ) : ℝ))
      (fun n ↦ (n : ℝ) ^ 3 + (n : ℝ) ^ (w + 1)) := by
    have hbound : Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ (n : ℝ) * (n : ℝ) ^ w) (fun n : ℕ ↦ (n : ℝ) ^ 3 + (n : ℝ) ^ (w + 1)) :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ by
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity,
          show (n : ℝ) * (n : ℝ) ^ w = (n : ℝ) ^ (w + 1) by ring])
    simpa only [Nat.cast_mul] using (hcost.mul (osdWCandidateCount_add_isBigO w hk)).trans hbound
  simpa only [osdWTotalOps_apply, Nat.cast_add] using h1.add h2

/-- When `w ≤ 2`, `m(n) = O(n)`, and `k(n) ≤ n`, order-`w` OSD runs in `O(n^3)` operations. -/
theorem osdWTotalOps_isBigO_cube_of_le_two {k m : ℕ → ℕ} {w : ℕ} (hw : w ≤ 2)
    (hm : Asymptotics.IsBigO Filter.atTop (fun n ↦ (m n : ℝ)) (fun n ↦ (n : ℝ)))
    (hk : ∀ n, k n ≤ n) :
    Asymptotics.IsBigO Filter.atTop
      (fun n ↦ (osdWTotalOps n (k n) (m n) w : ℝ)) (fun n ↦ (n : ℝ) ^ 3) := by
  refine (osdWTotalOps_isBigO w hm hk).trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hpow : (n : ℝ) ^ (w + 1) ≤ (n : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith

end Papers.arxiv_2412_21118
