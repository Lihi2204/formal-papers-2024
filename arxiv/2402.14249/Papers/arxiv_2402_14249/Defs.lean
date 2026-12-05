module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler J. Evans, Alice Fialowski, Yong Yang,
   "On the cohomology of restricted Heisenberg Lie algebras", arXiv:2402.14249,
   https://arxiv.org/abs/2402.14249, DOI: https://doi.org/10.1016/j.laa.2024.06.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SchurMultiplier.Heisenberg
public import PaperLib.RepresentationTheory.Lie.Restricted
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Restricted Heisenberg Lie Algebras (`arXiv:2402.14249`)

Foundational definitions, canonical paper basis, restricted Lie algebra structures `h_m^λ(p)`, and
symplectic matrix helpers for Evans--Fialowski--Yang (`arXiv:2402.14249`), built directly on
`LieAlgebra.SymplecticHeisenbergLie` and `LieAlgebra.Restricted` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_14249.Heisenberg`, `Papers.arxiv_2402_14249.pairIdxEquiv`,
  `Papers.arxiv_2402_14249.blockIdxEquiv`, `Papers.arxiv_2402_14249.paperVecEquiv`,
  `Papers.arxiv_2402_14249.coordEquiv`, `Papers.arxiv_2402_14249.eBasis`,
  `Papers.arxiv_2402_14249.eCenter`, `Papers.arxiv_2402_14249.equivTauCeti_eBasis`.
* `Papers.arxiv_2402_14249.RestrictedHeisenberg`, `Papers.arxiv_2402_14249.ofHeisenberg`,
  `Papers.arxiv_2402_14249.toHeisenbergEquiv`, `Papers.arxiv_2402_14249.pMapCoeff`,
  `Papers.arxiv_2402_14249.heisenbergPMap`, `Papers.arxiv_2402_14249.instRestricted`,
  `Papers.arxiv_2402_14249.pMap_eBasis`, `Papers.arxiv_2402_14249.pMap_eq_of_two_lt`,
  `Papers.arxiv_2402_14249.pMap_add_two`, `Papers.arxiv_2402_14249.pMap_eq_of_eq_two`,
  `Papers.arxiv_2402_14249.existsUnique_dual_of_restricted`.
* `Papers.arxiv_2402_14249.sympMat`, `Papers.arxiv_2402_14249.sympMat_eq_neg_reindex_J`,
  `Papers.arxiv_2402_14249.isUnit_det_sympMat`,
  `Papers.arxiv_2402_14249.det_sq_eq_pow_of_mul_sympMat_mul_transpose`,
  `Papers.arxiv_2402_14249.frobeniusMat`, `Papers.arxiv_2402_14249.partI`,
  `Papers.arxiv_2402_14249.partII`, `Papers.arxiv_2402_14249.vecPart`,
  `Papers.arxiv_2402_14249.lamVec`, `Papers.arxiv_2402_14249.lamCenter`,
  `Papers.arxiv_2402_14249.RestrictedIso`.
-/

public section

namespace Papers.arxiv_2402_14249

/-! ### Canonical Heisenberg Carrier and Paper Basis -/

section Basis

/-- The `(2m + 1)`-dimensional Heisenberg Lie algebra over `F`, modeled by the canonical shared
carrier `LieAlgebra.SymplecticHeisenbergLie F m`. -/
abbrev Heisenberg (F : Type*) [CommRing F] (m : ℕ) :=
  LieAlgebra.SymplecticHeisenbergLie F m

/-- Reindexing `Fin m ⊕ Fin m ≃ Fin (2 * m)` interleaved into even and odd indices. -/
def pairIdxEquiv (m : ℕ) : (Fin m ⊕ Fin m) ≃ Fin (2 * m) where
  toFun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩
  invFun k :=
    if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv
    | Sum.inl i => by simp [show (2 * i.1) % 2 = 0 by omega]
    | Sum.inr i => by simp [show (2 * i.1 + 1) / 2 = i.1 by omega]
  right_inv k := by
    by_cases h : k.1 % 2 = 0 <;> simp only [h, ↓reduceIte] <;> exact Fin.ext (by dsimp; omega)

@[simp]
theorem pairIdxEquiv_inl (m : ℕ) (i : Fin m) :
    pairIdxEquiv m (Sum.inl i) = ⟨2 * i.1, by omega⟩ := by rfl

@[simp]
theorem pairIdxEquiv_inr (m : ℕ) (i : Fin m) :
    pairIdxEquiv m (Sum.inr i) = ⟨2 * i.1 + 1, by omega⟩ := by rfl

@[simp]
theorem pairIdxEquiv_symm_even (m : ℕ) (i : Fin m) :
    (pairIdxEquiv m).symm ⟨2 * i.1, by omega⟩ = Sum.inl i :=
  (pairIdxEquiv m).symm_apply_eq.mpr (pairIdxEquiv_inl m i).symm

@[simp]
theorem pairIdxEquiv_symm_odd (m : ℕ) (i : Fin m) :
    (pairIdxEquiv m).symm ⟨2 * i.1 + 1, by omega⟩ = Sum.inr i :=
  (pairIdxEquiv m).symm_apply_eq.mpr (pairIdxEquiv_inr m i).symm

/-- Block reindexing `Fin m ⊕ Fin m ≃ Fin (2 * m)` mapping the left summand to `{0, ..., m - 1}`
and the right summand to `{m, ..., 2m - 1}`. -/
def blockIdxEquiv (m : ℕ) : (Fin m ⊕ Fin m) ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

/-- Definitional expansion of `blockIdxEquiv`. -/
theorem blockIdxEquiv_def (m : ℕ) :
    blockIdxEquiv m = finSumFinEquiv.trans (finCongr (two_mul m).symm) := by rfl

@[simp]
theorem blockIdxEquiv_inl (m : ℕ) (i : Fin m) :
    blockIdxEquiv m (Sum.inl i) = ⟨i.1, by omega⟩ :=
  Fin.ext (by simp [blockIdxEquiv_def])

@[simp]
theorem blockIdxEquiv_inr (m : ℕ) (i : Fin m) :
    blockIdxEquiv m (Sum.inr i) = ⟨m + i.1, by omega⟩ :=
  Fin.ext (by simp [blockIdxEquiv_def, Nat.add_comm])

@[simp]
theorem blockIdxEquiv_symm_left (m : ℕ) (i : Fin m) :
    (blockIdxEquiv m).symm ⟨i.1, by omega⟩ = Sum.inl i :=
  (blockIdxEquiv m).symm_apply_eq.mpr (blockIdxEquiv_inl m i).symm

@[simp]
theorem blockIdxEquiv_symm_right (m : ℕ) (i : Fin m) :
    (blockIdxEquiv m).symm ⟨m + i.1, by omega⟩ = Sum.inr i :=
  (blockIdxEquiv m).symm_apply_eq.mpr (blockIdxEquiv_inr m i).symm

/-- Permutation of `Fin (2 * m)` translating between the block ordering `(e_1, ..., e_m, e_{m+1},
..., e_{2m})` and the interleaved symplectic ordering of `SymplecticHeisenbergLie`. -/
def paperVecEquiv (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) :=
  (blockIdxEquiv m).symm.trans (pairIdxEquiv m)

/-- Definitional expansion of `paperVecEquiv`. -/
theorem paperVecEquiv_def (m : ℕ) :
    paperVecEquiv m = (blockIdxEquiv m).symm.trans (pairIdxEquiv m) := by rfl

@[simp]
theorem paperVecEquiv_left (m : ℕ) (i : Fin m) :
    paperVecEquiv m ⟨i.1, by omega⟩ = ⟨2 * i.1, by omega⟩ := by
  simp [paperVecEquiv_def]

@[simp]
theorem paperVecEquiv_right (m : ℕ) (i : Fin m) :
    paperVecEquiv m ⟨m + i.1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩ := by
  simp [paperVecEquiv_def]

@[simp]
theorem paperVecEquiv_symm_even (m : ℕ) (i : Fin m) :
    (paperVecEquiv m).symm ⟨2 * i.1, by omega⟩ = ⟨i.1, by omega⟩ :=
  (paperVecEquiv m).symm_apply_eq.mpr (paperVecEquiv_left m i).symm

@[simp]
theorem paperVecEquiv_symm_odd (m : ℕ) (i : Fin m) :
    (paperVecEquiv m).symm ⟨2 * i.1 + 1, by omega⟩ = ⟨m + i.1, by omega⟩ :=
  (paperVecEquiv m).symm_apply_eq.mpr (paperVecEquiv_right m i).symm

variable (F : Type*) [CommRing F] (m : ℕ)

/-- Linear equivalence identifying `Heisenberg F m` with coordinate tuples `Fin (2 * m + 1) → F`
in the basis ordering `(e_1, ..., e_m, e_{m+1}, ..., e_{2m}, e_{2m+1})`. -/
def coordEquiv : Heisenberg F m ≃ₗ[F] (Fin (2 * m + 1) → F) where
  toFun x k :=
    if h : k.1 < 2 * m then x.vec (paperVecEquiv m ⟨k.1, h⟩) else x.centerCoord
  invFun a :=
    ⟨fun j ↦ a ⟨((paperVecEquiv m).symm j).1, by omega⟩, a ⟨2 * m, by omega⟩⟩
  map_add' x y := by ext k; by_cases h : k.1 < 2 * m <;> simp [h]
  map_smul' c x := by ext k; by_cases h : k.1 < 2 * m <;> simp [h]
  left_inv x := by
    ext j
    · simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · simp
  right_inv a := by
    ext k
    by_cases h : k.1 < 2 * m
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
    · have hk : k = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [hk]

variable {F m}

/-- Coordinate evaluation formula for `coordEquiv`. -/
theorem coordEquiv_apply (x : Heisenberg F m) (k : Fin (2 * m + 1)) :
    coordEquiv F m x k =
      if h : k.1 < 2 * m then x.vec (paperVecEquiv m ⟨k.1, h⟩) else x.centerCoord := by rfl

/-- Evaluation of `coordEquiv` on the first `2m` indices. -/
theorem coordEquiv_apply_lt (x : Heisenberg F m) (k : Fin (2 * m)) :
    coordEquiv F m x ⟨k.1, by omega⟩ = x.vec (paperVecEquiv m k) := by
  simp [coordEquiv_apply]

@[simp]
theorem coordEquiv_apply_left (x : Heisenberg F m) (i : Fin m) :
    coordEquiv F m x ⟨i.1, by omega⟩ = x.vec ⟨2 * i.1, by omega⟩ := by
  simp [coordEquiv_apply, show i.1 < 2 * m by omega]

@[simp]
theorem coordEquiv_apply_right (x : Heisenberg F m) (i : Fin m) :
    coordEquiv F m x ⟨m + i.1, by omega⟩ = x.vec ⟨2 * i.1 + 1, by omega⟩ := by
  simp [coordEquiv_apply, show m + i.1 < 2 * m by omega]

@[simp]
theorem coordEquiv_apply_last (x : Heisenberg F m) :
    coordEquiv F m x ⟨2 * m, by omega⟩ = x.centerCoord := by
  simp [coordEquiv_apply]

/-- Explicit formula for the inverse coordinate map `(coordEquiv F m).symm`. -/
theorem coordEquiv_symm_apply (a : Fin (2 * m + 1) → F) :
    (coordEquiv F m).symm a =
      ⟨fun j ↦ a ⟨((paperVecEquiv m).symm j).1, by omega⟩, a ⟨2 * m, by omega⟩⟩ := by rfl

@[simp]
theorem coordEquiv_symm_vec (a : Fin (2 * m + 1) → F) (j : Fin (2 * m)) :
    ((coordEquiv F m).symm a).vec j = a ⟨((paperVecEquiv m).symm j).1, by omega⟩ := by rfl

@[simp]
theorem coordEquiv_symm_centerCoord (a : Fin (2 * m + 1) → F) :
    ((coordEquiv F m).symm a).centerCoord = a ⟨2 * m, by omega⟩ := by rfl

variable (F m)

/-- The canonical basis `{e_1, ..., e_{2m+1}}` of `Heisenberg F m`. -/
noncomputable def eBasis : Module.Basis (Fin (2 * m + 1)) F (Heisenberg F m) :=
  Module.Basis.ofEquivFun (coordEquiv F m)

/-- Definitional expansion of `eBasis`. -/
theorem eBasis_def : eBasis F m = Module.Basis.ofEquivFun (coordEquiv F m) := by rfl

@[simp]
theorem eBasis_equivFun : (eBasis F m).equivFun = coordEquiv F m := by
  simp [eBasis_def]

@[simp]
theorem eBasis_repr_apply (x : Heisenberg F m) (k : Fin (2 * m + 1)) :
    (eBasis F m).repr x k = coordEquiv F m x k := by
  simp [eBasis_def]

@[simp]
theorem coordEquiv_eBasis (i : Fin (2 * m + 1)) :
    coordEquiv F m (eBasis F m i) = Pi.single i 1 := by
  classical
  ext k
  simp [eBasis_def]

/-- Expansion of any element of `Heisenberg F m` in the basis `eBasis F m`. -/
theorem heisenberg_eq_sum_eBasis (x : Heisenberg F m) :
    x = ∑ i : Fin (2 * m + 1), coordEquiv F m x i • eBasis F m i := by
  simpa [eBasis_repr_apply] using ((eBasis F m).sum_repr x).symm

/-- The central basis vector `e_{2m+1}` of `Heisenberg F m`. -/
noncomputable def eCenter : Heisenberg F m :=
  eBasis F m ⟨2 * m, by omega⟩

/-- Definitional expansion of `eCenter`. -/
theorem eCenter_def : eCenter F m = eBasis F m ⟨2 * m, by omega⟩ := by rfl

/-- Explicit coordinate representation `eCenter F m = ⟨0, 1⟩`. -/
theorem eCenter_eq_mk : eCenter F m = ⟨0, 1⟩ := by
  apply (coordEquiv F m).injective
  ext k
  rw [eCenter_def, coordEquiv_eBasis]
  by_cases h : k.1 < 2 * m
  · have hne : k ≠ ⟨2 * m, by omega⟩ := fun hk ↦ by
      have := congrArg Fin.val hk; dsimp at this; omega
    simp [coordEquiv_apply, h, Pi.single_eq_of_ne hne]
  · have hk : k = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk]
    simp [coordEquiv_apply]

@[simp]
theorem eCenter_vec : (eCenter F m).vec = 0 := by rw [eCenter_eq_mk]

@[simp]
theorem eCenter_centerCoord : (eCenter F m).centerCoord = 1 := by rw [eCenter_eq_mk]

variable {F m}

@[simp]
theorem smul_eCenter_eq_zero_iff (c : F) : c • eCenter F m = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using congrArg LieAlgebra.SymplecticHeisenbergLie.centerCoord h,
   fun h ↦ by rw [h, zero_smul]⟩

/-- Scalar multiples of `eCenter F m` are injective in the scalar. -/
theorem smul_eCenter_inj {c d : F} : c • eCenter F m = d • eCenter F m ↔ c = d :=
  ⟨fun h ↦ by simpa using congrArg LieAlgebra.SymplecticHeisenbergLie.centerCoord h,
   fun h ↦ by rw [h]⟩

/-- Over a nontrivial ring, the central basis vector `eCenter F m` is nonzero. -/
theorem eCenter_ne_zero [Nontrivial F] : eCenter F m ≠ 0 := by
  intro h
  have hc := congrArg LieAlgebra.SymplecticHeisenbergLie.centerCoord h
  simp at hc

/-- Coordinate formula for the Lie bracket on `Heisenberg F m` in the basis `eBasis F m`. -/
theorem bracket_eq_sum_eCenter (g h : Heisenberg F m) :
    ⁅g, h⁆ =
      (∑ i : Fin m,
        (coordEquiv F m g ⟨i.1, by omega⟩ * coordEquiv F m h ⟨m + i.1, by omega⟩ -
          coordEquiv F m g ⟨m + i.1, by omega⟩ * coordEquiv F m h ⟨i.1, by omega⟩)) •
        eCenter F m := by
  ext j
  · simp
  · simp [LieAlgebra.SymplecticHeisenbergLie.sympForm_def]

@[simp]
theorem bracket_eBasis_left_right (i : Fin m) :
    ⁅eBasis F m ⟨i.1, by omega⟩, eBasis F m ⟨m + i.1, by omega⟩⁆ = eCenter F m := by
  classical
  rw [bracket_eq_sum_eCenter]
  simp only [coordEquiv_eBasis]
  have hsum :
      (∑ k : Fin m,
        ((Pi.single (⟨i.1, by omega⟩ : Fin (2 * m + 1)) (1 : F) : Fin (2 * m + 1) → F)
            ⟨k.1, by omega⟩ *
          (Pi.single (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) (1 : F) : Fin (2 * m + 1) → F)
            ⟨m + k.1, by omega⟩ -
          (Pi.single (⟨i.1, by omega⟩ : Fin (2 * m + 1)) (1 : F) : Fin (2 * m + 1) → F)
            ⟨m + k.1, by omega⟩ *
          (Pi.single (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) (1 : F) : Fin (2 * m + 1) → F)
            ⟨k.1, by omega⟩)) = 1 := by
    rw [Finset.sum_eq_single i]
    · have hne : (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨i.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · intro k _ hki
      have h1 : (⟨k.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨i.1, by omega⟩ := fun h ↦
        hki (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
      have h2 : (⟨m + k.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨i.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, one_smul]

@[simp]
theorem bracket_eBasis_right_left (i : Fin m) :
    ⁅eBasis F m ⟨m + i.1, by omega⟩, eBasis F m ⟨i.1, by omega⟩⁆ = -eCenter F m := by
  rw [← lie_skew, bracket_eBasis_left_right]

/-- All basis pairs outside the canonical symplectic pairs `(e_i, e_{m+i})` have zero bracket. -/
theorem bracket_eBasis_eq_zero_of_ne {i j : Fin (2 * m + 1)}
    (h₁ : ¬ (i.1 < m ∧ j.1 = m + i.1)) (h₂ : ¬ (j.1 < m ∧ i.1 = m + j.1)) :
    ⁅eBasis F m i, eBasis F m j⁆ = 0 := by
  classical
  rw [bracket_eq_sum_eCenter]
  simp only [coordEquiv_eBasis]
  have hsum :
      (∑ k : Fin m,
        ((Pi.single i (1 : F) : Fin (2 * m + 1) → F) ⟨k.1, by omega⟩ *
          (Pi.single j (1 : F) : Fin (2 * m + 1) → F) ⟨m + k.1, by omega⟩ -
          (Pi.single i (1 : F) : Fin (2 * m + 1) → F) ⟨m + k.1, by omega⟩ *
          (Pi.single j (1 : F) : Fin (2 * m + 1) → F) ⟨k.1, by omega⟩)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Pi.single_apply]
    have ht1 : (if (⟨k.1, by omega⟩ : Fin (2 * m + 1)) = i then (1 : F) else 0) *
        (if (⟨m + k.1, by omega⟩ : Fin (2 * m + 1)) = j then (1 : F) else 0) = 0 := by
      split_ifs with ha hb
      · exfalso; apply h₁
        have hai := congrArg Fin.val ha; have hbj := congrArg Fin.val hb; dsimp at hai hbj
        exact ⟨by omega, by omega⟩
      · simp
      · simp
      · simp
    have ht2 : (if (⟨m + k.1, by omega⟩ : Fin (2 * m + 1)) = i then (1 : F) else 0) *
        (if (⟨k.1, by omega⟩ : Fin (2 * m + 1)) = j then (1 : F) else 0) = 0 := by
      split_ifs with ha hb
      · exfalso; apply h₂
        have hai := congrArg Fin.val ha; have hbj := congrArg Fin.val hb; dsimp at hai hbj
        exact ⟨by omega, by omega⟩
      · simp
      · simp
      · simp
    rw [ht1, ht2, sub_self]
  rw [hsum, zero_smul]

@[simp]
theorem bracket_eBasis_left_left (i j : Fin m) :
    ⁅eBasis F m ⟨i.1, by omega⟩, eBasis F m ⟨j.1, by omega⟩⁆ = 0 :=
  bracket_eBasis_eq_zero_of_ne (by dsimp; omega) (by dsimp; omega)

@[simp]
theorem bracket_eBasis_right_right (i j : Fin m) :
    ⁅eBasis F m ⟨m + i.1, by omega⟩, eBasis F m ⟨m + j.1, by omega⟩⁆ = 0 :=
  bracket_eBasis_eq_zero_of_ne (by dsimp; omega) (by dsimp; omega)

/-- Basis vectors `e_i` and `e_{m+j}` commute when `i ≠ j`. -/
theorem bracket_eBasis_left_right_of_ne {i j : Fin m} (h : i ≠ j) :
    ⁅eBasis F m ⟨i.1, by omega⟩, eBasis F m ⟨m + j.1, by omega⟩⁆ = 0 :=
  bracket_eBasis_eq_zero_of_ne
    (fun ⟨_, heq⟩ ↦ h (Fin.ext (by dsimp at heq; omega))) (by dsimp; omega)

/-- Basis vectors `e_{m+i}` and `e_j` commute when `i ≠ j`. -/
theorem bracket_eBasis_right_left_of_ne {i j : Fin m} (h : i ≠ j) :
    ⁅eBasis F m ⟨m + i.1, by omega⟩, eBasis F m ⟨j.1, by omega⟩⁆ = 0 :=
  bracket_eBasis_eq_zero_of_ne
    (by dsimp; omega) (fun ⟨_, heq⟩ ↦ h (Fin.ext (by dsimp at heq; omega)))

@[simp]
theorem bracket_eCenter_left (x : Heisenberg F m) : ⁅eCenter F m, x⁆ = 0 := by
  ext j <;> simp [LieAlgebra.SymplecticHeisenbergLie.sympForm_def]

@[simp]
theorem bracket_eCenter_right (x : Heisenberg F m) : ⁅x, eCenter F m⁆ = 0 := by
  rw [← lie_skew, bracket_eCenter_left, neg_zero]

@[simp]
theorem lie_lie_eq_zero (g h k : Heisenberg F m) : ⁅g, ⁅h, k⁆⁆ = 0 := by
  ext j <;> simp [LieAlgebra.SymplecticHeisenbergLie.sympForm_def]

theorem lie_lie_eq_zero_left (g h k : Heisenberg F m) : ⁅⁅g, h⁆, k⁆ = 0 := by
  rw [← lie_skew, lie_lie_eq_zero, neg_zero]

/-- An element of `Heisenberg F m` lies in the center if and only if its symplectic coordinate
vector vanishes (for every `m : ℕ`, including `m = 0`). -/
theorem mem_center_iff_vec_eq_zero (x : Heisenberg F m) :
    x ∈ LieAlgebra.center F (Heisenberg F m) ↔ x.vec = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ ↦ funext fun j ↦ absurd j.2 (by omega), fun _ y ↦ ?_⟩
    ext j
    · exact absurd j.2 (by omega)
    · simp [LieAlgebra.SymplecticHeisenbergLie.sympForm_def]
  · rw [LieAlgebra.SymplecticHeisenbergLie.center_eq_derivedSeries_one F hm,
      LieAlgebra.SymplecticHeisenbergLie.mem_derivedSeries_one_iff F hm]

/-- An element of `Heisenberg F m` lies in the center if and only if it is a scalar multiple of
`eCenter F m` (for every `m : ℕ`). -/
theorem mem_center_iff (x : Heisenberg F m) :
    x ∈ LieAlgebra.center F (Heisenberg F m) ↔ x = x.centerCoord • eCenter F m := by
  rw [mem_center_iff_vec_eq_zero]
  exact ⟨fun hx ↦ by ext j <;> simp [hx], fun hx ↦ by rw [hx]; simp⟩

end Basis

/-- Over a field `K`, the dimension of `Heisenberg K m` is `2 * m + 1`. -/
theorem finrank_heisenberg (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (Heisenberg K m) = 2 * m + 1 :=
  LieAlgebra.SymplecticHeisenbergLie.finrank_eq K m

/-- At `m = 1`, `SymplecticHeisenbergLie.equivTauCeti` sends `eBasis F 1` to
`TauCeti.heisenbergBasis F`. -/
theorem equivTauCeti_eBasis (F : Type*) [CommRing F] (i : Fin 3) :
    LieAlgebra.SymplecticHeisenbergLie.equivTauCeti F (eBasis F 1 i) =
      TauCeti.heisenbergBasis F i := by
  have h0 : (eBasis F 1 i).vec 0 = coordEquiv F 1 (eBasis F 1 i) 0 := by
    simpa using (coordEquiv_apply_left (eBasis F 1 i) ⟨0, by omega⟩).symm
  have h1 : (eBasis F 1 i).vec 1 = coordEquiv F 1 (eBasis F 1 i) 1 := by
    simpa using (coordEquiv_apply_right (eBasis F 1 i) ⟨0, by omega⟩).symm
  have h2 : (eBasis F 1 i).centerCoord = coordEquiv F 1 (eBasis F 1 i) 2 := by
    simpa using (coordEquiv_apply_last (eBasis F 1 i)).symm
  rw [LieAlgebra.SymplecticHeisenbergLie.equivTauCeti_apply, h0, h1, h2, coordEquiv_eBasis]
  fin_cases i <;> simp [TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
    TauCeti.heisenbergBasis_two]

/-! ### Restricted Heisenberg Lie Algebras -/

section RestrictedStructure

/-- Type synonym equipping `Heisenberg F m` with the restricted Lie algebra structure determined
by the linear form `lam : Module.Dual F (Heisenberg F m)` in characteristic `p`. -/
@[ext]
structure RestrictedHeisenberg (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) where
  /-- The underlying element of the Heisenberg Lie algebra. -/
  toHeisenberg : Heisenberg F m

variable {p : ℕ} {F : Type*} [CommRing F] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)}

/-- Canonical constructor embedding `Heisenberg F m` into `RestrictedHeisenberg p F m lam`. -/
def ofHeisenberg (x : Heisenberg F m) : RestrictedHeisenberg p F m lam := ⟨x⟩

@[simp]
theorem toHeisenberg_ofHeisenberg (x : Heisenberg F m) :
    (ofHeisenberg (p := p) (lam := lam) x).toHeisenberg = x := by rfl

@[simp]
theorem ofHeisenberg_toHeisenberg (x : RestrictedHeisenberg p F m lam) :
    ofHeisenberg x.toHeisenberg = x := by rfl

/-- Additive commutative group structure on `RestrictedHeisenberg p F m lam`. -/
instance instAddCommGroupRestrictedHeisenberg :
    AddCommGroup (RestrictedHeisenberg p F m lam) :=
  ({ toFun := RestrictedHeisenberg.toHeisenberg
     invFun := RestrictedHeisenberg.mk
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } : RestrictedHeisenberg p F m lam ≃ Heisenberg F m).addCommGroup

/-- `F`-module structure on `RestrictedHeisenberg p F m lam`. -/
instance instModuleRestrictedHeisenberg :
    Module F (RestrictedHeisenberg p F m lam) :=
  ({ toFun := RestrictedHeisenberg.toHeisenberg
     invFun := RestrictedHeisenberg.mk
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } : RestrictedHeisenberg p F m lam ≃+ Heisenberg F m).module F

@[simp]
theorem toHeisenberg_zero : (0 : RestrictedHeisenberg p F m lam).toHeisenberg = 0 := by rfl

@[simp]
theorem toHeisenberg_add (x y : RestrictedHeisenberg p F m lam) :
    (x + y).toHeisenberg = x.toHeisenberg + y.toHeisenberg := by rfl

@[simp]
theorem toHeisenberg_neg (x : RestrictedHeisenberg p F m lam) :
    (-x).toHeisenberg = -x.toHeisenberg := by rfl

@[simp]
theorem toHeisenberg_sub (x y : RestrictedHeisenberg p F m lam) :
    (x - y).toHeisenberg = x.toHeisenberg - y.toHeisenberg := by rfl

@[simp]
theorem toHeisenberg_smul (c : F) (x : RestrictedHeisenberg p F m lam) :
    (c • x).toHeisenberg = c • x.toHeisenberg := by rfl

/-- Lie ring structure on `RestrictedHeisenberg p F m lam` transferred from `Heisenberg F m`. -/
instance instLieRingRestrictedHeisenberg :
    LieRing (RestrictedHeisenberg p F m lam) where
  bracket x y := ⟨⁅x.toHeisenberg, y.toHeisenberg⁆⟩
  add_lie x y z := RestrictedHeisenberg.ext (add_lie x.toHeisenberg y.toHeisenberg z.toHeisenberg)
  lie_add x y z := RestrictedHeisenberg.ext (lie_add x.toHeisenberg y.toHeisenberg z.toHeisenberg)
  lie_self x := RestrictedHeisenberg.ext (lie_self x.toHeisenberg)
  leibniz_lie x y z :=
    RestrictedHeisenberg.ext (leibniz_lie x.toHeisenberg y.toHeisenberg z.toHeisenberg)

/-- `F`-Lie algebra structure on `RestrictedHeisenberg p F m lam`. -/
instance instLieAlgebraRestrictedHeisenberg :
    LieAlgebra F (RestrictedHeisenberg p F m lam) where
  lie_smul c x y := RestrictedHeisenberg.ext (lie_smul c x.toHeisenberg y.toHeisenberg)

@[simp]
theorem toHeisenberg_bracket (x y : RestrictedHeisenberg p F m lam) :
    ⁅x, y⁆.toHeisenberg = ⁅x.toHeisenberg, y.toHeisenberg⁆ := by rfl

@[simp]
theorem ofHeisenberg_zero :
    (ofHeisenberg (p := p) (lam := lam) (0 : Heisenberg F m)) = 0 := by rfl

@[simp]
theorem ofHeisenberg_add (x y : Heisenberg F m) :
    ofHeisenberg (p := p) (lam := lam) (x + y) = ofHeisenberg x + ofHeisenberg y := by rfl

@[simp]
theorem ofHeisenberg_neg (x : Heisenberg F m) :
    ofHeisenberg (p := p) (lam := lam) (-x) = -ofHeisenberg x := by rfl

@[simp]
theorem ofHeisenberg_sub (x y : Heisenberg F m) :
    ofHeisenberg (p := p) (lam := lam) (x - y) = ofHeisenberg x - ofHeisenberg y := by rfl

@[simp]
theorem ofHeisenberg_smul (c : F) (x : Heisenberg F m) :
    ofHeisenberg (p := p) (lam := lam) (c • x) = c • ofHeisenberg x := by rfl

@[simp]
theorem ofHeisenberg_bracket (x y : Heisenberg F m) :
    ofHeisenberg (p := p) (lam := lam) ⁅x, y⁆ =
      ⁅ofHeisenberg (p := p) (lam := lam) x, ofHeisenberg y⁆ := by rfl

@[simp]
theorem lie_lie_restricted_eq_zero (x y z : RestrictedHeisenberg p F m lam) :
    ⁅x, ⁅y, z⁆⁆ = 0 :=
  RestrictedHeisenberg.ext (lie_lie_eq_zero x.toHeisenberg y.toHeisenberg z.toHeisenberg)

variable (p F m lam)

/-- Underlying Lie algebra equivalence `RestrictedHeisenberg p F m lam ≃ₗ⁅F⁆ Heisenberg F m`. -/
def toHeisenbergEquiv : RestrictedHeisenberg p F m lam ≃ₗ⁅F⁆ Heisenberg F m where
  toFun := RestrictedHeisenberg.toHeisenberg
  invFun := RestrictedHeisenberg.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {p F m lam}

@[simp]
theorem toHeisenbergEquiv_apply (x : RestrictedHeisenberg p F m lam) :
    toHeisenbergEquiv p F m lam x = x.toHeisenberg := by rfl

@[simp]
theorem toHeisenbergEquiv_symm_apply (x : Heisenberg F m) :
    (toHeisenbergEquiv p F m lam).symm x = ofHeisenberg x := by rfl

/-- `RestrictedHeisenberg p F m lam` is finitely generated as an `F`-module. -/
instance instModuleFiniteRestrictedHeisenberg :
    Module.Finite F (RestrictedHeisenberg p F m lam) :=
  Module.Finite.equiv (toHeisenbergEquiv p F m lam).toLinearEquiv.symm

/-- `RestrictedHeisenberg p F m lam` is free as an `F`-module. -/
instance instModuleFreeRestrictedHeisenberg :
    Module.Free F (RestrictedHeisenberg p F m lam) :=
  Module.Free.of_equiv (toHeisenbergEquiv p F m lam).toLinearEquiv.symm

/-- Over a field `K`, the dimension of `RestrictedHeisenberg p K m lam` is `2 * m + 1`. -/
theorem finrank_restrictedHeisenberg (p : ℕ) (K : Type*) [Field K] (m : ℕ)
    (lam : Module.Dual K (Heisenberg K m)) :
    Module.finrank K (RestrictedHeisenberg p K m lam) = 2 * m + 1 := by
  rw [(toHeisenbergEquiv p K m lam).toLinearEquiv.finrank_eq, finrank_heisenberg]

variable (p F m lam)

/-- The scalar coefficient of the central basis vector `eCenter F m` in the `[p]`-map of
`RestrictedHeisenberg p F m lam`, unifying the `p > 2` and `p = 2` formulas. -/
noncomputable def pMapCoeff (x : RestrictedHeisenberg p F m lam) : F :=
  (∑ i : Fin (2 * m + 1), coordEquiv F m x.toHeisenberg i ^ p * lam (eBasis F m i)) +
    if p = 2 then
      ∑ j : Fin m,
        coordEquiv F m x.toHeisenberg ⟨j.1, by omega⟩ *
          coordEquiv F m x.toHeisenberg ⟨m + j.1, by omega⟩
    else 0

/-- Definitional expansion of `pMapCoeff`. -/
theorem pMapCoeff_def (x : RestrictedHeisenberg p F m lam) :
    pMapCoeff p F m lam x =
      (∑ i : Fin (2 * m + 1), coordEquiv F m x.toHeisenberg i ^ p * lam (eBasis F m i)) +
        if p = 2 then
          ∑ j : Fin m,
            coordEquiv F m x.toHeisenberg ⟨j.1, by omega⟩ *
              coordEquiv F m x.toHeisenberg ⟨m + j.1, by omega⟩
        else 0 := by rfl

/-- Explicit `[p]`-operator on `RestrictedHeisenberg p F m lam`. -/
noncomputable def heisenbergPMap (x : RestrictedHeisenberg p F m lam) :
    RestrictedHeisenberg p F m lam :=
  ofHeisenberg (pMapCoeff p F m lam x • eCenter F m)

/-- Definitional expansion of `heisenbergPMap`. -/
theorem heisenbergPMap_def (x : RestrictedHeisenberg p F m lam) :
    heisenbergPMap p F m lam x = ofHeisenberg (pMapCoeff p F m lam x • eCenter F m) := by rfl

variable {p F m lam}

private lemma jacobsonAdIter_eq_zero_of_two_le {L : Type*} [LieRing L]
    (h2 : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0) (x y : L) :
    ∀ {n k : ℕ}, 2 ≤ n → LieAlgebra.jacobsonAdIter x y n k = 0
  | 0, _, h => by omega
  | 1, _, h => by omega
  | 2, k, _ => by
    rw [LieAlgebra.jacobsonAdIter_succ, LieAlgebra.jacobsonAdStep_def]
    have h1 : ∀ j : ℕ, ⁅x, LieAlgebra.jacobsonAdIter x y 1 j⁆ = 0 ∧
        ⁅y, LieAlgebra.jacobsonAdIter x y 1 j⁆ = 0 := fun j ↦ by
      rw [LieAlgebra.jacobsonAdIter_succ, LieAlgebra.jacobsonAdStep_def]
      rcases j with _ | _ | j <;> simp [h2]
    split_ifs <;> simp [h1]
  | n + 3, k, _ => by
    rw [LieAlgebra.jacobsonAdIter_succ, LieAlgebra.jacobsonAdStep_def]
    have ih1 := jacobsonAdIter_eq_zero_of_two_le h2 x y (n := n + 2) (k := k - 1) (by omega)
    have ih2 := jacobsonAdIter_eq_zero_of_two_le h2 x y (n := n + 2) (k := k) (by omega)
    simp [ih1, ih2]

private lemma jacobsonPoly_eq_zero_of_two_lt {L : Type*} [LieRing L] [LieAlgebra F L]
    (h2 : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0) (hp : 2 < p) (x y : L) (i : ℕ) :
    LieAlgebra.jacobsonPoly p F x y i = 0 := by
  rw [LieAlgebra.jacobsonPoly_def, LieAlgebra.jacobsonAdCoeff_def,
    jacobsonAdIter_eq_zero_of_two_le h2 x y (by omega)]
  simp

private lemma neg_eq_self_charTwo [CharP F 2]
    {M : Type*} [AddCommGroup M] [Module F M] (z : M) : -z = z := by
  have h1 : (-1 : F) = 1 := by
    apply eq_of_sub_eq_zero
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    rw [show (-1 : F) - 1 = -(2 : F) by ring, h2, neg_zero]
  rw [← neg_one_smul F z, h1, one_smul]

private lemma sum_jacobsonPoly_two {L : Type*} [LieRing L] [LieAlgebra F L]
    [CharP F 2] (x y : L) :
    ∑ i ∈ Finset.Icc 1 (2 - 1), LieAlgebra.jacobsonPoly 2 F x y i = ⁅x, y⁆ := by
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, LieAlgebra.jacobsonPoly_def]
  simp only [le_refl, Nat.reduceSub, and_self, ↓reduceIte, Nat.cast_one, Nat.sub_self,
    LieAlgebra.jacobsonAdCoeff_def]
  have hval : ((1 : ZMod 2)⁻¹.val : F) = 1 := by simp
  rw [hval, one_smul, LieAlgebra.jacobsonAdIter_succ, LieAlgebra.jacobsonAdStep_def]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add, le_refl, LieAlgebra.jacobsonAdIter_zero_zero]
  rw [← lie_skew, neg_eq_self_charTwo (F := F)]

private lemma ad_pow_eq_zero_of_two_le {L : Type*} [LieRing L] [LieAlgebra F L]
    (h2 : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0) {k : ℕ} (hk : 2 ≤ k) (x : L) :
    (LieAlgebra.ad F L x) ^ k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  ext y
  rw [pow_add, mul_apply_eq_comp, pow_two, mul_apply_eq_comp, LieAlgebra.ad_apply,
    LieAlgebra.ad_apply, h2, map_zero, LinearMap.zero_apply]

private lemma pMapCoeff_smul (c : F) (x : RestrictedHeisenberg p F m lam) :
    pMapCoeff p F m lam (c • x) = c ^ p * pMapCoeff p F m lam x := by
  simp only [pMapCoeff_def, toHeisenberg_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · split_ifs with hp
    · subst hp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [mul_zero]

private lemma pMapCoeff_add_of_two_lt [Fact p.Prime] [CharP F p] (hp : 2 < p)
    (x y : RestrictedHeisenberg p F m lam) :
    pMapCoeff p F m lam (x + y) = pMapCoeff p F m lam x + pMapCoeff p F m lam y := by
  have hpne : p ≠ 2 := by omega
  simp only [pMapCoeff_def, hpne, ↓reduceIte, add_zero, toHeisenberg_add, map_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_pow_char, add_mul]

private lemma pMapCoeff_add_two [CharP F 2] (x y : RestrictedHeisenberg 2 F m lam) :
    pMapCoeff 2 F m lam (x + y) =
      pMapCoeff 2 F m lam x + pMapCoeff 2 F m lam y +
        ∑ j : Fin m,
          (coordEquiv F m x.toHeisenberg ⟨j.1, by omega⟩ *
              coordEquiv F m y.toHeisenberg ⟨m + j.1, by omega⟩ -
            coordEquiv F m x.toHeisenberg ⟨m + j.1, by omega⟩ *
              coordEquiv F m y.toHeisenberg ⟨j.1, by omega⟩) := by
  simp only [pMapCoeff_def, ↓reduceIte, toHeisenberg_add, map_add, Pi.add_apply]
  have h1 :
      (∑ i : Fin (2 * m + 1),
        (coordEquiv F m x.toHeisenberg i + coordEquiv F m y.toHeisenberg i) ^ 2 *
          lam (eBasis F m i)) =
      (∑ i : Fin (2 * m + 1), coordEquiv F m x.toHeisenberg i ^ 2 * lam (eBasis F m i)) +
      (∑ i : Fin (2 * m + 1), coordEquiv F m y.toHeisenberg i ^ 2 * lam (eBasis F m i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_pow_char, add_mul]
  have h2 :
      (∑ j : Fin m,
        (coordEquiv F m x.toHeisenberg ⟨j.1, by omega⟩ +
            coordEquiv F m y.toHeisenberg ⟨j.1, by omega⟩) *
          (coordEquiv F m x.toHeisenberg ⟨m + j.1, by omega⟩ +
            coordEquiv F m y.toHeisenberg ⟨m + j.1, by omega⟩)) =
      (∑ j : Fin m,
        coordEquiv F m x.toHeisenberg ⟨j.1, by omega⟩ *
          coordEquiv F m x.toHeisenberg ⟨m + j.1, by omega⟩) +
      (∑ j : Fin m,
        coordEquiv F m y.toHeisenberg ⟨j.1, by omega⟩ *
          coordEquiv F m y.toHeisenberg ⟨m + j.1, by omega⟩) +
      (∑ j : Fin m,
        (coordEquiv F m x.toHeisenberg ⟨j.1, by omega⟩ *
            coordEquiv F m y.toHeisenberg ⟨m + j.1, by omega⟩ -
          coordEquiv F m x.toHeisenberg ⟨m + j.1, by omega⟩ *
            coordEquiv F m y.toHeisenberg ⟨j.1, by omega⟩)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_eq_add_neg, neg_eq_self_charTwo (F := F)]; ring
  rw [h1, h2]; ring

/-- Canonical restricted Lie algebra structure on `RestrictedHeisenberg p F m lam` for every prime
`p` and commutative ring `F` of characteristic `p`. -/
noncomputable instance instRestricted [Fact p.Prime] [CharP F p] :
    LieAlgebra.Restricted p F (RestrictedHeisenberg p F m lam) where
  pMap := heisenbergPMap p F m lam
  pMap_smul c x := by
    rw [heisenbergPMap_def, heisenbergPMap_def, pMapCoeff_smul, ← ofHeisenberg_smul, smul_smul]
  ad_pMap x := by
    rw [ad_pow_eq_zero_of_two_le lie_lie_restricted_eq_zero (Fact.out : p.Prime).two_le]
    refine LinearMap.ext fun y ↦ ?_
    rw [LieAlgebra.ad_apply, LinearMap.zero_apply]
    exact RestrictedHeisenberg.ext (by
      simp only [heisenbergPMap_def, toHeisenberg_bracket, toHeisenberg_ofHeisenberg, smul_lie,
        bracket_eCenter_left, smul_zero, toHeisenberg_zero])
  pMap_add x y := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
    · rw [sum_jacobsonPoly_two]
      refine RestrictedHeisenberg.ext ?_
      simp only [heisenbergPMap_def, toHeisenberg_ofHeisenberg, toHeisenberg_add,
        toHeisenberg_bracket, pMapCoeff_add_two, add_smul, bracket_eq_sum_eCenter]
    · have hp : 2 < p := by
        have h2 := (Fact.out : p.Prime).two_le
        have hne : p ≠ 2 := fun h ↦ by subst h; exact absurd hodd (by decide)
        omega
      have hjac :
          ∑ i ∈ Finset.Icc 1 (p - 1), LieAlgebra.jacobsonPoly p F x y i = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          jacobsonPoly_eq_zero_of_two_lt lie_lie_restricted_eq_zero hp _ _ _
      rw [hjac, add_zero]
      refine RestrictedHeisenberg.ext ?_
      simp only [heisenbergPMap_def, toHeisenberg_ofHeisenberg, toHeisenberg_add,
        pMapCoeff_add_of_two_lt hp, add_smul]

/-- Evaluation of `LieAlgebra.pMap` on `RestrictedHeisenberg p F m lam` via `pMapCoeff`. -/
theorem pMap_eq_ofHeisenberg_pMapCoeff [Fact p.Prime] [CharP F p]
    (x : RestrictedHeisenberg p F m lam) :
    LieAlgebra.pMap p F x = ofHeisenberg (pMapCoeff p F m lam x • eCenter F m) := by
  rw [LieAlgebra.pMap_def]; rfl

@[simp]
theorem pMap_eBasis [Fact p.Prime] [CharP F p] (i : Fin (2 * m + 1)) :
    LieAlgebra.pMap p F (ofHeisenberg (p := p) (lam := lam) (eBasis F m i)) =
      lam (eBasis F m i) • ofHeisenberg (eCenter F m) := by
  classical
  rw [pMap_eq_ofHeisenberg_pMapCoeff, pMapCoeff_def, toHeisenberg_ofHeisenberg, coordEquiv_eBasis,
    ofHeisenberg_smul]
  have h1 :
      (∑ k : Fin (2 * m + 1),
        ((Pi.single i (1 : F) : Fin (2 * m + 1) → F) k) ^ p * lam (eBasis F m k)) =
      lam (eBasis F m i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki, zero_pow (Fact.out : p.Prime).ne_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 :
      (if p = 2 then
        ∑ j : Fin m,
          (Pi.single i (1 : F) : Fin (2 * m + 1) → F) ⟨j.1, by omega⟩ *
            (Pi.single i (1 : F) : Fin (2 * m + 1) → F) ⟨m + j.1, by omega⟩
      else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Pi.single_apply]
      split_ifs with ha hb
      · exfalso
        have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb; dsimp at h1 h2; omega
      · simp
      · simp
      · simp
    · rfl
  rw [h1, h2, add_zero]

@[simp]
theorem pMap_eCenter [Fact p.Prime] [CharP F p] :
    LieAlgebra.pMap p F (ofHeisenberg (p := p) (lam := lam) (eCenter F m)) =
      lam (eCenter F m) • ofHeisenberg (eCenter F m) := by
  simp [eCenter_def]

/-- For odd prime characteristic `p > 2`, the `[p]`-operator on `RestrictedHeisenberg p F m lam`
is additive. -/
theorem pMap_add_of_two_lt [Fact p.Prime] [CharP F p] (hp : 2 < p)
    (x y : RestrictedHeisenberg p F m lam) :
    LieAlgebra.pMap p F (x + y) = LieAlgebra.pMap p F x + LieAlgebra.pMap p F y := by
  rw [pMap_eq_ofHeisenberg_pMapCoeff, pMap_eq_ofHeisenberg_pMapCoeff,
    pMap_eq_ofHeisenberg_pMapCoeff, pMapCoeff_add_of_two_lt hp, add_smul, ofHeisenberg_add]

/-- Explicit `[p]`-map formula on `RestrictedHeisenberg p F m lam` for `p > 2`. -/
theorem pMap_eq_of_two_lt [Fact p.Prime] [CharP F p] (hp : 2 < p)
    (x : RestrictedHeisenberg p F m lam) :
    LieAlgebra.pMap p F x =
      (∑ i : Fin (2 * m + 1), coordEquiv F m x.toHeisenberg i ^ p * lam (eBasis F m i)) •
        ofHeisenberg (eCenter F m) := by
  have hpne : p ≠ 2 := by omega
  rw [pMap_eq_ofHeisenberg_pMapCoeff, pMapCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpne),
    add_zero, ofHeisenberg_smul]

/-- Sum formula `(x + y)^[2] = x^[2] + y^[2] + ⁅x, y⁆` for `p = 2`. -/
theorem pMap_add_two [CharP F 2] (x y : RestrictedHeisenberg 2 F m lam) :
    LieAlgebra.pMap 2 F (x + y) = LieAlgebra.pMap 2 F x + LieAlgebra.pMap 2 F y + ⁅x, y⁆ := by
  rw [LieAlgebra.pMap_add, sum_jacobsonPoly_two]

/-- Explicit `[2]`-map formula on `RestrictedHeisenberg 2 F m lam`. -/
theorem pMap_eq_of_eq_two [CharP F 2] (x : RestrictedHeisenberg 2 F m lam) :
    LieAlgebra.pMap 2 F x =
      ((∑ i : Fin (2 * m + 1), coordEquiv F m x.toHeisenberg i ^ 2 * lam (eBasis F m i)) +
        ∑ j : Fin m,
          coordEquiv F m x.toHeisenberg ⟨j.1, by omega⟩ *
            coordEquiv F m x.toHeisenberg ⟨m + j.1, by omega⟩) •
        ofHeisenberg (eCenter F m) := by
  rw [pMap_eq_ofHeisenberg_pMapCoeff, pMapCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ofHeisenberg_smul]

end RestrictedStructure

/-- Every restricted Lie algebra structure on `Heisenberg F m` agrees with
`RestrictedHeisenberg p F m lam` for a unique linear form `lam : Module.Dual F (Heisenberg F m)`
(for all `m : ℕ`). -/
theorem existsUnique_dual_of_restricted (p : ℕ) (F : Type*)
    [Fact p.Prime] [CommRing F] [CharP F p] (m : ℕ)
    (inst : LieAlgebra.Restricted p F (Heisenberg F m)) :
    ∃! lam : Module.Dual F (Heisenberg F m),
      ∀ x : Heisenberg F m,
        @LieAlgebra.pMap p F (Heisenberg F m) _ _ _ _ _ inst x =
          (LieAlgebra.pMap p F (ofHeisenberg (p := p) (lam := lam) x)).toHeisenberg := by
  let q : Heisenberg F m → Heisenberg F m :=
    @LieAlgebra.pMap p F (Heisenberg F m) _ _ _ _ _ inst
  let lam : Module.Dual F (Heisenberg F m) :=
    (eBasis F m).constr F fun i ↦ (q (eBasis F m i)).centerCoord
  have hmem : ∀ x : Heisenberg F m, q x ∈ LieAlgebra.center F (Heisenberg F m) := by
    intro x y
    rw [← lie_skew, neg_eq_zero]
    have had := @LieAlgebra.ad_pMap_apply p F (Heisenberg F m) _ _ _ _ _ inst x y
    rw [ad_pow_eq_zero_of_two_le lie_lie_eq_zero (Fact.out : p.Prime).two_le] at had
    simpa [q] using had
  have hlam_basis : ∀ i : Fin (2 * m + 1), q (eBasis F m i) = lam (eBasis F m i) • eCenter F m := by
    intro i
    have hc := (mem_center_iff (q (eBasis F m i))).mp (hmem (eBasis F m i))
    rw [show lam (eBasis F m i) = (q (eBasis F m i)).centerCoord from
      Module.Basis.constr_basis (eBasis F m) F _ i]
    exact hc
  refine ⟨lam, ?_, ?_⟩
  · let q' : Heisenberg F m → Heisenberg F m :=
      fun x ↦ (LieAlgebra.pMap p F (ofHeisenberg (p := p) (lam := lam) x)).toHeisenberg
    let δ : Heisenberg F m → Heisenberg F m := fun x ↦ q x - q' x
    have hδ_zero : δ 0 = 0 := by
      have hq0 : q 0 = 0 := @LieAlgebra.pMap_zero p F (Heisenberg F m) _ _ _ _ _ inst
      have hq'0 : q' 0 = 0 := by simp [q']
      simp [δ, hq0, hq'0]
    have hδ_add : ∀ x y : Heisenberg F m, δ (x + y) = δ x + δ y := by
      intro x y
      have hq := @LieAlgebra.pMap_add p F (Heisenberg F m) _ _ _ _ _ inst x y
      have hq' := congrArg RestrictedHeisenberg.toHeisenberg
        (LieAlgebra.pMap_add p F (ofHeisenberg (p := p) (lam := lam) x) (ofHeisenberg y))
      simp only [toHeisenberg_add, ← ofHeisenberg_add] at hq'
      have hjac :
          (∑ i ∈ Finset.Icc 1 (p - 1),
            LieAlgebra.jacobsonPoly p F (ofHeisenberg (p := p) (lam := lam) x)
              (ofHeisenberg y) i).toHeisenberg =
          ∑ i ∈ Finset.Icc 1 (p - 1), LieAlgebra.jacobsonPoly p F x y i := by
        rw [← toHeisenbergEquiv_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa using
          LieAlgebra.map_jacobsonPoly p F (toHeisenbergEquiv p F m lam).toLieHom
            (ofHeisenberg (p := p) (lam := lam) x) (ofHeisenberg y) i
      rw [hjac] at hq'
      change q (x + y) - q' (x + y) = (q x - q' x) + (q y - q' y)
      rw [show q (x + y) = q x + q y + ∑ i ∈ Finset.Icc 1 (p - 1),
            LieAlgebra.jacobsonPoly p F x y i from hq,
          show q' (x + y) = q' x + q' y + ∑ i ∈ Finset.Icc 1 (p - 1),
            LieAlgebra.jacobsonPoly p F x y i from hq']
      abel
    have hδ_smul : ∀ (c : F) (x : Heisenberg F m), δ (c • x) = c ^ p • δ x := by
      intro c x
      have hq := @LieAlgebra.pMap_smul p F (Heisenberg F m) _ _ _ _ _ inst c x
      have hq' := congrArg RestrictedHeisenberg.toHeisenberg
        (LieAlgebra.pMap_smul p F c (ofHeisenberg (p := p) (lam := lam) x))
      simp only [toHeisenberg_smul, ← ofHeisenberg_smul] at hq'
      change q (c • x) - q' (c • x) = c ^ p • (q x - q' x)
      rw [show q (c • x) = c ^ p • q x from hq, show q' (c • x) = c ^ p • q' x from hq', smul_sub]
    have hδ_basis : ∀ i : Fin (2 * m + 1), δ (eBasis F m i) = 0 := by
      intro i
      change q (eBasis F m i) - q' (eBasis F m i) = 0
      rw [hlam_basis i]
      simp [q', pMap_eBasis]
    have hδ_sum : ∀ (s : Finset (Fin (2 * m + 1))) (f : Fin (2 * m + 1) → Heisenberg F m),
        δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [hδ_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hδ_add, ih]
    intro x
    have hx : δ x = 0 := by
      rw [heisenberg_eq_sum_eBasis F m x, hδ_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hδ_smul, hδ_basis, smul_zero]
    exact sub_eq_zero.mp hx
  · intro lam' hlam'
    apply (eBasis F m).ext
    intro i
    have hi : q (eBasis F m i) =
        (LieAlgebra.pMap p F (ofHeisenberg (p := p) (lam := lam') (eBasis F m i))).toHeisenberg :=
      hlam' (eBasis F m i)
    rw [hlam_basis i, pMap_eBasis, toHeisenberg_smul, toHeisenberg_ofHeisenberg] at hi
    exact (smul_eCenter_inj.mp hi).symm

/-! ### Symplectic Matrix, Coordinate Splits and Restricted Isomorphism -/

section VectorSplits

variable {F : Type*} {m : ℕ}

/-- First half `(a_1, ..., a_m)` of a vector `a : Fin (2 * m) → F`. -/
def partI (a : Fin (2 * m) → F) : Fin m → F :=
  fun j ↦ a ⟨j.1, by omega⟩

/-- Definitional expansion of `partI`. -/
theorem partI_def (a : Fin (2 * m) → F) :
    partI a = fun j : Fin m ↦ a ⟨j.1, by omega⟩ := by rfl

@[simp]
theorem partI_apply (a : Fin (2 * m) → F) (j : Fin m) :
    partI a j = a ⟨j.1, by omega⟩ := by rfl

/-- Second half `(a_{m+1}, ..., a_{2m})` of a vector `a : Fin (2 * m) → F`. -/
def partII (a : Fin (2 * m) → F) : Fin m → F :=
  fun j ↦ a ⟨m + j.1, by omega⟩

/-- Definitional expansion of `partII`. -/
theorem partII_def (a : Fin (2 * m) → F) :
    partII a = fun j : Fin m ↦ a ⟨m + j.1, by omega⟩ := by rfl

@[simp]
theorem partII_apply (a : Fin (2 * m) → F) (j : Fin m) :
    partII a j = a ⟨m + j.1, by omega⟩ := by rfl

end VectorSplits

section SymplecticMatrix

open Matrix

/-- The standard `2m × 2m` symplectic block matrix `[[0, I_m], [-I_m, 0]]` on `Fin (2 * m)`. -/
def sympMat (F : Type*) [CommRing F] (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  -Matrix.reindex (blockIdxEquiv m) (blockIdxEquiv m) (Matrix.J (Fin m) F)

/-- Identification of `sympMat F m` with `-Matrix.J (Fin m) F` reindexed via `finSumFinEquiv`. -/
theorem sympMat_eq_neg_reindex_J (F : Type*) [CommRing F] (m : ℕ) :
    sympMat F m =
      -Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul m).symm))
        (finSumFinEquiv.trans (finCongr (two_mul m).symm)) (Matrix.J (Fin m) F) := by rfl

/-- Skew-symmetry of `sympMat F m`. -/
theorem sympMat_transpose (F : Type*) [CommRing F] (m : ℕ) :
    (sympMat F m)ᵀ = -sympMat F m := by
  rw [sympMat, Matrix.transpose_neg, Matrix.transpose_reindex, Matrix.J_transpose,
    Matrix.reindex_apply, Matrix.reindex_apply, neg_neg]
  ext i j
  simp

/-- `sympMat F m` squares to `-1`. -/
theorem sympMat_mul_sympMat (F : Type*) [CommRing F] (m : ℕ) :
    sympMat F m * sympMat F m = -1 := by
  rw [sympMat, neg_mul_neg, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ (blockIdxEquiv m).symm _, Matrix.J_squared]
  ext i j
  simp [Matrix.one_apply]

/-- The determinant of `sympMat F m` equals `(Matrix.J (Fin m) F).det`. -/
theorem sympMat_det_eq_det_J (F : Type*) [CommRing F] (m : ℕ) :
    (sympMat F m).det = (Matrix.J (Fin m) F).det := by
  rw [sympMat, Matrix.det_neg, Fintype.card_fin,
    Even.neg_one_pow (even_two_mul m), one_mul, Matrix.det_reindex_self]

/-- `(sympMat F m).det * (sympMat F m).det = 1`. -/
theorem sympMat_det_mul_sympMat_det (F : Type*) [CommRing F] (m : ℕ) :
    (sympMat F m).det * (sympMat F m).det = 1 := by
  rw [sympMat_det_eq_det_J]
  exact Matrix.J_det_mul_J_det (Fin m) F

/-- The determinant of `sympMat F m` is a unit in `F`. -/
theorem isUnit_det_sympMat (F : Type*) [CommRing F] (m : ℕ) :
    IsUnit (sympMat F m).det :=
  isUnit_iff_exists_inv.mpr ⟨(sympMat F m).det, sympMat_det_mul_sympMat_det F m⟩

variable {F : Type*} [CommRing F] {m : ℕ}

@[simp]
theorem sympMat_apply_left_left (i j : Fin m) :
    sympMat F m ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
  simp [sympMat, Matrix.J]

@[simp]
theorem sympMat_apply_left_right (i j : Fin m) :
    sympMat F m ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = if i = j then 1 else 0 := by
  simp [sympMat, Matrix.J, Matrix.one_apply]

@[simp]
theorem sympMat_apply_right_left (i j : Fin m) :
    sympMat F m ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ = if i = j then -1 else 0 := by
  simp only [sympMat, Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockIdxEquiv_symm_right, blockIdxEquiv_symm_left, Matrix.J, Matrix.fromBlocks_apply₂₁,
    Matrix.one_apply]
  split_ifs <;> simp

@[simp]
theorem sympMat_apply_right_right (i j : Fin m) :
    sympMat F m ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ = 0 := by
  simp [sympMat, Matrix.J]

/-- Any symplectic similitude `A * sympMat F m * Aᵀ = μ • sympMat F m` satisfies
`A.det ^ 2 = μ ^ (2 * m)`. -/
theorem det_sq_eq_pow_of_mul_sympMat_mul_transpose
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) F} {μ : F}
    (h : A * sympMat F m * Aᵀ = μ • sympMat F m) :
    A.det ^ 2 = μ ^ (2 * m) := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Fintype.card_fin] at hdet
  have hmul := congrArg (· * (sympMat F m).det) hdet
  have hsq : A.det * (sympMat F m).det * A.det * (sympMat F m).det =
      A.det ^ 2 * ((sympMat F m).det * (sympMat F m).det) := by ring
  have hrhs : μ ^ (2 * m) * (sympMat F m).det * (sympMat F m).det =
      μ ^ (2 * m) * ((sympMat F m).det * (sympMat F m).det) := by ring
  rw [hsq, hrhs, sympMat_det_mul_sympMat_det, mul_one, mul_one] at hmul
  exact hmul

/-- Entrywise `p`-th power matrix `A^{[p]} = (a_{ij}^p)`. -/
def frobeniusMat (p : ℕ)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  A.map (· ^ p)

/-- Definitional expansion of `frobeniusMat`. -/
theorem frobeniusMat_def (p : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) :
    frobeniusMat p A = A.map (· ^ p) := by rfl

@[simp]
theorem frobeniusMat_apply (p : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F)
    (i j : Fin (2 * m)) : frobeniusMat p A i j = A i j ^ p := by rfl

/-- The first `2m` basis coordinates of an element `x : Heisenberg F m`. -/
def vecPart (x : Heisenberg F m) : Fin (2 * m) → F :=
  fun i ↦ coordEquiv F m x ⟨i.1, by omega⟩

/-- Definitional expansion of `vecPart`. -/
theorem vecPart_def (x : Heisenberg F m) :
    vecPart x = fun i : Fin (2 * m) ↦ coordEquiv F m x ⟨i.1, by omega⟩ := by rfl

@[simp]
theorem vecPart_apply (x : Heisenberg F m) (i : Fin (2 * m)) :
    vecPart x i = coordEquiv F m x ⟨i.1, by omega⟩ := by rfl

/-- Matrix-vector form of the Lie bracket on `Heisenberg F m` via `sympMat F m`. -/
theorem bracket_eq_dotProduct_sympMat (g h : Heisenberg F m) :
    ⁅g, h⁆ = dotProduct (vecPart g) ((sympMat F m).mulVec (vecPart h)) • eCenter F m := by
  rw [bracket_eq_sum_eCenter]
  congr 1
  rw [dotProduct, ← (blockIdxEquiv m).sum_comp, Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin m,
        vecPart g (blockIdxEquiv m (Sum.inl i)) *
          (sympMat F m).mulVec (vecPart h) (blockIdxEquiv m (Sum.inl i))) =
      ∑ i : Fin m,
        coordEquiv F m g ⟨i.1, by omega⟩ * coordEquiv F m h ⟨m + i.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [blockIdxEquiv_inl, vecPart_apply, Matrix.mulVec, dotProduct]
    congr 1
    rw [← (blockIdxEquiv m).sum_comp, Fintype.sum_sum_type]
    simp
  have hright :
      (∑ i : Fin m,
        vecPart g (blockIdxEquiv m (Sum.inr i)) *
          (sympMat F m).mulVec (vecPart h) (blockIdxEquiv m (Sum.inr i))) =
      ∑ i : Fin m,
        -(coordEquiv F m g ⟨m + i.1, by omega⟩ * coordEquiv F m h ⟨i.1, by omega⟩) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [blockIdxEquiv_inr, vecPart_apply, Matrix.mulVec, dotProduct]
    rw [← (blockIdxEquiv m).sum_comp, Fintype.sum_sum_type]
    simp only [blockIdxEquiv_inl, blockIdxEquiv_inr, sympMat_apply_right_left,
      sympMat_apply_right_right, zero_mul, Finset.sum_const_zero, add_zero]
    have hsum :
        (∑ j : Fin m, (if i = j then (-1 : F) else 0) * coordEquiv F m h ⟨j.1, by omega⟩) =
          -coordEquiv F m h ⟨i.1, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, mul_neg]
  rw [hleft, hright, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The non-central vector `(λ(e_1), ..., λ(e_{2m}))` of a dual linear form `lam`. -/
noncomputable def lamVec (lam : Module.Dual F (Heisenberg F m)) : Fin (2 * m) → F :=
  fun i ↦ lam (eBasis F m ⟨i.1, by omega⟩)

/-- Definitional expansion of `lamVec`. -/
theorem lamVec_def (lam : Module.Dual F (Heisenberg F m)) :
    lamVec lam = fun i : Fin (2 * m) ↦ lam (eBasis F m ⟨i.1, by omega⟩) := by rfl

@[simp]
theorem lamVec_apply (lam : Module.Dual F (Heisenberg F m)) (i : Fin (2 * m)) :
    lamVec lam i = lam (eBasis F m ⟨i.1, by omega⟩) := by rfl

/-- The central value `λ(e_{2m+1})` of a dual linear form `lam`. -/
noncomputable def lamCenter (lam : Module.Dual F (Heisenberg F m)) : F :=
  lam (eCenter F m)

/-- Definitional expansion of `lamCenter`. -/
theorem lamCenter_def (lam : Module.Dual F (Heisenberg F m)) :
    lamCenter lam = lam (eCenter F m) := by rfl

end SymplecticMatrix

section RestrictedIso

/-- Existence of a restricted Lie algebra isomorphism between `RestrictedHeisenberg p F m lam` and
`RestrictedHeisenberg p F m lam'`. -/
def RestrictedIso (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p] (m : ℕ)
    (lam lam' : Module.Dual F (Heisenberg F m)) : Prop :=
  Nonempty { Ψ : RestrictedHeisenberg p F m lam ≃ₗ⁅F⁆ RestrictedHeisenberg p F m lam' //
    Ψ.toLieHom.IsRestricted p }

/-- Definitional expansion of `RestrictedIso`. -/
theorem restrictedIso_def (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p] (m : ℕ)
    (lam lam' : Module.Dual F (Heisenberg F m)) :
    RestrictedIso p F m lam lam' =
      Nonempty { Ψ : RestrictedHeisenberg p F m lam ≃ₗ⁅F⁆ RestrictedHeisenberg p F m lam' //
        Ψ.toLieHom.IsRestricted p } := by rfl

@[simp]
theorem restrictedIso_iff {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p] {m : ℕ}
    {lam lam' : Module.Dual F (Heisenberg F m)} :
    RestrictedIso p F m lam lam' ↔
      ∃ Ψ : RestrictedHeisenberg p F m lam ≃ₗ⁅F⁆ RestrictedHeisenberg p F m lam',
        Ψ.toLieHom.IsRestricted p := by
  simp [restrictedIso_def]

/-- Reflexivity of `RestrictedIso`. -/
theorem RestrictedIso.refl {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) :
    RestrictedIso p F m lam lam :=
  ⟨⟨LieEquiv.refl, LieHom.isRestricted_id p⟩⟩

/-- Symmetry of `RestrictedIso`. -/
theorem RestrictedIso.symm {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p] {m : ℕ}
    {lam lam' : Module.Dual F (Heisenberg F m)} (h : RestrictedIso p F m lam lam') :
    RestrictedIso p F m lam' lam := by
  obtain ⟨⟨Ψ, hΨ⟩⟩ := h
  refine ⟨⟨Ψ.symm, (LieHom.isRestricted_iff p).mpr fun y ↦ Ψ.injective ?_⟩⟩
  have h1 : Ψ (Ψ.symm (LieAlgebra.pMap p F y)) = LieAlgebra.pMap p F y := Ψ.apply_symm_apply _
  have h2 : Ψ (LieAlgebra.pMap p F (Ψ.symm y)) = LieAlgebra.pMap p F y := by
    calc
      Ψ (LieAlgebra.pMap p F (Ψ.symm y))
          = LieAlgebra.pMap p F (Ψ (Ψ.symm y)) := hΨ.map_pMap p (Ψ.symm y)
      _ = LieAlgebra.pMap p F y := by rw [Ψ.apply_symm_apply]
  exact h1.trans h2.symm

/-- Transitivity of `RestrictedIso`. -/
theorem RestrictedIso.trans {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p] {m : ℕ}
    {lam₁ lam₂ lam₃ : Module.Dual F (Heisenberg F m)}
    (h₁ : RestrictedIso p F m lam₁ lam₂) (h₂ : RestrictedIso p F m lam₂ lam₃) :
    RestrictedIso p F m lam₁ lam₃ := by
  obtain ⟨⟨Ψ₁, hΨ₁⟩⟩ := h₁
  obtain ⟨⟨Ψ₂, hΨ₂⟩⟩ := h₂
  exact ⟨⟨Ψ₁.trans Ψ₂, LieHom.IsRestricted.comp p hΨ₂ hΨ₁⟩⟩

end RestrictedIso

end Papers.arxiv_2402_14249
