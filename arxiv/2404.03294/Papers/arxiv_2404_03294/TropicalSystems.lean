module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Otero Sánchez, Daniel Camazón, Juan
   Antonio López Ramos, "On the solutions of linear systems over additively idempotent
   semirings", arXiv:2404.03294 (v1), https://arxiv.org/abs/2404.03294. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03294.Tropical

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Complete Solution Characterization and `O(nm)` Algorithm over Generalized Tropical Semirings

This module formalizes the second half of Section 3 of *On the solutions of linear systems over
additively idempotent semirings* (`arXiv:2404.03294v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

It develops:
- `Theorem \ref{ThmChar}` (`thm_char`, `unital_thm_char`): necessary and sufficient conditions for
  `X A = Y` over any generalized tropical semiring (coordinatewise upper bounds `x_i a_{i,j} ≤ y_j`
  and per-column attainment `∃ h, x_h a_{h,j} = y_j`).
- `Corollary \ref{CorCharSol}` (`cor_char_sol`, `cor_char_sol_of_embedding`): characterization over
  generalized tropical semirings whose multiplicative part is a group (or embeds into one) via
  `x_i ∈ W_i` and `x_h = C_h = y_j a_{h,j}⁻¹`.
- `Remark \ref{RCaracterizacion}` (`aiMulVec`, `r_caracterizacion`, `tropMaxColVec`,
  `cor_char_sol_mulVec`): dual characterization for right-hand systems `A X = Y`.
- The `O(nm)` algorithm via `M_i = (y_j a_{i,j}⁻¹)_j`, `Row(i)`, and `Index(j)` (`tropQuotMatrix`,
  `rowMinSet`, `colIndexSet`, `buildColIndexSet_eq_colIndexSet`,
  `solution_iff_le_and_exists_mem_colIndexSet`, `exists_sol_iff_forall_colIndexSet_nonempty`,
  `solveAlgorithmCost_le`), as well as compatibility transfer along `tropicalCompletionMap`
  (`cancellative_system_sol_iff_embedding_sol`).

## Main declarations

- `thm_char`, `unital_thm_char`.
- `cor_char_sol`, `cor_char_sol_of_embedding`.
- `aiMulVec`, `r_caracterizacion`, `tropMaxColVec`, `cor_char_sol_mulVec`.
- `tropQuotMatrix`, `rowMinSet`, `colIndexSet`, `buildColIndexSet`,
  `buildColIndexSet_eq_colIndexSet`, `solution_iff_le_and_exists_mem_colIndexSet`,
  `exists_sol_iff_forall_colIndexSet_nonempty`, `solveAlgorithmCost`, `solveAlgorithmCost_le`,
  `cancellative_system_sol_iff_embedding_sol`.

## Source correspondence

- Source file: `Fuzzy.tex` (Section 3, lines 344–477).
- Theorem `\ref{ThmChar}` (`Fuzzy.tex:344–389`): `thm_char`, `unital_thm_char`.
- Corollary `\ref{CorCharSol}` (`Fuzzy.tex:391–418`): `cor_char_sol`, `cor_char_sol_of_embedding`.
- Remark `\ref{RCaracterizacion}` (`Fuzzy.tex:420–427`): `aiMulVec`, `r_caracterizacion`,
  `tropMaxColVec`, `cor_char_sol_mulVec`.
- `O(nm)` algorithm and `Row(i)` / `Index(j)` sets (`Fuzzy.tex:429–473`): `tropQuotMatrix`,
  `rowMinSet`, `colIndexSet`, `buildColIndexSet_eq_colIndexSet`,
  `solution_iff_le_and_exists_mem_colIndexSet`, `exists_sol_iff_forall_colIndexSet_nonempty`,
  `solveAlgorithmCost_le`.
- Cancellative embedding remark (`Fuzzy.tex:475–477`): `cancellative_system_sol_iff_embedding_sol`.
-/

public section

namespace Papers.arxiv_2404_03294

open scoped Matrix

/-! ### Complete Solution Characterization (`Theorem \ref{ThmChar}`) -/

section TheoremChar

private lemma finsetSum_eq_iff_le_and_exists_eq {ι R : Type*} [AddIdempSemiring R]
    [IsGeneralizedTropical R] {s : Finset ι} (hs : s.Nonempty) (f : ι → R) (y : R) :
    AddIdempSemiring.finsetSum s hs f = y ↔
      (∀ i ∈ s, addLE (f i) y) ∧ ∃ h ∈ s, f h = y := by
  classical
  constructor
  · intro hsum
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [← hsum]
      exact AddIdempSemiring.natLE_finsetSum hs f hi
    · induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        rw [AddIdempSemiring.finsetSum_singleton] at hsum
        exact ⟨a, Finset.mem_singleton_self a, hsum⟩
      | @cons a t ha ht ih =>
        have hcons :
            AddIdempSemiring.finsetSum (Finset.cons a t ha) (Finset.cons_nonempty ha) f =
              f a + AddIdempSemiring.finsetSum t ht f :=
          (AddIdempSemiring.finsetSum_congr (Finset.cons_nonempty ha) (Finset.insert_nonempty a t)
            (Finset.cons_eq_insert a t ha) (fun _ _ ↦ rfl)).trans
            (AddIdempSemiring.finsetSum_insert ht a f)
        rw [hcons] at hsum
        rcases IsGeneralizedTropical.add_eq_left_or_right (f a)
            (AddIdempSemiring.finsetSum t ht f) with h | h
        · exact ⟨a, Finset.mem_cons_self a t, h.symm.trans hsum⟩
        · obtain ⟨k, hk, hfk⟩ := ih (h.symm.trans hsum)
          exact ⟨k, Finset.mem_cons_of_mem hk, hfk⟩
  · rintro ⟨hle, h, hh, hfh⟩
    have hupper : addLE (AddIdempSemiring.finsetSum s hs f) y :=
      (AddIdempSemiring.finsetSum_natLE_iff hs f).mpr hle
    have hlower : addLE y (AddIdempSemiring.finsetSum s hs f) := by
      rw [← hfh]
      exact AddIdempSemiring.natLE_finsetSum hs f hh
    exact addLE_antisymm hupper hlower

/-- **Theorem `\ref{ThmChar}` (constant-free)**: over a generalized tropical semiring `R`,
`X` solves `aiVecMul X A = Y` if and only if:
1. `X i * A i j + Y j = Y j` for all `i, j`, and
2. for every column `j`, there exists `h` such that `X h * A h j = Y j`. -/
theorem thm_char {ι κ R : Type*} [AddIdempSemiring R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] (A : Matrix ι κ R) (Y : κ → R) (X : ι → R) :
    aiVecMul X A = Y ↔
      (∀ i j, X i * A i j + Y j = Y j) ∧ (∀ j, ∃ h : ι, X h * A h j = Y j) := by
  rw [funext_iff]
  simp only [aiVecMul_apply, finsetSum_eq_iff_le_and_exists_eq Finset.univ_nonempty,
    Finset.mem_univ, true_implies, true_and, addLE_iff, forall_and]
  exact and_congr ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩ Iff.rfl

/-- **Theorem `\ref{ThmChar}` (unital)**: over a unital generalized tropical semiring `R`,
`X ᵥ* A = Y` if and only if `X i * A i j + Y j = Y j` for all `i, j` and for every `j` there
exists `h` with `X h * A h j = Y j` (when `ι` is nonempty). -/
theorem unital_thm_char {ι κ R : Type*} [Semiring R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] (A : Matrix ι κ R) (Y : κ → R) (X : ι → R) :
    X ᵥ* A = Y ↔
      (∀ i j, X i * A i j + Y j = Y j) ∧ (∀ j, ∃ h : ι, X h * A h j = Y j) := by
  let _ := toAddIdempSemiring R
  rw [← aiVecMul_toAddIdempSemiring_eq_vecMul]
  exact thm_char A Y X

end TheoremChar

/-! ### Group-Case Solution Characterization (`Corollary \ref{CorCharSol}`) -/

section CorollaryCharSol

/-- **Corollary `\ref{CorCharSol}`**: over a generalized tropical semiring `R` whose
multiplicative part is a group, `X` solves `aiVecMul X A = Y` if and only if:
1. `X i ∈ wSet A Y i` for all `i`, and
2. for every `j`, there exists `h` such that `X h = tropMaxVec A Y h` and
   `tropMaxVec A Y h = Y j * (A h j)⁻¹`. -/
theorem cor_char_sol {ι κ R : Type*} [AddCommSemigroup R] [Group R] [LeftDistribClass R]
    [RightDistribClass R] [IsGeneralizedTropical R] [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R) (X : ι → R) :
    @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ X A = Y ↔
      (∀ i, X i ∈ wSet A Y i) ∧
        (∀ j, ∃ h : ι, X h = tropMaxVec A Y h ∧ tropMaxVec A Y h = Y j * (A h j)⁻¹) := by
  let _ := groupAddIdempSemiring R
  rw [thm_char]
  have h1 : (∀ i j, X i * A i j + Y j = Y j) ↔ ∀ i, X i ∈ wSet A Y i := by
    simp only [mem_wSet_iff_forall, addLE_iff]
  refine (and_congr h1 Iff.rfl).trans (and_congr_right fun hw ↦ ?_)
  constructor
  · intro hcol j
    obtain ⟨h, hEq⟩ := hcol j
    have hle : addLE (X h) (tropMaxVec A Y h) :=
      (tropMaxVec_isMax_wSet A Y h).2 (X h) (hw h)
    have hge : addLE (tropMaxVec A Y h) (Y j * (A h j)⁻¹) :=
      tropMaxVec_le A Y h j
    have hX_eq : X h = Y j * (A h j)⁻¹ := by
      rw [← hEq, mul_inv_cancel_right]
    have hC_eq : tropMaxVec A Y h = X h :=
      addLE_antisymm (hX_eq ▸ hge) hle
    exact ⟨h, hC_eq.symm, hC_eq.trans hX_eq⟩
  · intro hex j
    obtain ⟨h, hXC, hCY⟩ := hex j
    refine ⟨h, ?_⟩
    rw [hXC, hCY, inv_mul_cancel_right]

/-- **Corollary `\ref{CorCharSol}` via embedding**: when a generalized tropical semiring `R`
embeds via an injective `(+, ·)`-homomorphism `f : R → S` into a generalized tropical semiring `S`
whose multiplicative part is a group, `X` solves `aiVecMul X A = Y` in `R` iff `f ∘ X` satisfies
the group-case characterization in `S`. -/
theorem cor_char_sol_of_embedding {ι κ R S : Type*} [AddIdempSemiring R]
    [AddCommSemigroup S] [Group S] [LeftDistribClass S] [RightDistribClass S]
    [IsGeneralizedTropical S] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (f : R → S) (hf_inj : Function.Injective f) (hf_add : ∀ a b, f (a + b) = f a + f b)
    (hf_mul : ∀ a b, f (a * b) = f a * f b) (A : Matrix ι κ R) (Y : κ → R) (X : ι → R) :
    aiVecMul X A = Y ↔
      (∀ i, f (X i) ∈ wSet (A.map f) (f ∘ Y) i) ∧
        (∀ j, ∃ h : ι, f (X h) = tropMaxVec (A.map f) (f ∘ Y) h ∧
          tropMaxVec (A.map f) (f ∘ Y) h = f (Y j) * (f (A h j))⁻¹) := by
  let _ := groupAddIdempSemiring S
  have hsys : aiVecMul X A = Y ↔
      @aiVecMul ι κ S (groupAddIdempSemiring S) _ _ (f ∘ X) (A.map f) = f ∘ Y := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    simp only [aiVecMul_apply, Function.comp_apply, Matrix.map_apply]
    have hmap : f (AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
          (fun i ↦ X i * A i j)) =
        @AddIdempSemiring.finsetSum S (groupAddIdempSemiring S) ι Finset.univ Finset.univ_nonempty
          (fun i ↦ f (X i) * f (A i j)) := by
      have h1 := AddIdempSemiring.map_finsetSum f hf_add
        Finset.univ_nonempty (fun i ↦ X i * A i j)
      simpa only [hf_mul] using h1
    rw [← hmap]
    exact hf_inj.eq_iff.symm
  rw [hsys, cor_char_sol]
  rfl

end CorollaryCharSol

/-! ### Dual System `A X = Y` (`Remark \ref{RCaracterizacion}`) -/

section DualRightSystem

/-- Matrix-vector product `A X` over a constant-free `AddIdempSemiring`, whose `j`-th entry is
`finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ A j i * X i)`. -/
@[expose] def aiMulVec {κ ι R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (A : Matrix κ ι R) (X : ι → R) : κ → R :=
  fun j ↦ AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ A j i * X i)

/-- Definitional unfolding of `aiMulVec`. -/
theorem aiMulVec_def {κ ι R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (A : Matrix κ ι R) (X : ι → R) :
    aiMulVec A X =
      fun j ↦ AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ A j i * X i) :=
  rfl

/-- Coordinate characterization of `aiMulVec`. -/
@[simp, grind =]
theorem aiMulVec_apply {κ ι R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (A : Matrix κ ι R) (X : ι → R) (j : κ) :
    aiMulVec A X j =
      AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ A j i * X i) :=
  rfl

/-- Under `toAddIdempSemiring R`, `aiMulVec A X` coincides with Mathlib's `A *ᵥ X`. -/
@[simp]
theorem aiMulVec_toAddIdempSemiring_eq_mulVec {κ ι R : Type*} [NonUnitalSemiring R]
    [IsAddIdempotent R] [Fintype ι] [Nonempty ι] (A : Matrix κ ι R) (X : ι → R) :
    @aiMulVec κ ι R (toAddIdempSemiring R) _ _ A X = A *ᵥ X := by
  ext j
  simp only [aiMulVec_apply, Matrix.mulVec, dotProduct]
  exact finsetSum_toAddIdempSemiring_eq_sum Finset.univ_nonempty (fun i ↦ A j i * X i)

/-- **Remark `\ref{RCaracterizacion}`**: over a generalized tropical semiring `R`, `X` solves
the dual system `aiMulVec A X = Y` if and only if for every equation `j`:
1. `A j i * X i + Y j = Y j` for all `i`, and
2. `∃ h, A j h * X h = Y j`. -/
theorem r_caracterizacion {κ ι R : Type*} [AddIdempSemiring R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] (A : Matrix κ ι R) (Y : κ → R) (X : ι → R) :
    aiMulVec A X = Y ↔
      ∀ j : κ, (∀ i : ι, A j i * X i + Y j = Y j) ∧ (∃ h : ι, A j h * X h = Y j) := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [aiMulVec_apply, finsetSum_eq_iff_le_and_exists_eq Finset.univ_nonempty]
  simp only [Finset.mem_univ, true_implies, true_and, addLE_iff]

/-- Candidate maximal column-variable vector `C'_i = min_j ((A j i)⁻¹ * Y j)` for the dual
right-hand system `A X = Y` over a generalized tropical group semiring. -/
@[expose] noncomputable def tropMaxColVec {κ ι R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix κ ι R) (Y : κ → R)
    (i : ι) : R :=
  @Finset.inf' R κ (@LinearOrder.toLattice R (addLinearOrder R)).toSemilatticeInf Finset.univ
    Finset.univ_nonempty (fun j ↦ (A j i)⁻¹ * Y j)

/-- Definitional unfolding of `tropMaxColVec`. -/
theorem tropMaxColVec_def {κ ι R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix κ ι R) (Y : κ → R)
    (i : ι) :
    tropMaxColVec A Y i =
      @Finset.inf' R κ (@LinearOrder.toLattice R (addLinearOrder R)).toSemilatticeInf Finset.univ
        Finset.univ_nonempty (fun j ↦ (A j i)⁻¹ * Y j) :=
  rfl

/-- Coordinate characterization of `tropMaxColVec`. -/
@[simp, grind =]
theorem tropMaxColVec_apply {κ ι R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix κ ι R) (Y : κ → R)
    (i : ι) :
    tropMaxColVec A Y i =
      @Finset.inf' R κ (@LinearOrder.toLattice R (addLinearOrder R)).toSemilatticeInf Finset.univ
        Finset.univ_nonempty (fun j ↦ (A j i)⁻¹ * Y j) :=
  rfl

/-- `x ≤ tropMaxColVec A Y i` in `addLE` iff `x ≤ (A j i)⁻¹ * Y j` for every `j`. -/
theorem addLE_tropMaxColVec_iff {κ ι R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] {A : Matrix κ ι R} {Y : κ → R}
    {i : ι} {x : R} :
    addLE x (tropMaxColVec A Y i) ↔ ∀ j, addLE x ((A j i)⁻¹ * Y j) := by
  let _ := addLinearOrder R
  rw [tropMaxColVec_apply, ← addLinearOrder_le, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies, addLinearOrder_le]

/-- `tropMaxColVec A Y i` lies below `(A j i)⁻¹ * Y j` for every `j`. -/
theorem tropMaxColVec_le {κ ι R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix κ ι R) (Y : κ → R)
    (i : ι) (j : κ) :
    addLE (tropMaxColVec A Y i) ((A j i)⁻¹ * Y j) :=
  addLE_tropMaxColVec_iff.mp (addLE_refl _) j

/-- Dual group-case characterization for `A X = Y`: `X` solves `aiMulVec A X = Y` iff
`addLE (X i) (tropMaxColVec A Y i)` for all `i`, and for every `j` there exists `h` with
`X h = tropMaxColVec A Y h` and `tropMaxColVec A Y h = (A j h)⁻¹ * Y j`. -/
theorem cor_char_sol_mulVec {κ ι R : Type*} [AddCommSemigroup R] [Group R] [LeftDistribClass R]
    [RightDistribClass R] [IsGeneralizedTropical R] [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (A : Matrix κ ι R) (Y : κ → R) (X : ι → R) :
    @aiMulVec κ ι R (groupAddIdempSemiring R) _ _ A X = Y ↔
      (∀ i, addLE (X i) (tropMaxColVec A Y i)) ∧
        (∀ j, ∃ h : ι, X h = tropMaxColVec A Y h ∧ tropMaxColVec A Y h = (A j h)⁻¹ * Y j) := by
  let _ := groupAddIdempSemiring R
  rw [r_caracterizacion]
  have h1 : (∀ j i, addLE (A j i * X i) (Y j)) ↔ ∀ i, addLE (X i) (tropMaxColVec A Y i) := by
    simp only [addLE_tropMaxColVec_iff, mul_addLE_iff_addLE_inv_mul]
    exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩
  constructor
  · intro hall
    have hle : ∀ i, addLE (X i) (tropMaxColVec A Y i) :=
      h1.mp fun j i ↦ addLE_iff.mpr ((hall j).1 i)
    refine ⟨hle, fun j ↦ ?_⟩
    obtain ⟨h, hh⟩ := (hall j).2
    have hX_eq : X h = (A j h)⁻¹ * Y j := by
      rw [← hh, inv_mul_cancel_left]
    have hC_eq : tropMaxColVec A Y h = X h :=
      addLE_antisymm (hX_eq ▸ tropMaxColVec_le A Y h j) (hle h)
    exact ⟨h, hC_eq.symm, hC_eq.trans hX_eq⟩
  · rintro ⟨hle, hex⟩ j
    refine ⟨fun i ↦ addLE_iff.mp (h1.mpr hle j i), ?_⟩
    obtain ⟨h, hXC, hCY⟩ := hex j
    refine ⟨h, ?_⟩
    rw [hXC, hCY, mul_inv_cancel_left]

end DualRightSystem

/-! ### `O(nm)` Algorithm (`Row(i)`, `Index(j)`, and Cost Bound) -/

section AlgorithmAndComplexity

/-- Quotient matrix `M` with entry `M i j = Y j * (A i j)⁻¹` (`Fuzzy.tex:448–458`). -/
@[expose] def tropQuotMatrix {ι κ R : Type*} [Mul R] [Inv R] (A : Matrix ι κ R) (Y : κ → R) :
    Matrix ι κ R :=
  Matrix.of fun i j ↦ Y j * (A i j)⁻¹

/-- Definitional unfolding of `tropQuotMatrix`. -/
theorem tropQuotMatrix_def {ι κ R : Type*} [Mul R] [Inv R] (A : Matrix ι κ R) (Y : κ → R) :
    tropQuotMatrix A Y = Matrix.of fun i j ↦ Y j * (A i j)⁻¹ :=
  rfl

/-- Entry formula for `tropQuotMatrix`. -/
@[simp, grind =]
theorem tropQuotMatrix_apply {ι κ R : Type*} [Mul R] [Inv R] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) (j : κ) :
    tropQuotMatrix A Y i j = Y j * (A i j)⁻¹ :=
  rfl

/-- Row attainment set `Row(i) = { j | C_i = Y j * (A i j)⁻¹ }` (`Fuzzy.tex:462`). -/
@[expose] noncomputable def rowMinSet {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) : Finset κ :=
  @Finset.filter κ (fun j ↦ tropMaxVec A Y i = Y j * (A i j)⁻¹) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `rowMinSet`. -/
theorem rowMinSet_def {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) :
    rowMinSet A Y i =
      @Finset.filter κ (fun j ↦ tropMaxVec A Y i = Y j * (A i j)⁻¹) (Classical.decPred _)
        Finset.univ :=
  rfl

/-- Membership characterization for `rowMinSet A Y i`. -/
@[simp, grind =]
theorem mem_rowMinSet_iff {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] {A : Matrix ι κ R} {Y : κ → R}
    {i : ι} {j : κ} :
    j ∈ rowMinSet A Y i ↔ tropMaxVec A Y i = Y j * (A i j)⁻¹ := by
  rw [rowMinSet_def, @Finset.mem_filter κ _ (Classical.decPred _) Finset.univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ j, h⟩⟩

/-- Column attainment set `Index(j) = { i | C_i = Y j * (A i j)⁻¹ }`
(`Fuzzy.tex:429, 444, 464`). -/
@[expose] noncomputable def colIndexSet {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) (j : κ) : Finset ι :=
  @Finset.filter ι (fun i ↦ tropMaxVec A Y i = Y j * (A i j)⁻¹) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `colIndexSet`. -/
theorem colIndexSet_def {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) (j : κ) :
    colIndexSet A Y j =
      @Finset.filter ι (fun i ↦ tropMaxVec A Y i = Y j * (A i j)⁻¹) (Classical.decPred _)
        Finset.univ :=
  rfl

/-- Membership characterization for `colIndexSet A Y j`. -/
@[simp, grind =]
theorem mem_colIndexSet_iff {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    {A : Matrix ι κ R} {Y : κ → R} {i : ι} {j : κ} :
    i ∈ colIndexSet A Y j ↔ tropMaxVec A Y i = Y j * (A i j)⁻¹ := by
  rw [colIndexSet_def, @Finset.mem_filter ι _ (Classical.decPred _) Finset.univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

/-- Procedural construction of `Index(j)` by scanning `Row(i)` across `i : ι`
(`Fuzzy.tex:465–468`). -/
@[expose] noncomputable def buildColIndexSet {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) (j : κ) : Finset ι :=
  @Finset.filter ι (fun i ↦ j ∈ rowMinSet A Y i) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `buildColIndexSet`. -/
theorem buildColIndexSet_def {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) (j : κ) :
    buildColIndexSet A Y j =
      @Finset.filter ι (fun i ↦ j ∈ rowMinSet A Y i) (Classical.decPred _) Finset.univ :=
  rfl

/-- `buildColIndexSet A Y j` agrees with `colIndexSet A Y j` (`Fuzzy.tex:465–468`). -/
theorem buildColIndexSet_eq_colIndexSet {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) (j : κ) :
    buildColIndexSet A Y j = colIndexSet A Y j := by
  ext i
  rw [buildColIndexSet_def, @Finset.mem_filter ι _ (Classical.decPred _) Finset.univ,
    mem_rowMinSet_iff, mem_colIndexSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

/-- **Complete explicit solution parameterization (`Fuzzy.tex:436–445`)**:
over a generalized tropical semiring whose multiplicative part is a group, `X` solves
`aiVecMul X A = Y` if and only if `addLE (X i) (tropMaxVec A Y i)` for every `i`, and for
every `j` there exists `h ∈ colIndexSet A Y j` with `X h = tropMaxVec A Y h`. -/
theorem solution_iff_le_and_exists_mem_colIndexSet {ι κ R : Type*} [AddCommSemigroup R]
    [Group R] [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (X : ι → R) :
    @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ X A = Y ↔
      (∀ i, addLE (X i) (tropMaxVec A Y i)) ∧
        (∀ j, ∃ h ∈ colIndexSet A Y j, X h = tropMaxVec A Y h) := by
  rw [cor_char_sol]
  simp only [mem_wSet_iff_addLE_tropMaxVec, mem_colIndexSet_iff]
  refine and_congr Iff.rfl (forall_congr' fun j ↦ exists_congr fun h ↦ ?_)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- **Compatibility via `colIndexSet` (`Fuzzy.tex:429, 444`)**:
`aiVecMul X A = Y` admits a solution if and only if every `colIndexSet A Y j` is nonempty. -/
theorem exists_sol_iff_forall_colIndexSet_nonempty {ι κ R : Type*} [AddCommSemigroup R]
    [Group R] [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R) :
    (∃ X : ι → R, @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ X A = Y) ↔
      ∀ j, (colIndexSet A Y j).Nonempty := by
  constructor
  · rintro ⟨X, hX⟩ j
    obtain ⟨h, hh, _⟩ := ((solution_iff_le_and_exists_mem_colIndexSet A Y X).mp hX).2 j
    exact ⟨h, hh⟩
  · intro hne
    refine ⟨tropMaxVec A Y, (solution_iff_le_and_exists_mem_colIndexSet A Y _).mpr ?_⟩
    refine ⟨fun i ↦ addLE_refl _, fun j ↦ ?_⟩
    obtain ⟨h, hh⟩ := hne j
    exact ⟨h, hh, rfl⟩

/-- Exact operation count of the four stages of the `O(nm)` algorithm (`Fuzzy.tex:460–472`):
`n * m` inversions, `n * m` multiplications, `n * m` column-minimum comparisons, and
`∑ i, (rowMinSet A Y i).card` index insertions. -/
@[expose] noncomputable def solveAlgorithmCost {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) : ℕ :=
  Fintype.card ι * Fintype.card κ +
    Fintype.card ι * Fintype.card κ +
    Fintype.card ι * Fintype.card κ +
    ∑ i : ι, (rowMinSet A Y i).card

/-- Definitional unfolding of `solveAlgorithmCost`. -/
theorem solveAlgorithmCost_def {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) :
    solveAlgorithmCost A Y =
      Fintype.card ι * Fintype.card κ +
        Fintype.card ι * Fintype.card κ +
        Fintype.card ι * Fintype.card κ +
        ∑ i : ι, (rowMinSet A Y i).card :=
  rfl

/-- **`O(nm)` computational cost bound (`Fuzzy.tex:431–433, 460–472`)**:
the total number of basic semiring and group operations performed to compute `C_i` and
`Index(j)` is at most `4 * n * m`. -/
theorem solveAlgorithmCost_le {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) :
    solveAlgorithmCost A Y ≤ 4 * (Fintype.card ι * Fintype.card κ) := by
  rw [solveAlgorithmCost_def]
  have hsum : ∑ i : ι, (rowMinSet A Y i).card ≤ Fintype.card ι * Fintype.card κ := by
    calc
      ∑ i : ι, (rowMinSet A Y i).card ≤ ∑ _ : ι, Fintype.card κ :=
        Finset.sum_le_sum fun i _ ↦ (rowMinSet A Y i).card_le_univ
      _ = Fintype.card ι * Fintype.card κ := by simp
  omega

/-- **Cancellative embedding remark (`Fuzzy.tex:475–477`)**:
over a cancellative generalized tropical semiring `R` with commutative multiplication, `X` solves
`aiVecMul X A = Y` in `R` if and only if `tropicalCompletionMap ∘ X` solves the embedded system
in `TropicalCompletion R` (to which `solution_iff_le_and_exists_mem_colIndexSet` applies). -/
theorem cancellative_system_sol_iff_embedding_sol {ι κ R : Type*} [AddCommSemigroup R]
    [CommSemigroup R] [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [IsCancelMul R] [Fintype ι] [Nonempty ι] (A : Matrix ι κ R) (Y : κ → R) (X : ι → R) :
    let instR : AddIdempSemiring R :=
      { left_distrib := left_distrib, right_distrib := right_distrib,
        add_self := IsAddIdempotent.add_idem }
    @aiVecMul ι κ R instR _ _ X A = Y ↔
      @aiVecMul ι κ (TropicalCompletion R) (tropicalCompletionAddIdempSemiring R) _ _
        (tropicalCompletionMap ∘ X) (A.map tropicalCompletionMap) =
        tropicalCompletionMap ∘ Y := by
  intro instR
  let _ : AddIdempSemiring R := instR
  let _ : AddIdempSemiring (TropicalCompletion R) := tropicalCompletionAddIdempSemiring R
  rw [funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [aiVecMul_apply, Function.comp_apply, Matrix.map_apply]
  have hmap : tropicalCompletionMap (AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
        (fun i ↦ X i * A i j)) =
      AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
        (fun i ↦ tropicalCompletionMap (X i) * tropicalCompletionMap (A i j)) := by
    have h1 := AddIdempSemiring.map_finsetSum
      tropicalCompletionMap tropicalCompletionMap_add Finset.univ_nonempty
      (fun i ↦ X i * A i j)
    simpa only [tropicalCompletionMap_mul] using h1
  rw [← hmap]
  exact tropicalCompletionMap_injective.eq_iff.symm

end AlgorithmAndComplexity

end Papers.arxiv_2404_03294
