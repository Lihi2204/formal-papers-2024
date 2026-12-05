module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Hiram H. López,
   Gretchen L. Matthews, Diego Ruano, Rodrigo San-José, Ivan Soprunov, "Binary Triorthogonal and
   CSS-T Codes for Quantum Error Correction", arXiv:2408.02916 (v1),
   https://arxiv.org/abs/2408.02916. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2408_02916.Triorthogonal

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Matrix Transformations and Quantum Parameters of Binary Triorthogonal Codes

This module formalizes the matrix equivalence characterization of binary triorthogonal generator
matrices and the resulting quantum code parameters and stabilizer structure from Section 3 of
Camps-Moreno, López, Matthews, Ruano, San-José, and Soprunov (`arXiv:2408.02916v1`):

* Block Gram identity `G * Gᵀ = Matrix.fromBlocks 1 0 0 0` for parity-split triorthogonal matrices
  (`lemma:duh`).
* Nonsingular square binary triorthogonal matrices are permutation matrices
  (`lemma:nosingulartri`).
* Characterization of invertible row transformations `M * G` preserving triorthogonality
  (`T:matrix_form`), both when the odd/even row partition is preserved and in general up to a row
  permutation `Q`, together with a `4`-column `3`-row counterexample showing row permutations
  cannot be omitted when `M` swaps odd and even rows.
* Existence of non-triorthogonal full-rank generator matrices for a binary triorthogonal code, and
  uniqueness of the odd-weight generator rows modulo `C.hull`.
* Parameters `[[n, dim C - dim C.hull, ≥ d(C + C^⊥)]]_2` and exact `X`/`Z` stabilizer
  characterization of the quantum triorthogonal CSS code, independent of the choice of
  triorthogonal generator matrix.

## Main declarations

* `Papers.arxiv_2408_02916.triorthogonal_mul_transpose_eq_fromBlocks`
* `Papers.arxiv_2408_02916.isPermMatrix_of_isUnit_of_isTriorthogonal`
* `Papers.arxiv_2408_02916.isTriorthogonalMatrix_blockUpper_mul`
* `Papers.arxiv_2408_02916.isTriorthogonalMatrix_mul_iff_blockPreserving`
* `Papers.arxiv_2408_02916.isTriorthogonalMatrix_mul_iff_exists_rowPerm`
* `Papers.arxiv_2408_02916.counterexample_matrix_form_without_row_perm`
* `Papers.arxiv_2408_02916.not_forall_isTriorthogonalMatrix_mul_blockUpper`
* `Papers.arxiv_2408_02916.exists_not_isTriorthogonalMatrix_generator`
* `Papers.arxiv_2408_02916.triorthogonal_oddRows_unique_mod_hull`,
  `Papers.arxiv_2408_02916.triorthogonal_oddRows_unique_mod_hull_equiv`
* `Papers.arxiv_2408_02916.triorthogonal_cssStabilizerCode_parameters_enat`,
  `Papers.arxiv_2408_02916.quantumTriorthogonalCode_parameters_enat`
* `Papers.arxiv_2408_02916.triorthogonal_cssStabilizerCode_parameters`,
  `Papers.arxiv_2408_02916.quantumTriorthogonalCode_parameters`
* `Papers.arxiv_2408_02916.triorthogonal_cssStabilizerCode_stabilizers`,
  `Papers.arxiv_2408_02916.quantumTriorthogonalCode_stabilizers`
* `Papers.arxiv_2408_02916.quantumTriorthogonalCode_eq_of_isGeneratorMatrix`

## Source correspondence

* `Allerton.tex` (`arXiv:2408.02916v1`):
  `\label{lemma:duh}` (lines 344–350), `\label{lemma:nosingulartri}` (lines 352–365),
  `\label{T:matrix_form}` (lines 367–423), Section 3 Remark (lines 425–427),
  uniqueness modulo hull and Section 3 Corollary (lines 431–435), and Section 3 Remark
  (lines 437–439).

## Formalization notes

* In Theorem `\ref{T:matrix_form}` (lines 367–377), the proof explicitly notes at line 403
  ("permuting rows if necessary") that `M * G` may permute odd-weight and even-weight rows across
  the two row blocks; without a row permutation `Q` of `M * G` (or preservation of the odd/even
  block split), swapping an odd row and an even row gives a counterexample
  (`counterexample_matrix_form_without_row_perm`). Both the exact block-preserving equivalence
  (`isTriorthogonalMatrix_mul_iff_blockPreserving`) and the general equivalence up to row
  permutation (`isTriorthogonalMatrix_mul_iff_exists_rowPerm`) are proved under standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2408_02916

open Matrix Submodule TauCeti QuantumCoding

/-! ### Block Gram matrix of a split triorthogonal matrix (`lemma:duh`) -/
section BlockGramMatrix

private lemma mul_transpose_apply {m n ι : Type*} [Fintype ι]
    (A : Matrix m ι (ZMod 2)) (B : Matrix n ι (ZMod 2)) (i : m) (j : n) :
    (A * Bᵀ) i j = A.row i ⬝ᵥ B.row j := by
  simp [Matrix.mul_apply, dotProduct, Matrix.row_apply]

/-- For a binary triorthogonal matrix `G = Matrix.fromRows G₁ G₀` partitioned into odd-weight rows
`G₁` and even-weight rows `G₀`, one has `G₁ * G₁ᵀ = 1`, `G₁ * G₀ᵀ = 0`, `G₀ * G₁ᵀ = 0`,
`G₀ * G₀ᵀ = 0`, and `G * Gᵀ = Matrix.fromBlocks 1 0 0 0`. -/
theorem triorthogonal_mul_transpose_eq_fromBlocks {m₁ m₀ ι : Type*}
    [DecidableEq m₁] [Fintype ι]
    {G₁ : Matrix m₁ ι (ZMod 2)} {G₀ : Matrix m₀ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀))
    (hodd : IsOddRowMatrix G₁) (heven : IsEvenRowMatrix G₀) :
    G₁ * G₁ᵀ = 1 ∧
    G₁ * G₀ᵀ = 0 ∧
    G₀ * G₁ᵀ = 0 ∧
    G₀ * G₀ᵀ = 0 ∧
    Matrix.fromRows G₁ G₀ * (Matrix.fromRows G₁ G₀)ᵀ = Matrix.fromBlocks 1 0 0 0 := by
  obtain ⟨hG₁, hG₀, _, _, _⟩ := (isTriorthogonalMatrix_fromRows_iff G₁ G₀).mp hG
  have h11 : G₁ * G₁ᵀ = 1 := by
    ext i j
    rw [mul_transpose_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hodd.dotProduct_self_eq_one i]
    · simp [hij, hG₁.dotProduct_eq_zero hij]
  have h10 : G₁ * G₀ᵀ = 0 := by
    ext i j
    rw [mul_transpose_apply, Matrix.zero_apply]
    exact hG.dotProduct_eq_zero (r₁ := Sum.inl i) (r₂ := Sum.inr j) Sum.inl_ne_inr
  have h01 : G₀ * G₁ᵀ = 0 := by
    ext j i
    rw [mul_transpose_apply, Matrix.zero_apply]
    exact hG.dotProduct_eq_zero (r₁ := Sum.inr j) (r₂ := Sum.inl i) Sum.inr_ne_inl
  have h00 : G₀ * G₀ᵀ = 0 := by
    ext j₁ j₂
    rw [mul_transpose_apply, Matrix.zero_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      exact heven.dotProduct_self_eq_zero j₁
    · exact hG₀.dotProduct_eq_zero hj
  refine ⟨h11, h10, h01, h00, ?_⟩
  rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, h11, h10, h01, h00]

end BlockGramMatrix

/-! ### Nonsingular square triorthogonal matrices (`lemma:nosingulartri`) -/
section NonsingularTriorthogonal

private lemma even_hammingNorm_iff_dotProduct_one {ι : Type*} [Fintype ι] (w : ι → ZMod 2) :
    Even (hammingNorm w) ↔ w ⬝ᵥ 1 = 0 := by
  rw [dotProduct_one_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even]

private lemma odd_hammingNorm_iff_dotProduct_one {ι : Type*} [Fintype ι] (w : ι → ZMod 2) :
    Odd (hammingNorm w) ↔ w ⬝ᵥ 1 = 1 := by
  rw [← Nat.not_even_iff_odd, even_hammingNorm_iff_dotProduct_one]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (w ⬝ᵥ 1) with h | h <;> simp [h]

private lemma zmod2_vec_mul_self {ι : Type*} (w : ι → ZMod 2) : w * w = w :=
  funext fun i ↦ (by decide : ∀ x : ZMod 2, x * x = x) (w i)

private lemma mul_dotProduct_eq_dotProduct_one {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    u ⬝ᵥ v = (u * v) ⬝ᵥ 1 := by
  simp [dotProduct]

private lemma permMatrix_apply_eq {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) (i j : n) :
    (σ.permMatrix (ZMod 2)) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Every nonsingular square binary triorthogonal matrix is a permutation matrix. -/
theorem isPermMatrix_of_isUnit_of_isTriorthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n (ZMod 2)} (hunit : IsUnit G) (hG : IsTriorthogonalMatrix G) :
    ∃ σ : Equiv.Perm n, G = σ.permMatrix (ZMod 2) := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hunit
  have hgen_top : (⊤ : LinearCode (ZMod 2) n).IsGeneratorMatrix G := by
    rw [LinearCode.isGeneratorMatrix_def, eq_top_iff]
    intro w _
    rw [mem_generatedBy_iff]
    exact ⟨w ᵥ* G⁻¹, by rw [vecMul_vecMul, Matrix.nonsing_inv_mul G hdet, vecMul_one]⟩
  have hrow_ne : ∀ i : n, G.row i ≠ 0 := by
    intro i h0
    let e_i : n → ZMod 2 := Pi.single i 1
    have hsingle : e_i ᵥ* G = G.row i := by
      ext c
      simp only [vecMul, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hji
        simp [e_i, Pi.single_eq_of_ne hji]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    have hid : e_i = 0 := by
      calc
        e_i = e_i ᵥ* (G * G⁻¹) := by
          rw [Matrix.mul_nonsing_inv G hdet, vecMul_one]
        _ = (e_i ᵥ* G) ᵥ* G⁻¹ := (vecMul_vecMul e_i G G⁻¹).symm
        _ = 0 := by rw [hsingle, h0, zero_vecMul]
    have h1 : (1 : ZMod 2) = 0 := by
      simpa [e_i] using congrFun hid i
    exact one_ne_zero h1
  have hodd : IsOddRowMatrix G := by
    rw [isOddRowMatrix_iff]
    intro i
    rw [← Nat.not_even_iff_odd]
    intro heven
    have hhull := hG.generatedBy_evenRows_eq_hull hgen_top
    rw [Submodule.hull_top] at hhull
    let Gev := G.submatrix (Subtype.val : {r : n // Even (hammingNorm (G.row r))} → n) id
    have hmem : G.row i ∈ Gev.generatedBy :=
      Matrix.row_mem_generatedBy Gev ⟨i, heven⟩
    rw [hhull, Submodule.mem_bot] at hmem
    exact hrow_ne i hmem
  have hmul_zero : ∀ i j : n, i ≠ j → G.row i * G.row j = 0 := by
    intro i j hij
    have hmem : G.row i * G.row j ∈ G.generatedBy := by
      rw [(LinearCode.isGeneratorMatrix_def _ _).mp hgen_top]
      trivial
    obtain ⟨α, hα⟩ := mem_generatedBy_iff.mp hmem
    have hα0 : ∀ k : n, α k = 0 := by
      intro k
      have hdot0 : (G.row i * G.row j) ⬝ᵥ G.row k = 0 := by
        rw [mul_dotProduct_eq_dotProduct_one, ← even_hammingNorm_iff_dotProduct_one]
        by_cases hki : k = i
        · subst hki
          have hsq : G.row k * G.row j * G.row k = G.row k * G.row j := by
            calc
              G.row k * G.row j * G.row k = (G.row k * G.row k) * G.row j := by ring
              _ = G.row k * G.row j := by rw [zmod2_vec_mul_self]
          rw [hsq]
          exact hG.even_pair hij
        · by_cases hkj : k = j
          · subst hkj
            have hsq : G.row i * G.row k * G.row k = G.row i * G.row k := by
              rw [mul_assoc, zmod2_vec_mul_self]
            rw [hsq]
            exact hG.even_pair hij
          · exact hG.even_triple hij (Ne.symm hki) (Ne.symm hkj)
      rw [← hα, vecMul_eq_sum, sum_dotProduct] at hdot0
      have hsingle : (∑ h : n, (α h • G.row h) ⬝ᵥ G.row k) = α k := by
        rw [Finset.sum_eq_single k]
        · rw [smul_dotProduct, hodd.dotProduct_self_eq_one k, smul_eq_mul, mul_one]
        · intro h _ hhk
          rw [smul_dotProduct, hG.dotProduct_eq_zero hhk, smul_eq_mul, mul_zero]
        · intro hmem_univ
          exact absurd (Finset.mem_univ k) hmem_univ
      exact hsingle ▸ hdot0
    rw [← hα, vecMul_eq_sum]
    simp [hα0]
  let S : n → Finset n := fun i ↦ Finset.univ.filter fun c ↦ G i c ≠ 0
  have hcard_ge : ∀ i : n, 1 ≤ (S i).card := by
    intro i
    rcases isOddRowMatrix_iff.mp hodd i with ⟨m, hm⟩
    have hcard_eq : (S i).card = hammingNorm (G.row i) := rfl
    omega
  have hdisj : ((Finset.univ : Finset n) : Set n).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro c hci hcj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hci hcj
    have hprod : (G.row i * G.row j) c ≠ 0 := mul_ne_zero hci hcj
    rw [hmul_zero i j hij] at hprod
    exact hprod rfl
  have hsum_le : ∑ i : n, (S i).card ≤ ∑ _i : n, 1 := by
    calc
      ∑ i : n, (S i).card = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset n).card := Finset.card_le_card (Finset.subset_univ _)
      _ = ∑ _i : n, 1 := by simp
  have hsum_eq : ∑ _i : n, 1 = ∑ i : n, (S i).card :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hcard_ge i) hsum_le
  have hcard_one : ∀ i : n, (S i).card = 1 := fun i ↦
    ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hcard_ge j).mp hsum_eq i (Finset.mem_univ i)).symm
  have hex : ∀ i : n, ∃ c : n, S i = {c} := fun i ↦ Finset.card_eq_one.mp (hcard_one i)
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hmem_i : f i ∈ S i := by rw [hf i]; exact Finset.mem_singleton_self _
    have hmem_j : f i ∈ S j := by rw [hij, hf j]; exact Finset.mem_singleton_self _
    exact Finset.disjoint_left.mp
      (hdisj (Finset.mem_univ i) (Finset.mem_univ j) hne) hmem_i hmem_j
  let σ : Equiv.Perm n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  ext i c
  rw [permMatrix_apply_eq]
  have hmem_iff : G i c ≠ 0 ↔ c = σ i := by
    change G i c ≠ 0 ↔ c = f i
    have hmem : c ∈ S i ↔ c = f i := by rw [hf i, Finset.mem_singleton]
    simpa [S] using hmem
  by_cases hsc : σ i = c
  · have hnz : G i c ≠ 0 := hmem_iff.mpr hsc.symm
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (G i c) with h0 | h1
    · exact absurd h0 hnz
    · simp [hsc, h1]
  · have hz : G i c = 0 := not_ne_iff.mp fun hnz ↦ hsc (hmem_iff.mp hnz).symm
    simp [hsc, hz]

end NonsingularTriorthogonal

/-! ### Matrix equivalence of split triorthogonal matrices (`T:matrix_form`) -/
section MatrixEquivalence

private lemma fromBlocks_eta_eq {m₁ m₀ n₁ n₀ R : Type*}
    (M : Matrix (m₁ ⊕ m₀) (n₁ ⊕ n₀) R) :
    Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = M := by
  ext (i | j) (i' | j') <;> rfl

private lemma fromBlocks_mul_fromRows {m₁ m₀ k₁ k₀ ι R : Type*}
    [Fintype k₁] [Fintype k₀] [Semiring R]
    (M₁ : Matrix m₁ k₁ R) (M₂ : Matrix m₁ k₀ R)
    (M₃ : Matrix m₀ k₁ R) (M₄ : Matrix m₀ k₀ R)
    (G₁ : Matrix k₁ ι R) (G₀ : Matrix k₀ ι R) :
    Matrix.fromBlocks M₁ M₂ M₃ M₄ * Matrix.fromRows G₁ G₀ =
      Matrix.fromRows (M₁ * G₁ + M₂ * G₀) (M₃ * G₁ + M₄ * G₀) := by
  ext (i | j) c <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma row_mul_eq_vecMul {m n ι R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (B : Matrix n ι R) (i : m) :
    (A * B).row i = A.row i ᵥ* B := by
  ext c
  simp [Matrix.mul_apply, vecMul, dotProduct, Matrix.row_apply]

private lemma isUnit_permMatrix {m : Type*} [Fintype m] [DecidableEq m] (σ : Equiv.Perm m) :
    IsUnit (σ.permMatrix (ZMod 2)) := by
  refine IsUnit.of_mul_eq_one (σ⁻¹.permMatrix (ZMod 2)) ?_
  rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma split_evenRows_properties {m₁ m₀ ι : Type*}
    [Fintype m₁] [Fintype m₀] [Fintype ι]
    {G₁ : Matrix m₁ ι (ZMod 2)} {G₀ : Matrix m₀ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀))
    (hodd : IsOddRowMatrix G₁) (heven : IsEvenRowMatrix G₀) :
    G₀.generatedBy = (Matrix.fromRows G₁ G₀).generatedBy.hull ∧
    G₀.generatedBy ≤ (Matrix.fromRows G₁ G₀).generatedBy.schurSquare.euclideanDual := by
  set G := Matrix.fromRows G₁ G₀
  set C := G.generatedBy
  have hgen : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hC : IsTriorthogonalCode C := IsTriorthogonalCode.of_isGeneratorMatrix hgen hG
  have hhull_eq : G₀.generatedBy = C.hull := by
    rw [← hG.generatedBy_evenRows_eq_hull hgen, generatedBy_eq_span_rows,
      generatedBy_eq_span_rows]
    congr 1
    ext x
    simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Sum.inr j, isEvenRowMatrix_iff.mp heven j, rfl⟩
    · rintro ⟨i | j, hr, rfl⟩
      · exact absurd hr (Nat.not_even_iff_odd.mpr (isOddRowMatrix_iff.mp hodd i))
      · exact ⟨j, rfl⟩
  refine ⟨hhull_eq, ?_⟩
  rw [hhull_eq]
  exact ((isCSSTPair_def C C.hull).mp hC.isCSSTPair_hull).2

private lemma dotProduct_one_triple_add_hull {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι}
    (hdual : ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ C.hull, (x * y * u) ⬝ᵥ 1 = 0)
    {g₁ g₂ g₃ u₁ u₂ u₃ : ι → ZMod 2}
    (hg₁ : g₁ ∈ C) (hg₂ : g₂ ∈ C) (hg₃ : g₃ ∈ C)
    (hu₁ : u₁ ∈ C.hull) (hu₂ : u₂ ∈ C.hull) (hu₃ : u₃ ∈ C.hull) :
    ((g₁ + u₁) * (g₂ + u₂) * (g₃ + u₃)) ⬝ᵥ 1 = (g₁ * g₂ * g₃) ⬝ᵥ 1 := by
  have hu₁C : u₁ ∈ C := hull_le_left C hu₁
  have hu₂C : u₂ ∈ C := hull_le_left C hu₂
  have hexpand :
      (g₁ + u₁) * (g₂ + u₂) * (g₃ + u₃) =
        g₁ * g₂ * g₃ +
          (g₁ * g₂ * u₃ + g₁ * g₃ * u₂ + g₂ * g₃ * u₁ +
           (g₁ * u₂) * u₃ + (g₂ * u₁) * u₃ + (g₃ * u₁) * u₂ + (u₁ * u₂) * u₃) := by
    ring
  rw [hexpand, add_dotProduct]
  have h1 : (g₁ * g₂ * u₃) ⬝ᵥ 1 = 0 := hdual g₁ hg₁ g₂ hg₂ u₃ hu₃
  have h2 : (g₁ * g₃ * u₂) ⬝ᵥ 1 = 0 := hdual g₁ hg₁ g₃ hg₃ u₂ hu₂
  have h3 : (g₂ * g₃ * u₁) ⬝ᵥ 1 = 0 := hdual g₂ hg₂ g₃ hg₃ u₁ hu₁
  have h4 : (g₁ * u₂ * u₃) ⬝ᵥ 1 = 0 := hdual g₁ hg₁ u₂ hu₂C u₃ hu₃
  have h5 : (g₂ * u₁ * u₃) ⬝ᵥ 1 = 0 := hdual g₂ hg₂ u₁ hu₁C u₃ hu₃
  have h6 : (g₃ * u₁ * u₂) ⬝ᵥ 1 = 0 := hdual g₃ hg₃ u₁ hu₁C u₂ hu₂
  have h7 : (u₁ * u₂ * u₃) ⬝ᵥ 1 = 0 := hdual u₁ hu₁C u₂ hu₂C u₃ hu₃
  simp only [add_dotProduct, h1, h2, h3, h4, h5, h6, h7, add_zero]

/-- Multiplying a split binary triorthogonal matrix `G = Matrix.fromRows G₁ G₀` on the left by a
block upper-triangular matrix `M = Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄` with
`IsUnit M₄` produces an invertible transformation `M` such that `M * G` is triorthogonal and
preserves the odd/even row parity partition. -/
theorem isTriorthogonalMatrix_blockUpper_mul {m₁ m₀ ι : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₀] [DecidableEq m₀] [Fintype ι]
    {G₁ : Matrix m₁ ι (ZMod 2)} {G₀ : Matrix m₀ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀))
    (hodd : IsOddRowMatrix G₁) (heven : IsEvenRowMatrix G₀)
    (σ : Equiv.Perm m₁) (M₂ : Matrix m₁ m₀ (ZMod 2))
    {M₄ : Matrix m₀ m₀ (ZMod 2)} (hM₄ : IsUnit M₄) :
    let M := Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄
    IsUnit M ∧
    IsTriorthogonalMatrix (M * Matrix.fromRows G₁ G₀) ∧
    IsOddRowMatrix ((M * Matrix.fromRows G₁ G₀).submatrix Sum.inl id) ∧
    IsEvenRowMatrix ((M * Matrix.fromRows G₁ G₀).submatrix Sum.inr id) := by
  intro M
  set G := Matrix.fromRows G₁ G₀
  set C := G.generatedBy
  obtain ⟨hhull_eq, hschur_dual⟩ := split_evenRows_properties hG hodd heven
  obtain ⟨hG₁, _, _, _, _⟩ := (isTriorthogonalMatrix_fromRows_iff G₁ G₀).mp hG
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp (isUnit_permMatrix σ),
      (Matrix.isUnit_iff_isUnit_det _).mp hM₄⟩
  have hG₁_mem : ∀ i : m₁, G₁.row i ∈ C := fun i ↦
    Matrix.row_mem_generatedBy G (Sum.inl i)
  have hG₀_hull : ∀ w ∈ G₀.generatedBy, w ∈ C.hull := by
    rw [hhull_eq]
    exact fun _ hw ↦ hw
  have heven_hull : ∀ u ∈ C.hull, u ⬝ᵥ 1 = 0 := by
    intro u hu
    rw [← hhull_eq] at hu
    have hev := BinaryCode.isEven_iff.mp (isEven_generatedBy_of_isEvenRowMatrix heven) u hu
    exact (even_hammingNorm_iff_dotProduct_one u).mp hev
  have hpair_hull : ∀ x ∈ C, ∀ u ∈ C.hull, (x * u) ⬝ᵥ 1 = 0 := by
    intro x hx u hu
    rw [← mul_dotProduct_eq_dotProduct_one, dotProduct_comm]
    exact (mem_euclideanDual'.mp (hull_le_right C hu)) x hx
  have htriple_hull : ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ C.hull, (x * y * u) ⬝ᵥ 1 = 0 := by
    intro x hx y hy u hu
    rw [← mul_dotProduct_eq_dotProduct_one, dotProduct_comm]
    have hxy : x * y ∈ C.schurSquare := mul_mem_schurSquare hx hy
    have hu_dual : u ∈ C.schurSquare.euclideanDual := by
      rw [← hhull_eq] at hu
      exact hschur_dual hu
    exact (mem_euclideanDual'.mp hu_dual) (x * y) hxy
  have hMG_eq : M * G = Matrix.fromRows (σ.permMatrix (ZMod 2) * G₁ + M₂ * G₀) (M₄ * G₀) := by
    dsimp [M, G]
    rw [fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add]
  have hperm_mul : σ.permMatrix (ZMod 2) * G₁ = G₁.submatrix σ id :=
    PEquiv.toMatrix_toPEquiv_mul σ G₁
  have htop_row : ∀ i : m₁,
      (σ.permMatrix (ZMod 2) * G₁ + M₂ * G₀).row i = G₁.row (σ i) + (M₂ * G₀).row i := by
    intro i
    rw [hperm_mul]
    rfl
  have hM₂_hull : ∀ i : m₁, (M₂ * G₀).row i ∈ C.hull := fun i ↦ by
    rw [row_mul_eq_vecMul]
    exact hG₀_hull _ (mem_generatedBy_iff.mpr ⟨M₂.row i, rfl⟩)
  have hM₄_hull : ∀ j : m₀, (M₄ * G₀).row j ∈ C.hull := fun j ↦ by
    rw [row_mul_eq_vecMul]
    exact hG₀_hull _ (mem_generatedBy_iff.mpr ⟨M₄.row j, rfl⟩)
  have htop_mem : ∀ i : m₁, (σ.permMatrix (ZMod 2) * G₁ + M₂ * G₀).row i ∈ C := fun i ↦ by
    rw [htop_row]
    exact C.add_mem (hG₁_mem (σ i)) (hull_le_left C (hM₂_hull i))
  have hbot_mem : ∀ j : m₀, (M₄ * G₀).row j ∈ C := fun j ↦
    hull_le_left C (hM₄_hull j)
  have hodd_top : IsOddRowMatrix (σ.permMatrix (ZMod 2) * G₁ + M₂ * G₀) := by
    rw [isOddRowMatrix_iff]
    intro i
    rw [odd_hammingNorm_iff_dotProduct_one, htop_row, add_dotProduct,
      (odd_hammingNorm_iff_dotProduct_one _).mp (isOddRowMatrix_iff.mp hodd (σ i)),
      heven_hull _ (hM₂_hull i), add_zero]
  have heven_bot : IsEvenRowMatrix (M₄ * G₀) := by
    rw [isEvenRowMatrix_iff]
    intro j
    rw [even_hammingNorm_iff_dotProduct_one]
    exact heven_hull _ (hM₄_hull j)
  have htri_MG : IsTriorthogonalMatrix (M * G) := by
    rw [hMG_eq, isTriorthogonalMatrix_fromRows_iff]
    refine ⟨isTriorthogonalMatrix_iff.mpr ⟨fun i₁ i₂ h12 ↦ ?_, fun i₁ i₂ i₃ h12 h13 h23 ↦ ?_⟩,
      isTriorthogonalMatrix_iff.mpr ⟨fun j₁ j₂ _ ↦ ?_, fun j₁ j₂ j₃ _ _ _ ↦ ?_⟩,
      ?_, ?_, ?_⟩
    · rw [even_hammingNorm_iff_dotProduct_one, htop_row i₁, htop_row i₂]
      have hexp :
          (G₁.row (σ i₁) + (M₂ * G₀).row i₁) * (G₁.row (σ i₂) + (M₂ * G₀).row i₂) =
            G₁.row (σ i₁) * G₁.row (σ i₂) + G₁.row (σ i₁) * (M₂ * G₀).row i₂ +
              G₁.row (σ i₂) * (M₂ * G₀).row i₁ + (M₂ * G₀).row i₁ * (M₂ * G₀).row i₂ := by
        ring
      rw [hexp, add_dotProduct, add_dotProduct, add_dotProduct,
        (even_hammingNorm_iff_dotProduct_one _).mp (hG₁.even_pair (σ.injective.ne h12)),
        hpair_hull _ (hG₁_mem _) _ (hM₂_hull _),
        hpair_hull _ (hG₁_mem _) _ (hM₂_hull _),
        hpair_hull _ (hull_le_left C (hM₂_hull _)) _ (hM₂_hull _)]
      simp
    · rw [even_hammingNorm_iff_dotProduct_one, htop_row i₁, htop_row i₂, htop_row i₃,
        dotProduct_one_triple_add_hull htriple_hull
          (hG₁_mem _) (hG₁_mem _) (hG₁_mem _) (hM₂_hull _) (hM₂_hull _) (hM₂_hull _)]
      exact (even_hammingNorm_iff_dotProduct_one _).mp
        (hG₁.even_triple (σ.injective.ne h12) (σ.injective.ne h13) (σ.injective.ne h23))
    · rw [even_hammingNorm_iff_dotProduct_one]
      exact hpair_hull _ (hbot_mem j₁) _ (hM₄_hull j₂)
    · rw [even_hammingNorm_iff_dotProduct_one]
      exact htriple_hull _ (hbot_mem j₁) _ (hbot_mem j₂) _ (hM₄_hull j₃)
    · intro i j
      rw [even_hammingNorm_iff_dotProduct_one]
      exact hpair_hull _ (htop_mem i) _ (hM₄_hull j)
    · intro i₁ i₂ j _
      rw [even_hammingNorm_iff_dotProduct_one]
      exact htriple_hull _ (htop_mem i₁) _ (htop_mem i₂) _ (hM₄_hull j)
    · intro i j₁ j₂ _
      rw [even_hammingNorm_iff_dotProduct_one]
      exact htriple_hull _ (htop_mem i) _ (hbot_mem j₁) _ (hM₄_hull j₂)
  refine ⟨hM_unit, htri_MG, ?_, ?_⟩
  · rw [hMG_eq]
    exact hodd_top
  · rw [hMG_eq]
    exact heven_bot

/-- Exact block-preserving matrix equivalence for split binary triorthogonal matrices: for an
invertible matrix `M`, `M * Matrix.fromRows G₁ G₀` is triorthogonal with odd top rows and even
bottom rows if and only if `M = Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄` for a
permutation `σ` and an invertible matrix `M₄`. -/
theorem isTriorthogonalMatrix_mul_iff_blockPreserving {m₁ m₀ ι : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₀] [DecidableEq m₀] [Fintype ι]
    {G₁ : Matrix m₁ ι (ZMod 2)} {G₀ : Matrix m₀ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀))
    (hodd : IsOddRowMatrix G₁) (heven : IsEvenRowMatrix G₀)
    {M : Matrix (m₁ ⊕ m₀) (m₁ ⊕ m₀) (ZMod 2)} (hM : IsUnit M) :
    (IsTriorthogonalMatrix (M * Matrix.fromRows G₁ G₀) ∧
     IsOddRowMatrix ((M * Matrix.fromRows G₁ G₀).submatrix Sum.inl id) ∧
     IsEvenRowMatrix ((M * Matrix.fromRows G₁ G₀).submatrix Sum.inr id)) ↔
      ∃ (σ : Equiv.Perm m₁) (M₂ : Matrix m₁ m₀ (ZMod 2)) (M₄ : Matrix m₀ m₀ (ZMod 2)),
        IsUnit M₄ ∧ M = Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄ := by
  constructor
  · rintro ⟨hMG, hodd_MG, heven_MG⟩
    set G := Matrix.fromRows G₁ G₀
    set M₁ := M.toBlocks₁₁
    set M₂ := M.toBlocks₁₂
    set M₃ := M.toBlocks₂₁
    set M₄ := M.toBlocks₂₂
    have hMeta : Matrix.fromBlocks M₁ M₂ M₃ M₄ = M := fromBlocks_eta_eq M
    have hMG_blocks : M * G = Matrix.fromRows (M₁ * G₁ + M₂ * G₀) (M₃ * G₁ + M₄ * G₀) := by
      rw [← hMeta, fromBlocks_mul_fromRows]
    have hsub₁ :
        (Matrix.fromRows (M₁ * G₁ + M₂ * G₀) (M₃ * G₁ + M₄ * G₀)).submatrix Sum.inl id =
          M₁ * G₁ + M₂ * G₀ := by
      ext i c; rfl
    have hsub₀ :
        (Matrix.fromRows (M₁ * G₁ + M₂ * G₀) (M₃ * G₁ + M₄ * G₀)).submatrix Sum.inr id =
          M₃ * G₁ + M₄ * G₀ := by
      ext j c; rfl
    have hodd' : IsOddRowMatrix (M₁ * G₁ + M₂ * G₀) := by
      rwa [hMG_blocks, hsub₁] at hodd_MG
    have heven' : IsEvenRowMatrix (M₃ * G₁ + M₄ * G₀) := by
      rwa [hMG_blocks, hsub₀] at heven_MG
    have hMG_tri : IsTriorthogonalMatrix
        (Matrix.fromRows (M₁ * G₁ + M₂ * G₀) (M₃ * G₁ + M₄ * G₀)) := by
      rwa [hMG_blocks] at hMG
    have hgram_G := (triorthogonal_mul_transpose_eq_fromBlocks hG hodd heven).2.2.2.2
    have hgram_MG :=
      (triorthogonal_mul_transpose_eq_fromBlocks hMG_tri hodd' heven').2.2.2.2
    have hgram_calc :
        (M * G) * (M * G)ᵀ =
          Matrix.fromBlocks (M₁ * M₁ᵀ) (M₁ * M₃ᵀ) (M₃ * M₁ᵀ) (M₃ * M₃ᵀ) := by
      calc
        (M * G) * (M * G)ᵀ = M * (G * Gᵀ) * Mᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.fromBlocks M₁ M₂ M₃ M₄ * Matrix.fromBlocks 1 0 0 0 *
              (Matrix.fromBlocks M₁ M₂ M₃ M₄)ᵀ := by
          rw [hMeta, hgram_G]
        _ = Matrix.fromBlocks (M₁ * M₁ᵀ) (M₁ * M₃ᵀ) (M₃ * M₁ᵀ) (M₃ * M₃ᵀ) := by
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_multiply]
          simp
    have hblocks_eq :
        Matrix.fromBlocks (M₁ * M₁ᵀ) (M₁ * M₃ᵀ) (M₃ * M₁ᵀ) (M₃ * M₃ᵀ) =
          Matrix.fromBlocks (1 : Matrix m₁ m₁ (ZMod 2)) 0 0 0 := by
      rw [← hgram_calc, hMG_blocks, hgram_MG]
    have hM₁_orth : M₁ * M₁ᵀ = 1 := by
      simpa using congrArg Matrix.toBlocks₁₁ hblocks_eq
    have hM₃_orth : M₃ * M₁ᵀ = 0 := by
      simpa using congrArg Matrix.toBlocks₂₁ hblocks_eq
    have hM₁_orth' : M₁ᵀ * M₁ = 1 := mul_eq_one_comm.mp hM₁_orth
    have hM₃_zero : M₃ = 0 := by
      calc
        M₃ = M₃ * (M₁ᵀ * M₁) := by rw [hM₁_orth', Matrix.mul_one]
        _ = (M₃ * M₁ᵀ) * M₁ := (Matrix.mul_assoc M₃ M₁ᵀ M₁).symm
        _ = 0 := by rw [hM₃_orth, Matrix.zero_mul]
    have hM₁_unit : IsUnit M₁ := IsUnit.of_mul_eq_one M₁ᵀ hM₁_orth
    have hM_upper : M = Matrix.fromBlocks M₁ M₂ 0 M₄ := by
      rw [← hMeta, hM₃_zero]
    have hM₄_unit : IsUnit M₄ := by
      have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
      rw [hM_upper, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff] at hdetM
      exact (Matrix.isUnit_iff_isUnit_det M₄).mpr hdetM.2
    obtain ⟨hhull_eq, hschur_dual⟩ := split_evenRows_properties hG hodd heven
    set C := G.generatedBy
    obtain ⟨hG₁, _, _, _, _⟩ := (isTriorthogonalMatrix_fromRows_iff G₁ G₀).mp hG
    have htriple_hull : ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ C.hull, (x * y * u) ⬝ᵥ 1 = 0 := by
      intro x hx y hy u hu
      rw [← mul_dotProduct_eq_dotProduct_one, dotProduct_comm]
      have hu_dual : u ∈ C.schurSquare.euclideanDual := by
        rw [← hhull_eq] at hu
        exact hschur_dual hu
      exact (mem_euclideanDual'.mp hu_dual) (x * y) (mul_mem_schurSquare hx hy)
    have hM₁G₁_mem : ∀ i : m₁, (M₁ * G₁).row i ∈ C := fun i ↦ by
      rw [row_mul_eq_vecMul, vecMul_eq_sum]
      exact Submodule.sum_mem C fun j _ ↦
        C.smul_mem _ (Matrix.row_mem_generatedBy G (Sum.inl j))
    have hM₂G₀_hull : ∀ i : m₁, (M₂ * G₀).row i ∈ C.hull := fun i ↦ by
      rw [← hhull_eq, row_mul_eq_vecMul]
      exact mem_generatedBy_iff.mpr ⟨M₂.row i, rfl⟩
    have hG₁_triple_delta : ∀ j₁ j₂ j₃ : m₁,
        (G₁.row j₁ * G₁.row j₂ * G₁.row j₃) ⬝ᵥ 1 =
          if j₁ = j₂ ∧ j₂ = j₃ then 1 else 0 := by
      intro j₁ j₂ j₃
      split_ifs with hdiag
      · rcases hdiag with ⟨rfl, rfl⟩
        have hcube : G₁.row j₁ * G₁.row j₁ * G₁.row j₁ = G₁.row j₁ := by
          rw [zmod2_vec_mul_self, zmod2_vec_mul_self]
        rw [hcube]
        exact (odd_hammingNorm_iff_dotProduct_one _).mp (isOddRowMatrix_iff.mp hodd j₁)
      · rw [← even_hammingNorm_iff_dotProduct_one]
        by_cases h12 : j₁ = j₂
        · subst h12
          have h23 : j₁ ≠ j₃ := fun h ↦ hdiag ⟨rfl, h⟩
          rw [zmod2_vec_mul_self]
          exact hG₁.even_pair h23
        · by_cases h23 : j₂ = j₃
          · subst h23
            rw [mul_assoc, zmod2_vec_mul_self]
            exact hG₁.even_pair h12
          · by_cases h13 : j₁ = j₃
            · subst h13
              have hsq : G₁.row j₁ * G₁.row j₂ * G₁.row j₁ = G₁.row j₁ * G₁.row j₂ := by
                calc
                  G₁.row j₁ * G₁.row j₂ * G₁.row j₁ =
                    (G₁.row j₁ * G₁.row j₁) * G₁.row j₂ := by ring
                  _ = G₁.row j₁ * G₁.row j₂ := by rw [zmod2_vec_mul_self]
              rw [hsq]
              exact hG₁.even_pair h12
            · exact hG₁.even_triple h12 h13 h23
    have hM₁_tri : IsTriorthogonalMatrix M₁ := by
      rw [isTriorthogonalMatrix_iff]
      refine ⟨fun i₁ i₂ h12 ↦ ?_, fun i₁ i₂ i₃ h12 h13 h23 ↦ ?_⟩
      · rw [even_hammingNorm_iff_dotProduct_one, ← mul_dotProduct_eq_dotProduct_one,
          ← mul_transpose_apply, hM₁_orth, Matrix.one_apply_ne h12]
      · obtain ⟨hMG_top, _, _, _, _⟩ := (isTriorthogonalMatrix_fromRows_iff _ _).mp hMG_tri
        have htop_even :=
          (even_hammingNorm_iff_dotProduct_one _).mp (hMG_top.even_triple h12 h13 h23)
        have hadd_row : ∀ i : m₁,
            (M₁ * G₁ + M₂ * G₀).row i = (M₁ * G₁).row i + (M₂ * G₀).row i := fun _ ↦ rfl
        rw [hadd_row i₁, hadd_row i₂, hadd_row i₃,
          dotProduct_one_triple_add_hull htriple_hull
            (hM₁G₁_mem i₁) (hM₁G₁_mem i₂) (hM₁G₁_mem i₃)
            (hM₂G₀_hull i₁) (hM₂G₀_hull i₂) (hM₂G₀_hull i₃)] at htop_even
        have hw : ∀ i : m₁, (M₁ * G₁).row i = ∑ j : m₁, M₁.row i j • G₁.row j := fun i ↦ by
          rw [row_mul_eq_vecMul, vecMul_eq_sum]
          rfl
        have htriple_calc :
            ((M₁ * G₁).row i₁ * (M₁ * G₁).row i₂ * (M₁ * G₁).row i₃) ⬝ᵥ 1 =
              (M₁.row i₁ * M₁.row i₂ * M₁.row i₃) ⬝ᵥ 1 := by
          rw [hw i₁, hw i₂, hw i₃]
          simp only [Finset.sum_mul, Finset.mul_sum, sum_dotProduct]
          rw [dotProduct]
          refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
          rw [Finset.sum_eq_single j₃]
          · rw [Finset.sum_eq_single j₃]
            · have hsmul :
                  M₁.row i₁ j₃ • G₁.row j₃ * (M₁.row i₂ j₃ • G₁.row j₃) *
                      (M₁.row i₃ j₃ • G₁.row j₃) =
                    (M₁.row i₁ j₃ * M₁.row i₂ j₃ * M₁.row i₃ j₃) •
                      (G₁.row j₃ * G₁.row j₃ * G₁.row j₃) := by
                ext c
                simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
                ring
              rw [hsmul, smul_dotProduct, hG₁_triple_delta j₃ j₃ j₃]
              simp
            · intro j₁ _ hj₁
              have hsmul :
                  M₁.row i₁ j₁ • G₁.row j₁ * (M₁.row i₂ j₃ • G₁.row j₃) *
                      (M₁.row i₃ j₃ • G₁.row j₃) =
                    (M₁.row i₁ j₁ * M₁.row i₂ j₃ * M₁.row i₃ j₃) •
                      (G₁.row j₁ * G₁.row j₃ * G₁.row j₃) := by
                ext c
                simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
                ring
              rw [hsmul, smul_dotProduct, hG₁_triple_delta j₁ j₃ j₃]
              simp [hj₁]
            · intro hmem
              exact absurd (Finset.mem_univ j₃) hmem
          · intro j₂ _ hj₂
            refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
            have hsmul :
                M₁.row i₁ j₁ • G₁.row j₁ * (M₁.row i₂ j₂ • G₁.row j₂) *
                    (M₁.row i₃ j₃ • G₁.row j₃) =
                  (M₁.row i₁ j₁ * M₁.row i₂ j₂ * M₁.row i₃ j₃) •
                    (G₁.row j₁ * G₁.row j₂ * G₁.row j₃) := by
              ext c
              simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hsmul, smul_dotProduct, hG₁_triple_delta j₁ j₂ j₃]
            simp [hj₂]
          · intro hmem
            exact absurd (Finset.mem_univ j₃) hmem
        rw [even_hammingNorm_iff_dotProduct_one, ← htriple_calc]
        exact htop_even
    obtain ⟨σ, hM₁_eq⟩ := isPermMatrix_of_isUnit_of_isTriorthogonal hM₁_unit hM₁_tri
    rw [hM₁_eq] at hM_upper
    exact ⟨σ, M₂, M₄, hM₄_unit, hM_upper⟩
  · rintro ⟨σ, M₂, M₄, hM₄, rfl⟩
    have h := isTriorthogonalMatrix_blockUpper_mul hG hodd heven σ M₂ hM₄
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

private lemma card_oddRows_eq_finrank_sub_hull {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {H : Matrix ρ ι (ZMod 2)} (hH : IsTriorthogonalMatrix H) :
    Fintype.card {r : ρ // Odd (hammingNorm (H.row r))} =
      Module.finrank (ZMod 2) H.generatedBy -
        Module.finrank (ZMod 2) H.generatedBy.hull := by
  classical
  let P : ρ → Prop := fun r ↦ Odd (hammingNorm (H.row r))
  let H₁ := H.submatrix (Subtype.val : {r : ρ // P r} → ρ) id
  let H₀ := H.submatrix (Subtype.val : {r : ρ // ¬P r} → ρ) id
  have hf_inj : Function.Injective (Equiv.sumCompl P) := (Equiv.sumCompl P).injective
  have hfrom : Matrix.fromRows H₁ H₀ = H.submatrix (Equiv.sumCompl P) id := by
    ext (i | j) c <;> rfl
  have htri_from : IsTriorthogonalMatrix (Matrix.fromRows H₁ H₀) := by
    rw [hfrom]
    exact hH.submatrix_row hf_inj
  have hodd₁ : IsOddRowMatrix H₁ := isOddRowMatrix_iff.mpr fun i ↦ i.2
  have heven₀ : IsEvenRowMatrix H₀ :=
    isEvenRowMatrix_iff.mpr fun j ↦ Nat.not_odd_iff_even.mp j.2
  have hgram₁ := (triorthogonal_mul_transpose_eq_fromBlocks htri_from hodd₁ heven₀).1
  have hli₁ : LinearIndependent (ZMod 2) H₁.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hvec : a ᵥ* H₁ = 0 := by
      rw [vecMul_eq_sum]
      exact ha
    have ha_eq : a = (a ᵥ* H₁) ᵥ* H₁ᵀ := by
      rw [vecMul_vecMul, hgram₁, vecMul_one]
    rw [hvec, zero_vecMul] at ha_eq
    exact congrFun ha_eq i
  have hhull₀ : H₀.generatedBy = H.generatedBy.hull := by
    have hsplit := (split_evenRows_properties htri_from hodd₁ heven₀).1
    have hgen_eq : (Matrix.fromRows H₁ H₀).generatedBy = H.generatedBy := by
      rw [hfrom]
      apply le_antisymm
      · rw [generatedBy_le_iff]
        intro u
        exact Matrix.row_mem_generatedBy H (Equiv.sumCompl P u)
      · rw [generatedBy_le_iff]
        intro r
        obtain ⟨u, rfl⟩ := (Equiv.sumCompl P).surjective r
        exact Matrix.row_mem_generatedBy (H.submatrix (Equiv.sumCompl P) id) u
    rwa [hgen_eq] at hsplit
  have hsup : H₁.generatedBy ⊔ H₀.generatedBy = H.generatedBy := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [generatedBy_le_iff]
        intro i
        exact Matrix.row_mem_generatedBy H i.1
      · rw [generatedBy_le_iff]
        intro j
        exact Matrix.row_mem_generatedBy H j.1
    · rw [generatedBy_le_iff]
      intro r
      by_cases hr : P r
      · exact Submodule.mem_sup_left (Matrix.row_mem_generatedBy H₁ ⟨r, hr⟩)
      · exact Submodule.mem_sup_right (Matrix.row_mem_generatedBy H₀ ⟨r, hr⟩)
  have hinf : H₁.generatedBy ⊓ H₀.generatedBy = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_generatedBy_iff, hhull₀] at hx
    rcases hx with ⟨⟨a, rfl⟩, hxhull⟩
    have ha0 : a = 0 := by
      ext i
      have hdot : (a ᵥ* H₁) ⬝ᵥ H₁.row i = 0 :=
        (mem_euclideanDual'.mp (hull_le_right _ hxhull)) (H₁.row i)
          (Matrix.row_mem_generatedBy H i.1)
      have hmul_row : ((a ᵥ* H₁) ᵥ* H₁ᵀ) i = (a ᵥ* H₁) ⬝ᵥ H₁.row i := by
        simp [vecMul, dotProduct, Matrix.row_apply]
      rw [← hmul_row, vecMul_vecMul, hgram₁, vecMul_one] at hdot
      exact hdot
    simp [ha0]
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq H₁.generatedBy H₀.generatedBy
  rw [hsup, hinf, finrank_bot, add_zero, hhull₀] at hdim_sum
  have hcard₁ := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy H₁) hli₁
  dsimp only [P] at hcard₁
  omega

/-- General matrix equivalence for split binary triorthogonal matrices up to row permutation: for
a split binary triorthogonal matrix `G = Matrix.fromRows G₁ G₀` and an invertible matrix `M`,
`M * G` is triorthogonal if and only if there exists a row permutation `Q` of `M * G` bringing `M`
into the block upper-triangular form `Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄` with
`IsUnit M₄`. -/
theorem isTriorthogonalMatrix_mul_iff_exists_rowPerm {m₁ m₀ ι : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₀] [DecidableEq m₀] [Fintype ι]
    {G₁ : Matrix m₁ ι (ZMod 2)} {G₀ : Matrix m₀ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀))
    (hodd : IsOddRowMatrix G₁) (heven : IsEvenRowMatrix G₀)
    {M : Matrix (m₁ ⊕ m₀) (m₁ ⊕ m₀) (ZMod 2)} (hM : IsUnit M) :
    IsTriorthogonalMatrix (M * Matrix.fromRows G₁ G₀) ↔
      ∃ (Q : Equiv.Perm (m₁ ⊕ m₀)) (σ : Equiv.Perm m₁)
        (M₂ : Matrix m₁ m₀ (ZMod 2)) (M₄ : Matrix m₀ m₀ (ZMod 2)),
        IsUnit M₄ ∧
        Q.permMatrix (ZMod 2) * M = Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄ := by
  classical
  set G := Matrix.fromRows G₁ G₀
  constructor
  · intro hMG
    have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    have hgen_eq : (M * G).generatedBy = G.generatedBy := by
      apply le_antisymm
      · rw [generatedBy_le_iff]
        intro r
        rw [row_mul_eq_vecMul]
        exact mem_generatedBy_iff.mpr ⟨M.row r, rfl⟩
      · rw [generatedBy_le_iff]
        intro r
        have hrow : G.row r = (M⁻¹.row r) ᵥ* (M * G) := by
          rw [← row_mul_eq_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdetM,
            Matrix.one_mul]
        rw [hrow]
        exact mem_generatedBy_iff.mpr ⟨M⁻¹.row r, rfl⟩
    let P_G : m₁ ⊕ m₀ → Prop := fun r ↦ Odd (hammingNorm (G.row r))
    let P_MG : m₁ ⊕ m₀ → Prop := fun r ↦ Odd (hammingNorm ((M * G).row r))
    have hcard_G : Fintype.card {r : m₁ ⊕ m₀ // P_G r} = Fintype.card m₁ := by
      refine Fintype.card_eq.mpr ⟨{
        toFun := fun x ↦ match x with
          | ⟨Sum.inl i, _⟩ => i
          | ⟨Sum.inr j, hj⟩ =>
              False.elim (Nat.not_even_iff_odd.mpr hj (isEvenRowMatrix_iff.mp heven j))
        invFun := fun i ↦ ⟨Sum.inl i, isOddRowMatrix_iff.mp hodd i⟩
        left_inv := fun x ↦ by
          rcases x with ⟨i | j, hx⟩
          · rfl
          · exact False.elim (Nat.not_even_iff_odd.mpr hx (isEvenRowMatrix_iff.mp heven j))
        right_inv := fun _ ↦ rfl }⟩
    have hcard_MG : Fintype.card {r : m₁ ⊕ m₀ // P_MG r} = Fintype.card m₁ := by
      calc
        Fintype.card {r : m₁ ⊕ m₀ // P_MG r}
          = Module.finrank (ZMod 2) (M * G).generatedBy -
              Module.finrank (ZMod 2) (M * G).generatedBy.hull :=
            card_oddRows_eq_finrank_sub_hull hMG
        _ = Module.finrank (ZMod 2) G.generatedBy -
              Module.finrank (ZMod 2) G.generatedBy.hull := by rw [hgen_eq]
        _ = Fintype.card {r : m₁ ⊕ m₀ // P_G r} :=
            (card_oddRows_eq_finrank_sub_hull hG).symm
        _ = Fintype.card m₁ := hcard_G
    have hcard_MG0 : Fintype.card {r : m₁ ⊕ m₀ // ¬P_MG r} = Fintype.card m₀ := by
      have htot := Fintype.card_congr (Equiv.sumCompl P_MG)
      rw [Fintype.card_sum, Fintype.card_sum, hcard_MG] at htot
      omega
    let e₁ : m₁ ≃ {r : m₁ ⊕ m₀ // P_MG r} := Fintype.equivOfCardEq hcard_MG.symm
    let e₀ : m₀ ≃ {r : m₁ ⊕ m₀ // ¬P_MG r} := Fintype.equivOfCardEq hcard_MG0.symm
    let Q : Equiv.Perm (m₁ ⊕ m₀) := (Equiv.sumCongr e₁ e₀).trans (Equiv.sumCompl P_MG)
    have hQM_unit : IsUnit (Q.permMatrix (ZMod 2) * M) :=
      IsUnit.mul (isUnit_permMatrix Q) hM
    have hQMG : (Q.permMatrix (ZMod 2) * M) * G = (M * G).submatrix Q id := by
      rw [Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul]
    have hQ_tri : IsTriorthogonalMatrix ((Q.permMatrix (ZMod 2) * M) * G) := by
      rw [hQMG]
      exact hMG.submatrix_row Q.injective
    have hQ_odd : IsOddRowMatrix (((Q.permMatrix (ZMod 2) * M) * G).submatrix Sum.inl id) := by
      rw [hQMG, isOddRowMatrix_iff]
      intro i
      exact (e₁ i).2
    have hQ_even : IsEvenRowMatrix (((Q.permMatrix (ZMod 2) * M) * G).submatrix Sum.inr id) := by
      rw [hQMG, isEvenRowMatrix_iff]
      intro j
      exact Nat.not_odd_iff_even.mp (e₀ j).2
    obtain ⟨σ, M₂, M₄, hM₄, hQM_eq⟩ :=
      (isTriorthogonalMatrix_mul_iff_blockPreserving hG hodd heven hQM_unit).mp
        ⟨hQ_tri, hQ_odd, hQ_even⟩
    exact ⟨Q, σ, M₂, M₄, hM₄, hQM_eq⟩
  · rintro ⟨Q, σ, M₂, M₄, hM₄, hQM⟩
    have htri :=
      (isTriorthogonalMatrix_blockUpper_mul hG hodd heven σ M₂ hM₄).2.1
    rw [← hQM] at htri
    have hsub : M * G = ((Q.permMatrix (ZMod 2) * M) * G).submatrix Q.symm id := by
      calc
        M * G = (Q⁻¹.permMatrix (ZMod 2) * (Q.permMatrix (ZMod 2) * M)) * G := by
          rw [← Matrix.mul_assoc, ← Matrix.permMatrix_mul, mul_inv_cancel,
            Matrix.permMatrix_one, Matrix.one_mul]
        _ = Q⁻¹.permMatrix (ZMod 2) * ((Q.permMatrix (ZMod 2) * M) * G) :=
          Matrix.mul_assoc _ _ _
        _ = ((Q.permMatrix (ZMod 2) * M) * G).submatrix Q.symm id :=
          PEquiv.toMatrix_toPEquiv_mul Q⁻¹ _
    rw [hsub]
    exact htri.submatrix_row Q.symm.injective

/-- Concrete `n = 4, k₁ = 2, k₀ = 1` counterexample to omitting row permutations when an
invertible transformation `M` swaps odd-weight and even-weight rows: for
`G₁ = ![![1, 0, 0, 0], ![0, 1, 0, 0]]`, `G₀ = ![![0, 0, 1, 1]]`, and `M` swapping the first odd
row with the even row, `G = Matrix.fromRows G₁ G₀` has `3` linearly independent rows, nonzero
columns, and is triorthogonal, `M` is invertible, and `M * G` is triorthogonal, yet `M` is not
block upper-triangular. -/
theorem counterexample_matrix_form_without_row_perm :
    ∃ (G₁ : Matrix (Fin 2) (Fin 4) (ZMod 2))
      (G₀ : Matrix (Fin 1) (Fin 4) (ZMod 2))
      (M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) (ZMod 2)),
      IsOddRowMatrix G₁ ∧
      IsEvenRowMatrix G₀ ∧
      LinearIndependent (ZMod 2) (Matrix.fromRows G₁ G₀).row ∧
      (∀ j : Fin 4, (Matrix.fromRows G₁ G₀).col j ≠ 0) ∧
      IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀) ∧
      IsUnit M ∧
      IsTriorthogonalMatrix (M * Matrix.fromRows G₁ G₀) ∧
      ¬ ∃ (σ : Equiv.Perm (Fin 2)) (M₂ : Matrix (Fin 2) (Fin 1) (ZMod 2))
          (M₄ : Matrix (Fin 1) (Fin 1) (ZMod 2)),
          M = Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄ := by
  let G₁ : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
    Matrix.of ![ ![1, 0, 0, 0], ![0, 1, 0, 0] ]
  let G₀ : Matrix (Fin 1) (Fin 4) (ZMod 2) :=
    Matrix.of ![ ![0, 0, 1, 1] ]
  let τ : Equiv.Perm (Fin 2 ⊕ Fin 1) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  let M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) (ZMod 2) := τ.permMatrix (ZMod 2)
  have hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀) := by
    rw [isTriorthogonalMatrix_iff]
    decide
  refine ⟨G₁, G₀, M, ?_, ?_, ?_, ?_, hG, isUnit_permMatrix τ, ?_, ?_⟩
  · rw [isOddRowMatrix_iff]
    decide
  · rw [isEvenRowMatrix_iff]
    decide
  · rw [Fintype.linearIndependent_iff]
    have hdec : ∀ a : Fin 2 ⊕ Fin 1 → ZMod 2,
        (∑ u : Fin 2 ⊕ Fin 1, a u • (Matrix.fromRows G₁ G₀).row u) = 0 →
          ∀ u : Fin 2 ⊕ Fin 1, a u = 0 := by
      decide
    exact hdec
  · decide
  · have hsub : M * Matrix.fromRows G₁ G₀ = (Matrix.fromRows G₁ G₀).submatrix τ id :=
      PEquiv.toMatrix_toPEquiv_mul τ (Matrix.fromRows G₁ G₀)
    rw [hsub]
    exact hG.submatrix_row τ.injective
  · rintro ⟨σ, M₂, M₄, hM_eq⟩
    have hentry := congrFun (congrFun hM_eq (Sum.inr 0)) (Sum.inl 0)
    have hM_val : M (Sum.inr 0) (Sum.inl 0) = 1 := by decide
    rw [hM_val] at hentry
    simp at hentry

/-- Explicit negation of the unqualified literal reading of Theorem 3.9 (`T:matrix_form`) when
arbitrary row permutations are not factored out: there exist `k₁, k₀, n`, a split triorthogonal
matrix `G = Matrix.fromRows G₁ G₀`, and a nonsingular matrix `M` with `M * G` triorthogonal that is
not of block upper-triangular form. -/
theorem not_forall_isTriorthogonalMatrix_mul_blockUpper :
    ¬ ∀ (k₁ k₀ n : ℕ) (G₁ : Matrix (Fin k₁) (Fin n) (ZMod 2))
      (G₀ : Matrix (Fin k₀) (Fin n) (ZMod 2))
      (M : Matrix (Fin k₁ ⊕ Fin k₀) (Fin k₁ ⊕ Fin k₀) (ZMod 2)),
      IsOddRowMatrix G₁ →
      IsEvenRowMatrix G₀ →
      LinearIndependent (ZMod 2) (Matrix.fromRows G₁ G₀).row →
      IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀) →
      IsUnit M →
      IsTriorthogonalMatrix (M * Matrix.fromRows G₁ G₀) →
      ∃ (σ : Equiv.Perm (Fin k₁)) (M₂ : Matrix (Fin k₁) (Fin k₀) (ZMod 2))
        (M₄ : Matrix (Fin k₀) (Fin k₀) (ZMod 2)),
        M = Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄ := by
  intro h
  obtain ⟨G₁, G₀, M, hodd, heven, hli, _, hG, hM, hMG, hnot⟩ :=
    counterexample_matrix_form_without_row_perm
  exact hnot (h 2 1 4 G₁ G₀ M hodd heven hli hG hM hMG)

end MatrixEquivalence

/-! ### Non-triorthogonal generator matrices and uniqueness modulo the hull -/
section NonTriorthogonalGenerator

/-- A binary triorthogonal code can admit a full-rank generator matrix that is not a binary
triorthogonal matrix (`n = 3`, triorthogonal generator `![![1, 0, 0], ![0, 1, 1]]`,
non-triorthogonal generator `![![1, 0, 0], ![1, 1, 1]]`). -/
theorem exists_not_isTriorthogonalMatrix_generator :
    ∃ (C : LinearCode (ZMod 2) (Fin 3)) (G' : Matrix (Fin 2) (Fin 3) (ZMod 2)),
      IsTriorthogonalCode C ∧
      C.IsGeneratorMatrix G' ∧
      LinearIndependent (ZMod 2) G'.row ∧
      ¬ IsTriorthogonalMatrix G' := by
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![0, 1, 1]]
  let G' : Matrix (Fin 2) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![1, 1, 1]]
  let C : LinearCode (ZMod 2) (Fin 3) := G.generatedBy
  have hli_G : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [Fin.sum_univ_two] at ha
    have h0 : a 0 = 0 := by
      have h := congrFun ha 0
      change a 0 * 1 + a 1 * 0 = 0 at h
      simpa using h
    have h1 : a 1 = 0 := by
      have h := congrFun ha 1
      change a 0 * 0 + a 1 * 1 = 0 at h
      simpa using h
    fin_cases i
    · exact h0
    · exact h1
  have htri_G : IsTriorthogonalMatrix G := by
    rw [isTriorthogonalMatrix_iff]
    refine ⟨fun r₁ r₂ h12 ↦ ?_, fun r₁ r₂ r₃ h12 h13 h23 ↦ ?_⟩
    · fin_cases r₁ <;> fin_cases r₂
      · exact absurd rfl h12
      · change Even (hammingNorm (G.row 0 * G.row 1))
        have hnorm : hammingNorm (G.row 0 * G.row 1) = 0 := by decide
        rw [hnorm]; exact Even.zero
      · change Even (hammingNorm (G.row 1 * G.row 0))
        have hnorm : hammingNorm (G.row 1 * G.row 0) = 0 := by decide
        rw [hnorm]; exact Even.zero
      · exact absurd rfl h12
    · fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> contradiction
  have hC : IsTriorthogonalCode C :=
    isTriorthogonalCode_iff.mpr ⟨2, G, Matrix.isGeneratorMatrix_generatedBy G, hli_G, htri_G⟩
  have hgen_G' : C.IsGeneratorMatrix G' := by
    rw [LinearCode.isGeneratorMatrix_def]
    apply le_antisymm
    · rw [generatedBy_le_iff]
      intro r
      fin_cases r
      · exact Matrix.row_mem_generatedBy G 0
      · change G'.row 1 ∈ C
        have hsum : G'.row 1 = G.row 0 + G.row 1 := by decide
        rw [hsum]
        exact C.add_mem (Matrix.row_mem_generatedBy G 0) (Matrix.row_mem_generatedBy G 1)
    · rw [generatedBy_le_iff]
      intro r
      fin_cases r
      · exact Matrix.row_mem_generatedBy G' 0
      · change G.row 1 ∈ G'.generatedBy
        have hsum : G.row 1 = G'.row 0 + G'.row 1 := by decide
        rw [hsum]
        exact G'.generatedBy.add_mem (Matrix.row_mem_generatedBy G' 0)
          (Matrix.row_mem_generatedBy G' 1)
  have hli_G' : LinearIndependent (ZMod 2) G'.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [Fin.sum_univ_two] at ha
    have ha1 : a 1 = 0 := by
      have h1 := congrFun ha 1
      change a 0 * 0 + a 1 * 1 = 0 at h1
      simpa using h1
    have ha0 : a 0 = 0 := by
      have h0 := congrFun ha 0
      change a 0 * 1 + a 1 * 1 = 0 at h0
      simpa [ha1] using h0
    fin_cases i
    · exact ha0
    · exact ha1
  have hnot_tri_G' : ¬ IsTriorthogonalMatrix G' := by
    intro htri
    have heven := htri.even_pair (show (0 : Fin 2) ≠ 1 by decide)
    have hnorm : hammingNorm (G'.row 0 * G'.row 1) = 1 := by decide
    rw [hnorm] at heven
    exact absurd heven (by decide)
  exact ⟨C, G', hC, hgen_G', hli_G', hnot_tri_G'⟩

/-- Uniqueness of odd-weight rows of a split triorthogonal basis modulo `C.hull`: if
`Matrix.fromRows G₁ G₀` and `Matrix.fromRows G₁' G₀'` are two full-rank split triorthogonal
generator matrices of `C` on the same row-block index types, then up to a permutation `σ` of the
odd rows, `G₁'.row i - G₁.row (σ i) ∈ C.hull` for every `i`. -/
theorem triorthogonal_oddRows_unique_mod_hull {m₁ m₀ ι : Type*}
    [Fintype m₁] [Fintype m₀] [Fintype ι]
    {C : LinearCode (ZMod 2) ι}
    {G₁ G₁' : Matrix m₁ ι (ZMod 2)} {G₀ G₀' : Matrix m₀ ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix (Matrix.fromRows G₁ G₀))
    (hli : LinearIndependent (ZMod 2) (Matrix.fromRows G₁ G₀).row)
    (hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀))
    (hodd : IsOddRowMatrix G₁) (heven : IsEvenRowMatrix G₀)
    (hgen' : C.IsGeneratorMatrix (Matrix.fromRows G₁' G₀'))
    (hli' : LinearIndependent (ZMod 2) (Matrix.fromRows G₁' G₀').row)
    (hG' : IsTriorthogonalMatrix (Matrix.fromRows G₁' G₀'))
    (hodd' : IsOddRowMatrix G₁') (heven' : IsEvenRowMatrix G₀') :
    ∃ σ : Equiv.Perm m₁, ∀ i : m₁, G₁'.row i - G₁.row (σ i) ∈ C.hull := by
  classical
  set G := Matrix.fromRows G₁ G₀
  set G' := Matrix.fromRows G₁' G₀'
  let enc := hgen.encodingEquiv hli
  let enc' := hgen'.encodingEquiv hli'
  let e : (m₁ ⊕ m₀ → ZMod 2) ≃ₗ[ZMod 2] (m₁ ⊕ m₀ → ZMod 2) := enc'.trans enc.symm
  let M : Matrix (m₁ ⊕ m₀) (m₁ ⊕ m₀) (ZMod 2) :=
    Matrix.of fun r ↦ e (Pi.single r 1)
  let N : Matrix (m₁ ⊕ m₀) (m₁ ⊕ m₀) (ZMod 2) :=
    Matrix.of fun r ↦ e.symm (Pi.single r 1)
  have hsum_single : ∀ a : m₁ ⊕ m₀ → ZMod 2,
      (∑ r : m₁ ⊕ m₀, a r • (Pi.single r 1 : m₁ ⊕ m₀ → ZMod 2)) = a := by
    intro a
    ext s
    rw [Finset.sum_apply, Finset.sum_eq_single s]
    · simp
    · intro r _ hrs
      simp [Pi.single_eq_of_ne hrs.symm]
    · intro hmem
      exact absurd (Finset.mem_univ s) hmem
  have hvec_esym : ∀ a : m₁ ⊕ m₀ → ZMod 2, a ᵥ* N = e.symm a := by
    intro a
    calc
      a ᵥ* N = ∑ r : m₁ ⊕ m₀, a r • e.symm (Pi.single r 1) := by
        rw [vecMul_eq_sum]; rfl
      _ = ∑ r : m₁ ⊕ m₀, e.symm (a r • Pi.single r 1) := by
        refine Finset.sum_congr rfl fun r _ ↦ (e.symm.map_smul _ _).symm
      _ = e.symm (∑ r : m₁ ⊕ m₀, a r • Pi.single r 1) := (map_sum e.symm _ _).symm
      _ = e.symm a := by rw [hsum_single]
  have hMN : M * N = 1 := by
    ext r s
    have hrow : (M.row r ᵥ* N) s = (Pi.single r (1 : ZMod 2) : m₁ ⊕ m₀ → ZMod 2) s := by
      rw [hvec_esym]
      change (e.symm (e (Pi.single r 1))) s = _
      simp
    simpa [vecMul, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
      using hrow
  have hM_unit : IsUnit M := IsUnit.of_mul_eq_one N hMN
  have hMG : M * G = G' := by
    ext r c
    have h1 : (M.row r ᵥ* G) = G'.row r := by
      change e (Pi.single r 1) ᵥ* G = G'.row r
      have henc : (enc (e (Pi.single r 1)) : ι → ZMod 2) =
          (enc' (Pi.single r 1) : ι → ZMod 2) :=
        congrArg Subtype.val (enc.apply_symm_apply (enc' (Pi.single r 1)))
      rw [hgen.coe_encodingEquiv_apply hli, hgen'.coe_encodingEquiv_apply hli'] at henc
      have hsingle : (Pi.single r (1 : ZMod 2) : m₁ ⊕ m₀ → ZMod 2) ᵥ* G' = G'.row r := by
        ext j
        simp only [vecMul, dotProduct]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr
          simp [Pi.single_eq_of_ne hsr]
        · intro hmem
          exact absurd (Finset.mem_univ r) hmem
      rwa [hsingle] at henc
    change (M * G).row r c = G'.row r c
    rw [row_mul_eq_vecMul, h1]
  have hpres :
      IsTriorthogonalMatrix (M * G) ∧
      IsOddRowMatrix ((M * G).submatrix Sum.inl id) ∧
      IsEvenRowMatrix ((M * G).submatrix Sum.inr id) := by
    rw [hMG]
    exact ⟨hG', hodd', heven'⟩
  obtain ⟨σ, M₂, M₄, _, hM_eq⟩ :=
    (isTriorthogonalMatrix_mul_iff_blockPreserving hG hodd heven hM_unit).mp hpres
  have htop_eq : G₁' = σ.permMatrix (ZMod 2) * G₁ + M₂ * G₀ := by
    have hblocks : Matrix.fromRows G₁' G₀' =
        Matrix.fromRows (σ.permMatrix (ZMod 2) * G₁ + M₂ * G₀) (M₄ * G₀) := by
      calc
        Matrix.fromRows G₁' G₀' = M * G := hMG.symm
        _ = Matrix.fromBlocks (σ.permMatrix (ZMod 2)) M₂ 0 M₄ * Matrix.fromRows G₁ G₀ := by
          rw [hM_eq]
        _ = Matrix.fromRows (σ.permMatrix (ZMod 2) * G₁ + M₂ * G₀) (M₄ * G₀) := by
          rw [fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add]
    ext i c
    exact congrFun (congrFun hblocks (Sum.inl i)) c
  obtain ⟨hhull_eq, _⟩ := split_evenRows_properties hG hodd heven
  rw [(LinearCode.isGeneratorMatrix_def C G).mp hgen] at hhull_eq
  refine ⟨σ, fun i ↦ ?_⟩
  have hperm_row : (σ.permMatrix (ZMod 2) * G₁).row i = G₁.row (σ i) := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    rfl
  have hsub : G₁'.row i - G₁.row (σ i) = (M₂ * G₀).row i := by
    ext c
    have hc := congrFun (congrFun htop_eq i) c
    have hp := congrFun hperm_row c
    change G₁' i c - G₁ (σ i) c = (M₂ * G₀) i c
    change G₁' i c = (σ.permMatrix (ZMod 2) * G₁) i c + (M₂ * G₀) i c at hc
    change (σ.permMatrix (ZMod 2) * G₁) i c = G₁ (σ i) c at hp
    rw [hc, hp, add_sub_cancel_left]
  rw [hsub, ← hhull_eq, row_mul_eq_vecMul]
  exact mem_generatedBy_iff.mpr ⟨M₂.row i, rfl⟩

/-- Uniqueness of odd-weight rows modulo `C.hull` across arbitrary finite row-block index types:
any two full-rank split triorthogonal generator matrices `Matrix.fromRows G₁ G₀` and
`Matrix.fromRows G₁' G₀'` of `C` automatically have bijective even-row and odd-row index sets and
satisfy `G₁'.row i - G₁.row (σ i) ∈ C.hull` for a bijection `σ : m₁' ≃ m₁`. -/
theorem triorthogonal_oddRows_unique_mod_hull_equiv {m₁ m₀ m₁' m₀' ι : Type*}
    [Fintype m₁] [Fintype m₀] [Fintype m₁'] [Fintype m₀'] [Fintype ι]
    {C : LinearCode (ZMod 2) ι}
    {G₁ : Matrix m₁ ι (ZMod 2)} {G₀ : Matrix m₀ ι (ZMod 2)}
    {G₁' : Matrix m₁' ι (ZMod 2)} {G₀' : Matrix m₀' ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix (Matrix.fromRows G₁ G₀))
    (hli : LinearIndependent (ZMod 2) (Matrix.fromRows G₁ G₀).row)
    (hG : IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀))
    (hodd : IsOddRowMatrix G₁) (heven : IsEvenRowMatrix G₀)
    (hgen' : C.IsGeneratorMatrix (Matrix.fromRows G₁' G₀'))
    (hli' : LinearIndependent (ZMod 2) (Matrix.fromRows G₁' G₀').row)
    (hG' : IsTriorthogonalMatrix (Matrix.fromRows G₁' G₀'))
    (hodd' : IsOddRowMatrix G₁') (heven' : IsEvenRowMatrix G₀') :
    Nonempty (m₀' ≃ m₀) ∧
    ∃ σ : m₁' ≃ m₁, ∀ i : m₁', G₁'.row i - G₁.row (σ i) ∈ C.hull := by
  have hhull₀ : G₀.generatedBy = C.hull := by
    have h := (split_evenRows_properties hG hodd heven).1
    rwa [(LinearCode.isGeneratorMatrix_def C _).mp hgen] at h
  have hhull₀' : G₀'.generatedBy = C.hull := by
    have h := (split_evenRows_properties hG' hodd' heven').1
    rwa [(LinearCode.isGeneratorMatrix_def C _).mp hgen'] at h
  have hli₀ : LinearIndependent (ZMod 2) G₀.row :=
    hli.comp Sum.inr Sum.inr_injective
  have hli₀' : LinearIndependent (ZMod 2) G₀'.row :=
    hli'.comp Sum.inr Sum.inr_injective
  have hcard₀ : Fintype.card m₀ = Module.finrank (ZMod 2) C.hull := by
    rw [← hhull₀]
    exact LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₀) hli₀
  have hcard₀' : Fintype.card m₀' = Module.finrank (ZMod 2) C.hull := by
    rw [← hhull₀']
    exact LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₀') hli₀'
  have hcard_tot := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hgen hli
  have hcard_tot' :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hgen' hli'
  rw [Fintype.card_sum] at hcard_tot hcard_tot'
  have hcard₁ : Fintype.card m₁ = Fintype.card m₁' := by omega
  let e₀ : m₀ ≃ m₀' := Fintype.equivOfCardEq (hcard₀.trans hcard₀'.symm)
  let e₁ : m₁ ≃ m₁' := Fintype.equivOfCardEq hcard₁
  let f : m₁ ⊕ m₀ ≃ m₁' ⊕ m₀' := Equiv.sumCongr e₁ e₀
  have hfrom : Matrix.fromRows (G₁'.submatrix e₁ id) (G₀'.submatrix e₀ id) =
      (Matrix.fromRows G₁' G₀').submatrix f id := by
    ext (i | j) c <;> rfl
  have hgen'' :
      C.IsGeneratorMatrix (Matrix.fromRows (G₁'.submatrix e₁ id) (G₀'.submatrix e₀ id)) := by
    rw [hfrom, LinearCode.isGeneratorMatrix_def] at *
    rw [← hgen']
    apply le_antisymm
    · rw [generatedBy_le_iff]
      intro u
      exact Matrix.row_mem_generatedBy (Matrix.fromRows G₁' G₀') (f u)
    · rw [generatedBy_le_iff]
      intro u
      have hrow_eq : ((Matrix.fromRows G₁' G₀').submatrix f id).row (f.symm u) =
          (Matrix.fromRows G₁' G₀').row u := by
        ext c
        change (Matrix.fromRows G₁' G₀') (f (f.symm u)) c = (Matrix.fromRows G₁' G₀') u c
        rw [f.apply_symm_apply]
      rw [← hrow_eq]
      exact Matrix.row_mem_generatedBy _ (f.symm u)
  have hli'' :
      LinearIndependent (ZMod 2)
        (Matrix.fromRows (G₁'.submatrix e₁ id) (G₀'.submatrix e₀ id)).row := by
    rw [hfrom]
    exact hli'.comp f f.injective
  have hG'' :
      IsTriorthogonalMatrix (Matrix.fromRows (G₁'.submatrix e₁ id) (G₀'.submatrix e₀ id)) := by
    rw [hfrom]
    exact hG'.submatrix_row f.injective
  have hodd'' : IsOddRowMatrix (G₁'.submatrix e₁ id) :=
    isOddRowMatrix_iff.mpr fun i ↦ isOddRowMatrix_iff.mp hodd' (e₁ i)
  have heven'' : IsEvenRowMatrix (G₀'.submatrix e₀ id) :=
    isEvenRowMatrix_iff.mpr fun j ↦ isEvenRowMatrix_iff.mp heven' (e₀ j)
  obtain ⟨σ₀, hσ₀⟩ :=
    triorthogonal_oddRows_unique_mod_hull hgen hli hG hodd heven hgen'' hli'' hG'' hodd'' heven''
  refine ⟨⟨e₀.symm⟩, e₁.symm.trans σ₀, fun i' ↦ ?_⟩
  have hrow : (G₁'.submatrix e₁ id).row (e₁.symm i') = G₁'.row i' := by
    ext c
    simp [Matrix.row_apply]
  simpa [Equiv.trans_apply, hrow] using hσ₀ (e₁.symm i')

end NonTriorthogonalGenerator

/-! ### Quantum triorthogonal code parameters and stabilizers -/
section QuantumTriorthogonalParameters

variable {ι : Type*} [Fintype ι]

/-- Extended-natural quantum parameters of `cssStabilizerCode C C.hull`: for any binary
triorthogonal code `C`, `Q(C, C.hull)` has Hilbert-space dimension `2 ^ (dim C - dim C.hull)` and
extended minimum distance at least `d_∞(C ⊔ C^⊥)`. -/
theorem triorthogonal_cssStabilizerCode_parameters_enat {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) :
    Module.finrank ℂ (cssStabilizerCode C C.hull) =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) C.hull) ∧
    Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      cssDistENat C C.hull := by
  refine ⟨finrank_cssStabilizerCode (hull_le_left C), ?_⟩
  rw [← Submodule.euclideanDual_hull C]
  exact (prop_CSST_params_enat hC.isCSSTPair_hull).2

/-- Natural-number quantum parameters of `cssStabilizerCode C C.hull` when `C.hull < C`:
`Q(C, C.hull)` has Hilbert-space dimension `2 ^ (dim C - dim C.hull)` and minimum distance at
least `d(C ⊔ C^⊥)`. -/
theorem triorthogonal_cssStabilizerCode_parameters {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) (hlt : C.hull < C) :
    Module.finrank ℂ (cssStabilizerCode C C.hull) =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) C.hull) ∧
    Set.hammingMinDist ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      cssDist C C.hull := by
  refine ⟨finrank_cssStabilizerCode (hull_le_left C), ?_⟩
  rw [← Submodule.euclideanDual_hull C]
  exact (prop_CSST_params hC.isCSSTPair_hull hlt).2

private lemma cosetIndicator_mem_cssStabilizerCode (C : LinearCode (ZMod 2) ι)
    {x : ι → ZMod 2} (hx : x ∈ C) :
    let ψ : EuclideanSpace ℂ (ι → ZMod 2) :=
      by classical exact (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦
        if v - x ∈ C.hull then 1 else 0
    ψ ∈ cssStabilizerCode C C.hull := by
  classical
  intro ψ
  rw [mem_cssStabilizerCode]
  constructor
  · intro a ha
    ext v
    simp only [pauliXOn_apply]
    change (if v + a - x ∈ C.hull then (1 : ℂ) else 0) =
      if v - x ∈ C.hull then 1 else 0
    have hiff : v + a - x ∈ C.hull ↔ v - x ∈ C.hull := by
      have heq : v + a - x = (v - x) + a := by ring
      rw [heq]
      exact ⟨fun h ↦ by simpa using C.hull.sub_mem h ha, fun h ↦ C.hull.add_mem h ha⟩
    by_cases hv : v - x ∈ C.hull
    · simp [hv, hiff.mpr hv]
    · simp [hv, mt hiff.mp hv]
  · intro b hb
    ext v
    simp only [pauliZOn_apply]
    change ((-1 : ℂ) ^ (b ⬝ᵥ v).val) * (if v - x ∈ C.hull then (1 : ℂ) else 0) =
      if v - x ∈ C.hull then 1 else 0
    by_cases hv : v - x ∈ C.hull
    · have hvC : v ∈ C := by
        have hsum : (v - x) + x = v := sub_add_cancel v x
        rw [← hsum]
        exact C.add_mem (hull_le_left C hv) hx
      have hbv : b ⬝ᵥ v = 0 := (mem_euclideanDual'.mp hb) v hvC
      simp [hv, hbv]
    · simp [hv]

/-- Exact Pauli stabilizer characterization of `cssStabilizerCode C C.hull`: the `X`-stabilizers
are precisely `C.hull` and the `Z`-stabilizers are precisely `C^⊥`. -/
theorem triorthogonal_cssStabilizerCode_stabilizers (C : LinearCode (ZMod 2) ι) :
    (∀ a : ι → ZMod 2,
      (∀ ψ ∈ cssStabilizerCode C C.hull, pauliXOn a ψ = ψ) ↔ a ∈ C.hull) ∧
    (∀ b : ι → ZMod 2,
      (∀ ψ ∈ cssStabilizerCode C C.hull, pauliZOn b ψ = ψ) ↔ b ∈ C.euclideanDual) := by
  classical
  constructor
  · intro a
    constructor
    · intro hstab
      let ψ₀ : EuclideanSpace ℂ (ι → ZMod 2) :=
        (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦
          if v - 0 ∈ C.hull then 1 else 0
      have hψ₀ : ψ₀ ∈ cssStabilizerCode C C.hull :=
        cosetIndicator_mem_cssStabilizerCode C C.zero_mem
      have hev := congrFun (congrArg (⇑) (hstab ψ₀ hψ₀)) 0
      simp only [pauliXOn_apply, zero_add] at hev
      change (if a - 0 ∈ C.hull then (1 : ℂ) else 0) =
        if (0 : ι → ZMod 2) - 0 ∈ C.hull then 1 else 0 at hev
      simp only [sub_zero, C.hull.zero_mem, ↓reduceIte] at hev
      by_contra ha
      simp [ha] at hev
    · intro ha ψ hψ
      exact (mem_cssStabilizerCode.mp hψ).1 a ha
  · intro b
    constructor
    · intro hstab
      rw [mem_euclideanDual']
      intro x hx
      let ψx : EuclideanSpace ℂ (ι → ZMod 2) :=
        (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm fun v ↦
          if v - x ∈ C.hull then 1 else 0
      have hψx : ψx ∈ cssStabilizerCode C C.hull :=
        cosetIndicator_mem_cssStabilizerCode C hx
      have hev := congrFun (congrArg (⇑) (hstab ψx hψx)) x
      simp only [pauliZOn_apply] at hev
      change ((-1 : ℂ) ^ (b ⬝ᵥ x).val) * (if x - x ∈ C.hull then (1 : ℂ) else 0) =
        if x - x ∈ C.hull then 1 else 0 at hev
      simp only [sub_self, C.hull.zero_mem, ↓reduceIte, mul_one] at hev
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (b ⬝ᵥ x) with h0 | h1
      · exact h0
      · rw [h1, ZMod.val_one, pow_one] at hev
        norm_num at hev
    · intro hb ψ hψ
      exact (mem_cssStabilizerCode.mp hψ).2 b hb

/-- Generator-matrix independence of `quantumTriorthogonalCode`: any two triorthogonal generator
matrices `G₁` and `G₂` of the same binary linear code `C` define the same even-row hull `C.hull`
and the same quantum triorthogonal code `quantumTriorthogonalCode C`. -/
theorem quantumTriorthogonalCode_eq_of_isGeneratorMatrix {ρ₁ ρ₂ : Type*}
    [Fintype ρ₁] [Fintype ρ₂]
    {C : LinearCode (ZMod 2) ι}
    {G₁ : Matrix ρ₁ ι (ZMod 2)} {G₂ : Matrix ρ₂ ι (ZMod 2)}
    (hgen₁ : C.IsGeneratorMatrix G₁) (hG₁ : IsTriorthogonalMatrix G₁)
    (hgen₂ : C.IsGeneratorMatrix G₂) (hG₂ : IsTriorthogonalMatrix G₂) :
    (G₁.submatrix (Subtype.val : {r : ρ₁ // Even (hammingNorm (G₁.row r))} → ρ₁) id).generatedBy =
      C.hull ∧
    (G₂.submatrix (Subtype.val : {r : ρ₂ // Even (hammingNorm (G₂.row r))} → ρ₂) id).generatedBy =
      C.hull ∧
    quantumTriorthogonalCode G₁.generatedBy = quantumTriorthogonalCode C ∧
    quantumTriorthogonalCode G₂.generatedBy = quantumTriorthogonalCode C := by
  refine ⟨hG₁.generatedBy_evenRows_eq_hull hgen₁, hG₂.generatedBy_evenRows_eq_hull hgen₂, ?_, ?_⟩
  · rw [(LinearCode.isGeneratorMatrix_def C G₁).mp hgen₁]
  · rw [(LinearCode.isGeneratorMatrix_def C G₂).mp hgen₂]

/-- Extended-natural quantum parameters of `quantumTriorthogonalCode C`: for any binary
triorthogonal code `C`, `dim_ℂ Q(C, C.hull) = 2 ^ (dim C - dim C.hull)` and
`d_∞(C ⊔ C^⊥) ≤ cssDistENat C C.hull`. -/
theorem quantumTriorthogonalCode_parameters_enat {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) :
    Module.finrank ℂ (quantumTriorthogonalCode C) =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) C.hull) ∧
    Set.hammingMinDistENat ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      cssDistENat C C.hull := by
  rw [quantumTriorthogonalCode_def]
  exact triorthogonal_cssStabilizerCode_parameters_enat hC

/-- Natural-number quantum parameters of `quantumTriorthogonalCode C` when `C.hull < C`:
`dim_ℂ Q(C, C.hull) = 2 ^ (dim C - dim C.hull)` and `d(C ⊔ C^⊥) ≤ cssDist C C.hull`. -/
theorem quantumTriorthogonalCode_parameters {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) (hlt : C.hull < C) :
    Module.finrank ℂ (quantumTriorthogonalCode C) =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) C.hull) ∧
    Set.hammingMinDist ((C ⊔ C.euclideanDual : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2)) ≤
      cssDist C C.hull := by
  rw [quantumTriorthogonalCode_def]
  exact triorthogonal_cssStabilizerCode_parameters hC hlt

/-- Exact Pauli stabilizer characterization of `quantumTriorthogonalCode C`: the `X`-stabilizers
are `C.hull` and the `Z`-stabilizers are `C.euclideanDual`. -/
theorem quantumTriorthogonalCode_stabilizers (C : LinearCode (ZMod 2) ι) :
    (∀ a : ι → ZMod 2,
      (∀ ψ ∈ quantumTriorthogonalCode C, pauliXOn a ψ = ψ) ↔ a ∈ C.hull) ∧
    (∀ b : ι → ZMod 2,
      (∀ ψ ∈ quantumTriorthogonalCode C, pauliZOn b ψ = ψ) ↔ b ∈ C.euclideanDual) := by
  rw [quantumTriorthogonalCode_def]
  exact triorthogonal_cssStabilizerCode_stabilizers C

end QuantumTriorthogonalParameters

end Papers.arxiv_2408_02916
