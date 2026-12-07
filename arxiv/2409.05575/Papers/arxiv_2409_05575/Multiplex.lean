module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Communication in Multiplex Transportation Networks", arXiv:2409.05575,
   https://arxiv.org/abs/2409.05575. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Multiplex Network Matrices, Supra-Adjacency Irreducibility, and Single-Layer Reduction

This module formalizes the foundational matrix constructions for multiplex networks, the
irreducibility preservation theorem for the supra-adjacency matrix, and the single-layer (`L = 1`)
specialization from Sections 1, 2, and 5.1 of Silvia Noschese and Lothar Reichel,
*Communication in Multiplex Transportation Networks* (`arXiv:2409.05575`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2409_05575.aggMatrix`: the aggregated adjacency matrix `A⁺ = ∑ ℓ, A ℓ` with
  nonnegativity, transposition, and symmetry API.
* `Papers.arxiv_2409_05575.blockDiagMatrix`: the block-diagonal intra-layer matrix
  `blkdiag[A⁽¹⁾, …, A⁽ᴸ⁾]` indexed on `Fin L × Fin N`, shown equal to
  `(Matrix.blockDiagonal A).submatrix Prod.swap Prod.swap`.
* `Papers.arxiv_2409_05575.interLayerMatrix`: the inter-layer coupling matrix
  `γ • ((of fun _ _ ↦ 1) ⊗ₖ 1 - 1)` with entrywise characterization, nonnegativity, and symmetry.
* `Papers.arxiv_2409_05575.supraAdj`: the supra-adjacency matrix
  `B(γ) = blockDiagMatrix A + interLayerMatrix N L γ` with entrywise characterization,
  nonnegativity, transposition, and symmetry.
* `Papers.arxiv_2409_05575.isIrreducible_supraAdj`: if `A` is entrywise nonnegative, `γ > 0`,
  and `aggMatrix A` is irreducible, then `supraAdj A γ` is irreducible.
* `Papers.arxiv_2409_05575.finOneProdEquiv`,
  `Papers.arxiv_2409_05575.aggMatrix_finOne`,
  `Papers.arxiv_2409_05575.interLayerMatrix_finOne`,
  `Papers.arxiv_2409_05575.blockDiagMatrix_finOne_submatrix`,
  `Papers.arxiv_2409_05575.supraAdj_finOne_submatrix`,
  `Papers.arxiv_2409_05575.mem_supportPattern_aggMatrix_iff`,
  `Papers.arxiv_2409_05575.mem_supportPattern_blockDiagMatrix_iff`, and single-layer support
  equivalences.

## Source correspondence

* Section 1 (lines 137–174 of `main.tex`, eq. `Bgamma`):
  `aggMatrix`, `blockDiagMatrix`, `interLayerMatrix`, `supraAdj`, symmetry and nonnegativity.
* Section 2 (lines 327–340 of `main.tex`):
  `isIrreducible_supraAdj`, `mem_supportPattern_aggMatrix_iff`,
  `mem_supportPattern_blockDiagMatrix_iff`, `supportPattern_aggMatrix_eq_iUnion`.
* Section 5.1 (lines 770–773 of `main.tex`):
  `finOneProdEquiv`, `aggMatrix_finOne`, `interLayerMatrix_finOne`,
  `blockDiagMatrix_finOne_submatrix`, `supraAdj_finOne_submatrix`, and the `L = 1` `supportPattern`
  and `sparsitySubmodule` equivalences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_05575

open scoped Kronecker Matrix

/-! ### 1. Multiplex adjacency, block-diagonal, inter-layer, and supra-adjacency matrices -/

section MultiplexMatrices

/-- The aggregated adjacency matrix `A⁺ = ∑ ℓ, A ℓ` of an `L`-layer multiplex network on `N`
vertices. -/
def aggMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ ℓ : Fin L, A ℓ

/-- Definitional unfolding of `aggMatrix`. -/
theorem aggMatrix_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    aggMatrix A = ∑ ℓ : Fin L, A ℓ := by rfl

/-- Entrywise formula for the aggregated matrix `aggMatrix A`. -/
@[simp, grind =]
theorem aggMatrix_apply {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    aggMatrix A i j = ∑ ℓ : Fin L, A ℓ i j := by
  rw [aggMatrix_def, Matrix.sum_apply]

/-- If every layer matrix `A ℓ` is entrywise nonnegative, so is `aggMatrix A`. -/
theorem aggMatrix_nonneg {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (i j : Fin N) :
    0 ≤ aggMatrix A i j := by
  rw [aggMatrix_apply]
  exact Finset.sum_nonneg fun ℓ _ ↦ hA ℓ i j

/-- Transposition commutes with layer aggregation. -/
theorem aggMatrix_transpose {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    (aggMatrix A)ᵀ = aggMatrix fun ℓ ↦ (A ℓ)ᵀ := by
  ext i j
  simp

/-- If every layer matrix `A ℓ` is symmetric, then `aggMatrix A` is symmetric. -/
theorem aggMatrix_isSymm {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ ℓ, (A ℓ).IsSymm) : (aggMatrix A).IsSymm := by
  rw [Matrix.IsSymm, aggMatrix_transpose]
  congr 1
  exact funext fun ℓ ↦ (hA ℓ).eq

/-- The block-diagonal intra-layer adjacency matrix `blkdiag[A⁽¹⁾, …, A⁽ᴸ⁾]` indexed on
`Fin L × Fin N`, reordered from `Matrix.blockDiagonal` so the layer index comes first. -/
def blockDiagMatrix {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
  (Matrix.blockDiagonal A).submatrix Prod.swap Prod.swap

/-- Definitional unfolding of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    blockDiagMatrix A = (Matrix.blockDiagonal A).submatrix Prod.swap Prod.swap := by rfl

/-- Entrywise formula for `blockDiagMatrix A`: `A p.1 p.2 q.2` on diagonal layer blocks `p.1 = q.1`
and `0` on off-diagonal layer blocks. -/
@[simp, grind =]
theorem blockDiagMatrix_apply {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (p q : Fin L × Fin N) :
    blockDiagMatrix A p q = if p.1 = q.1 then A p.1 p.2 q.2 else 0 := by rfl

/-- Explicit `Matrix.of` form of `blockDiagMatrix A`. -/
theorem blockDiagMatrix_eq_of {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    blockDiagMatrix A = Matrix.of fun p q ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0 := by
  ext p q
  simp

/-- If every layer matrix `A ℓ` is entrywise nonnegative, so is `blockDiagMatrix A`. -/
theorem blockDiagMatrix_nonneg {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (p q : Fin L × Fin N) :
    0 ≤ blockDiagMatrix A p q := by
  rw [blockDiagMatrix_apply]
  split_ifs
  · exact hA p.1 p.2 q.2
  · exact le_rfl

/-- Transposition acts blockwise on `blockDiagMatrix A`. -/
theorem blockDiagMatrix_transpose {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    (blockDiagMatrix A)ᵀ = blockDiagMatrix fun ℓ ↦ (A ℓ)ᵀ := by
  ext ⟨ℓ₁, i⟩ ⟨ℓ₂, j⟩
  simp only [Matrix.transpose_apply, blockDiagMatrix_apply]
  by_cases h : ℓ₁ = ℓ₂
  · subst h; simp
  · have h' : ℓ₂ ≠ ℓ₁ := fun hqp ↦ h hqp.symm
    simp [h, h']

/-- If every layer matrix `A ℓ` is symmetric, then `blockDiagMatrix A` is symmetric. -/
theorem blockDiagMatrix_isSymm {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ ℓ, (A ℓ).IsSymm) : (blockDiagMatrix A).IsSymm := by
  rw [Matrix.IsSymm, blockDiagMatrix_transpose]
  congr 1
  exact funext fun ℓ ↦ (hA ℓ).eq

/-- `blockDiagMatrix A` is symmetric if and only if every layer matrix `A ℓ` is symmetric. -/
theorem blockDiagMatrix_isSymm_iff {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} :
    (blockDiagMatrix A).IsSymm ↔ ∀ ℓ, (A ℓ).IsSymm := by
  refine ⟨fun h ℓ ↦ ?_, blockDiagMatrix_isSymm⟩
  ext i j
  have hij := h.apply (ℓ, i) (ℓ, j)
  simpa using hij

/-- The inter-layer coupling matrix `γ • ((1_L 1_Lᵀ) ⊗ₖ I_N - I_{NL})` with weight `γ` between
distinct copies `(ℓ₁, i)` and `(ℓ₂, i)` (`ℓ₁ ≠ ℓ₂`) of the same vertex. -/
def interLayerMatrix (N L : ℕ) (γ : ℝ) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
  γ • ((Matrix.of (fun _ _ : Fin L ↦ (1 : ℝ))) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) - 1)

/-- Definitional unfolding of `interLayerMatrix`. -/
theorem interLayerMatrix_def (N L : ℕ) (γ : ℝ) :
    interLayerMatrix N L γ =
      γ • ((Matrix.of (fun _ _ : Fin L ↦ (1 : ℝ))) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) - 1) := by
  rfl

/-- Entrywise formula for `interLayerMatrix N L γ`: equals `γ` when `p.1 ≠ q.1 ∧ p.2 = q.2`,
and `0` otherwise. -/
@[simp, grind =]
theorem interLayerMatrix_apply (N L : ℕ) (γ : ℝ) (p q : Fin L × Fin N) :
    interLayerMatrix N L γ p q = if p.1 ≠ q.1 ∧ p.2 = q.2 then γ else 0 := by
  simp only [interLayerMatrix_def, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    simp [hpq]
  · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
    simp [h2, hpq]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, h2, hpq]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h2, hpq]

/-- If `0 ≤ γ`, then `interLayerMatrix N L γ` is entrywise nonnegative. -/
theorem interLayerMatrix_nonneg (N L : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (p q : Fin L × Fin N) :
    0 ≤ interLayerMatrix N L γ p q := by
  rw [interLayerMatrix_apply]
  split_ifs
  · exact hγ
  · exact le_rfl

/-- `interLayerMatrix N L γ` is invariant under transposition. -/
theorem interLayerMatrix_transpose (N L : ℕ) (γ : ℝ) :
    (interLayerMatrix N L γ)ᵀ = interLayerMatrix N L γ := by
  ext p q
  simp only [Matrix.transpose_apply, interLayerMatrix_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, eq_comm]

/-- `interLayerMatrix N L γ` is symmetric for every coupling weight `γ`. -/
theorem interLayerMatrix_isSymm (N L : ℕ) (γ : ℝ) :
    (interLayerMatrix N L γ).IsSymm :=
  interLayerMatrix_transpose N L γ

/-- The supra-adjacency matrix `B(γ) = blockDiagMatrix A + interLayerMatrix N L γ` of an
`L`-layer multiplex network with `N` vertices and inter-layer coupling weight `γ`. -/
def supraAdj {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
  blockDiagMatrix A + interLayerMatrix N L γ

/-- Definitional unfolding of `supraAdj`. -/
theorem supraAdj_def {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    supraAdj A γ = blockDiagMatrix A + interLayerMatrix N L γ := by rfl

/-- Entrywise formula for `supraAdj A γ`: equals `A p.1 p.2 q.2` on intra-layer pairs
`p.1 = q.1`, `γ` on inter-layer pairs `p.1 ≠ q.1` with `p.2 = q.2`, and `0` otherwise. -/
@[simp, grind =]
theorem supraAdj_apply {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (p q : Fin L × Fin N) :
    supraAdj A γ p q = if p.1 = q.1 then A p.1 p.2 q.2 else if p.2 = q.2 then γ else 0 := by
  rw [supraAdj_def, Matrix.add_apply, blockDiagMatrix_apply, interLayerMatrix_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-- Additive entrywise expansion of `supraAdj A γ`. -/
theorem supraAdj_apply_eq_add {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (p q : Fin L × Fin N) :
    supraAdj A γ p q =
      (if p.1 = q.1 then A p.1 p.2 q.2 else 0) +
        (if p.1 ≠ q.1 ∧ p.2 = q.2 then γ else 0) := by
  rw [supraAdj_def, Matrix.add_apply, blockDiagMatrix_apply, interLayerMatrix_apply]

/-- Diagonal blocks of `supraAdj A γ` equal the individual layer matrices `A ℓ`. -/
theorem supraAdj_apply_same_layer {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (ℓ : Fin L) (i j : Fin N) :
    supraAdj A γ (ℓ, i) (ℓ, j) = A ℓ i j := by
  simp

/-- Off-diagonal blocks `ℓ₁ ≠ ℓ₂` of `supraAdj A γ` equal `γ • 1`. -/
theorem supraAdj_apply_diff_layer {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    {ℓ₁ ℓ₂ : Fin L} (hℓ : ℓ₁ ≠ ℓ₂) (i j : Fin N) :
    supraAdj A γ (ℓ₁, i) (ℓ₂, j) = γ * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  by_cases hij : i = j <;> simp [hℓ, hij, Matrix.one_apply]

/-- If every layer matrix `A ℓ` is entrywise nonnegative and `0 ≤ γ`, then `supraAdj A γ` is
entrywise nonnegative. -/
theorem supraAdj_nonneg {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 ≤ γ) (p q : Fin L × Fin N) :
    0 ≤ supraAdj A γ p q := by
  rw [supraAdj_def, Matrix.add_apply]
  exact add_nonneg (blockDiagMatrix_nonneg hA p q) (interLayerMatrix_nonneg N L hγ p q)

/-- Transposing `supraAdj A γ` transposes each layer matrix `A ℓ`. -/
theorem supraAdj_transpose {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    (supraAdj A γ)ᵀ = supraAdj (fun ℓ ↦ (A ℓ)ᵀ) γ := by
  rw [supraAdj_def, Matrix.transpose_add, blockDiagMatrix_transpose, interLayerMatrix_transpose,
    ← supraAdj_def]

/-- If every layer matrix `A ℓ` is symmetric, then `supraAdj A γ` is symmetric. -/
theorem supraAdj_isSymm {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA : ∀ ℓ, (A ℓ).IsSymm) : (supraAdj A γ).IsSymm := by
  rw [Matrix.IsSymm, supraAdj_transpose]
  congr 1
  exact funext fun ℓ ↦ (hA ℓ).eq

/-- `supraAdj A γ` is symmetric if and only if every layer matrix `A ℓ` is symmetric. -/
theorem supraAdj_isSymm_iff {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} :
    (supraAdj A γ).IsSymm ↔ ∀ ℓ, (A ℓ).IsSymm := by
  refine ⟨fun h ↦ ?_, supraAdj_isSymm⟩
  intro ℓ
  ext i j
  have hij := h.apply (ℓ, i) (ℓ, j)
  simpa using hij

end MultiplexMatrices

/-! ### 2. Irreducibility of the supra-adjacency matrix -/

section Irreducibility

private lemma exists_layerSwitchPath {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hγ : 0 < γ) (ℓ₁ ℓ₂ : Fin L) (u : Fin N) :
    Nonempty (@Quiver.Path (Fin L × Fin N) (supraAdj A γ).toQuiver (ℓ₁, u) (ℓ₂, u)) := by
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    exact ⟨@Quiver.Path.nil _ (supraAdj A γ).toQuiver _⟩
  · exact ⟨@Quiver.Hom.toPath _ (supraAdj A γ).toQuiver (ℓ₁, u) (ℓ₂, u)
      (PLift.up (by simpa [supraAdj_apply, hℓ] using hγ))⟩

private lemma exists_supraAdj_path_of_aggMatrix_path {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA_nn : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ)
    {i j : Fin N} (p : @Quiver.Path (Fin N) (aggMatrix A).toQuiver i j)
    (ℓ₁ ℓ₂ : Fin L) :
    ∃ q : @Quiver.Path (Fin L × Fin N) (supraAdj A γ).toQuiver (ℓ₁, i) (ℓ₂, j),
      @Quiver.Path.length _ (aggMatrix A).toQuiver _ _ p ≤
        @Quiver.Path.length _ (supraAdj A γ).toQuiver _ _ q := by
  let _ : Quiver (Fin N) := (aggMatrix A).toQuiver
  let _ : Quiver (Fin L × Fin N) := (supraAdj A γ).toQuiver
  induction p generalizing ℓ₂ with
  | nil =>
    obtain ⟨q⟩ := exists_layerSwitchPath (A := A) hγ ℓ₁ ℓ₂ i
    exact ⟨q, Nat.zero_le _⟩
  | @cons b c p' e ih =>
    have hsum : 0 < ∑ ℓ : Fin L, A ℓ b c := by
      simpa [aggMatrix_apply] using e.down
    obtain ⟨m, _, hm⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun ℓ _ ↦ hA_nn ℓ b c).mp hsum
    obtain ⟨q', hlen⟩ := ih m
    have em : (m, b) ⟶ (m, c) := PLift.up (by simpa [supraAdj_apply] using hm)
    obtain ⟨q_sw⟩ := exists_layerSwitchPath (A := A) hγ m ℓ₂ c
    refine ⟨(q'.cons em).comp q_sw, ?_⟩
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
    omega

/-- **Supra-adjacency irreducibility**: for a nonnegative multiplex network with positive
inter-layer coupling `γ > 0`, irreducibility of the aggregated adjacency matrix `aggMatrix A`
implies irreducibility of the supra-adjacency matrix `supraAdj A γ`. -/
theorem isIrreducible_supraAdj {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}
    (hA_nn : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ) (h_irr : (aggMatrix A).IsIrreducible) :
    (supraAdj A γ).IsIrreducible := by
  refine ⟨supraAdj_nonneg hA_nn hγ.le, ?_⟩
  rintro ⟨ℓ₁, i⟩ ⟨ℓ₂, j⟩
  obtain ⟨p, hp⟩ := h_irr.connected i j
  obtain ⟨q, hlen⟩ := exists_supraAdj_path_of_aggMatrix_path hA_nn hγ p ℓ₁ ℓ₂
  exact ⟨q, lt_of_lt_of_le hp hlen⟩

end Irreducibility

/-! ### 3. Support patterns and single-layer (`L = 1`) specialization -/

section SupportAndFinOne

/-- For any multiplex layer family `A`, the support pattern of `aggMatrix A` is contained in the
union of the layer support patterns. -/
theorem supportPattern_aggMatrix_subset {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    (aggMatrix A).supportPattern ⊆ ⋃ ℓ : Fin L, (A ℓ).supportPattern := by
  intro p hp
  rw [Matrix.mem_supportPattern_iff, aggMatrix_apply] at hp
  by_contra hnone
  simp only [Set.mem_iUnion, Matrix.mem_supportPattern_iff, not_exists, not_not] at hnone
  exact hp (Finset.sum_eq_zero fun ℓ _ ↦ hnone ℓ)

/-- For entrywise nonnegative layer matrices `A`, an edge lies in the support pattern of
`aggMatrix A` if and only if it lies in the support pattern of at least one layer `A ℓ`. -/
theorem mem_supportPattern_aggMatrix_iff {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) {p : Fin N × Fin N} :
    p ∈ (aggMatrix A).supportPattern ↔ ∃ ℓ : Fin L, p ∈ (A ℓ).supportPattern := by
  simp only [Matrix.mem_supportPattern_iff, aggMatrix_apply]
  constructor
  · intro hne
    have hpos : 0 < ∑ ℓ : Fin L, A ℓ p.1 p.2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun ℓ _ ↦ hA ℓ p.1 p.2) hne.symm
    obtain ⟨ℓ, _, hℓ⟩ := (Finset.sum_pos_iff_of_nonneg fun ℓ _ ↦ hA ℓ p.1 p.2).mp hpos
    exact ⟨ℓ, hℓ.ne'⟩
  · rintro ⟨ℓ, hℓ⟩
    have hℓ_pos : 0 < A ℓ p.1 p.2 := lt_of_le_of_ne (hA ℓ p.1 p.2) hℓ.symm
    have hpos : 0 < ∑ m : Fin L, A m p.1 p.2 :=
      (Finset.sum_pos_iff_of_nonneg fun m _ ↦ hA m p.1 p.2).mpr
        ⟨ℓ, Finset.mem_univ ℓ, hℓ_pos⟩
    exact hpos.ne'

/-- For entrywise nonnegative layer matrices `A`, `(aggMatrix A).supportPattern` equals the union
of the layer support patterns. -/
theorem supportPattern_aggMatrix_eq_iUnion {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) :
    (aggMatrix A).supportPattern = ⋃ ℓ : Fin L, (A ℓ).supportPattern := by
  ext p
  simp [mem_supportPattern_aggMatrix_iff hA]

/-- Membership in `(blockDiagMatrix A).supportPattern`: an entry belongs to the support pattern
iff it lies in a diagonal layer block `x.1.1 = x.2.1` and in `(A x.1.1).supportPattern`. -/
theorem mem_supportPattern_blockDiagMatrix_iff {N L : ℕ}
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {x : (Fin L × Fin N) × (Fin L × Fin N)} :
    x ∈ (blockDiagMatrix A).supportPattern ↔
      x.1.1 = x.2.1 ∧ (x.1.2, x.2.2) ∈ (A x.1.1).supportPattern := by
  rw [Matrix.mem_supportPattern_iff, blockDiagMatrix_apply]
  by_cases h : x.1.1 = x.2.1 <;> simp [h]

/-- The support pattern of `blockDiagMatrix A` is contained in the block-diagonal sparsity pattern
induced by the layer projection `Prod.fst`. -/
theorem supportPattern_blockDiagMatrix_subset_blockDiagSparsity {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    (blockDiagMatrix A).supportPattern ⊆ Matrix.blockDiagSparsity Prod.fst :=
  fun _ hx ↦ (mem_supportPattern_blockDiagMatrix_iff.mp hx).1

/-- `blockDiagMatrix A` belongs to the block-diagonal standard matrix subspace induced by
`Prod.fst`. -/
theorem blockDiagMatrix_mem_sparsitySubmodule_blockDiagSparsity {N L : ℕ}
    (A : Fin L → Matrix (Fin N) (Fin N) ℝ) :
    blockDiagMatrix A ∈ Matrix.sparsitySubmodule ℝ (Matrix.blockDiagSparsity Prod.fst) :=
  Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mpr
    (supportPattern_blockDiagMatrix_subset_blockDiagSparsity A)

/-- Support pattern of the supra-adjacency matrix `supraAdj A γ` for nonzero `γ`. -/
theorem mem_supportPattern_supraAdj_iff {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {γ : ℝ} (hγ : γ ≠ 0) {x : (Fin L × Fin N) × (Fin L × Fin N)} :
    x ∈ (supraAdj A γ).supportPattern ↔
      x ∈ (blockDiagMatrix A).supportPattern ∨ (x.1.1 ≠ x.2.1 ∧ x.1.2 = x.2.2) := by
  rw [Matrix.mem_supportPattern_iff, supraAdj_apply, mem_supportPattern_blockDiagMatrix_iff,
    Matrix.mem_supportPattern_iff]
  by_cases h1 : x.1.1 = x.2.1 <;> by_cases h2 : x.1.2 = x.2.2 <;> simp [h1, h2, hγ]

/-- Canonical equivalence `Fin 1 × Fin N ≃ Fin N` identifying a single-layer product index with
the vertex index. -/
def finOneProdEquiv (N : ℕ) : Fin 1 × Fin N ≃ Fin N where
  toFun p := p.2
  invFun i := (0, i)
  left_inv p := Prod.ext (Subsingleton.elim 0 p.1) rfl
  right_inv _ := by rfl

/-- Forward action of `finOneProdEquiv N`. -/
@[simp, grind =]
theorem finOneProdEquiv_apply (N : ℕ) (p : Fin 1 × Fin N) :
    finOneProdEquiv N p = p.2 := by rfl

/-- Inverse action of `finOneProdEquiv N`. -/
@[simp, grind =]
theorem finOneProdEquiv_symm_apply (N : ℕ) (i : Fin N) :
    (finOneProdEquiv N).symm i = (0, i) := by rfl

/-- For `L = 1`, the aggregated matrix reduces to the single layer matrix `A 0`. -/
theorem aggMatrix_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) :
    aggMatrix A = A 0 := by
  simp [aggMatrix_def]

/-- For `L = 1`, the inter-layer coupling matrix vanishes identically. -/
theorem interLayerMatrix_finOne (N : ℕ) (γ : ℝ) :
    interLayerMatrix N 1 γ = 0 := by
  ext p q
  simp [Subsingleton.elim p.1 q.1]

/-- For `L = 1`, reindexing `blockDiagMatrix A` along `(finOneProdEquiv N).symm` recovers `A 0`. -/
theorem blockDiagMatrix_finOne_submatrix {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) :
    (blockDiagMatrix A).submatrix (finOneProdEquiv N).symm (finOneProdEquiv N).symm = A 0 := by
  ext i j
  simp

/-- For `L = 1`, reindexing the supra-adjacency matrix `supraAdj A γ` along
`(finOneProdEquiv N).symm` recovers `A 0`. -/
theorem supraAdj_finOne_submatrix {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    (supraAdj A γ).submatrix (finOneProdEquiv N).symm (finOneProdEquiv N).symm = A 0 := by
  ext i j
  simp

/-- For `L = 1`, the support pattern of `aggMatrix A` equals `(A 0).supportPattern`. -/
theorem supportPattern_aggMatrix_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) :
    (aggMatrix A).supportPattern = (A 0).supportPattern := by
  rw [aggMatrix_finOne]

/-- For `L = 1`, entry membership in `(blockDiagMatrix A).supportPattern` matches membership in
`(A 0).supportPattern` under `finOneProdEquiv N`. -/
theorem mem_supportPattern_blockDiagMatrix_finOne_iff {N : ℕ}
    (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) {x : (Fin 1 × Fin N) × (Fin 1 × Fin N)} :
    x ∈ (blockDiagMatrix A).supportPattern ↔
      (finOneProdEquiv N x.1, finOneProdEquiv N x.2) ∈ (A 0).supportPattern := by
  simp [Subsingleton.elim x.1.1 0, Subsingleton.elim x.2.1 0]

/-- For `L = 1`, the image of `(blockDiagMatrix A).supportPattern` under
`Prod.map (finOneProdEquiv N) (finOneProdEquiv N)` equals `(A 0).supportPattern`. -/
theorem supportPattern_blockDiagMatrix_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) :
    Prod.map (finOneProdEquiv N) (finOneProdEquiv N) '' (blockDiagMatrix A).supportPattern =
      (A 0).supportPattern := by
  ext ⟨i, j⟩
  simp only [Set.mem_image, mem_supportPattern_blockDiagMatrix_finOne_iff,
    finOneProdEquiv_apply]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, h⟩
    cases h
    exact hpq
  · intro hij
    exact ⟨((0, i), (0, j)), hij, rfl⟩

/-- For `L = 1`, the image of `(blockDiagMatrix A).supportPattern` under
`Prod.map (finOneProdEquiv N) (finOneProdEquiv N)` also equals `(aggMatrix A).supportPattern`. -/
theorem supportPattern_blockDiagMatrix_finOne_eq_aggMatrix {N : ℕ}
    (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) :
    Prod.map (finOneProdEquiv N) (finOneProdEquiv N) '' (blockDiagMatrix A).supportPattern =
      (aggMatrix A).supportPattern := by
  rw [supportPattern_blockDiagMatrix_finOne, aggMatrix_finOne]

/-- For `L = 1`, the image of `(supraAdj A γ).supportPattern` under
`Prod.map (finOneProdEquiv N) (finOneProdEquiv N)` equals `(A 0).supportPattern`. -/
theorem supportPattern_supraAdj_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) :
    Prod.map (finOneProdEquiv N) (finOneProdEquiv N) '' (supraAdj A γ).supportPattern =
      (A 0).supportPattern := by
  rw [supraAdj_def, interLayerMatrix_finOne, add_zero, supportPattern_blockDiagMatrix_finOne]

/-- For `L = 1`, the sparsity submodule supported on `aggMatrix A` equals the sparsity submodule
supported on `A 0`. -/
theorem sparsitySubmodule_aggMatrix_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) :
    Matrix.sparsitySubmodule ℝ (aggMatrix A).supportPattern =
      Matrix.sparsitySubmodule ℝ (A 0).supportPattern := by
  rw [supportPattern_aggMatrix_finOne]

/-- For `L = 1`, a matrix on `Fin 1 × Fin N` belongs to the sparsity submodule supported on
`blockDiagMatrix A` iff its `finOneProdEquiv N`-reindexed matrix belongs to the sparsity submodule
supported on `A 0`. -/
theorem mem_sparsitySubmodule_blockDiagMatrix_finOne_iff {N : ℕ}
    (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (M : Matrix (Fin 1 × Fin N) (Fin 1 × Fin N) ℝ) :
    M ∈ Matrix.sparsitySubmodule ℝ (blockDiagMatrix A).supportPattern ↔
      M.submatrix (finOneProdEquiv N).symm (finOneProdEquiv N).symm ∈
        Matrix.sparsitySubmodule ℝ (A 0).supportPattern := by
  simp only [Matrix.mem_sparsitySubmodule_iff, Matrix.submatrix_apply,
    finOneProdEquiv_symm_apply, mem_supportPattern_blockDiagMatrix_finOne_iff,
    finOneProdEquiv_apply]
  refine ⟨fun h i j hij ↦ h (0, i) (0, j) hij, fun h p q hpq ↦ ?_⟩
  have hp0 : p = (0, p.2) := Prod.ext (Subsingleton.elim p.1 0) rfl
  have hq0 : q = (0, q.2) := Prod.ext (Subsingleton.elim q.1 0) rfl
  rw [hp0, hq0]
  exact h p.2 q.2 hpq

end SupportAndFinOne

end Papers.arxiv_2409_05575
