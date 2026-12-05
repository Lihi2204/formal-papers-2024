module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita, Mamta Amol Wagh, Suman Kumar, Akhil
   Prakash, "On the Rank of a bicomplex matrix", arXiv:2412.05682,
   https://arxiv.org/abs/2412.05682. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05682.RowColumnRank

/-!
# Idempotent Subspaces, Idempotent Row/Column Spaces, and Rank Identities

This module formalizes idempotent multiples `V e₁` and `V e₂` of complex vector subspaces,
idempotent row and column spaces and ranks `ρ_{ir}(A)` and `ρ_{ic}(A)` of bicomplex matrices,
direct-sum decompositions, dimension formulas, and the equality `ρ_{ir}(A) = ρ_{ic}(A)` from
Section 2 of Amita, Mamta Amol Wagh, Suman Kumar, and Akhil Prakash,
"On the Rank of a bicomplex matrix" (`arXiv:2412.05682`).

## Main declarations

- `idemMulSet₁`, `idemMulSet₂`, `idemMulSet₁_def`, `idemMulSet₂_def`: the sets `V e₁` and `V e₂`
  of idempotent multiples of a subset `V ⊆ ℂ^n`.
- `vecMulIdem₁LinearMap`, `vecMulIdem₂LinearMap`, `vecMulIdem₁LinearMap_def`,
  `vecMulIdem₂LinearMap_def`, `idemSubmodule₁`, `idemSubmodule₂`, `idemSubmodule₁_def`,
  `idemSubmodule₂_def`: `ℂ`-linear embeddings `ℂ^n →ₗ[ℂ] ℂ₂^n` and the resulting `ℂ`-subspaces
  `V e₁` and `V e₂` of `ℂ₂^n`.
- `idemSubmoduleSum`, `idemSubmoduleSum_def`: the sum `1_V e₁ + 2_V e₂` as a `ℂ`-subspace of `ℂ₂^n`.
- `idempotentRowSpace`, `idempotentRowRank`, `idempotentColSpace`, `idempotentColRank`,
  `idempotentRowSpace_def`, `idempotentRowRank_def`, `idempotentColSpace_def`,
  `idempotentColRank_def`: the idempotent row and column spaces of `A ∈ ℂ₂^{n × m}` and their
  dimensions `ρ_{ir}(A)` and `ρ_{ic}(A)`.
- `rowSpace_le_idempotentRowSpace`, `rowRank_le_idempotentRowRank`,
  `colSpace_le_idempotentColSpace`, `colRank_le_idempotentColRank`: containment and dimension
  inequalities relating ordinary and idempotent row/column spaces.
- `idemSubmodule_disjoint`, `idemSubmodule_inf_eq_bot`, `idemMulSet_inter_eq_singleton`,
  `idemSubmoduleSum_linearEquiv_prod`: trivial intersection `1_V e₁ ∩ 2_V e₂ = {0}` and direct-sum
  isomorphism `1_V e₁ + 2_V e₂ ≃ₗ[ℂ] 1_V e₁ × 2_V e₂`.
- `finrank_idemSubmodule₁`, `finrank_idemSubmodule₂`, `finrank_idemSubmodule_sup`,
  `idempotentRowRank_eq_idempotentColRank`: dimension preservation, additivity
  `dim(1_V e₁ + 2_V e₂) = dim(1_V) + dim(2_V)`, and `ρ_{ir}(A) = ρ_{ic}(A)`.

## Source correspondence

Source: `main.tex` (`arXiv:2412.05682`), Section 2.

- Definition 2.1 (`main.tex:205-211`): `idemMulSet₁`, `idemMulSet₂`, `mem_idemMulSet₁_iff`,
  `mem_idemMulSet₂_iff`.
- Definitions 2.25 and 2.26: `idempotentRowSpace`,
  `idempotentRowRank`, `idempotentColSpace`, `idempotentColRank`.
- Theorems 2.27 and 2.28: `rowSpace_le_idempotentRowSpace`,
  `colSpace_le_idempotentColSpace`.
- Theorems 2.39 and 2.40: `vecMulIdem₁LinearMap`,
  `vecMulIdem₂LinearMap`, `idemSubmodule₁`, `idemSubmodule₂`,
  `coe_idemSubmodule₁_eq_idemMulSet₁`, `coe_idemSubmodule₂_eq_idemMulSet₂`.
- Proposition 2.41: `idemSubmoduleSum`, `mem_idemSubmoduleSum_iff`,
  `coe_idemSubmoduleSum_eq`.
- Remark 2.42: `idempotentRowSpace_eq_idemSubmoduleSum`,
  `idempotentColSpace_eq_idemSubmoduleSum`.
- Corollaries 2.43 and 2.44: `colRank_le_idempotentColRank`,
  `rowRank_le_idempotentRowRank`.
- Proposition 2.45: `idemSubmodule_disjoint`, `idemSubmodule_inf_eq_bot`,
  `idemMulSet_inter_eq_singleton`.
- Corollary 2.46: `idemSubmoduleSum_linearEquiv_prod`.
- Theorems 2.47, 2.48, and 2.49:
  `finrank_idemSubmodule₁`, `finrank_idemSubmodule₂`, `finrank_idemSubmodule_sup`.
- Proposition 2.50: `idempotentRowRank_eq_idempotentColRank`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05682

section IdempotentSetsAndSubspaces

/-- Definition 2.1 (`main.tex:205-211`): For `V ⊆ ℂ^n`, the subset
`V e₁ = {(x₁, ..., xₙ) e₁ : (x₁, ..., xₙ) ∈ V}` of `ℂ₂^n`. -/
noncomputable def idemMulSet₁ {n : ℕ} (V : Set (Fin n → ℂ)) : Set (Fin n → Bicomplex) :=
  vecMulIdem₁ n '' V

/-- Definition 2.1 (`main.tex:205-211`): For `V ⊆ ℂ^n`, the subset
`V e₂ = {(x₁, ..., xₙ) e₂ : (x₁, ..., xₙ) ∈ V}` of `ℂ₂^n`. -/
noncomputable def idemMulSet₂ {n : ℕ} (V : Set (Fin n → ℂ)) : Set (Fin n → Bicomplex) :=
  vecMulIdem₂ n '' V

/-- Unfolding lemma for `idemMulSet₁`. -/
theorem idemMulSet₁_def {n : ℕ} (V : Set (Fin n → ℂ)) :
    idemMulSet₁ V = vecMulIdem₁ n '' V := by
  rfl

/-- Unfolding lemma for `idemMulSet₂`. -/
theorem idemMulSet₂_def {n : ℕ} (V : Set (Fin n → ℂ)) :
    idemMulSet₂ V = vecMulIdem₂ n '' V := by
  rfl

/-- Membership characterization for `idemMulSet₁`. -/
@[simp]
theorem mem_idemMulSet₁_iff {n : ℕ} (V : Set (Fin n → ℂ)) (v : Fin n → Bicomplex) :
    v ∈ idemMulSet₁ V ↔ ∃ u ∈ V, vecMulIdem₁ n u = v := by
  rfl

/-- Membership characterization for `idemMulSet₂`. -/
@[simp]
theorem mem_idemMulSet₂_iff {n : ℕ} (V : Set (Fin n → ℂ)) (v : Fin n → Bicomplex) :
    v ∈ idemMulSet₂ V ↔ ∃ u ∈ V, vecMulIdem₂ n u = v := by
  rfl

/-- The `ℂ`-linear map `(Fin n → ℂ) →ₗ[ℂ] (Fin n → Bicomplex)` multiplying entrywise by `e₁`. -/
noncomputable def vecMulIdem₁LinearMap (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → Bicomplex) :=
  vecMulIdem₁ n

/-- The `ℂ`-linear map `(Fin n → ℂ) →ₗ[ℂ] (Fin n → Bicomplex)` multiplying entrywise by `e₂`. -/
noncomputable def vecMulIdem₂LinearMap (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → Bicomplex) :=
  vecMulIdem₂ n

/-- Unfolding lemma for `vecMulIdem₁LinearMap`. -/
theorem vecMulIdem₁LinearMap_def (n : ℕ) :
    vecMulIdem₁LinearMap n = vecMulIdem₁ n := by
  rfl

/-- Unfolding lemma for `vecMulIdem₂LinearMap`. -/
theorem vecMulIdem₂LinearMap_def (n : ℕ) :
    vecMulIdem₂LinearMap n = vecMulIdem₂ n := by
  rfl

/-- Evaluation of `vecMulIdem₁LinearMap`. -/
@[simp]
theorem vecMulIdem₁LinearMap_apply (n : ℕ) (u : Fin n → ℂ) :
    vecMulIdem₁LinearMap n u = vecMulIdem₁ n u := by
  rfl

/-- Evaluation of `vecMulIdem₂LinearMap`. -/
@[simp]
theorem vecMulIdem₂LinearMap_apply (n : ℕ) (u : Fin n → ℂ) :
    vecMulIdem₂LinearMap n u = vecMulIdem₂ n u := by
  rfl

/-- Theorem 2.39: For a `ℂ`-subspace `V` of `ℂ^n`, `V e₁` as a
`ℂ`-submodule of `ℂ₂^n`. -/
noncomputable def idemSubmodule₁ {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Fin n → Bicomplex) :=
  V.map (vecMulIdem₁LinearMap n)

/-- Theorem 2.40: For a `ℂ`-subspace `V` of `ℂ^n`, `V e₂` as a
`ℂ`-submodule of `ℂ₂^n`. -/
noncomputable def idemSubmodule₂ {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Fin n → Bicomplex) :=
  V.map (vecMulIdem₂LinearMap n)

/-- Unfolding lemma for `idemSubmodule₁`. -/
theorem idemSubmodule₁_def {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    idemSubmodule₁ V = V.map (vecMulIdem₁LinearMap n) := by
  rfl

/-- Unfolding lemma for `idemSubmodule₂`. -/
theorem idemSubmodule₂_def {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    idemSubmodule₂ V = V.map (vecMulIdem₂LinearMap n) := by
  rfl

/-- Membership characterization for `idemSubmodule₁`. -/
@[simp]
theorem mem_idemSubmodule₁_iff {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) (v : Fin n → Bicomplex) :
    v ∈ idemSubmodule₁ V ↔ ∃ u ∈ V, vecMulIdem₁ n u = v := by
  rw [idemSubmodule₁_def, Submodule.mem_map]
  simp only [vecMulIdem₁LinearMap_apply]

/-- Membership characterization for `idemSubmodule₂`. -/
@[simp]
theorem mem_idemSubmodule₂_iff {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) (v : Fin n → Bicomplex) :
    v ∈ idemSubmodule₂ V ↔ ∃ u ∈ V, vecMulIdem₂ n u = v := by
  rw [idemSubmodule₂_def, Submodule.mem_map]
  simp only [vecMulIdem₂LinearMap_apply]

/-- Theorem 2.39: The underlying set of the `ℂ`-subspace `idemSubmodule₁ V`
coincides with `idemMulSet₁ V`, establishing that `V e₁` forms a `ℂ`-subspace of `ℂ₂^n`. -/
theorem coe_idemSubmodule₁_eq_idemMulSet₁ {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    (idemSubmodule₁ V : Set (Fin n → Bicomplex)) = idemMulSet₁ (V : Set (Fin n → ℂ)) := by
  ext v
  simp

/-- Theorem 2.40: The underlying set of the `ℂ`-subspace `idemSubmodule₂ V`
coincides with `idemMulSet₂ V`, establishing that `V e₂` forms a `ℂ`-subspace of `ℂ₂^n`. -/
theorem coe_idemSubmodule₂_eq_idemMulSet₂ {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    (idemSubmodule₂ V : Set (Fin n → Bicomplex)) = idemMulSet₂ (V : Set (Fin n → ℂ)) := by
  ext v
  simp

/-- Proposition 2.41: For two `ℂ`-subspaces `1_V` and `2_V` of `ℂ^n`, the
sum `1_V e₁ + 2_V e₂` as a `ℂ`-subspace of `ℂ₂^n`. -/
noncomputable def idemSubmoduleSum {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Fin n → Bicomplex) :=
  idemSubmodule₁ V₁ ⊔ idemSubmodule₂ V₂

/-- Unfolding lemma for `idemSubmoduleSum`. -/
theorem idemSubmoduleSum_def {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    idemSubmoduleSum V₁ V₂ = idemSubmodule₁ V₁ ⊔ idemSubmodule₂ V₂ := by
  rfl

/-- Membership characterization for `idemSubmoduleSum`. -/
theorem mem_idemSubmoduleSum_iff {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ))
    (v : Fin n → Bicomplex) :
    v ∈ idemSubmoduleSum V₁ V₂ ↔
      ∃ u₁ ∈ V₁, ∃ u₂ ∈ V₂, vecMulIdem₁ n u₁ + vecMulIdem₂ n u₂ = v := by
  rw [idemSubmoduleSum_def, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_idemSubmodule₁_iff] at hx
    rw [mem_idemSubmodule₂_iff] at hy
    rcases hx with ⟨u₁, hu₁, rfl⟩
    rcases hy with ⟨u₂, hu₂, rfl⟩
    exact ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨vecMulIdem₁ n u₁, (mem_idemSubmodule₁_iff V₁ _).mpr ⟨u₁, hu₁, rfl⟩,
      vecMulIdem₂ n u₂, (mem_idemSubmodule₂_iff V₂ _).mpr ⟨u₂, hu₂, rfl⟩, rfl⟩

/-- Proposition 2.41: The underlying set of `idemSubmoduleSum V₁ V₂` is the
elementwise sum `1_V e₁ + 2_V e₂`, establishing that `1_V e₁ + 2_V e₂` is a `ℂ`-subspace of
`ℂ₂^n`. -/
theorem coe_idemSubmoduleSum_eq {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    (idemSubmoduleSum V₁ V₂ : Set (Fin n → Bicomplex)) =
      {v | ∃ x ∈ idemMulSet₁ (V₁ : Set (Fin n → ℂ)),
        ∃ y ∈ idemMulSet₂ (V₂ : Set (Fin n → ℂ)), x + y = v} := by
  ext v
  simp only [SetLike.mem_coe, mem_idemSubmoduleSum_iff, Set.mem_ofPred_eq, mem_idemMulSet₁_iff,
    mem_idemMulSet₂_iff]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨vecMulIdem₁ n u₁, ⟨u₁, hu₁, rfl⟩, vecMulIdem₂ n u₂, ⟨u₂, hu₂, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨u₁, hu₁, rfl⟩, y, ⟨u₂, hu₂, rfl⟩, rfl⟩
    exact ⟨u₁, hu₁, u₂, hu₂, rfl⟩

end IdempotentSetsAndSubspaces

section IdempotentRowAndColumnSpaces

/-- Definition 2.25: The idempotent row space of `A ∈ ℂ₂^{n × m}` is
`(row space of 1_A) e₁ + (row space of 2_A) e₂` in `ℂ₂^m`. -/
noncomputable def idempotentRowSpace {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    Submodule ℂ (Fin m → Bicomplex) :=
  idemSubmodule₁ (Submodule.span ℂ (Set.range (matProj₁ A).row)) ⊔
    idemSubmodule₂ (Submodule.span ℂ (Set.range (matProj₂ A).row))

/-- Definition 2.25: The idempotent row rank `ρ_{ir}(A)` is the
`ℂ₁`-dimension of the idempotent row space of `A`. -/
noncomputable def idempotentRowRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : ℕ :=
  Module.finrank ℂ (idempotentRowSpace A)

/-- Definition 2.26: The idempotent column space of `A ∈ ℂ₂^{n × m}` is
`(column space of 1_A) e₁ + (column space of 2_A) e₂` in `ℂ₂^n`. -/
noncomputable def idempotentColSpace {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    Submodule ℂ (Fin n → Bicomplex) :=
  idemSubmodule₁ (Submodule.span ℂ (Set.range (matProj₁ A).col)) ⊔
    idemSubmodule₂ (Submodule.span ℂ (Set.range (matProj₂ A).col))

/-- Definition 2.26: The idempotent column rank `ρ_{ic}(A)` is the
`ℂ₁`-dimension of the idempotent column space of `A`. -/
noncomputable def idempotentColRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) : ℕ :=
  Module.finrank ℂ (idempotentColSpace A)

/-- Unfolding lemma for `idempotentRowSpace`. -/
theorem idempotentRowSpace_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    idempotentRowSpace A =
      idemSubmodule₁ (Submodule.span ℂ (Set.range (matProj₁ A).row)) ⊔
        idemSubmodule₂ (Submodule.span ℂ (Set.range (matProj₂ A).row)) := by
  rfl

/-- Unfolding lemma for `idempotentRowRank`. -/
theorem idempotentRowRank_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    idempotentRowRank A = Module.finrank ℂ (idempotentRowSpace A) := by
  rfl

/-- Unfolding lemma for `idempotentColSpace`. -/
theorem idempotentColSpace_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    idempotentColSpace A =
      idemSubmodule₁ (Submodule.span ℂ (Set.range (matProj₁ A).col)) ⊔
        idemSubmodule₂ (Submodule.span ℂ (Set.range (matProj₂ A).col)) := by
  rfl

/-- Unfolding lemma for `idempotentColRank`. -/
theorem idempotentColRank_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    idempotentColRank A = Module.finrank ℂ (idempotentColSpace A) := by
  rfl

/-- Remark 2.42 (row case): The idempotent row space of `A ∈ ℂ₂^{n × m}` is the sum subspace
`idemSubmoduleSum` of the row spaces of `1_A` and `2_A`. -/
theorem idempotentRowSpace_eq_idemSubmoduleSum {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) Bicomplex) :
    idempotentRowSpace A =
      idemSubmoduleSum (Submodule.span ℂ (Set.range (matProj₁ A).row))
        (Submodule.span ℂ (Set.range (matProj₂ A).row)) := by
  rfl

/-- Remark 2.42 (column case): The idempotent column space of `A ∈ ℂ₂^{n × m}` is the sum
subspace `idemSubmoduleSum` of the column spaces of `1_A` and `2_A`. -/
theorem idempotentColSpace_eq_idemSubmoduleSum {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) Bicomplex) :
    idempotentColSpace A =
      idemSubmoduleSum (Submodule.span ℂ (Set.range (matProj₁ A).col))
        (Submodule.span ℂ (Set.range (matProj₂ A).col)) := by
  rfl

/-- Theorem 2.27 and Corollary 2.44: The row space of `A`
is a `ℂ₁`-subspace of the idempotent row space of `A`. -/
theorem rowSpace_le_idempotentRowSpace {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    rowSpace A ≤ idempotentRowSpace A := by
  rw [rowSpace_def, idempotentRowSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, vec_idem_repr (A.row i), ← matProj₁_row, ← matProj₂_row]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [mem_idemSubmodule₁_iff]
    exact ⟨(matProj₁ A).row i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  · rw [mem_idemSubmodule₂_iff]
    exact ⟨(matProj₂ A).row i, Submodule.subset_span (Set.mem_range_self i), rfl⟩

private theorem finite_idemSubmodule₁ {n : ℕ} (V₁ : Submodule ℂ (Fin n → ℂ)) :
    Module.Finite ℂ (idemSubmodule₁ V₁) :=
  Module.Finite.equiv
    (Submodule.equivMapOfInjective (vecMulIdem₁LinearMap n) (vecMulIdem₁_injective n) V₁)

private theorem finite_idemSubmodule₂ {n : ℕ} (V₂ : Submodule ℂ (Fin n → ℂ)) :
    Module.Finite ℂ (idemSubmodule₂ V₂) :=
  Module.Finite.equiv
    (Submodule.equivMapOfInjective (vecMulIdem₂LinearMap n) (vecMulIdem₂_injective n) V₂)

/-- Corollary 2.44, rank inequality: `ρ_r(A) ≤ ρ_{ir}(A)`. -/
theorem rowRank_le_idempotentRowRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    rowRank A ≤ idempotentRowRank A := by
  have _ := finite_idemSubmodule₁ (Submodule.span ℂ (Set.range (matProj₁ A).row))
  have _ := finite_idemSubmodule₂ (Submodule.span ℂ (Set.range (matProj₂ A).row))
  have hfin : Module.Finite ℂ (idempotentRowSpace A) :=
    Submodule.finite_sup _ _
  rw [rowRank_def, idempotentRowRank_def]
  exact Submodule.finrank_mono (rowSpace_le_idempotentRowSpace A)

/-- Theorem 2.28 and Corollary 2.43: The column space of `A`
is a `ℂ₁`-subspace of the idempotent column space of `A`. -/
theorem colSpace_le_idempotentColSpace {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    colSpace A ≤ idempotentColSpace A := by
  rw [colSpace_def, idempotentColSpace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, vec_idem_repr (A.col j), ← matProj₁_col, ← matProj₂_col]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [mem_idemSubmodule₁_iff]
    exact ⟨(matProj₁ A).col j, Submodule.subset_span (Set.mem_range_self j), rfl⟩
  · rw [mem_idemSubmodule₂_iff]
    exact ⟨(matProj₂ A).col j, Submodule.subset_span (Set.mem_range_self j), rfl⟩

/-- Corollary 2.43, rank inequality: `ρ_c(A) ≤ ρ_{ic}(A)`. -/
theorem colRank_le_idempotentColRank {n m : ℕ} (A : Matrix (Fin n) (Fin m) Bicomplex) :
    colRank A ≤ idempotentColRank A := by
  have _ := finite_idemSubmodule₁ (Submodule.span ℂ (Set.range (matProj₁ A).col))
  have _ := finite_idemSubmodule₂ (Submodule.span ℂ (Set.range (matProj₂ A).col))
  have hfin : Module.Finite ℂ (idempotentColSpace A) :=
    Submodule.finite_sup _ _
  rw [colRank_def, idempotentColRank_def]
  exact Submodule.finrank_mono (colSpace_le_idempotentColSpace A)

end IdempotentRowAndColumnSpaces

section DirectSumAndDimensionFormulas

/-- Proposition 2.45, disjointness form: For any two `ℂ`-subspaces `1_V` and
`2_V` of `ℂ^n`, `idemSubmodule₁ V₁` and `idemSubmodule₂ V₂` are disjoint. -/
theorem idemSubmodule_disjoint {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    Disjoint (idemSubmodule₁ V₁) (idemSubmodule₂ V₂) := by
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  rw [mem_idemSubmodule₁_iff] at hx₁
  rw [mem_idemSubmodule₂_iff] at hx₂
  rcases hx₁ with ⟨u₁, _, rfl⟩
  rcases hx₂ with ⟨u₂, _, hu₂⟩
  have h1 : vecProj₂ (vecMulIdem₁ n u₁) = 0 := vecProj₂_vecMulIdem₁ u₁
  have h2 : vecProj₁ (vecMulIdem₁ n u₁) = 0 := by
    rw [← hu₂]
    exact vecProj₁_vecMulIdem₂ u₂
  rw [vec_idem_repr (vecMulIdem₁ n u₁), h1, h2, map_zero, map_zero, add_zero]

/-- Proposition 2.45, infimum form: `idemSubmodule₁ V₁ ⊓ idemSubmodule₂ V₂ = ⊥`. -/
theorem idemSubmodule_inf_eq_bot {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    idemSubmodule₁ V₁ ⊓ idemSubmodule₂ V₂ = ⊥ :=
  disjoint_iff.mp (idemSubmodule_disjoint V₁ V₂)

/-- Proposition 2.45, set-intersection form: `1_V e₁ ∩ 2_V e₂ = {0}`. -/
theorem idemMulSet_inter_eq_singleton {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    idemMulSet₁ (V₁ : Set (Fin n → ℂ)) ∩ idemMulSet₂ (V₂ : Set (Fin n → ℂ)) = {0} := by
  rw [← coe_idemSubmodule₁_eq_idemMulSet₁, ← coe_idemSubmodule₂_eq_idemMulSet₂,
    ← Submodule.coe_inf, idemSubmodule_inf_eq_bot, Submodule.bot_coe]

/-- Corollary 2.46: `1_V e₁ + 2_V e₂` is the internal direct sum
`1_V e₁ ⊕ 2_V e₂`, realized as a `ℂ`-linear isomorphism with
`idemSubmodule₁ V₁ × idemSubmodule₂ V₂`. -/
theorem idemSubmoduleSum_linearEquiv_prod {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    Nonempty
      (↥(idemSubmodule₁ V₁ ⊔ idemSubmodule₂ V₂) ≃ₗ[ℂ]
        (idemSubmodule₁ V₁ × idemSubmodule₂ V₂)) := by
  let f : (idemSubmodule₁ V₁ × idemSubmodule₂ V₂) →ₗ[ℂ]
      ↥(idemSubmodule₁ V₁ ⊔ idemSubmodule₂ V₂) :=
    ((idemSubmodule₁ V₁).subtype.coprod (idemSubmodule₂ V₂).subtype).codRestrict
      (idemSubmodule₁ V₁ ⊔ idemSubmodule₂ V₂)
      (fun p ↦ Submodule.add_mem_sup p.1.2 p.2.2)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ hp
    have hsum : (x : Fin n → Bicomplex) + (y : Fin n → Bicomplex) = 0 :=
      congrArg Subtype.val hp
    have hx_eq : (x : Fin n → Bicomplex) = -(y : Fin n → Bicomplex) :=
      eq_neg_of_add_eq_zero_left hsum
    have hx_mem : (x : Fin n → Bicomplex) ∈ idemSubmodule₁ V₁ ⊓ idemSubmodule₂ V₂ :=
      ⟨x.2, hx_eq ▸ (idemSubmodule₂ V₂).neg_mem y.2⟩
    rw [idemSubmodule_inf_eq_bot, Submodule.mem_bot] at hx_mem
    have hy_mem : (y : Fin n → Bicomplex) = 0 := by
      rw [hx_mem] at hsum
      simpa using hsum
    exact Prod.ext (Subtype.ext hx_mem) (Subtype.ext hy_mem)
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

/-- Theorem 2.47: `dim(1_V e₁) = dim(1_V)`. -/
theorem finrank_idemSubmodule₁ {n : ℕ} (V₁ : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (idemSubmodule₁ V₁) = Module.finrank ℂ V₁ := by
  rw [idemSubmodule₁_def]
  exact (Submodule.equivMapOfInjective (vecMulIdem₁LinearMap n)
    (vecMulIdem₁_injective n) V₁).finrank_eq.symm

/-- Theorem 2.48: `dim(2_V e₂) = dim(2_V)`. -/
theorem finrank_idemSubmodule₂ {n : ℕ} (V₂ : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (idemSubmodule₂ V₂) = Module.finrank ℂ V₂ := by
  rw [idemSubmodule₂_def]
  exact (Submodule.equivMapOfInjective (vecMulIdem₂LinearMap n)
    (vecMulIdem₂_injective n) V₂).finrank_eq.symm

/-- Theorem 2.49: `dim(1_V e₁ + 2_V e₂) = dim(1_V) + dim(2_V)`. -/
theorem finrank_idemSubmodule_sup {n : ℕ} (V₁ V₂ : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ ↥(idemSubmodule₁ V₁ ⊔ idemSubmodule₂ V₂) =
      Module.finrank ℂ V₁ + Module.finrank ℂ V₂ := by
  have _ := finite_idemSubmodule₁ V₁
  have _ := finite_idemSubmodule₂ V₂
  obtain ⟨e⟩ := idemSubmoduleSum_linearEquiv_prod V₁ V₂
  rw [e.finrank_eq, Module.finrank_prod, finrank_idemSubmodule₁, finrank_idemSubmodule₂]

/-- Proposition 2.50: For every bicomplex matrix `A ∈ ℂ₂^{n × m}`,
`ρ_{ir}(A) = ρ_{ic}(A)`. -/
theorem idempotentRowRank_eq_idempotentColRank {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) Bicomplex) :
    idempotentRowRank A = idempotentColRank A := by
  have hrow_eq_col : ∀ M : Matrix (Fin n) (Fin m) ℂ,
      Module.finrank ℂ (Submodule.span ℂ (Set.range M.row)) =
        Module.finrank ℂ (Submodule.span ℂ (Set.range M.col)) := by
    intro M
    have hrow : Module.finrank ℂ (Submodule.span ℂ (Set.range M.row)) = M.rank := by
      have ht : M.transpose.col = M.row := rfl
      rw [← ht, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose]
    have hcol : Module.finrank ℂ (Submodule.span ℂ (Set.range M.col)) = M.rank :=
      (Matrix.rank_eq_finrank_span_cols M).symm
    rw [hrow, hcol]
  rw [idempotentRowRank_def, idempotentRowSpace_def, finrank_idemSubmodule_sup,
    idempotentColRank_def, idempotentColSpace_def, finrank_idemSubmodule_sup,
    hrow_eq_col (matProj₁ A), hrow_eq_col (matProj₂ A)]

end DirectSumAndDimensionFormulas

end Papers.arxiv_2412_05682
