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

public import PaperLib.Algebra.Multicomplex.Idempotent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Span

/-!
# Bicomplex Numbers, Idempotent Representation, and Bicomplex Matrices

This module formalizes Section 1 of Amita, Mamta Amol Wagh, Suman Kumar, and Akhil Prakash,
"On the Rank of a bicomplex matrix" (`arXiv:2412.05682`).

We realize the commutative algebra of bicomplex numbers `\mathbb{C}_2` via the canonical
carrier `Multicomplex ℝ 2`, equipped with its two commuting imaginary units `i₁ = unit ℝ 2 0`
and `i₂ = unit ℝ 2 1`, its `ℂ`-algebra structure `Multicomplex.instAlgebraComplex 1`, and its
canonical orthogonal idempotents `e₁ = stdGamma ℝ 0` and `e₂ = stdGammaConj ℝ 0`.

## Main declarations

- `Bicomplex`, `bicomplexI₁`, `bicomplexI₂`, `idemE₁`, `idemE₂`, `proj₁`, `proj₂`: canonical
  bicomplex carrier, imaginary units, idempotent basis elements, and complex idempotent
  projections.
- `singularSet`, `principalIdealE₁`, `principalIdealE₂`: singular bicomplex elements `O₂` and
  principal ideals `I₁ = ⟨e₁⟩` and `I₂ = ⟨e₂⟩`.
- `mem_singularSet_iff_mem_union_principalIdeals`, `isUnit_iff_not_mem_union_principalIdeals`:
  characterizations of singular and non-singular bicomplex numbers via `I₁ ∪ I₂`.
- `vecProj₁`, `vecProj₂`, `vecMulIdem₁`, `vecMulIdem₂`, `vec_idem_repr`: idempotent
  decomposition of `ℂ₂ⁿ`.
- `matProj₁`, `matProj₂`, `mat_idem_repr`: idempotent decomposition of bicomplex matrices.
- `IsNonsingularBicomplexMatrix`, `IsSingularBicomplexMatrix`, `det_bicomplex_eq`,
  `isNonsingular_iff_det_proj_ne_zero`, `isSingular_iff_det_proj_eq_zero`: determinant
  decomposition and singularity criteria for square bicomplex matrices.

## Source correspondence

Source: `main.tex` (`arXiv:2412.05682`), Section 1.

- Principal ideals `I₁`, `I₂` (Section 1): `principalIdealE₁`, `principalIdealE₂`,
  `mem_principalIdealE₁_iff`, `mem_principalIdealE₂_iff`.
- `\label{th1}`: `mem_singularSet_iff_mem_union_principalIdeals`.
- `\label{th2}`: `isUnit_iff_not_mem_union_principalIdeals`.
- `\label{th5}`, `\label{th49}`: `vecProj₁`, `vecProj₂`, `vecMulIdem₁`, `vecMulIdem₂`,
  `vec_idem_repr`, `vec_eq_iff_proj`, `vec_mul_idem₁`, `vec_mul_idem₂`.
- `\label{th6}`: `matProj₁`, `matProj₂`, `mat_idem_repr`, `mat_eq_iff_proj`.
- Bicomplex singular and non-singular matrix (Section 1): `IsNonsingularBicomplexMatrix`,
  `IsSingularBicomplexMatrix`.
- `\label{th7}`: `det_bicomplex_eq`.
- `\label{th9}`: `isNonsingular_iff_det_proj_ne_zero`.
- `\label{th10}`: `isSingular_iff_det_proj_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_05682

section BicomplexScalars

/-- The commutative algebra `\mathbb{C}_2` of bicomplex numbers over `ℝ` (and `ℂ`). -/
abbrev Bicomplex : Type :=
  Multicomplex ℝ 2

/-- The first imaginary unit `i₁` of `Bicomplex`, satisfying `i₁^2 = -1`. -/
noncomputable def bicomplexI₁ : Bicomplex :=
  Multicomplex.unit ℝ 2 0

/-- The second imaginary unit `i₂` of `Bicomplex`, satisfying `i₂^2 = -1` and `i₁ i₂ = i₂ i₁`. -/
noncomputable def bicomplexI₂ : Bicomplex :=
  Multicomplex.unit ℝ 2 1

/-- The first standard idempotent `e₁ = (1 + i₁ i₂) / 2` in `Bicomplex`. -/
noncomputable def idemE₁ : Bicomplex :=
  Multicomplex.stdGamma ℝ 0

/-- The second standard idempotent `e₂ = (1 - i₁ i₂) / 2` in `Bicomplex`. -/
noncomputable def idemE₂ : Bicomplex :=
  Multicomplex.stdGammaConj ℝ 0

/-- The first complex idempotent projection `ξ ↦ 1_ξ : Bicomplex →ₐ[ℂ] ℂ`. -/
noncomputable def proj₁ : Bicomplex →ₐ[ℂ] ℂ :=
  Multicomplex.projℂ 1 0

/-- The second complex idempotent projection `ξ ↦ 2_ξ : Bicomplex →ₐ[ℂ] ℂ`. -/
noncomputable def proj₂ : Bicomplex →ₐ[ℂ] ℂ :=
  Multicomplex.projℂ 1 1

/-- `idemE₁` coincides with `Multicomplex.canonIdem ℝ 1 0`. -/
theorem idemE₁_eq_canonIdem : idemE₁ = Multicomplex.canonIdem ℝ 1 0 := by
  have h0 : Multicomplex.finTwoPowEquiv 0 (Sum.inl 0) = 0 :=
    Multicomplex.finTwoPowEquiv_inl_zero 0
  rw [← h0, Multicomplex.canonIdem_succ_inl, Multicomplex.canonIdem_zero, map_one, one_mul]
  rfl

/-- `idemE₂` coincides with `Multicomplex.canonIdem ℝ 1 1`. -/
theorem idemE₂_eq_canonIdem : idemE₂ = Multicomplex.canonIdem ℝ 1 1 := by
  have h1 : Multicomplex.finTwoPowEquiv 0 (Sum.inr 0) = 1 := by
    decide
  rw [← h1, Multicomplex.canonIdem_succ_inr, Multicomplex.canonIdem_zero, map_one, one_mul]
  rfl

/-- `idemE₁` is idempotent: `e₁ * e₁ = e₁`. -/
theorem idemE₁_mul_self : idemE₁ * idemE₁ = idemE₁ :=
  Multicomplex.stdGamma_mul_self 0

/-- `idemE₂` is idempotent: `e₂ * e₂ = e₂`. -/
theorem idemE₂_mul_self : idemE₂ * idemE₂ = idemE₂ :=
  Multicomplex.stdGammaConj_mul_self 0

/-- Orthogonality of `idemE₁` and `idemE₂`: `e₁ * e₂ = 0`. -/
theorem idemE₁_mul_idemE₂ : idemE₁ * idemE₂ = 0 :=
  Multicomplex.stdGamma_mul_stdGammaConj 0

/-- Orthogonality of `idemE₂` and `idemE₁`: `e₂ * e₁ = 0`. -/
theorem idemE₂_mul_idemE₁ : idemE₂ * idemE₁ = 0 :=
  Multicomplex.stdGammaConj_mul_stdGamma 0

/-- Completeness of `idemE₁` and `idemE₂`: `e₁ + e₂ = 1`. -/
@[simp]
theorem idemE₁_add_idemE₂ : idemE₁ + idemE₂ = 1 :=
  Multicomplex.stdGamma_add_stdGammaConj 0

/-- `idemE₂ + idemE₁ = 1`. -/
@[simp]
theorem idemE₂_add_idemE₁ : idemE₂ + idemE₁ = 1 :=
  Multicomplex.stdGammaConj_add_stdGamma 0

/-- `idemE₁` is nonzero. -/
theorem idemE₁_ne_zero : idemE₁ ≠ 0 := by
  rw [idemE₁_eq_canonIdem]
  exact Multicomplex.canonIdem_ne_zero 1 0

/-- `idemE₂` is nonzero. -/
theorem idemE₂_ne_zero : idemE₂ ≠ 0 := by
  rw [idemE₂_eq_canonIdem]
  exact Multicomplex.canonIdem_ne_zero 1 1

/-- `proj₁ idemE₁ = 1`. -/
@[simp]
theorem proj₁_idemE₁ : proj₁ idemE₁ = 1 := by
  rw [proj₁, idemE₁_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  rfl

/-- `proj₁ idemE₂ = 0`. -/
@[simp]
theorem proj₁_idemE₂ : proj₁ idemE₂ = 0 := by
  rw [proj₁, idemE₂_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  simp

/-- `proj₂ idemE₁ = 0`. -/
@[simp]
theorem proj₂_idemE₁ : proj₂ idemE₁ = 0 := by
  rw [proj₂, idemE₁_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  simp

/-- `proj₂ idemE₂ = 1`. -/
@[simp]
theorem proj₂_idemE₂ : proj₂ idemE₂ = 1 := by
  rw [proj₂, idemE₂_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  rfl

/-- `proj₁` acts as the identity on `ℂ` embedded in `Bicomplex`. -/
theorem proj₁_algebraMap (z : ℂ) : proj₁ (algebraMap ℂ Bicomplex z) = z :=
  proj₁.commutes z

/-- `proj₂` acts as the identity on `ℂ` embedded in `Bicomplex`. -/
theorem proj₂_algebraMap (z : ℂ) : proj₂ (algebraMap ℂ Bicomplex z) = z :=
  proj₂.commutes z

/-- `proj₁` of `z • idemE₁ + w • idemE₂` is `z`. -/
@[simp]
theorem proj₁_smul_add_smul (z w : ℂ) : proj₁ (z • idemE₁ + w • idemE₂) = z := by
  simp

/-- `proj₂` of `z • idemE₁ + w • idemE₂` is `w`. -/
@[simp]
theorem proj₂_smul_add_smul (z w : ℂ) : proj₂ (z • idemE₁ + w • idemE₂) = w := by
  simp

/-- Every bicomplex number `ξ` has the unique idempotent representation
`ξ = proj₁ ξ • idemE₁ + proj₂ ξ • idemE₂`. -/
theorem bicomplex_idem_repr (ξ : Bicomplex) :
    ξ = proj₁ ξ • idemE₁ + proj₂ ξ • idemE₂ := by
  have h := Multicomplex.canonIdem_repr 1 ξ
  change ξ = ∑ k : Fin 2, Multicomplex.projℂ 1 k ξ • Multicomplex.canonIdem ℝ 1 k at h
  conv_lhs => rw [h]
  rw [Fin.sum_univ_two, ← idemE₁_eq_canonIdem, ← idemE₂_eq_canonIdem]
  rfl

/-- Two bicomplex numbers are equal iff their two idempotent projections coincide. -/
theorem bicomplex_eq_iff_proj (ξ η : Bicomplex) :
    ξ = η ↔ proj₁ ξ = proj₁ η ∧ proj₂ ξ = proj₂ η := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [bicomplex_idem_repr ξ, bicomplex_idem_repr η, h1, h2]

/-- Componentwise multiplication in the idempotent representation. -/
theorem bicomplex_mul_idem_repr (ξ η : Bicomplex) :
    ξ * η = (proj₁ ξ * proj₁ η) • idemE₁ + (proj₂ ξ * proj₂ η) • idemE₂ := by
  rw [bicomplex_idem_repr (ξ * η), map_mul, map_mul]

/-- Multiplying `ξ` by `idemE₁` extracts `proj₁ ξ • idemE₁`. -/
@[simp]
theorem mul_idemE₁_eq (ξ : Bicomplex) : ξ * idemE₁ = proj₁ ξ • idemE₁ := by
  rw [idemE₁_eq_canonIdem]
  exact Multicomplex.mul_canonIdem_eq_projℂ_smul 1 0 ξ

/-- Multiplying `ξ` by `idemE₂` extracts `proj₂ ξ • idemE₂`. -/
@[simp]
theorem mul_idemE₂_eq (ξ : Bicomplex) : ξ * idemE₂ = proj₂ ξ • idemE₂ := by
  rw [idemE₂_eq_canonIdem]
  exact Multicomplex.mul_canonIdem_eq_projℂ_smul 1 1 ξ

/-- `z • idemE₁ = 0` iff `z = 0`. -/
theorem smul_idemE₁_eq_zero_iff (z : ℂ) : z • idemE₁ = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hp := congrArg proj₁ h
    simpa using hp
  · rintro rfl
    exact zero_smul ℂ idemE₁

/-- `z • idemE₂ = 0` iff `z = 0`. -/
theorem smul_idemE₂_eq_zero_iff (z : ℂ) : z • idemE₂ = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hp := congrArg proj₂ h
    simpa using hp
  · rintro rfl
    exact zero_smul ℂ idemE₂

/-- `z • idemE₁ = w • idemE₂` iff both complex scalars vanish. -/
theorem smul_idemE₁_eq_smul_idemE₂_iff (z w : ℂ) :
    z • idemE₁ = w • idemE₂ ↔ z = 0 ∧ w = 0 := by
  constructor
  · intro h
    have h1 := congrArg proj₁ h
    have h2 := congrArg proj₂ h
    simp only [map_smul, proj₁_idemE₁, proj₁_idemE₂, proj₂_idemE₁, proj₂_idemE₂, smul_eq_mul,
      mul_one, mul_zero] at h1 h2
    exact ⟨h1, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

end BicomplexScalars

section PrincipalIdealsAndSingularity

/-- The set `O₂` of singular (non-invertible) elements of `Bicomplex`. -/
def singularSet : Set Bicomplex :=
  nonunits Bicomplex

/-- The principal ideal `I₁ = ⟨e₁⟩` in `Bicomplex`. -/
noncomputable def principalIdealE₁ : Ideal Bicomplex :=
  Ideal.span {idemE₁}

/-- The principal ideal `I₂ = ⟨e₂⟩` in `Bicomplex`. -/
noncomputable def principalIdealE₂ : Ideal Bicomplex :=
  Ideal.span {idemE₂}

/-- Membership in `principalIdealE₁` is equivalent to `proj₂ ξ = 0`. -/
@[simp]
theorem mem_principalIdealE₁_iff (ξ : Bicomplex) :
    ξ ∈ principalIdealE₁ ↔ proj₂ ξ = 0 := by
  rw [principalIdealE₁, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨η, rfl⟩
    simp
  · intro h2
    refine ⟨algebraMap ℂ Bicomplex (proj₁ ξ), ?_⟩
    rw [mul_comm, ← Algebra.smul_def]
    conv_lhs => rw [bicomplex_idem_repr ξ, h2, zero_smul, add_zero]

/-- Membership in `principalIdealE₂` is equivalent to `proj₁ ξ = 0`. -/
@[simp]
theorem mem_principalIdealE₂_iff (ξ : Bicomplex) :
    ξ ∈ principalIdealE₂ ↔ proj₁ ξ = 0 := by
  rw [principalIdealE₂, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨η, rfl⟩
    simp
  · intro h1
    refine ⟨algebraMap ℂ Bicomplex (proj₂ ξ), ?_⟩
    rw [mul_comm, ← Algebra.smul_def]
    conv_lhs => rw [bicomplex_idem_repr ξ, h1, zero_smul, zero_add]

/-- A bicomplex number lies in `I₁` iff it equals `z • e₁` for some `z : ℂ`. -/
theorem mem_principalIdealE₁_iff_exists (ξ : Bicomplex) :
    ξ ∈ principalIdealE₁ ↔ ∃ z : ℂ, ξ = z • idemE₁ := by
  rw [mem_principalIdealE₁_iff]
  constructor
  · intro h2
    refine ⟨proj₁ ξ, ?_⟩
    conv_lhs => rw [bicomplex_idem_repr ξ, h2, zero_smul, add_zero]
  · rintro ⟨z, rfl⟩
    simp

/-- A bicomplex number lies in `I₂` iff it equals `z • e₂` for some `z : ℂ`. -/
theorem mem_principalIdealE₂_iff_exists (ξ : Bicomplex) :
    ξ ∈ principalIdealE₂ ↔ ∃ z : ℂ, ξ = z • idemE₂ := by
  rw [mem_principalIdealE₂_iff]
  constructor
  · intro h1
    refine ⟨proj₂ ξ, ?_⟩
    conv_lhs => rw [bicomplex_idem_repr ξ, h1, zero_smul, zero_add]
  · rintro ⟨z, rfl⟩
    simp

/-- A bicomplex number is invertible iff both idempotent projections are nonzero. -/
theorem isUnit_bicomplex_iff (ξ : Bicomplex) :
    IsUnit ξ ↔ proj₁ ξ ≠ 0 ∧ proj₂ ξ ≠ 0 := by
  have h := Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 ξ
  change IsUnit ξ ↔ ∀ k : Fin 2, Multicomplex.projℂ 1 k ξ ≠ 0 at h
  rw [h, Fin.forall_fin_two]
  rfl

/-- A bicomplex number lies in `O₂` iff at least one idempotent projection vanishes. -/
theorem mem_singularSet_iff (ξ : Bicomplex) :
    ξ ∈ singularSet ↔ proj₁ ξ = 0 ∨ proj₂ ξ = 0 := by
  rw [singularSet, mem_nonunits_iff, isUnit_bicomplex_iff]
  tauto

/-- A bicomplex number `ξ` is singular (`ξ ∈ O₂`) if and only if `ξ ∈ I₁ ∪ I₂`. -/
theorem mem_singularSet_iff_mem_union_principalIdeals (ξ : Bicomplex) :
    ξ ∈ singularSet ↔
      ξ ∈ (principalIdealE₁ : Set Bicomplex) ∪ (principalIdealE₂ : Set Bicomplex) := by
  rw [mem_singularSet_iff, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe,
    mem_principalIdealE₁_iff, mem_principalIdealE₂_iff, or_comm]

/-- A bicomplex number `ξ` is non-singular (`IsUnit ξ`) if and only if `ξ ∉ I₁ ∪ I₂`. -/
theorem isUnit_iff_not_mem_union_principalIdeals (ξ : Bicomplex) :
    IsUnit ξ ↔
      ξ ∉ (principalIdealE₁ : Set Bicomplex) ∪ (principalIdealE₂ : Set Bicomplex) := by
  rw [← mem_singularSet_iff_mem_union_principalIdeals, singularSet, mem_nonunits_iff, not_not]

end PrincipalIdealsAndSingularity

section BicomplexTuples

/-- First idempotent component tuple `1_v ∈ ℂ^n` of a bicomplex tuple `v ∈ ℂ₂^n`. -/
noncomputable def vecProj₁ {n : ℕ} (v : Fin n → Bicomplex) : Fin n → ℂ :=
  fun i ↦ proj₁ (v i)

/-- Second idempotent component tuple `2_v ∈ ℂ^n` of a bicomplex tuple `v ∈ ℂ₂^n`. -/
noncomputable def vecProj₂ {n : ℕ} (v : Fin n → Bicomplex) : Fin n → ℂ :=
  fun i ↦ proj₂ (v i)

/-- The `ℂ`-linear embedding `ℂ^n →ₗ[ℂ] ℂ₂^n` multiplying entrywise by `e₁`. -/
noncomputable def vecMulIdem₁ (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → Bicomplex) where
  toFun u i := u i • idemE₁
  map_add' u v := by
    funext i
    exact add_smul (u i) (v i) idemE₁
  map_smul' c u := by
    funext i
    exact mul_smul c (u i) idemE₁

/-- The `ℂ`-linear embedding `ℂ^n →ₗ[ℂ] ℂ₂^n` multiplying entrywise by `e₂`. -/
noncomputable def vecMulIdem₂ (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → Bicomplex) where
  toFun u i := u i • idemE₂
  map_add' u v := by
    funext i
    exact add_smul (u i) (v i) idemE₂
  map_smul' c u := by
    funext i
    exact mul_smul c (u i) idemE₂

/-- Evaluation of `vecProj₁`. -/
@[simp]
theorem vecProj₁_apply {n : ℕ} (v : Fin n → Bicomplex) (i : Fin n) :
    vecProj₁ v i = proj₁ (v i) :=
  rfl

/-- Evaluation of `vecProj₂`. -/
@[simp]
theorem vecProj₂_apply {n : ℕ} (v : Fin n → Bicomplex) (i : Fin n) :
    vecProj₂ v i = proj₂ (v i) :=
  rfl

/-- Evaluation of `vecMulIdem₁`. -/
@[simp]
theorem vecMulIdem₁_apply {n : ℕ} (u : Fin n → ℂ) (i : Fin n) :
    vecMulIdem₁ n u i = u i • idemE₁ :=
  rfl

/-- Evaluation of `vecMulIdem₂`. -/
@[simp]
theorem vecMulIdem₂_apply {n : ℕ} (u : Fin n → ℂ) (i : Fin n) :
    vecMulIdem₂ n u i = u i • idemE₂ :=
  rfl

/-- `vecProj₁` is a left inverse to `vecMulIdem₁`. -/
@[simp]
theorem vecProj₁_vecMulIdem₁ {n : ℕ} (u : Fin n → ℂ) :
    vecProj₁ (vecMulIdem₁ n u) = u := by
  funext i
  simp

/-- `vecProj₂` vanishes on `vecMulIdem₁ u`. -/
@[simp]
theorem vecProj₂_vecMulIdem₁ {n : ℕ} (u : Fin n → ℂ) :
    vecProj₂ (vecMulIdem₁ n u) = 0 := by
  funext i
  simp

/-- `vecProj₁` vanishes on `vecMulIdem₂ u`. -/
@[simp]
theorem vecProj₁_vecMulIdem₂ {n : ℕ} (u : Fin n → ℂ) :
    vecProj₁ (vecMulIdem₂ n u) = 0 := by
  funext i
  simp

/-- `vecProj₂` is a left inverse to `vecMulIdem₂`. -/
@[simp]
theorem vecProj₂_vecMulIdem₂ {n : ℕ} (u : Fin n → ℂ) :
    vecProj₂ (vecMulIdem₂ n u) = u := by
  funext i
  simp

/-- `vecMulIdem₁ n` is injective. -/
theorem vecMulIdem₁_injective (n : ℕ) : Function.Injective (vecMulIdem₁ n) := by
  intro u v h
  have hp := congrArg vecProj₁ h
  simpa using hp

/-- `vecMulIdem₂ n` is injective. -/
theorem vecMulIdem₂_injective (n : ℕ) : Function.Injective (vecMulIdem₂ n) := by
  intro u v h
  have hp := congrArg vecProj₂ h
  simpa using hp

/-- Idempotent representation of a bicomplex tuple `v ∈ ℂ₂^n`. -/
theorem vec_idem_repr {n : ℕ} (v : Fin n → Bicomplex) :
    v = vecMulIdem₁ n (vecProj₁ v) + vecMulIdem₂ n (vecProj₂ v) := by
  funext i
  exact bicomplex_idem_repr (v i)

/-- Two bicomplex tuples are equal iff their idempotent projections coincide. -/
theorem vec_eq_iff_proj {n : ℕ} (u v : Fin n → Bicomplex) :
    u = v ↔ vecProj₁ u = vecProj₁ v ∧ vecProj₂ u = vecProj₂ v := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [vec_idem_repr u, vec_idem_repr v, h1, h2]

/-- Entrywise multiplication of a bicomplex tuple by `idemE₁`. -/
theorem vec_mul_idem₁ {n : ℕ} (v : Fin n → Bicomplex) :
    (fun i ↦ v i * idemE₁) = vecMulIdem₁ n (vecProj₁ v) := by
  funext i
  exact mul_idemE₁_eq (v i)

/-- Entrywise multiplication of a bicomplex tuple by `idemE₂`. -/
theorem vec_mul_idem₂ {n : ℕ} (v : Fin n → Bicomplex) :
    (fun i ↦ v i * idemE₂) = vecMulIdem₂ n (vecProj₂ v) := by
  funext i
  exact mul_idemE₂_eq (v i)

end BicomplexTuples

section BicomplexMatrices

/-- First complex component matrix `1_A ∈ ℂ^{m × n}` of a bicomplex matrix `A ∈ ℂ₂^{m × n}`. -/
noncomputable def matProj₁ {m n : Type*} (A : Matrix m n Bicomplex) : Matrix m n ℂ :=
  A.map proj₁

/-- Second complex component matrix `2_A ∈ ℂ^{m × n}` of a bicomplex matrix `A ∈ ℂ₂^{m × n}`. -/
noncomputable def matProj₂ {m n : Type*} (A : Matrix m n Bicomplex) : Matrix m n ℂ :=
  A.map proj₂

/-- Entrywise evaluation of `matProj₁`. -/
@[simp]
theorem matProj₁_apply {m n : Type*} (A : Matrix m n Bicomplex) (i : m) (j : n) :
    matProj₁ A i j = proj₁ (A i j) :=
  rfl

/-- Entrywise evaluation of `matProj₂`. -/
@[simp]
theorem matProj₂_apply {m n : Type*} (A : Matrix m n Bicomplex) (i : m) (j : n) :
    matProj₂ A i j = proj₂ (A i j) :=
  rfl

/-- Idempotent representation `A = 1_A e₁ + 2_A e₂` of a bicomplex matrix. -/
theorem mat_idem_repr {m n : Type*} (A : Matrix m n Bicomplex) :
    A = (matProj₁ A).map (fun z ↦ z • idemE₁) + (matProj₂ A).map (fun z ↦ z • idemE₂) := by
  refine Matrix.ext fun i j ↦ ?_
  exact bicomplex_idem_repr (A i j)

/-- Two bicomplex matrices are equal iff their two complex component matrices coincide. -/
theorem mat_eq_iff_proj {m n : Type*} (A B : Matrix m n Bicomplex) :
    A = B ↔ matProj₁ A = matProj₁ B ∧ matProj₂ A = matProj₂ B := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [mat_idem_repr A, mat_idem_repr B, h1, h2]

/-- `matProj₁` commutes with matrix multiplication. -/
@[simp]
theorem matProj₁_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n Bicomplex) (B : Matrix n p Bicomplex) :
    matProj₁ (A * B) = matProj₁ A * matProj₁ B := by
  refine Matrix.ext fun i k ↦ ?_
  simp [Matrix.mul_apply]

/-- `matProj₂` commutes with matrix multiplication. -/
@[simp]
theorem matProj₂_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n Bicomplex) (B : Matrix n p Bicomplex) :
    matProj₂ (A * B) = matProj₂ A * matProj₂ B := by
  refine Matrix.ext fun i k ↦ ?_
  simp [Matrix.mul_apply]

/-- `matProj₁` commutes with `Matrix.submatrix`. -/
@[simp]
theorem matProj₁_submatrix {m n l o : Type*}
    (A : Matrix m n Bicomplex) (r : l → m) (c : o → n) :
    matProj₁ (A.submatrix r c) = (matProj₁ A).submatrix r c :=
  rfl

/-- `matProj₂` commutes with `Matrix.submatrix`. -/
@[simp]
theorem matProj₂_submatrix {m n l o : Type*}
    (A : Matrix m n Bicomplex) (r : l → m) (c : o → n) :
    matProj₂ (A.submatrix r c) = (matProj₂ A).submatrix r c :=
  rfl

/-- Row `i` of `matProj₁ A` equals `vecProj₁ (A.row i)`. -/
@[simp]
theorem matProj₁_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) :
    (matProj₁ A).row i = vecProj₁ (A.row i) :=
  rfl

/-- Row `i` of `matProj₂ A` equals `vecProj₂ (A.row i)`. -/
@[simp]
theorem matProj₂_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) :
    (matProj₂ A).row i = vecProj₂ (A.row i) :=
  rfl

/-- Column `j` of `matProj₁ A` equals `vecProj₁ (A.col j)`. -/
@[simp]
theorem matProj₁_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (j : Fin n) :
    (matProj₁ A).col j = vecProj₁ (A.col j) :=
  rfl

/-- Column `j` of `matProj₂ A` equals `vecProj₂ (A.col j)`. -/
@[simp]
theorem matProj₂_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (j : Fin n) :
    (matProj₂ A).col j = vecProj₂ (A.col j) :=
  rfl

/-- A square bicomplex matrix `A` is non-singular if `det(A) ∉ O₂` (equivalently `IsUnit A.det`). -/
def IsNonsingularBicomplexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) : Prop :=
  A.det ∉ singularSet

/-- A square bicomplex matrix `A` is singular if `det(A) ∈ O₂`. -/
def IsSingularBicomplexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) : Prop :=
  A.det ∈ singularSet

/-- Unfolding lemma for `IsNonsingularBicomplexMatrix`. -/
theorem isNonsingularBicomplexMatrix_iff_isUnit {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsNonsingularBicomplexMatrix A ↔ IsUnit A.det := by
  rw [IsNonsingularBicomplexMatrix, singularSet, mem_nonunits_iff, not_not]

/-- Unfolding lemma for `IsSingularBicomplexMatrix`. -/
theorem isSingularBicomplexMatrix_iff_not_isUnit {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsSingularBicomplexMatrix A ↔ ¬IsUnit A.det := by
  rw [IsSingularBicomplexMatrix, singularSet, mem_nonunits_iff]

/-- Determinant decomposition of a square bicomplex matrix:
`det(A) = det(1_A) e₁ + det(2_A) e₂`. -/
theorem det_bicomplex_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    A.det = (matProj₁ A).det • idemE₁ + (matProj₂ A).det • idemE₂ := by
  have h1 : proj₁ A.det = (matProj₁ A).det := proj₁.toRingHom.map_det A
  have h2 : proj₂ A.det = (matProj₂ A).det := proj₂.toRingHom.map_det A
  conv_lhs => rw [bicomplex_idem_repr A.det, h1, h2]

/-- A square bicomplex matrix `A` is non-singular iff `det(1_A) ≠ 0` and `det(2_A) ≠ 0`. -/
theorem isNonsingular_iff_det_proj_ne_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsNonsingularBicomplexMatrix A ↔ (matProj₁ A).det ≠ 0 ∧ (matProj₂ A).det ≠ 0 := by
  have h1 : proj₁ A.det = (matProj₁ A).det := proj₁.toRingHom.map_det A
  have h2 : proj₂ A.det = (matProj₂ A).det := proj₂.toRingHom.map_det A
  rw [isNonsingularBicomplexMatrix_iff_isUnit, isUnit_bicomplex_iff, h1, h2]

/-- A square bicomplex matrix `A` is singular iff `det(1_A) = 0` or `det(2_A) = 0`. -/
theorem isSingular_iff_det_proj_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsSingularBicomplexMatrix A ↔ (matProj₁ A).det = 0 ∨ (matProj₂ A).det = 0 := by
  have h1 : proj₁ A.det = (matProj₁ A).det := proj₁.toRingHom.map_det A
  have h2 : proj₂ A.det = (matProj₂ A).det := proj₂.toRingHom.map_det A
  rw [IsSingularBicomplexMatrix, mem_singularSet_iff, h1, h2]

end BicomplexMatrices

end Papers.arxiv_2412_05682
