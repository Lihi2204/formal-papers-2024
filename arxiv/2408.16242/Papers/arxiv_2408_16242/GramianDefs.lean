module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.HaradaNumber
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.ClassEquation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Group.Conj
import TauCeti.RepresentationTheory.CharacterTable.RealClasses

/-!
# Trace Hermitian Form, Gramian Determinants, and Group-Algebra Invariants

This module sets up the Section 2.1 Hermitian form, Gramian matrices, Gramian determinants, and
basis indices on a finite-dimensional complex algebra equipped with a skew-linear involution,
together with the Section 2.2 group-algebra invariants $c(G)$, $\gamma(G)$, and $\mu(G)$ on the
center $Z(\mathbb{C} G)$ of a finite group algebra.

## Main declarations

* `Papers.«arxiv-2408.16242».traceForm`, `gramMatrix`, `gramDet`, `basisIndex`: trace-induced
  sesquilinear form $\langle u \mid v \rangle = \mathrm{tr}(\bar u v)$, Gramian matrix
  $\Gamma(\mathcal{B})$, Gramian determinant $\gamma(\mathcal{B}) = |\det \Gamma(\mathcal{B})|$,
  and basis index $[\mathcal{B}_2 : \mathcal{B}_1]$.
* `Papers.«arxiv-2408.16242».gramDet_eq_basisIndex_sq_mul`: equation `(2.1)` (`\label{eqn3-2}`),
  $\gamma(\mathcal{B}_2) = [\mathcal{B}_2 : \mathcal{B}_1]^2 \gamma(\mathcal{B}_1)$.
* `Papers.«arxiv-2408.16242».gramDet_reindex`, `gramDet_smul_unit`, `gramDet_sigma_orthogonal`,
  `gramDet_kronecker`: reindexing, unitary rescaling, orthogonal-block factorization, and
  Kronecker-product determinant formulas.
* `Papers.«arxiv-2408.16242».groupAlgConj`, `centerConj`, `centerInner`: the skew-linear
  anti-automorphism $\overline{[g]} = [g^{-1}]$ on $\mathbb{C} G$, its restriction to
  $Z(\mathbb{C} G)$, and the center Hermitian form.
* `Papers.«arxiv-2408.16242».cVal`, `gammaVal`, `muVal`: the centralizer-order product $c(G)$,
  class-sum Gramian determinant $\gamma(G)$, and ratio $\mu(G) = \gamma(G) / c(G)$, together with
  isomorphism invariance along any `G ≃* H`.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 2.1 (`\label{eqn3-2}`): `traceForm`, `gramMatrix`, `gramDet`, `basisIndex`,
    `gramDet_eq_basisIndex_sq_mul`.
  * Section 2.2: `groupAlgConj`, `centerConj`, `centerInner`, `cVal`, `gammaVal`, `muVal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped Matrix BigOperators Kronecker

universe u v

/-! ### Section 2.1: Trace Hermitian form, Gramian determinant, and basis index -/

section HermitianSpace

variable {Z : Type u} [Ring Z] [Algebra ℂ Z]

/-- The trace-induced sesquilinear form `⟨u | v⟩ := tr_Z (conj u * v)` on a `ℂ`-algebra `Z`
equipped with a skew-linear endomorphism `conj : Z →ₛₗ[starRingEnd ℂ] Z`. -/
noncomputable def traceForm (conj : Z →ₛₗ[starRingEnd ℂ] Z) (u v : Z) : ℂ :=
  LinearMap.trace ℂ Z (Algebra.lmul ℂ Z (conj u * v))

/-- Definitional equation for `traceForm`. -/
theorem traceForm_def (conj : Z →ₛₗ[starRingEnd ℂ] Z) (u v : Z) :
    traceForm conj u v = LinearMap.trace ℂ Z (Algebra.lmul ℂ Z (conj u * v)) :=
  (rfl)

@[simp]
theorem traceForm_zero_left (conj : Z →ₛₗ[starRingEnd ℂ] Z) (v : Z) :
    traceForm conj 0 v = 0 := by
  simp [traceForm_def]

@[simp]
theorem traceForm_zero_right (conj : Z →ₛₗ[starRingEnd ℂ] Z) (u : Z) :
    traceForm conj u 0 = 0 := by
  simp [traceForm_def]

theorem traceForm_add_left (conj : Z →ₛₗ[starRingEnd ℂ] Z) (u₁ u₂ v : Z) :
    traceForm conj (u₁ + u₂) v = traceForm conj u₁ v + traceForm conj u₂ v := by
  simp [traceForm_def, add_mul, map_add]

theorem traceForm_add_right (conj : Z →ₛₗ[starRingEnd ℂ] Z) (u v₁ v₂ : Z) :
    traceForm conj u (v₁ + v₂) = traceForm conj u v₁ + traceForm conj u v₂ := by
  simp [traceForm_def, mul_add, map_add]

theorem traceForm_smul_left (conj : Z →ₛₗ[starRingEnd ℂ] Z) (c : ℂ) (u v : Z) :
    traceForm conj (c • u) v = star c * traceForm conj u v := by
  simp [traceForm_def, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]

theorem traceForm_smul_right (conj : Z →ₛₗ[starRingEnd ℂ] Z) (c : ℂ) (u v : Z) :
    traceForm conj u (c • v) = c * traceForm conj u v := by
  simp [traceForm_def, Algebra.mul_smul_comm, map_smul, smul_eq_mul]

theorem traceForm_sum_left {ι : Type*} (conj : Z →ₛₗ[starRingEnd ℂ] Z) (s : Finset ι)
    (f : ι → Z) (v : Z) :
    traceForm conj (∑ i ∈ s, f i) v = ∑ i ∈ s, traceForm conj (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, traceForm_add_left, ih]

theorem traceForm_sum_right {ι : Type*} (conj : Z →ₛₗ[starRingEnd ℂ] Z) (s : Finset ι)
    (u : Z) (f : ι → Z) :
    traceForm conj u (∑ i ∈ s, f i) = ∑ i ∈ s, traceForm conj u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, traceForm_add_right, ih]

/-- A `ℂ`-algebra isomorphism intertwining skew-linear endomorphisms preserves `traceForm`. -/
theorem traceForm_map_algEquiv {Z' : Type v} [Ring Z'] [Algebra ℂ Z']
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (conj' : Z' →ₛₗ[starRingEnd ℂ] Z')
    (e : Z ≃ₐ[ℂ] Z') (he : ∀ x, e (conj x) = conj' (e x)) (u v : Z) :
    traceForm conj' (e u) (e v) = traceForm conj u v := by
  rw [traceForm_def, traceForm_def, ← he u, ← map_mul]
  have hconj :
      Algebra.lmul ℂ Z' (e (conj u * v)) =
        e.toLinearEquiv.conj (Algebra.lmul ℂ Z (conj u * v)) := by
    ext x
    simp [LinearEquiv.conj_apply]
  rw [hconj, LinearMap.trace_conj']

/-- The Gramian matrix `Γ(B) = (⟨vᵢ | vⱼ⟩)_{i, j}` of an indexed family `B : ι → Z`. -/
noncomputable def gramMatrix {ι : Type*} (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ traceForm conj (B i) (B j)

/-- Definitional equation for `gramMatrix`. -/
theorem gramMatrix_def {ι : Type*} (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) :
    gramMatrix conj B = Matrix.of fun i j ↦ traceForm conj (B i) (B j) :=
  (rfl)

@[simp]
theorem gramMatrix_apply {ι : Type*} (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) (i j : ι) :
    gramMatrix conj B i j = traceForm conj (B i) (B j) :=
  (rfl)

/-- The Gramian determinant `γ(B) = |det Γ(B)|` of a finite indexed family `B : ι → Z`. -/
noncomputable def gramDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) : ℝ :=
  ‖(gramMatrix conj B).det‖

/-- Definitional equation for `gramDet`. -/
theorem gramDet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) :
    gramDet conj B = ‖(gramMatrix conj B).det‖ :=
  (rfl)

/-- Every Gramian determinant is nonnegative. -/
theorem gramDet_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) :
    0 ≤ gramDet conj B :=
  norm_nonneg _

/-- `gramDet` is invariant under a skew-equivariant `ℂ`-algebra isomorphism. -/
theorem gramDet_map_algEquiv {Z' : Type v} [Ring Z'] [Algebra ℂ Z']
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (conj' : Z' →ₛₗ[starRingEnd ℂ] Z')
    (e : Z ≃ₐ[ℂ] Z') (he : ∀ x, e (conj x) = conj' (e x)) (B : ι → Z) :
    gramDet conj' (fun i ↦ e (B i)) = gramDet conj B := by
  rw [gramDet_def, gramDet_def]
  congr 2
  ext i j
  exact traceForm_map_algEquiv conj conj' e he (B i) (B j)

/-- `gramDet` does not depend on the ordering or indexing bijection of the family. -/
theorem gramDet_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) (e : ι' ≃ ι) :
    gramDet conj (B ∘ e) = gramDet conj B := by
  rw [gramDet_def, gramDet_def]
  have hsub : gramMatrix conj (B ∘ e) = (gramMatrix conj B).submatrix e e := by
    ext i j
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- **Change-of-family formula for Gramian matrices**: if `B₂ i = ∑ j, T j i • B₁ j`, then
`Γ(B₂) = Tᴴ * Γ(B₁) * T`. -/
theorem gramMatrix_of_linearComb {ι : Type*} [Fintype ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B₁ B₂ : ι → Z) (T : Matrix ι ι ℂ)
    (hT : ∀ i, B₂ i = ∑ j, T j i • B₁ j) :
    gramMatrix conj B₂ = Tᴴ * gramMatrix conj B₁ * T := by
  ext i k
  rw [gramMatrix_apply, hT i, hT k, traceForm_sum_left]
  simp_rw [traceForm_sum_right, traceForm_smul_left, traceForm_smul_right]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gramMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Change-of-family formula for Gramian determinants**: if `B₂ i = ∑ j, T j i • B₁ j`, then
`γ(B₂) = |det T|² · γ(B₁)`. -/
theorem gramDet_of_linearComb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B₁ B₂ : ι → Z) (T : Matrix ι ι ℂ)
    (hT : ∀ i, B₂ i = ∑ j, T j i • B₁ j) :
    gramDet conj B₂ = ‖T.det‖ ^ 2 * gramDet conj B₁ := by
  rw [gramDet_def, gramDet_def, gramMatrix_of_linearComb conj B₁ B₂ T hT,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_mul,
    norm_star, sq]
  ring

/-- Scaling each vector of a family by a unit-modulus scalar preserves `gramDet`. -/
theorem gramDet_smul_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : ι → Z) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    gramDet conj (fun i ↦ c i • B i) = gramDet conj B := by
  have hT : ∀ i, c i • B i = ∑ j, Matrix.diagonal c j i • B j := fun i ↦ by
    simp [Matrix.diagonal]
  rw [gramDet_of_linearComb conj B (fun i ↦ c i • B i) (Matrix.diagonal c) hT,
    Matrix.det_diagonal, norm_prod]
  have h1 : ∏ i : ι, ‖c i‖ = 1 := Finset.prod_eq_one fun i _ ↦ hc i
  rw [h1, one_pow, one_mul]

/-- The **index** `[B₂ : b₁] := |det T_{b₁, B₂}|` of a family `B₂ : ι → S` with respect to a
basis `b₁ : Module.Basis ι ℂ S` of a subspace `S ≤ Z`. -/
noncomputable def basisIndex {S : Submodule ℂ Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℂ S) (B₂ : ι → S) : ℝ :=
  ‖(b₁.toMatrix B₂).det‖

/-- Definitional equation for `basisIndex`. -/
theorem basisIndex_def {S : Submodule ℂ Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℂ S) (B₂ : ι → S) :
    basisIndex b₁ B₂ = ‖(b₁.toMatrix B₂).det‖ :=
  (rfl)

/-- Every basis index is nonnegative. -/
theorem basisIndex_nonneg {S : Submodule ℂ Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℂ S) (B₂ : ι → S) :
    0 ≤ basisIndex b₁ B₂ :=
  norm_nonneg _

/-- **Gramian change-of-basis formula (equation `(2.1)`, `\label{eqn3-2}`)**:
for a basis `b₁` of a subspace `S ≤ Z` and any family `B₂ : ι → S`,
`γ(B₂) = [B₂ : b₁]² · γ(b₁)`. -/
theorem gramDet_eq_basisIndex_sq_mul {S : Submodule ℂ Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (b₁ : Module.Basis ι ℂ S) (B₂ : ι → S) :
    gramDet conj (fun i ↦ (B₂ i : Z)) =
      (basisIndex b₁ B₂) ^ 2 * gramDet conj (fun i ↦ (b₁ i : Z)) := by
  rw [basisIndex_def]
  refine gramDet_of_linearComb conj (fun i ↦ (b₁ i : Z)) (fun i ↦ (B₂ i : Z))
    (b₁.toMatrix B₂) fun i ↦ ?_
  have hrepr : B₂ i = ∑ j, b₁.toMatrix B₂ j i • b₁ j := by
    simp [Module.Basis.toMatrix_apply]
  rw [hrepr, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ ↦ rfl

/-- Reciprocal identity `[b₁ : b₂] · [b₂ : b₁] = 1` for two bases of the same subspace `S`. -/
theorem basisIndex_mul_symm {S : Submodule ℂ Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι ℂ S) :
    basisIndex b₁ b₂ * basisIndex b₂ b₁ = 1 := by
  rw [basisIndex_def, basisIndex_def, ← norm_mul, ← Matrix.det_mul,
    Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one, norm_one]

/-- Block-diagonal determinant identity for a matrix on a sigma type whose off-diagonal blocks
vanish. -/
theorem det_blockDiagonal_sigma {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    (M : Matrix (Σ a, β a) (Σ a, β a) ℂ)
    (hblock : ∀ a₁ a₂ (i₁ : β a₁) (i₂ : β a₂), a₁ ≠ a₂ → M ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ = 0) :
    M.det = ∏ a : α, (Matrix.of fun i j : β a ↦ M ⟨a, i⟩ ⟨a, j⟩).det := by
  suffices hfin : ∀ s : Finset α,
      (Matrix.of fun p q : (Σ a : ↥s, β a.1) ↦ M ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩).det =
        ∏ a ∈ s, (Matrix.of fun i j : β a ↦ M ⟨a, i⟩ ⟨a, j⟩).det by
    let e : (Σ a : ↥(Finset.univ : Finset α), β a.1) ≃ (Σ a : α, β a) :=
      { toFun := fun p ↦ ⟨p.1.1, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsub : M.submatrix e e =
        Matrix.of fun p q : (Σ a : ↥(Finset.univ : Finset α), β a.1) ↦
          M ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩ := rfl
    rw [← Matrix.det_submatrix_equiv_self e M, hsub, hfin Finset.univ]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (Σ a : ↥(∅ : Finset α), β a.1) := ⟨fun p ↦ Finset.notMem_empty _ p.1.2⟩
    simp [Matrix.det_isEmpty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    let e : (β a ⊕ (Σ x : ↥s, β x.1)) ≃ (Σ x : ↥(insert a s), β x.1) :=
      { toFun := Sum.elim
          (fun i ↦ ⟨⟨a, Finset.mem_insert_self a s⟩, i⟩)
          (fun p ↦ ⟨⟨p.1.1, Finset.mem_insert_of_mem p.1.2⟩, p.2⟩)
        invFun := fun p ↦
          if h : p.1.1 = a then Sum.inl (h ▸ p.2)
          else Sum.inr ⟨⟨p.1.1, (Finset.mem_insert.mp p.1.2).resolve_left h⟩, p.2⟩
        left_inv := by
          rintro (i | ⟨⟨x, hx⟩, i⟩)
          · simp
          · have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
            simp [hne]
        right_inv := by
          rintro ⟨⟨x, hx⟩, i⟩
          by_cases h : x = a
          · subst h
            simp
          · simp [h] }
    have hfrom :
        (Matrix.of fun p q : (Σ x : ↥(insert a s), β x.1) ↦ M ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩).submatrix
          e e =
          Matrix.fromBlocks
            (Matrix.of fun i j : β a ↦ M ⟨a, i⟩ ⟨a, j⟩)
            0
            0
            (Matrix.of fun p q : (Σ x : ↥s, β x.1) ↦ M ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩) := by
      ext (i | ⟨⟨x, hx⟩, i⟩) (j | ⟨⟨y, hy⟩, j⟩)
      · rfl
      · have hne : a ≠ y := fun h ↦ ha (h ▸ hy)
        exact hblock a y i j hne
      · have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
        exact hblock x a i j hne
      · rfl
    rw [← Matrix.det_submatrix_equiv_self e, hfrom, Matrix.det_fromBlocks_zero₂₁]

/-- **Orthogonal-block factorization of `gramDet`**: if a family indexed by `Σ a, β a` has
pairwise orthogonal blocks with respect to `traceForm conj`, then its Gramian determinant is the
product of the block Gramian determinants. -/
theorem gramDet_sigma_orthogonal {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (B : (Σ a, β a) → Z)
    (horth : ∀ a₁ a₂ (i₁ : β a₁) (i₂ : β a₂),
      a₁ ≠ a₂ → traceForm conj (B ⟨a₁, i₁⟩) (B ⟨a₂, i₂⟩) = 0) :
    gramDet conj B = ∏ a : α, gramDet conj (fun i : β a ↦ B ⟨a, i⟩) := by
  rw [gramDet_def, det_blockDiagonal_sigma (gramMatrix conj B) horth, norm_prod]
  rfl

/-- Kronecker-product norm formula for Gramian determinants: if a Gramian matrix on `α × β`
factors entrywise as `A i m * B j n`, then its Gramian determinant is
`‖det A‖ ^ |β| · ‖det B‖ ^ |α|`. -/
theorem gramDet_kronecker {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (conj : Z →ₛₗ[starRingEnd ℂ] Z) (F : α × β → Z) (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (hF : ∀ i m j n, traceForm conj (F (i, j)) (F (m, n)) = A i m * B j n) :
    gramDet conj F = ‖A.det‖ ^ Fintype.card β * ‖B.det‖ ^ Fintype.card α := by
  have hmat : gramMatrix conj F = A ⊗ₖ B := by
    ext ⟨i, j⟩ ⟨m, n⟩
    simp [gramMatrix_apply, hF, Matrix.kroneckerMap_apply]
  rw [gramDet_def, hmat, Matrix.det_kronecker, norm_mul, norm_pow, norm_pow]

end HermitianSpace

/-! ### Section 2.2: Group-algebra skew-linear involution and `c(G)`, `γ(G)`, `μ(G)` -/

section GroupAlgebra

variable (G : Type u) [Group G]

/-- The skew-linear anti-automorphism `∑ c_g [g] ↦ ∑ c̄_g [g⁻¹]` on the complex group algebra
`ℂ[G]`. -/
noncomputable def groupAlgConj : MonoidAlgebra ℂ G →ₛₗ[starRingEnd ℂ] MonoidAlgebra ℂ G where
  toFun x :=
    MonoidAlgebra.ofCoeff
      (Finsupp.equivMapDomain (Equiv.inv G) (x.coeff.mapRange (starRingEnd ℂ) (map_zero _)))
  map_add' x y := by
    ext g
    simp [Finsupp.equivMapDomain_apply]
  map_smul' r x := by
    ext g
    simp [Finsupp.equivMapDomain_apply]

/-- Coefficient formula for `groupAlgConj`: `(groupAlgConj G x).coeff g = star (x.coeff g⁻¹)`. -/
@[simp]
theorem groupAlgConj_coeff (x : MonoidAlgebra ℂ G) (g : G) :
    (groupAlgConj G x).coeff g = star (x.coeff g⁻¹) := by
  change (Finsupp.equivMapDomain (Equiv.inv G)
    (x.coeff.mapRange (starRingEnd ℂ) (map_zero _))) g = star (x.coeff g⁻¹)
  simp [Finsupp.equivMapDomain_apply]

@[simp]
theorem groupAlgConj_single (g : G) (c : ℂ) :
    groupAlgConj G (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ (star c) := by
  classical
  ext h
  simp only [groupAlgConj_coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hh : g = h⁻¹
  · subst hh
    simp
  · have hne : g⁻¹ ≠ h := fun h' ↦ hh (by rw [← h', inv_inv])
    simp [hh, hne]

theorem groupAlgConj_of (g : G) :
    groupAlgConj G (MonoidAlgebra.of ℂ G g) = MonoidAlgebra.of ℂ G g⁻¹ := by
  simp [MonoidAlgebra.of_apply]

@[simp]
theorem groupAlgConj_one : groupAlgConj G (1 : MonoidAlgebra ℂ G) = 1 := by
  simp [MonoidAlgebra.one_def]

/-- `groupAlgConj` is an anti-homomorphism of algebras: `conj (x * y) = conj y * conj x`. -/
theorem groupAlgConj_mul (x y : MonoidAlgebra ℂ G) :
    groupAlgConj G (x * y) = groupAlgConj G y * groupAlgConj G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, mul_add, map_add, hx₁, hx₂]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, map_add, hy₁, hy₂]
    | single h b =>
      simp only [MonoidAlgebra.single_mul_single, groupAlgConj_single, mul_inv_rev, star_mul',
        mul_comm (star a)]

/-- `groupAlgConj` is an involution. -/
@[simp]
theorem groupAlgConj_involutive (x : MonoidAlgebra ℂ G) :
    groupAlgConj G (groupAlgConj G x) = x := by
  ext g
  simp

/-- `groupAlgConj` maps the class sum `[K]` to the inverse class sum `[K⁻¹]`. -/
theorem groupAlgConj_classSum [Fintype G] [DecidableEq G] (C : ConjClasses G) :
    groupAlgConj G (TauCeti.classSum ℂ C) = TauCeti.classSum ℂ C⁻¹ := by
  ext g
  simp only [groupAlgConj_coeff, TauCeti.classSum_coeff]
  have hiff : ConjClasses.mk g⁻¹ = C ↔ ConjClasses.mk g = C⁻¹ := by
    rw [← ConjClasses.inv_mk, inv_eq_iff_eq_inv]
  by_cases hg : ConjClasses.mk g = C⁻¹
  · simp [hg, hiff.mpr hg]
  · simp [hg, mt hiff.mp hg]

/-- `groupAlgConj` preserves the center `Z(ℂ[G])`. -/
theorem groupAlgConj_mem_center {x : MonoidAlgebra ℂ G}
    (hx : x ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    groupAlgConj G x ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  rw [Subalgebra.mem_center_iff] at hx ⊢
  intro a
  have h := congrArg (groupAlgConj G) (hx (groupAlgConj G a))
  simpa only [groupAlgConj_mul, groupAlgConj_involutive] using h.symm

/-- The restriction of `groupAlgConj` to the center `Z(ℂ[G])`, where it is a skew-linear
involutive algebra automorphism. -/
noncomputable def centerConj :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) →ₛₗ[starRingEnd ℂ]
      Subalgebra.center ℂ (MonoidAlgebra ℂ G) where
  toFun z := ⟨groupAlgConj G z.1, groupAlgConj_mem_center G z.2⟩
  map_add' z w := Subtype.ext (map_add (groupAlgConj G) z.1 w.1)
  map_smul' r z := Subtype.ext (map_smulₛₗ (groupAlgConj G) r z.1)

@[simp]
theorem centerConj_coe (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    (centerConj G z : MonoidAlgebra ℂ G) = groupAlgConj G z.1 :=
  (rfl)

@[simp]
theorem centerConj_one : centerConj G 1 = 1 :=
  Subtype.ext (groupAlgConj_one G)

theorem centerConj_mul (z w : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    centerConj G (z * w) = centerConj G z * centerConj G w := by
  apply Subtype.ext
  change groupAlgConj G (z.1 * w.1) = groupAlgConj G z.1 * groupAlgConj G w.1
  rw [groupAlgConj_mul, Subalgebra.mem_center_iff.mp (groupAlgConj_mem_center G z.2)]

@[simp]
theorem centerConj_involutive (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    centerConj G (centerConj G z) = z :=
  Subtype.ext (groupAlgConj_involutive G z.1)

theorem centerConj_classSumCenter [Fintype G] [DecidableEq G] (C : ConjClasses G) :
    centerConj G (TauCeti.classSumCenter (k := ℂ) C) = TauCeti.classSumCenter (k := ℂ) C⁻¹ := by
  apply Subtype.ext
  rw [centerConj_coe, TauCeti.classSumCenter_coe, TauCeti.classSumCenter_coe]
  exact groupAlgConj_classSum G C

variable {G}

/-- The Hermitian trace inner product `⟨u | v⟩ = tr_{Z(ℂ G)} (ū v)` on `Z(ℂ[G])`. -/
noncomputable def centerInner (u v : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) : ℂ :=
  traceForm (centerConj G) u v

/-- Definitional equation for `centerInner`. -/
theorem centerInner_def (u v : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    centerInner u v = traceForm (centerConj G) u v :=
  (rfl)

private theorem mapDomain_equiv_coeff {H : Type v} [Group H] (e : G ≃* H)
    (a : MonoidAlgebra ℂ G) (x : H) :
    (MonoidAlgebra.mapDomain e a).coeff x = a.coeff (e.symm x) := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ha₁, ha₂]
  | single g c =>
    simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : e g = x
    · have hg : g = e.symm x := by rw [← h, e.symm_apply_apply]
      simp [hg]
    · have hg : g ≠ e.symm x := fun h' ↦ h (by rw [h', e.apply_symm_apply])
      simp [h, hg]

/-- Algebra isomorphism on centers of group algebras induced by a group isomorphism `e : G ≃* H`. -/
noncomputable def centerAlgEquivOfMulEquiv {H : Type v} [Group H] (e : G ≃* H) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₐ[ℂ] Subalgebra.center ℂ (MonoidAlgebra ℂ H) :=
  let φ : MonoidAlgebra ℂ G ≃ₐ[ℂ] MonoidAlgebra ℂ H :=
    { MonoidAlgebra.mapDomainAlgHom ℂ ℂ e.toMonoidHom with
      invFun := MonoidAlgebra.mapDomainAlgHom ℂ ℂ e.symm.toMonoidHom
      left_inv := fun x ↦ by
        ext g
        change (MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.mapDomain e x)).coeff g = x.coeff g
        rw [mapDomain_equiv_coeff e.symm, mapDomain_equiv_coeff e]
        simp
      right_inv := fun x ↦ by
        ext h
        change (MonoidAlgebra.mapDomain e (MonoidAlgebra.mapDomain e.symm x)).coeff h = x.coeff h
        rw [mapDomain_equiv_coeff e, mapDomain_equiv_coeff e.symm]
        simp }
  { toFun := fun z ↦ ⟨φ z.1, by
      rw [Subalgebra.mem_center_iff]
      intro b
      have h := congrArg φ (Subalgebra.mem_center_iff.mp z.2 (φ.symm b))
      simpa [map_mul] using h⟩
    invFun := fun z ↦ ⟨φ.symm z.1, by
      rw [Subalgebra.mem_center_iff]
      intro a
      have h := congrArg φ.symm (Subalgebra.mem_center_iff.mp z.2 (φ a))
      simpa [map_mul] using h⟩
    left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
    right_inv := fun z ↦ Subtype.ext (φ.apply_symm_apply z.1)
    map_mul' := fun z w ↦ Subtype.ext (map_mul φ z.1 w.1)
    map_add' := fun z w ↦ Subtype.ext (map_add φ z.1 w.1)
    commutes' := fun r ↦ Subtype.ext (φ.commutes r) }

@[simp]
theorem centerAlgEquivOfMulEquiv_coe {H : Type v} [Group H] (e : G ≃* H)
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    (centerAlgEquivOfMulEquiv e z : MonoidAlgebra ℂ H) = MonoidAlgebra.mapDomain e z.1 :=
  (rfl)

theorem centerAlgEquivOfMulEquiv_classSumCenter {H : Type v} [Group H]
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] (e : G ≃* H) (C : ConjClasses G) :
    centerAlgEquivOfMulEquiv e (TauCeti.classSumCenter (k := ℂ) C) =
      TauCeti.classSumCenter (k := ℂ) (ConjClasses.map e.toMonoidHom C) := by
  apply Subtype.ext
  ext h
  rw [centerAlgEquivOfMulEquiv_coe, TauCeti.classSumCenter_coe, TauCeti.classSumCenter_coe]
  change (MonoidAlgebra.mapDomain e (TauCeti.classSum ℂ C)).coeff h =
    (TauCeti.classSum ℂ (ConjClasses.map e.toMonoidHom C)).coeff h
  rw [mapDomain_equiv_coeff e, TauCeti.classSum_coeff, TauCeti.classSum_coeff]
  have hiff : ConjClasses.mk (e.symm h) = C ↔
      ConjClasses.mk h = ConjClasses.map e.toMonoidHom C := by
    constructor
    · intro h1
      rw [← h1, ConjClasses.map_mk]
      simp
    · intro h2
      have h3 := congrArg (ConjClasses.map e.symm.toMonoidHom) h2
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      simpa [ConjClasses.map_mk] using h3
  simp only [hiff]

theorem centerAlgEquivOfMulEquiv_conj {H : Type v} [Group H] (e : G ≃* H)
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    centerAlgEquivOfMulEquiv e (centerConj G z) = centerConj H (centerAlgEquivOfMulEquiv e z) := by
  apply Subtype.ext
  ext h
  rw [centerAlgEquivOfMulEquiv_coe, centerConj_coe, centerConj_coe, groupAlgConj_coeff,
    centerAlgEquivOfMulEquiv_coe, mapDomain_equiv_coeff e, mapDomain_equiv_coeff e,
    groupAlgConj_coeff, map_inv e.symm]

end GroupAlgebra

section GroupInvariants

/-- The centralizer-order product `c(G) := ∏_{K ∈ Conj(G)} |C_G(g_K)|`, equal to
`∏_{K ∈ Conj(G)} |G| / |K|`. -/
noncomputable def cVal (G : Type u) [Group G] : ℕ :=
  ∏ᶠ C : ConjClasses G, (Nat.card G / Nat.card C.carrier)

/-- Definitional equation for `cVal`. -/
theorem cVal_def (G : Type u) [Group G] :
    cVal G = ∏ᶠ C : ConjClasses G, (Nat.card G / Nat.card C.carrier) :=
  (rfl)

/-- Evaluates `cVal G` as a `Finset.prod` for any `Fintype (ConjClasses G)`. -/
theorem cVal_eq_prod {G : Type u} [Group G] [Fintype (ConjClasses G)] :
    cVal G = ∏ C : ConjClasses G, (Nat.card G / Nat.card C.carrier) := by
  rw [cVal_def, finprod_eq_prod_of_fintype]

/-- For every `g : G`, `|G| / |g^G| = |C_G(g)|`. -/
theorem natCard_div_conjClass_eq_centralizer {G : Type u} [Group G] [Finite G] (g : G) :
    Nat.card G / Nat.card (ConjClasses.mk g).carrier =
      Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  have hmul :
      Nat.card (Subgroup.centralizer ({g} : Set G)) * Nat.card (ConjClasses.mk g).carrier =
        Nat.card G := by
    rw [mul_comm, ConjClasses.card_carrier_mk g]
    exact Subgroup.index_mul_card (Subgroup.centralizer ({g} : Set G))
  have hpos : 0 < Nat.card (ConjClasses.mk g).carrier := by
    have : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    exact Nat.card_pos
  exact Nat.div_eq_of_eq_mul_left hpos hmul.symm

/-- Evaluates `cVal G` as `∏ C, |C_G(r C)|` for any choice of conjugacy-class
representatives `r`. -/
theorem cVal_eq_prod_centralizer {G : Type u} [Group G] [Finite G] [Fintype (ConjClasses G)]
    (r : ConjClasses G → G) (hr : ∀ C, ConjClasses.mk (r C) = C) :
    cVal G = ∏ C : ConjClasses G, Nat.card (Subgroup.centralizer ({r C} : Set G)) := by
  rw [cVal_eq_prod]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  conv_lhs => rw [← hr C]
  exact natCard_div_conjClass_eq_centralizer (r C)

/-- `c(G)` is strictly positive for every finite group `G`. -/
theorem cVal_pos (G : Type u) [Group G] [Finite G] : 0 < cVal G := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  rw [cVal_eq_prod]
  refine Finset.prod_pos fun C _ ↦ ?_
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [natCard_div_conjClass_eq_centralizer]
  exact Nat.card_pos

/-- `c(G)` is nonzero for every finite group `G`. -/
theorem cVal_ne_zero (G : Type u) [Group G] [Finite G] : cVal G ≠ 0 :=
  (cVal_pos G).ne'

/-- `c(G)` is invariant under group isomorphism. -/
theorem cVal_congr {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : cVal G = cVal H := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : Fintype (ConjClasses H) := Fintype.ofFinite (ConjClasses H)
  let eC : ConjClasses G ≃ ConjClasses H := e.conjClassesEquiv
  rw [cVal_eq_prod, cVal_eq_prod]
  refine Fintype.prod_equiv eC _ _ fun C ↦ ?_
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have h1 : eC (ConjClasses.mk g) = ConjClasses.mk (e g) := by
    simp [eC]
  rw [h1, natCard_div_conjClass_eq_centralizer, natCard_div_conjClass_eq_centralizer]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, by
        rw [Subgroup.mem_centralizer_iff]
        intro m hm
        rw [Set.mem_singleton_iff.mp hm]
        have hx := Subgroup.mem_centralizer_iff.mp x.2 g (Set.mem_singleton g)
        have h' := congrArg e hx
        simpa [map_mul] using h'⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rw [Subgroup.mem_centralizer_iff]
        intro m hm
        rw [Set.mem_singleton_iff.mp hm]
        have hy := Subgroup.mem_centralizer_iff.mp y.2 (e g) (Set.mem_singleton (e g))
        have h' := congrArg e.symm hy
        simpa [map_mul] using h'⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- The class-sum Gramian determinant `γ(G) := γ(B_conj(G))` of a finite group `G`. -/
noncomputable def gammaVal (G : Type u) [Group G] [Finite G] : ℝ :=
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  gramDet (centerConj G) (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C)

/-- Evaluates `gammaVal G` using any `Fintype` and `DecidableEq` instances on `G` and
`ConjClasses G`. -/
theorem gammaVal_eq_gramDet {G : Type u} [Group G] [fG : Fintype G] [dG : DecidableEq G]
    [fC : Fintype (ConjClasses G)] [dC : DecidableEq (ConjClasses G)] :
    gammaVal G =
      gramDet (centerConj G) (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C) := by
  unfold gammaVal
  have h1 : Fintype.ofFinite G = fG := Subsingleton.elim _ _
  have h2 : Classical.decEq G = dG := Subsingleton.elim _ _
  have h3 : Fintype.ofFinite (ConjClasses G) = fC := Subsingleton.elim _ _
  have h4 : Classical.decEq (ConjClasses G) = dC := Subsingleton.elim _ _
  rw [h1, h2, h3, h4]

/-- `γ(G)` is nonnegative. -/
theorem gammaVal_nonneg (G : Type u) [Group G] [Finite G] : 0 ≤ gammaVal G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  rw [gammaVal_eq_gramDet]
  exact gramDet_nonneg _ _

/-- `γ(G)` is invariant under group isomorphism. -/
theorem gammaVal_congr {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : gammaVal G = gammaVal H := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : DecidableEq H := Classical.decEq H
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  let _ : Fintype (ConjClasses H) := Fintype.ofFinite (ConjClasses H)
  let _ : DecidableEq (ConjClasses H) := Classical.decEq (ConjClasses H)
  rw [gammaVal_eq_gramDet, gammaVal_eq_gramDet]
  let eC : ConjClasses G ≃ ConjClasses H := e.conjClassesEquiv
  rw [← gramDet_map_algEquiv (centerConj G) (centerConj H) (centerAlgEquivOfMulEquiv e)
    (centerAlgEquivOfMulEquiv_conj e)]
  rw [← gramDet_reindex (centerConj H) (fun C ↦ TauCeti.classSumCenter (k := ℂ) C) eC]
  congr 1
  funext C
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have h1 : eC (ConjClasses.mk g) = ConjClasses.map e.toMonoidHom (ConjClasses.mk g) := by
    simp [eC, ConjClasses.map_mk]
  change centerAlgEquivOfMulEquiv e (TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk g)) =
    TauCeti.classSumCenter (k := ℂ) (eC (ConjClasses.mk g))
  rw [h1]
  exact centerAlgEquivOfMulEquiv_classSumCenter e (ConjClasses.mk g)

/-- The ratio `μ(G) := γ(G) / c(G)` (shown in Theorem 2.3 to equal `h(G)²`). -/
noncomputable def muVal (G : Type u) [Group G] [Finite G] : ℝ :=
  gammaVal G / (cVal G : ℝ)

/-- Definitional equation for `muVal`. -/
theorem muVal_def (G : Type u) [Group G] [Finite G] :
    muVal G = gammaVal G / (cVal G : ℝ) :=
  (rfl)

/-- `μ(G)` is nonnegative. -/
theorem muVal_nonneg (G : Type u) [Group G] [Finite G] : 0 ≤ muVal G :=
  div_nonneg (gammaVal_nonneg G) (Nat.cast_nonneg _)

/-- `μ(G)` is invariant under group isomorphism. -/
theorem muVal_congr {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : muVal G = muVal H := by
  rw [muVal_def, muVal_def, gammaVal_congr e, cVal_congr e]

end GroupInvariants

end Papers.arxiv_2408_16242
