module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.RingsAndGroups

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Catalytic Embeddings for Cyclotomic Unitary Groups

This module formalizes Section 4 (`sec:catembs`) of Glaudell, Ross, van de Wetering, and Yeh,
*Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits* (`arXiv:2405.08136`).

## Main definitions

* `vecTensor` and `matTensor`: Kronecker tensor products on `Fin n` and `Fin m` reindexed to
  `Fin (n * m)` via `finProdFinEquiv`.
* `CatalyticEmbedding`: an `m`-dimensional catalytic embedding `(φ, |c⟩) : U → V` (`def:catemb`).
* `CatalyticEmbedding.id` and `CatalyticEmbedding.comp`: identity and concatenation of catalytic
  embeddings (`def:concat`).
* `omegaMat` and `catalystVec`: the 3×3 companion unitary `Ω_k` and eigenvector `|c_k⟩`
  (`def:pcm`).
* `phiKMat` and `phiK`: the step embedding `φ_k : U(ℤ[1/3, ω_k]) → U(ℤ[1/3, ω_{k-1}])`
  (`prop:catembfunc`).
* `catEmbStep` and `catEmbIter`: the 3-dimensional catalytic embedding `(φ_k, |c_k⟩)`
  (`prop:catembkmone`) and iterated `3^{k-1}`-dimensional catalytic embedding into `U(ℤ[1/3, ω])`
  (`cor:concatemb`).

## Main results

* `omegaMat_mulVec_catalystVec`: `Ω_k |c_k⟩ = ω_k |c_k⟩` (`eq:eigenvector`).
* `phiKMat_mem_unitaryCyclotomic`: `φ_k(U) ∈ U_{3n}(ℤ[1/3, ω_{k-1}])` (`prop:catembfunc`).
* `matLde_phiKMat_le`: `lde(φ_k(U)) ≤ lde(U)` (used in `thm:complexitystep`).
* `catEmbIter_lde_le`: the iterated catalytic embedding preserves the `lde` upper bound.
-/

public section

namespace Papers.arxiv_2405_08136

open Matrix
open scoped BigOperators Kronecker

/-! ### Kronecker Products on `Fin n` and `Fin m` -/

/-- Tensor product of vectors `u : Fin n → ℂ` and `v : Fin m → ℂ` as a vector on `Fin (n * m)`. -/
def vecTensor {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) : Fin (n * m) → ℂ :=
  fun idx ↦ u (finProdFinEquiv.symm idx).1 * v (finProdFinEquiv.symm idx).2

/-- Entry formula for `vecTensor` at `finProdFinEquiv (i, j)`. -/
@[simp]
theorem vecTensor_apply {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) (i : Fin n) (j : Fin m) :
    vecTensor u v (finProdFinEquiv (i, j)) = u i * v j := by
  simp [vecTensor]

/-- Tensor (Kronecker) product of square matrices on `Fin n` and `Fin m`, reindexed to
`Fin (n * m)`. -/
def matTensor {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (n * m)) (Fin (n * m)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Entry formula for `matTensor` at `finProdFinEquiv` indices. -/
@[simp]
theorem matTensor_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (i₁ : Fin n) (i₂ : Fin m) (j₁ : Fin n) (j₂ : Fin m) :
    matTensor A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₁ j₁ * B i₂ j₂ := by
  simp [matTensor]

/-- `matTensor (1 : Matrix (Fin n) (Fin n) ℂ) 1 = 1`. -/
theorem matTensor_one {n m : ℕ} :
    matTensor (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext idx₁ idx₂
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp only [matTensor_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

/-- `matTensor` is bilinear (additive in the left argument). -/
theorem matTensor_add_left {n m : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    matTensor (A₁ + A₂) B = matTensor A₁ B + matTensor A₂ B := by
  ext idx₁ idx₂
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp [add_mul]

/-- `matTensor` respects scalar multiplication in the left argument. -/
theorem matTensor_smul_left {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    matTensor (c • A) B = c • matTensor A B := by
  ext idx₁ idx₂
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp [mul_assoc]

/-- `matTensor` respects scalar multiplication in the right argument. -/
theorem matTensor_smul_right {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    matTensor A (c • B) = c • matTensor A B := by
  ext idx₁ idx₂
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp [mul_left_comm]

/-- `matTensor` commutes with matrix multiplication: `(A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD)`. -/
theorem matTensor_mul {n m : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ)
    (B D : Matrix (Fin m) (Fin m) ℂ) :
    matTensor A B * matTensor C D = matTensor (A * C) (B * D) := by
  ext idx₁ idx₂
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [matTensor_apply, Matrix.mul_apply]
  calc ∑ k₁ : Fin n, ∑ k₂ : Fin m, A i₁ k₁ * B i₂ k₂ * (C k₁ j₁ * D k₂ j₂)
      = ∑ k₁ : Fin n, (A i₁ k₁ * C k₁ j₁) * ∑ k₂ : Fin m, B i₂ k₂ * D k₂ j₂ :=
        Finset.sum_congr rfl fun k₁ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
    _ = (∑ k₁ : Fin n, A i₁ k₁ * C k₁ j₁) * ∑ k₂ : Fin m, B i₂ k₂ * D k₂ j₂ := by
        rw [← Finset.sum_mul]

/-- `matTensor` commutes with conjugate transpose. -/
theorem matTensor_conjTranspose {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    (matTensor A B)ᴴ = matTensor Aᴴ Bᴴ := by
  ext idx₁ idx₂
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp [Matrix.conjTranspose_apply]

/-- Action of `matTensor A B` on `vecTensor u v`: `(A ⊗ B)(u ⊗ v) = (Au) ⊗ (Bv)`. -/
theorem matTensor_mulVec_vecTensor {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    matTensor A B *ᵥ vecTensor u v = vecTensor (A *ᵥ u) (B *ᵥ v) := by
  ext idx
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [vecTensor_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [matTensor_apply, vecTensor_apply, Fintype.sum_prod_type]
  calc ∑ j₁ : Fin n, ∑ j₂ : Fin m, A i₁ j₁ * B i₂ j₂ * (u j₁ * v j₂)
      = ∑ j₁ : Fin n, (A i₁ j₁ * u j₁) * ∑ j₂ : Fin m, B i₂ j₂ * v j₂ :=
        Finset.sum_congr rfl fun j₁ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
    _ = (∑ j₁ : Fin n, A i₁ j₁ * u j₁) * ∑ j₂ : Fin m, B i₂ j₂ * v j₂ := by rw [← Finset.sum_mul]
    _ = (A *ᵥ u) i₁ * (B *ᵥ v) i₂ := rfl

/-- `vecTensor` is linear in its first argument. -/
theorem vecTensor_add_left {n m : ℕ} (u₁ u₂ : Fin n → ℂ) (v : Fin m → ℂ) :
    vecTensor (u₁ + u₂) v = vecTensor u₁ v + vecTensor u₂ v := by
  ext idx; simp [vecTensor, add_mul]

/-- `vecTensor` satisfies `(c • u) ⊗ v = u ⊗ (c • v) = c • (u ⊗ v)`. -/
theorem vecTensor_smul_right {n m : ℕ} (c : ℂ) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    vecTensor u (c • v) = vecTensor (c • u) v := by
  ext idx; simp [vecTensor]; ring

/-- Reindexing a `Fin (n * m * p)` index to `Fin (n * (m * p))` via `Nat.mul_assoc` identifies
`vecTensor (vecTensor u v) w` with `vecTensor u (vecTensor v w)`. -/
theorem vecTensor_assoc {n m p : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ) (w : Fin p → ℂ)
    (idx : Fin (n * m * p)) :
    vecTensor (vecTensor u v) w idx =
      vecTensor u (vecTensor v w) (Fin.cast (Nat.mul_assoc n m p) idx) := by
  obtain ⟨⟨ij, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  rw [vecTensor_apply, vecTensor_apply]
  have hcast : Fin.cast (Nat.mul_assoc n m p) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
    apply Fin.ext
    simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    ring
  rw [hcast, vecTensor_apply, vecTensor_apply, mul_assoc]

/-! ### Definitions 4.1 & 4.2 (`def:catemb`, `def:concat`): Catalytic Embeddings -/

/-- Definition 4.1 (`def:catemb`): an `m`-dimensional catalytic embedding `(φ, |c⟩) : U → V`
between collections `U, V` of unitary matrices. -/
@[ext]
structure CatalyticEmbedding
    (U V : Set (Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ)) (m : ℕ) where
  /-- Embedding map sending an `n`-dimensional unitary `M ∈ U` to an `(n * m)`-dimensional
  unitary `φ(M)`. -/
  map : ∀ (p : Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ), p ∈ U →
    Matrix.unitaryGroup (Fin (p.1 * m)) ℂ
  /-- The `m`-dimensional catalyst vector `|c⟩ ∈ ℂ^m`. -/
  catalyst : Fin m → ℂ
  /-- The image of `map` lies in `V`. -/
  map_mem : ∀ (p : Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ) (hp : p ∈ U),
    (⟨p.1 * m, map p hp⟩ : Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ) ∈ V
  /-- Catalytic property: `φ(M) (|u⟩ ⊗ |c⟩) = (M |u⟩) ⊗ |c⟩` for every `|u⟩ ∈ ℂ^n`. -/
  catalytic_eq : ∀ (p : Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ) (hp : p ∈ U)
    (u : Fin p.1 → ℂ),
    (map p hp : Matrix (Fin (p.1 * m)) (Fin (p.1 * m)) ℂ) *ᵥ vecTensor u catalyst =
      vecTensor ((p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) *ᵥ u) catalyst

/-- Reindexing a unitary matrix along a dimension equality `h : a = b`. -/
def unitaryCast {a b : ℕ} (h : a = b) (U : Matrix.unitaryGroup (Fin a) ℂ) :
    Matrix.unitaryGroup (Fin b) ℂ :=
  ⟨(U : Matrix (Fin a) (Fin a) ℂ).submatrix (Fin.cast h.symm) (Fin.cast h.symm),
    Matrix.submatrix_equiv_mem_unitary (e₁ := finCongr h.symm) (e₂ := finCongr h.symm).mpr U.2⟩

/-- Identity 1-dimensional catalytic embedding `(1_U, [1]) : U → U`. -/
def CatalyticEmbedding.id (U : Set (Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ)) :
    CatalyticEmbedding U U 1 where
  map p _ := unitaryCast (Nat.mul_one p.1).symm p.2
  catalyst := fun _ ↦ 1
  map_mem p hp := by
    rcases p with ⟨n, M⟩
    have hcast : ∀ (m : ℕ) (h : n = m),
        (⟨m, unitaryCast h M⟩ : Σ k, Matrix.unitaryGroup (Fin k) ℂ) = ⟨n, M⟩ := by
      rintro m rfl; rfl
    simpa [hcast (n * 1) (Nat.mul_one n).symm] using hp
  catalytic_eq p _ u := by
    ext idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [vecTensor_apply, mul_one (((p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) *ᵥ u) i),
      Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (finCongr (Nat.mul_one p.1)).symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : finProdFinEquiv (i, (0 : Fin 1)) = (finCongr (Nat.mul_one p.1)).symm i := by
      apply Fin.ext; simp [finProdFinEquiv]
    have hk : vecTensor u (fun _ : Fin 1 ↦ 1) ((finCongr (Nat.mul_one p.1)).symm k) = u k := by
      have : (finCongr (Nat.mul_one p.1)).symm k = finProdFinEquiv (k, (0 : Fin 1)) := by
        apply Fin.ext; simp [finProdFinEquiv]
      rw [this, vecTensor_apply, mul_one]
    rw [hidx, hk]
    simp [unitaryCast]

/-- Definition 4.2 (`def:concat`): concatenation `(φ', |c'⟩) ∘ (φ, |c⟩) = (φ' ∘ φ, |c⟩ ⊗ |c'⟩)`
of an `m`-dimensional embedding `U → V` and an `m'`-dimensional embedding `V → W`. -/
def CatalyticEmbedding.comp
    {U V W : Set (Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ)} {m m' : ℕ}
    (e' : CatalyticEmbedding V W m') (e : CatalyticEmbedding U V m) :
    CatalyticEmbedding U W (m * m') where
  map p hp :=
    unitaryCast (Nat.mul_assoc p.1 m m') (e'.map ⟨p.1 * m, e.map p hp⟩ (e.map_mem p hp))
  catalyst := vecTensor e.catalyst e'.catalyst
  map_mem p hp := by
    have hm := e'.map_mem ⟨p.1 * m, e.map p hp⟩ (e.map_mem p hp)
    have hcast : ∀ {a b : ℕ} (h : a = b) (M : Matrix.unitaryGroup (Fin a) ℂ),
        (⟨a, M⟩ : Σ k, Matrix.unitaryGroup (Fin k) ℂ) ∈ W →
        (⟨b, unitaryCast h M⟩ : Σ k, Matrix.unitaryGroup (Fin k) ℂ) ∈ W := by
      rintro a b rfl M hM; exact hM
    exact hcast (Nat.mul_assoc p.1 m m') _ hm
  catalytic_eq p hp u := by
    have h1 := e.catalytic_eq p hp u
    have h2 := e'.catalytic_eq ⟨p.1 * m, e.map p hp⟩ (e.map_mem p hp) (vecTensor u e.catalyst)
    rw [h1] at h2
    ext idx
    have hcast_eq : ∀ v : Fin (p.1 * m * m') → ℂ,
        ((unitaryCast (Nat.mul_assoc p.1 m m')
          (e'.map ⟨p.1 * m, e.map p hp⟩ (e.map_mem p hp)) :
            Matrix (Fin (p.1 * (m * m'))) (Fin (p.1 * (m * m'))) ℂ) *ᵥ
          fun k ↦ v (Fin.cast (Nat.mul_assoc p.1 m m').symm k)) idx =
        ((e'.map ⟨p.1 * m, e.map p hp⟩ (e.map_mem p hp) :
            Matrix (Fin (p.1 * m * m')) (Fin (p.1 * m * m')) ℂ) *ᵥ v)
          (Fin.cast (Nat.mul_assoc p.1 m m').symm idx) := by
      intro v
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (finCongr (Nat.mul_assoc p.1 m m'))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [unitaryCast]
    have hvec_in : vecTensor u (vecTensor e.catalyst e'.catalyst) =
        fun k ↦ vecTensor (vecTensor u e.catalyst) e'.catalyst
          (Fin.cast (Nat.mul_assoc p.1 m m').symm k) := by
      ext k
      have := vecTensor_assoc u e.catalyst e'.catalyst (Fin.cast (Nat.mul_assoc p.1 m m').symm k)
      simpa using this.symm
    rw [hvec_in, hcast_eq, h2]
    have := vecTensor_assoc ((p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) *ᵥ u) e.catalyst e'.catalyst
      (Fin.cast (Nat.mul_assoc p.1 m m').symm idx)
    simpa using this

/-! ### Definition 4.3 (`def:pcm`): Companion Matrix `Ω_k` and Catalyst `|c_k⟩` -/

/-- Definition 4.3 (`def:pcm`): for `k ≥ 2`, the 3×3 unitary companion matrix
`Ω_k = [[0, 0, ω_{k-1}], [1, 0, 0], [0, 1, 0]]`. -/
noncomputable def omegaMat (k : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then omega (k - 1)
    else if i = 1 ∧ j = 0 then 1
    else if i = 2 ∧ j = 1 then 1
    else 0

/-- Definition 4.3 (`def:pcm`): for `k ≥ 2`, the 3-dimensional catalyst vector
`|c_k⟩ = (1 / λ) [1, ω_k⁻¹, ω_k⁻²]ᵀ`. -/
noncomputable def catalystVec (k : ℕ) : Fin 3 → ℂ :=
  fun i ↦ (1 / lam) * (omega k)⁻¹ ^ i.1

/-- Entrywise formula for `catalystVec k`. -/
theorem catalystVec_apply (k : ℕ) (i : Fin 3) :
    catalystVec k i = (1 / lam) * (omega k)⁻¹ ^ i.1 := by rfl

/-- `Ω_k` has entries in `ℤ[ω_{k-1}]` (hence in `ℤ[1/3, ω_{k-1}]`). -/
theorem omegaMat_mem_cyclotomicInt (k : ℕ) (i j : Fin 3) :
    omegaMat k i j ∈ cyclotomicInt (k - 1) := by
  fin_cases i <;> fin_cases j <;> simp [omegaMat, omega_mem_cyclotomicInt]

/-- `Ω_k^2` has entries in `ℤ[ω_{k-1}]`. -/
theorem omegaMat_sq_mem_cyclotomicInt (k : ℕ) (i j : Fin 3) :
    (omegaMat k ^ 2) i j ∈ cyclotomicInt (k - 1) := by
  rw [sq, Matrix.mul_apply]
  exact sum_mem fun r _ ↦ mul_mem (omegaMat_mem_cyclotomicInt k i r)
    (omegaMat_mem_cyclotomicInt k r j)

/-- `Ω_k` is unitary. -/
theorem omegaMat_mem_unitaryGroup (k : ℕ) : omegaMat k ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [omegaMat, conj_omega]

/-- `Ω_k^3 = ω_{k-1} • 1`. -/
theorem omegaMat_pow_three (k : ℕ) :
    omegaMat k ^ 3 = omega (k - 1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  rw [pow_succ, sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, omegaMat]

/-- `Ω_kᴴ = star(ω_{k-1}) • Ω_k^2`. -/
theorem omegaMat_conjTranspose (k : ℕ) :
    (omegaMat k)ᴴ = starRingEnd ℂ (omega (k - 1)) • (omegaMat k ^ 2) := by
  ext i j
  rw [sq, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [omegaMat, conj_omega, smul_eq_mul]

/-- Equation (`eq:eigenvector`): for `k ≥ 2`, `Ω_k |c_k⟩ = ω_k |c_k⟩`. -/
theorem omegaMat_mulVec_catalystVec {k : ℕ} (hk : 2 ≤ k) :
    omegaMat k *ᵥ catalystVec k = omega k • catalystVec k := by
  have h3 : omega (k - 1) = omega k ^ 3 := (omega_pow_three hk).symm
  have hne : omega k ≠ 0 := omega_ne_zero k
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [omegaMat, catalystVec, h3] <;> field_simp [hne]

/-- For `k ≥ 2`, `Ω_k^2 |c_k⟩ = ω_k^2 |c_k⟩`. -/
theorem omegaMat_sq_mulVec_catalystVec {k : ℕ} (hk : 2 ≤ k) :
    (omegaMat k ^ 2) *ᵥ catalystVec k = (omega k ^ 2) • catalystVec k := by
  rw [sq, ← Matrix.mulVec_mulVec, omegaMat_mulVec_catalystVec hk, Matrix.mulVec_smul,
    omegaMat_mulVec_catalystVec hk, smul_smul, sq]

/-! ### Propositions 4.4–4.5 & Corollary 4.6 (`prop:catembfunc`, `prop:catembkmone`,
`cor:concatemb`) -/

/-- Matrix decomposition of `U ∈ M_n(ℤ[1/3, ω_k])` (`k ≥ 2`) into `(A, B, C)` over `ℤ[1/3, ω_{k-1}]`
with `U = A + B ω_k + C ω_k^2`. -/
noncomputable def decompMat {n k : ℕ} (hk : 2 ≤ k) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ i j, U i j ∈ localizedCyclotomic k) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.of fun i j ↦ ((existsUnique_decomp_localizedCyclotomic hk (hU i j)).choose.1 : ℂ),
   Matrix.of fun i j ↦ ((existsUnique_decomp_localizedCyclotomic hk (hU i j)).choose.2.1 : ℂ),
   Matrix.of fun i j ↦ ((existsUnique_decomp_localizedCyclotomic hk (hU i j)).choose.2.2 : ℂ))

/-- Reconstruction `U = A + ω_k • B + ω_k^2 • C` for `decompMat`. -/
theorem decompMat_spec {n k : ℕ} (hk : 2 ≤ k) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ i j, U i j ∈ localizedCyclotomic k) :
    let d := decompMat hk U hU
    U = d.1 + omega k • d.2.1 + (omega k ^ 2) • d.2.2 := by
  ext i j
  have h := (existsUnique_decomp_localizedCyclotomic hk (hU i j)).choose_spec.1
  simp only [decompMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  conv_lhs => rw [h]
  ring

/-- Entrywise membership of the three components of `decompMat` in `ℤ[1/3, ω_{k-1}]`. -/
theorem decompMat_mem {n k : ℕ} (hk : 2 ≤ k) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ i j, U i j ∈ localizedCyclotomic k) :
    let d := decompMat hk U hU
    (∀ i j, d.1 i j ∈ localizedCyclotomic (k - 1)) ∧
    (∀ i j, d.2.1 i j ∈ localizedCyclotomic (k - 1)) ∧
    (∀ i j, d.2.2 i j ∈ localizedCyclotomic (k - 1)) :=
  ⟨fun i j ↦ (existsUnique_decomp_localizedCyclotomic hk (hU i j)).choose.1.2,
   fun i j ↦ (existsUnique_decomp_localizedCyclotomic hk (hU i j)).choose.2.1.2,
   fun i j ↦ (existsUnique_decomp_localizedCyclotomic hk (hU i j)).choose.2.2.2⟩

/-- Matrix-level linear independence of `1, ω_k, ω_k^2` over `ℤ[1/3, ω_{k-1}]`. -/
private theorem mat_linear_indep_localized {n k : ℕ} (hk : 2 ≤ k)
    {X Y Z : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ i j, X i j ∈ localizedCyclotomic (k - 1))
    (hY : ∀ i j, Y i j ∈ localizedCyclotomic (k - 1))
    (hZ : ∀ i j, Z i j ∈ localizedCyclotomic (k - 1))
    (heq : X + omega k • Y + (omega k ^ 2) • Z = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have hentry : ∀ i j, X i j = 0 ∧ Y i j = 0 ∧ Z i j = 0 := fun i j ↦ by
    have h := congrFun (congrFun heq i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
    exact linear_indep_localizedCyclotomic hk (hX i j) (hY i j) (hZ i j)
      (by linear_combination h)
  exact ⟨Matrix.ext fun i j ↦ (hentry i j).1, Matrix.ext fun i j ↦ (hentry i j).2.1,
    Matrix.ext fun i j ↦ (hentry i j).2.2⟩

/-- Definition of the step map `φ_k(A + B ω_k + C ω_k^2) = A ⊗ I + B ⊗ Ω_k + C ⊗ Ω_k^2`
(`prop:catembfunc`). -/
noncomputable def phiKMat {n k : ℕ} (hk : 2 ≤ k) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ i j, U i j ∈ localizedCyclotomic k) :
    Matrix (Fin (n * 3)) (Fin (n * 3)) ℂ :=
  let d := decompMat hk U hU
  matTensor d.1 (1 : Matrix (Fin 3) (Fin 3) ℂ) +
  matTensor d.2.1 (omegaMat k) +
  matTensor d.2.2 (omegaMat k ^ 2)

/-- Proposition 4.4 (`prop:catembfunc`): for `k ≥ 2`, `φ_k` maps `U_n(ℤ[1/3, ω_k])` into
`U_{3n}(ℤ[1/3, ω_{k-1}])`. -/
theorem phiKMat_mem_unitaryCyclotomic {n k : ℕ} (hk : 2 ≤ k) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : MemUnitaryCyclotomic n k U) :
    MemUnitaryCyclotomic (n * 3) (k - 1) (phiKMat hk U (memUnitaryCyclotomic_iff_and.mp hU).2) := by
  have hU' := memUnitaryCyclotomic_iff_and.mp hU
  let d := decompMat hk U hU'.2
  let A := d.1; let B := d.2.1; let C := d.2.2
  have hmem := decompMat_mem hk U hU'.2
  have hA : ∀ i j, A i j ∈ localizedCyclotomic (k - 1) := hmem.1
  have hB : ∀ i j, B i j ∈ localizedCyclotomic (k - 1) := hmem.2.1
  have hC : ∀ i j, C i j ∈ localizedCyclotomic (k - 1) := hmem.2.2
  have hU_eq : U = A + omega k • B + (omega k ^ 2) • C := decompMat_spec hk U hU'.2
  have hmat_mul_mem : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, X i j ∈ localizedCyclotomic (k - 1)) →
      (∀ i j, Y i j ∈ localizedCyclotomic (k - 1)) →
      ∀ i j, (X * Y) i j ∈ localizedCyclotomic (k - 1) := fun hX hY i j ↦ by
    rw [Matrix.mul_apply]; exact sum_mem fun r _ ↦ mul_mem (hX i r) (hY r j)
  have hmat_conj_mem : ∀ {X : Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, X i j ∈ localizedCyclotomic (k - 1)) →
      ∀ i j, Xᴴ i j ∈ localizedCyclotomic (k - 1) :=
    fun hX i j ↦ conj_mem_localizedCyclotomic (hX j i)
  have hmat_smul_mem : ∀ {c : ℂ} {X : Matrix (Fin n) (Fin n) ℂ},
      c ∈ localizedCyclotomic (k - 1) →
      (∀ i j, X i j ∈ localizedCyclotomic (k - 1)) →
      ∀ i j, (c • X) i j ∈ localizedCyclotomic (k - 1) :=
    fun hc hX i j ↦ mul_mem hc (hX i j)
  have hmat_add_mem : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, X i j ∈ localizedCyclotomic (k - 1)) →
      (∀ i j, Y i j ∈ localizedCyclotomic (k - 1)) →
      ∀ i j, (X + Y) i j ∈ localizedCyclotomic (k - 1) := fun hX hY i j ↦ add_mem (hX i j) (hY i j)
  have hmat_sub_mem : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, X i j ∈ localizedCyclotomic (k - 1)) →
      (∀ i j, Y i j ∈ localizedCyclotomic (k - 1)) →
      ∀ i j, (X - Y) i j ∈ localizedCyclotomic (k - 1) := fun hX hY i j ↦ sub_mem (hX i j) (hY i j)
  have h1_mem : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℂ) i j ∈ localizedCyclotomic (k - 1) :=
    fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hw_conj_mem : starRingEnd ℂ (omega (k - 1)) ∈ localizedCyclotomic (k - 1) :=
    conj_mem_localizedCyclotomic (omega_mem_localizedCyclotomic (k - 1))
  have hw_conj : starRingEnd ℂ (omega k) = starRingEnd ℂ (omega (k - 1)) * omega k ^ 2 :=
    conj_omega_eq_conj_pred_mul_sq hk
  have hw_sq_conj : starRingEnd ℂ (omega k ^ 2) = starRingEnd ℂ (omega (k - 1)) * omega k := by
    rw [map_pow, hw_conj]
    have h3 := omega_pow_three hk
    have hc : starRingEnd ℂ (omega (k - 1)) * omega (k - 1) = 1 := by
      rw [conj_omega]; exact inv_mul_cancel₀ (omega_ne_zero (k - 1))
    calc (starRingEnd ℂ (omega (k - 1)) * omega k ^ 2) ^ 2
        = starRingEnd ℂ (omega (k - 1)) *
            (starRingEnd ℂ (omega (k - 1)) * omega k ^ 3) * omega k := by ring
      _ = starRingEnd ℂ (omega (k - 1)) *
            (starRingEnd ℂ (omega (k - 1)) * omega (k - 1)) * omega k := by rw [h3]
      _ = starRingEnd ℂ (omega (k - 1)) * omega k := by rw [hc, mul_one]
  have hw3 : omega k ^ 3 = omega (k - 1) := omega_pow_three hk
  have hw4 : omega k ^ 4 = omega (k - 1) * omega k := by rw [pow_succ, hw3]
  have hcw : starRingEnd ℂ (omega (k - 1)) * omega (k - 1) = 1 := by
    rw [conj_omega]; exact inv_mul_cancel₀ (omega_ne_zero (k - 1))
  let M0 := Aᴴ * A + Bᴴ * B + Cᴴ * C
  let M1 := Aᴴ * B + Bᴴ * C + starRingEnd ℂ (omega (k - 1)) • (Cᴴ * A)
  let M2 := Aᴴ * C + starRingEnd ℂ (omega (k - 1)) • (Bᴴ * A) +
    starRingEnd ℂ (omega (k - 1)) • (Cᴴ * B)
  have hUhU : Uᴴ * U = M0 + omega k • M1 + (omega k ^ 2) • M2 := by
    have hUh : Uᴴ = Aᴴ + (starRingEnd ℂ (omega k)) • Bᴴ + (starRingEnd ℂ (omega k ^ 2)) • Cᴴ := by
      rw [hU_eq]; simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    rw [hUh, hU_eq]
    ext i j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M0, M1, M2, hw_conj, hw_sq_conj]
    have hc1 : starRingEnd ℂ (omega (k - 1)) * omega k ^ 2 * omega k = 1 := by
      calc starRingEnd ℂ (omega (k - 1)) * omega k ^ 2 * omega k
          = starRingEnd ℂ (omega (k - 1)) * omega k ^ 3 := by ring
        _ = 1 := by rw [hw3, hcw]
    have hc2 : starRingEnd ℂ (omega (k - 1)) * omega k ^ 2 * omega k ^ 2 = omega k := by
      calc starRingEnd ℂ (omega (k - 1)) * omega k ^ 2 * omega k ^ 2
          = starRingEnd ℂ (omega (k - 1)) * omega k ^ 4 := by ring
        _ = omega k := by rw [hw4, ← mul_assoc, hcw, one_mul]
    have hc3 : starRingEnd ℂ (omega (k - 1)) * omega k * omega k =
        starRingEnd ℂ (omega (k - 1)) * omega k ^ 2 := by ring
    have hc4 : starRingEnd ℂ (omega (k - 1)) * omega k * omega k ^ 2 = 1 := by
      calc starRingEnd ℂ (omega (k - 1)) * omega k * omega k ^ 2
          = starRingEnd ℂ (omega (k - 1)) * omega k ^ 3 := by ring
        _ = 1 := by rw [hw3, hcw]
    linear_combination
      (Bᴴ * B) i j * hc1 + (Bᴴ * C) i j * hc2 + (Cᴴ * B) i j * hc3 + (Cᴴ * C) i j * hc4
  have hUhU_one : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU'.1.1
  have hdecomp0 : (M0 - 1) + omega k • M1 + (omega k ^ 2) • M2 = 0 := by
    rw [← sub_eq_zero] at hUhU_one
    rw [hUhU] at hUhU_one
    ext i j
    have h := congrFun (congrFun hUhU_one i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at h ⊢
    linear_combination h
  have ⟨hM0_eq, hM1_eq, hM2_eq⟩ := mat_linear_indep_localized hk
    (hmat_sub_mem (hmat_add_mem (hmat_add_mem (hmat_mul_mem (hmat_conj_mem hA) hA)
      (hmat_mul_mem (hmat_conj_mem hB) hB)) (hmat_mul_mem (hmat_conj_mem hC) hC)) h1_mem)
    (hmat_add_mem (hmat_add_mem (hmat_mul_mem (hmat_conj_mem hA) hB)
      (hmat_mul_mem (hmat_conj_mem hB) hC))
      (hmat_smul_mem hw_conj_mem (hmat_mul_mem (hmat_conj_mem hC) hA)))
    (hmat_add_mem (hmat_add_mem (hmat_mul_mem (hmat_conj_mem hA) hC)
      (hmat_smul_mem hw_conj_mem (hmat_mul_mem (hmat_conj_mem hB) hA)))
      (hmat_smul_mem hw_conj_mem (hmat_mul_mem (hmat_conj_mem hC) hB)))
    hdecomp0
  have hM0 : M0 = 1 := sub_eq_zero.mp hM0_eq
  have hOm_h : (omegaMat k)ᴴ = starRingEnd ℂ (omega (k - 1)) • (omegaMat k ^ 2) :=
    omegaMat_conjTranspose k
  have hOm2_h : (omegaMat k ^ 2)ᴴ = starRingEnd ℂ (omega (k - 1)) • omegaMat k := by
    rw [sq, Matrix.conjTranspose_mul, hOm_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_add, show (2 : ℕ) + 2 = 3 + 1 by rfl, pow_add, omegaMat_pow_three, pow_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_assoc, hcw, mul_one]
  have hOm3 : omegaMat k ^ 3 = omega (k - 1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
    omegaMat_pow_three k
  have hOm4 : omegaMat k ^ 4 = omega (k - 1) • omegaMat k := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, hOm3, pow_one, Matrix.smul_mul, Matrix.one_mul]
  have hphi_unit : phiKMat hk U hU'.2 ∈ Matrix.unitaryGroup (Fin (n * 3)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (matTensor A 1 + matTensor B (omegaMat k) + matTensor C (omegaMat k ^ 2))ᴴ *
      (matTensor A 1 + matTensor B (omegaMat k) + matTensor C (omegaMat k ^ 2)) = 1
    simp only [Matrix.conjTranspose_add, matTensor_conjTranspose, Matrix.conjTranspose_one,
      hOm_h, hOm2_h, Matrix.add_mul, Matrix.mul_add, matTensor_mul, Matrix.mul_one, Matrix.one_mul,
      matTensor_smul_right, Matrix.smul_mul]
    have hO2_O : omegaMat k ^ 2 * omegaMat k = omega (k - 1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [← pow_succ, hOm3]
    have hO2_O2 : omegaMat k ^ 2 * omegaMat k ^ 2 = omega (k - 1) • omegaMat k := by
      rw [← pow_add, show (2 : ℕ) + 2 = 4 by rfl, hOm4]
    have hO_O2 : omegaMat k * omegaMat k ^ 2 = omega (k - 1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [← pow_succ', hOm3]
    have hO_O : omegaMat k * omegaMat k = omegaMat k ^ 2 := (sq _).symm
    rw [hO2_O, hO2_O2, hO_O2, hO_O]
    simp only [matTensor_smul_right, smul_smul, hcw, one_smul]
    trans (matTensor M0 1 + matTensor M1 (omegaMat k) + matTensor M2 (omegaMat k ^ 2))
    · simp only [M0, M1, M2, matTensor_add_left, matTensor_smul_left]
      abel
    have hM1 : M1 = 0 := hM1_eq
    have hM2 : M2 = 0 := hM2_eq
    rw [hM0, hM1, hM2, matTensor_one]
    have hzero : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, matTensor (0 : Matrix (Fin n) (Fin n) ℂ) X = 0 :=
      fun X ↦ by ext i j; simp [matTensor]
    rw [hzero, hzero, add_zero, add_zero]
  rw [memUnitaryCyclotomic_iff_and]
  refine ⟨hphi_unit, fun idx₁ idx₂ ↦ ?_⟩
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp only [phiKMat, Matrix.add_apply, matTensor_apply]
  refine add_mem (add_mem ?_ ?_) ?_
  · refine mul_mem (hA i₁ j₁) ?_; by_cases h : i₂ = j₂ <;> simp [Matrix.one_apply, h]
  · exact mul_mem (hB i₁ j₁)
      (cyclotomicInt_le_localizedCyclotomic _ (omegaMat_mem_cyclotomicInt k i₂ j₂))
  · exact mul_mem (hC i₁ j₁)
      (cyclotomicInt_le_localizedCyclotomic _ (omegaMat_sq_mem_cyclotomicInt k i₂ j₂))

/-- `φ_k` does not increase the least `λ`-denominator exponent: `lde(φ_k(U)) ≤ lde(U)`. -/
theorem matLde_phiKMat_le {n k : ℕ} (hk : 2 ≤ k) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ i j, U i j ∈ localizedCyclotomic k) :
    matLde (k - 1) (phiKMat hk U hU) ≤ matLde k U := by
  let ℓ := matLde k U
  have hden : IsMatDenomExp k U ℓ := isMatDenomExp_matLde (by omega) hU
  let d := decompMat hk U hU
  have hmem := decompMat_mem hk U hU
  have hU_eq := decompMat_spec hk U hU
  have hlam_mem : lam ^ ℓ ∈ localizedCyclotomic (k - 1) :=
    cyclotomicInt_le_localizedCyclotomic _ (pow_mem (lam_mem_cyclotomicInt (by omega)) ℓ)
  have hd_den : ∀ i j,
      IsDenomExp (k - 1) (d.1 i j) ℓ ∧
      IsDenomExp (k - 1) (d.2.1 i j) ℓ ∧
      IsDenomExp (k - 1) (d.2.2 i j) ℓ := by
    intro i j
    have hUij : lam ^ ℓ * U i j ∈ cyclotomicInt k :=
      isDenomExp_iff_mul_mem.mp (isMatDenomExp_iff.mp hden i j)
    have hmul : lam ^ ℓ * U i j =
        (lam ^ ℓ * d.1 i j) + (lam ^ ℓ * d.2.1 i j) * omega k +
        (lam ^ ℓ * d.2.2 i j) * omega k ^ 2 := by
      have h := congrFun (congrFun hU_eq i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [h]; ring
    rw [hmul] at hUij
    have ⟨ha, hb, hc⟩ := decomp_mem_cyclotomicInt hk
      (mul_mem hlam_mem (hmem.1 i j)) (mul_mem hlam_mem (hmem.2.1 i j))
      (mul_mem hlam_mem (hmem.2.2 i j)) hUij
    exact ⟨isDenomExp_iff_mul_mem.mpr ha, isDenomExp_iff_mul_mem.mpr hb,
      isDenomExp_iff_mul_mem.mpr hc⟩
  refine matLde_le (isMatDenomExp_iff.mpr fun idx₁ idx₂ ↦ ?_)
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp only [phiKMat, Matrix.add_apply, matTensor_apply]
  have ⟨h1, h2, h3⟩ := hd_den i₁ j₁
  have hI0 : IsDenomExp (k - 1) ((1 : Matrix (Fin 3) (Fin 3) ℂ) i₂ j₂) 0 := by
    rw [isDenomExp_iff_mul_mem, pow_zero, one_mul]
    by_cases h : i₂ = j₂ <;> simp [Matrix.one_apply, h]
  have hO0 : IsDenomExp (k - 1) (omegaMat k i₂ j₂) 0 := by
    rw [isDenomExp_iff_mul_mem, pow_zero, one_mul]; exact omegaMat_mem_cyclotomicInt k i₂ j₂
  have hO20 : IsDenomExp (k - 1) ((omegaMat k ^ 2) i₂ j₂) 0 := by
    rw [isDenomExp_iff_mul_mem, pow_zero, one_mul]; exact omegaMat_sq_mem_cyclotomicInt k i₂ j₂
  have h1' : IsDenomExp (k - 1) (d.1 i₁ j₁ * (1 : Matrix (Fin 3) (Fin 3) ℂ) i₂ j₂) ℓ := by
    simpa using h1.mul hI0
  have h2' : IsDenomExp (k - 1) (d.2.1 i₁ j₁ * omegaMat k i₂ j₂) ℓ := by
    simpa using h2.mul hO0
  have h3' : IsDenomExp (k - 1) (d.2.2 i₁ j₁ * (omegaMat k ^ 2) i₂ j₂) ℓ := by
    simpa using h3.mul hO20
  exact (h1'.add h2').add h3'

/-- Proposition 4.5 (`prop:catembkmone`): for `k ≥ 2`, `(φ_k, |c_k⟩)` is a 3-dimensional
catalytic embedding of `U(ℤ[1/3, ω_k])` into `U(ℤ[1/3, ω_{k-1}])`. -/
noncomputable def catEmbStep (k : ℕ) (hk : 2 ≤ k) :
    CatalyticEmbedding (AllUnitaryCyclotomic k) (AllUnitaryCyclotomic (k - 1)) 3 where
  map p hp :=
    let hp' := mem_unitaryCyclotomic_iff.mp (mem_allUnitaryCyclotomic_iff.mp hp)
    let hU : MemUnitaryCyclotomic p.1 k (p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) :=
      memUnitaryCyclotomic_iff_and.mpr ⟨p.2.2, hp'⟩
    ⟨phiKMat hk (p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) hp',
      (memUnitaryCyclotomic_iff_and.mp (phiKMat_mem_unitaryCyclotomic hk hU)).1⟩
  catalyst := catalystVec k
  map_mem p hp := by
    have hp' := mem_unitaryCyclotomic_iff.mp (mem_allUnitaryCyclotomic_iff.mp hp)
    have hU : MemUnitaryCyclotomic p.1 k (p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) :=
      memUnitaryCyclotomic_iff_and.mpr ⟨p.2.2, hp'⟩
    exact mem_allUnitaryCyclotomic_iff.mpr
      (mem_unitaryCyclotomic_iff.mpr
        (memUnitaryCyclotomic_iff_and.mp (phiKMat_mem_unitaryCyclotomic hk hU)).2)
  catalytic_eq p hp u := by
    have hp' := mem_unitaryCyclotomic_iff.mp (mem_allUnitaryCyclotomic_iff.mp hp)
    let d := decompMat hk (p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) hp'
    have hspec : (p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) =
        d.1 + omega k • d.2.1 + (omega k ^ 2) • d.2.2 := decompMat_spec hk _ hp'
    change (matTensor d.1 1 + matTensor d.2.1 (omegaMat k) + matTensor d.2.2 (omegaMat k ^ 2)) *ᵥ
      vecTensor u (catalystVec k) =
      vecTensor ((p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) *ᵥ u) (catalystVec k)
    rw [Matrix.add_mulVec, Matrix.add_mulVec,
      matTensor_mulVec_vecTensor, matTensor_mulVec_vecTensor, matTensor_mulVec_vecTensor,
      Matrix.one_mulVec, omegaMat_mulVec_catalystVec hk, omegaMat_sq_mulVec_catalystVec hk,
      vecTensor_smul_right, vecTensor_smul_right,
      ← vecTensor_add_left, ← vecTensor_add_left, hspec,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]

/-- Explicit catalyst vector `|c_k⟩ ⊗ ⋯ ⊗ |c_2⟩` for Corollary 4.6 (`cor:concatemb`). -/
noncomputable def iterCatalyst : (k : ℕ) → Fin (3 ^ (k - 1)) → ℂ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 1
  | m + 2 =>
    fun idx ↦
      vecTensor (catalystVec (m + 2)) (iterCatalyst (m + 1))
        (Fin.cast (by rw [show m + 2 - 1 = m + 1 by rfl, show m + 1 - 1 = m by rfl, pow_succ']) idx)

/-- Base case `k = 2`: `iterCatalyst 2` coincides entrywise with `catalystVec 2`. -/
theorem iterCatalyst_two (idx : Fin 3) :
    iterCatalyst 2 idx = catalystVec 2 idx := by
  simp only [iterCatalyst]
  have hidx : Fin.cast (by decide : 3 ^ (2 - 1) = 3 * 3 ^ (1 - 1)) idx =
      finProdFinEquiv (idx, (0 : Fin 1)) := by
    apply Fin.ext; simp [finProdFinEquiv]
  rw [hidx, vecTensor_apply, mul_one]

/-- Inductive step for `iterCatalyst (m + 3)`. -/
theorem iterCatalyst_add_three (m : ℕ) (idx : Fin (3 ^ (m + 2))) :
    iterCatalyst (m + 3) idx =
      vecTensor (catalystVec (m + 3)) (iterCatalyst (m + 2))
        (Fin.cast (pow_succ' 3 (m + 1)) idx) := by rfl

/-- Corollary 4.6 (`cor:concatemb`): for `k ≥ 2`, there is a `3^{k-1}`-dimensional catalytic
embedding `(φ, |c⟩) : U(ℤ[1/3, ω_k]) → U(ℤ[1/3, ω])` whose catalyst is `|c_k⟩ ⊗ ⋯ ⊗ |c_2⟩` and
which preserves the `lde` upper bound `lde(φ(U)) ≤ lde(U)`. -/
theorem exists_catEmbIter (k : ℕ) (hk : 2 ≤ k) :
    ∃ e : CatalyticEmbedding (AllUnitaryCyclotomic k) (AllUnitaryCyclotomic 1) (3 ^ (k - 1)),
      e.catalyst = iterCatalyst k ∧
      ∀ (p : Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ) (hp : p ∈ AllUnitaryCyclotomic k),
        matLde 1 (e.map p hp : Matrix (Fin (p.1 * 3 ^ (k - 1))) (Fin (p.1 * 3 ^ (k - 1))) ℂ) ≤
          matLde k (p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction m with
  | zero =>
    refine ⟨catEmbStep 2 le_rfl, ?_, ?_⟩
    · ext idx
      simp only [catEmbStep, iterCatalyst]
      have hidx : Fin.cast (by decide : 3 ^ (0 + 2 - 1) = 3 * 3 ^ (0 + 1 - 1)) idx =
          finProdFinEquiv (idx, (0 : Fin 1)) := by
        apply Fin.ext; simp [finProdFinEquiv]
      rw [hidx, vecTensor_apply, mul_one]
    · intro p hp
      exact matLde_phiKMat_le le_rfl
        (mem_unitaryCyclotomic_iff.mp (mem_allUnitaryCyclotomic_iff.mp hp))
  | succ m ih =>
    obtain ⟨e_prev, hcat_prev, hlde_prev⟩ := ih
    let e_raw := e_prev.comp (catEmbStep (m + 3) (by omega))
    have hpow : 3 * 3 ^ (m + 2 - 1) = 3 ^ (m + 3 - 1) := by
      change 3 * 3 ^ (m + 1) = 3 ^ (m + 2); ring
    let e : CatalyticEmbedding (AllUnitaryCyclotomic (m + 3)) (AllUnitaryCyclotomic 1)
        (3 ^ (m + 3 - 1)) :=
      { map := fun p hp ↦
          unitaryCast (congrArg (p.1 * ·) hpow) (e_raw.map p hp)
        catalyst := fun idx ↦ e_raw.catalyst (Fin.cast hpow.symm idx)
        map_mem := fun p hp ↦ by
          have hm := e_raw.map_mem p hp
          have hcast : ∀ {a b : ℕ} (h : a = b) (M : Matrix.unitaryGroup (Fin a) ℂ),
              (⟨a, M⟩ : Σ n, Matrix.unitaryGroup (Fin n) ℂ) ∈ AllUnitaryCyclotomic 1 →
              (⟨b, unitaryCast h M⟩ : Σ n, Matrix.unitaryGroup (Fin n) ℂ) ∈
                AllUnitaryCyclotomic 1 := by
            rintro a b rfl M hM; exact hM
          exact hcast (congrArg (p.1 * ·) hpow) _ hm
        catalytic_eq := fun p hp u ↦ by
          have heq := e_raw.catalytic_eq p hp u
          ext idx
          have hcast_mat : ∀ v : Fin (p.1 * (3 * 3 ^ (m + 2 - 1))) → ℂ,
              ((unitaryCast (congrArg (p.1 * ·) hpow) (e_raw.map p hp) :
                  Matrix (Fin (p.1 * 3 ^ (m + 3 - 1))) (Fin (p.1 * 3 ^ (m + 3 - 1))) ℂ) *ᵥ
                fun j ↦ v (Fin.cast (congrArg (p.1 * ·) hpow).symm j)) idx =
              ((e_raw.map p hp : Matrix (Fin (p.1 * (3 * 3 ^ (m + 2 - 1))))
                  (Fin (p.1 * (3 * 3 ^ (m + 2 - 1)))) ℂ) *ᵥ v)
                (Fin.cast (congrArg (p.1 * ·) hpow).symm idx) := by
            intro v
            rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
            rw [← Equiv.sum_comp (finCongr (congrArg (p.1 * ·) hpow))]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [unitaryCast]
          have hvec : ∀ (w : Fin p.1 → ℂ),
              vecTensor w (fun j ↦ e_raw.catalyst (Fin.cast hpow.symm j)) =
              fun j ↦ vecTensor w e_raw.catalyst (Fin.cast (congrArg (p.1 * ·) hpow).symm j) := by
            intro w; ext j
            obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective j
            rw [vecTensor_apply]
            have hidx : Fin.cast (congrArg (p.1 * ·) hpow).symm (finProdFinEquiv (i, r)) =
                finProdFinEquiv (i, Fin.cast hpow.symm r) := by
              apply Fin.ext; simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
              rw [hpow]
            rw [hidx, vecTensor_apply]
          rw [hvec u, hcast_mat, heq]
          exact (congrFun (hvec ((p.2 : Matrix (Fin p.1) (Fin p.1) ℂ) *ᵥ u)) idx).symm }
    refine ⟨e, ?_, ?_⟩
    · ext idx
      simp only [e, e_raw, CatalyticEmbedding.comp, catEmbStep, iterCatalyst, hcat_prev]
    · intro p hp
      have hstep1 := matLde_phiKMat_le (k := m + 3) (by omega)
        (mem_unitaryCyclotomic_iff.mp (mem_allUnitaryCyclotomic_iff.mp hp))
      have hstep2 := hlde_prev ⟨p.1 * 3, (catEmbStep (m + 3) (by omega)).map p hp⟩
        ((catEmbStep (m + 3) (by omega)).map_mem p hp)
      have hcast_lde : ∀ {a b : ℕ} (h : a = b) (M : Matrix.unitaryGroup (Fin a) ℂ),
          matLde 1 (unitaryCast h M : Matrix (Fin b) (Fin b) ℂ) =
          matLde 1 (M : Matrix (Fin a) (Fin a) ℂ) := by
        rintro a b rfl M; rfl
      have hl1 : matLde 1 (e.map p hp : Matrix (Fin (p.1 * 3 ^ (m + 3 - 1)))
            (Fin (p.1 * 3 ^ (m + 3 - 1))) ℂ) =
          matLde 1 (e_raw.map p hp : Matrix (Fin (p.1 * (3 * 3 ^ (m + 2 - 1))))
            (Fin (p.1 * (3 * 3 ^ (m + 2 - 1)))) ℂ) :=
        hcast_lde (congrArg (p.1 * ·) hpow) (e_raw.map p hp)
      have hl2 : matLde 1 (e_raw.map p hp : Matrix (Fin (p.1 * (3 * 3 ^ (m + 2 - 1))))
            (Fin (p.1 * (3 * 3 ^ (m + 2 - 1)))) ℂ) =
          matLde 1 (e_prev.map ⟨p.1 * 3, (catEmbStep (m + 3) (by omega)).map p hp⟩
            ((catEmbStep (m + 3) (by omega)).map_mem p hp) :
            Matrix (Fin (p.1 * 3 * 3 ^ (m + 2 - 1)))
              (Fin (p.1 * 3 * 3 ^ (m + 2 - 1))) ℂ) :=
        hcast_lde (Nat.mul_assoc p.1 3 (3 ^ (m + 2 - 1))) _
      rw [hl1, hl2]
      exact hstep2.trans hstep1

end Papers.arxiv_2405_08136
