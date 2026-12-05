module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2402_08274.Preliminaries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Nearly Orthogonal Sets: Vector Tensor Products and Cardinality

This module formalizes the vector tensor product preliminaries and cardinality claim from
Section 2 of Dror Chawin and Ishay Haviv, *Nearly Orthogonal Sets over Finite Fields*
(`arXiv:2402.08274v1`). All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08274.finPiFinEquiv`,
  `Papers.arxiv_2402_08274.vecTensor`,
  `Papers.arxiv_2402_08274.piVecTensor`,
  `Papers.arxiv_2402_08274.vecTensorPow`,
  `Papers.arxiv_2402_08274.finsetVecTensor₂`,
  `Papers.arxiv_2402_08274.finsetVecTensor`,
  `Papers.arxiv_2402_08274.finsetVecTensorPow`: lexicographic index equivalence
  `(Fin m → Fin t) ≃ Fin (t ^ m)` and vector / finset tensor products.
- `Papers.arxiv_2402_08274.dotProduct_vecTensor`,
  `Papers.arxiv_2402_08274.dotProduct_piVecTensor`,
  `Papers.arxiv_2402_08274.dotProduct_vecTensorPow`,
  `Papers.arxiv_2402_08274.areOrthogonalVec_piVecTensor_iff`,
  `Papers.arxiv_2402_08274.isSelfOrthogonalVec_piVecTensor_iff`: multiplicativity of `⬝ᵥ`
  under tensor products and orthogonality characterizations.
- `Papers.arxiv_2402_08274.IsFirstNonzeroOne`,
  `Papers.arxiv_2402_08274.card_finsetVecTensor₂_eq_mul`,
  `Papers.arxiv_2402_08274.card_finsetVecTensor_eq_prod`,
  `Papers.arxiv_2402_08274.card_finsetVecTensorPow_eq_pow`: cardinality formulas for tensor
  products of sets of vectors whose first nonzero coordinate is `1`.

## Source correspondence

Corresponds to `nearly.tex` (`arXiv:2402.08274v1`), Section 2:

- Section 2: `finPiFinEquiv`, `vecTensor`, `piVecTensor`, `vecTensorPow`,
  `dotProduct_vecTensor`, `dotProduct_piVecTensor`, `dotProduct_vecTensorPow`,
  `areOrthogonalVec_piVecTensor_iff`, `isSelfOrthogonalVec_piVecTensor_iff`.
- Section 2 (Claim 2.1): `finsetVecTensor₂`, `finsetVecTensor`,
  `finsetVecTensorPow`, `IsFirstNonzeroOne`, `IsFirstNonzeroOne.vecTensor`,
  `IsFirstNonzeroOne.piVecTensor`, `vecTensor_injective_of_isFirstNonzeroOne`,
  `card_finsetVecTensor₂_eq_mul`, `piVecTensor_injective_of_isFirstNonzeroOne`,
  `card_finsetVecTensor_eq_prod`, `card_finsetVecTensorPow_eq_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### 1. Vector Tensor Products and Multiplicativity of `⬝ᵥ` -/

section TensorProducts

/-- Binary vector tensor product `vecTensor u v : Fin (t₁ * t₂) → F`, indexed lexicographically
via `finProdFinEquiv`. -/
def vecTensor {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ} (u : Fin t₁ → F) (v : Fin t₂ → F) :
    Fin (t₁ * t₂) → F :=
  fun k ↦ u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `vecTensor`. -/
lemma vecTensor_def {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ} (u : Fin t₁ → F) (v : Fin t₂ → F) :
    vecTensor u v = fun k ↦ u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2 := by
  rfl

/-- Coordinate evaluation of `vecTensor u v` at `finProdFinEquiv (i, j)`. -/
@[grind =]
lemma vecTensor_apply_finProdFinEquiv {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ}
    (u : Fin t₁ → F) (v : Fin t₂ → F) (i : Fin t₁) (j : Fin t₂) :
    vecTensor u v (finProdFinEquiv (i, j)) = u i * v j := by
  simp [vecTensor]

/-- Coordinate evaluation of `vecTensor u v` at `k : Fin (t₁ * t₂)`. -/
@[simp, grind =]
lemma vecTensor_apply {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ} (u : Fin t₁ → F)
    (v : Fin t₂ → F) (k : Fin (t₁ * t₂)) :
    vecTensor u v k = u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2 := by
  rfl

/-- Base-case equivalence `(Fin 0 → Fin t) ≃ Fin (t ^ 0)`. -/
def finPiFinEquivZero (t : ℕ) : (Fin 0 → Fin t) ≃ Fin (t ^ 0) where
  toFun _ := ⟨0, by simp⟩
  invFun _ := Fin.elim0
  left_inv f := funext (fun i ↦ Fin.elim0 i)
  right_inv k := Fin.ext (by
    have hk : (k : ℕ) < 1 := by simpa using k.isLt
    change 0 = (k : ℕ)
    omega)

/-- Inductive step equivalence `(Fin (m + 1) → Fin t) ≃ Fin (t ^ (m + 1))`. -/
def finPiFinEquivSucc (m t : ℕ) (ih : (Fin m → Fin t) ≃ Fin (t ^ m)) :
    (Fin (m + 1) → Fin t) ≃ Fin (t ^ (m + 1)) :=
  let tailEquiv : (Fin (m + 1) → Fin t) ≃ Fin t × (Fin m → Fin t) :=
    { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun _f ↦ funext (Fin.cases rfl (fun _ ↦ rfl))
      right_inv := fun _ ↦ Prod.ext rfl rfl }
  let mulEquiv : Fin (t * t ^ m) ≃ Fin (t ^ (m + 1)) :=
    finCongr (pow_succ' t m).symm
  (tailEquiv.trans (Equiv.prodCongr (Equiv.refl (Fin t)) ih)).trans
    (finProdFinEquiv.trans mulEquiv)

/-- Lexicographic index equivalence `(Fin m → Fin t) ≃ Fin (t ^ m)`. -/
def finPiFinEquiv : ∀ (m t : ℕ), (Fin m → Fin t) ≃ Fin (t ^ m)
  | 0, t => finPiFinEquivZero t
  | m + 1, t => finPiFinEquivSucc m t (finPiFinEquiv m t)

/-- Base case `m = 0` for `finPiFinEquiv`: the unique index in `Fin (t ^ 0)` has value `0`. -/
lemma finPiFinEquiv_zero (t : ℕ) (f : Fin 0 → Fin t) :
    finPiFinEquiv 0 t f = ⟨0, by simp⟩ := by
  rfl

/-- Step equation for `finPiFinEquiv (m + 1) t` on `Fin.cons i₀ f`. -/
@[simp]
lemma finPiFinEquiv_cons {m t : ℕ} (i₀ : Fin t) (f : Fin m → Fin t) :
    finPiFinEquiv (m + 1) t (Fin.cons i₀ f) =
      finCongr (pow_succ' t m).symm (finProdFinEquiv (i₀, finPiFinEquiv m t f)) := by
  rfl

/-- Inverse step equation for `finPiFinEquiv (m + 1) t` at `0 : Fin (m + 1)`. -/
@[simp]
lemma finPiFinEquiv_symm_zero {m t : ℕ} (k : Fin (t ^ (m + 1))) :
    (finPiFinEquiv (m + 1) t).symm k 0 =
      (finProdFinEquiv.symm (finCongr (pow_succ' t m) k)).1 := by
  rfl

/-- Inverse step equation for `finPiFinEquiv (m + 1) t` at `j.succ`. -/
@[simp]
lemma finPiFinEquiv_symm_succ {m t : ℕ} (k : Fin (t ^ (m + 1))) (j : Fin m) :
    (finPiFinEquiv (m + 1) t).symm k j.succ =
      (finPiFinEquiv m t).symm
        (finProdFinEquiv.symm (finCongr (pow_succ' t m) k)).2 j := by
  rfl

/-- The `m`-fold vector tensor product `piVecTensor v : Fin (t ^ m) → F`. -/
def piVecTensor {F : Type*} [CommSemiring F] {m t : ℕ} (v : Fin m → Fin t → F) :
    Fin (t ^ m) → F :=
  fun k ↦ ∏ j : Fin m, v j ((finPiFinEquiv m t).symm k j)

/-- Definitional unfolding of `piVecTensor`. -/
lemma piVecTensor_def {F : Type*} [CommSemiring F] {m t : ℕ} (v : Fin m → Fin t → F) :
    piVecTensor v = fun k ↦ ∏ j : Fin m, v j ((finPiFinEquiv m t).symm k j) := by
  rfl

/-- Evaluation of `piVecTensor v` at `finPiFinEquiv m t f`. -/
@[grind =]
lemma piVecTensor_apply_finPiFinEquiv {F : Type*} [CommSemiring F] {m t : ℕ}
    (v : Fin m → Fin t → F) (f : Fin m → Fin t) :
    piVecTensor v (finPiFinEquiv m t f) = ∏ j : Fin m, v j (f j) := by
  simp [piVecTensor]

/-- Evaluation of `piVecTensor v` at `k : Fin (t ^ m)`. -/
@[simp, grind =]
lemma piVecTensor_apply {F : Type*} [CommSemiring F] {m t : ℕ} (v : Fin m → Fin t → F)
    (k : Fin (t ^ m)) :
    piVecTensor v k = ∏ j : Fin m, v j ((finPiFinEquiv m t).symm k j) := by
  rfl

/-- Recursive identification of `piVecTensor` at `m + 1` with `vecTensor` of the head vector and
the tail `piVecTensor` up to `finCongr`. -/
lemma piVecTensor_succ_apply_finCongr {F : Type*} [CommSemiring F] {m t : ℕ}
    (v : Fin (m + 1) → Fin t → F) (k : Fin (t * t ^ m)) :
    piVecTensor v (finCongr (pow_succ' t m).symm k) =
      vecTensor (v 0) (piVecTensor (fun j : Fin m ↦ v j.succ)) k := by
  rw [piVecTensor_apply, Fin.prod_univ_succ]
  simp only [finPiFinEquiv_symm_zero, finPiFinEquiv_symm_succ, vecTensor_apply, piVecTensor_apply,
    finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]

/-- The `m`-th tensor power `vecTensorPow m v : Fin (t ^ m) → F`. -/
def vecTensorPow {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ) (v : Fin t → F) :
    Fin (t ^ m) → F :=
  piVecTensor (fun _ : Fin m ↦ v)

/-- Definitional unfolding of `vecTensorPow`. -/
lemma vecTensorPow_def {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ) (v : Fin t → F) :
    vecTensorPow m v = piVecTensor (fun _ : Fin m ↦ v) := by
  rfl

/-- Evaluation of `vecTensorPow m v` at `finPiFinEquiv m t f`. -/
@[simp, grind =]
lemma vecTensorPow_apply_finPiFinEquiv {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (v : Fin t → F) (f : Fin m → Fin t) :
    vecTensorPow m v (finPiFinEquiv m t f) = ∏ j : Fin m, v (f j) := by
  simp [vecTensorPow]

/-- Multiplicativity of `⬝ᵥ` under binary vector tensor product. -/
theorem dotProduct_vecTensor {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ}
    (u₁ u₂ : Fin t₁ → F) (v₁ v₂ : Fin t₂ → F) :
    vecTensor u₁ v₁ ⬝ᵥ vecTensor u₂ v₂ = (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct]
  change (∑ k : Fin (t₁ * t₂), vecTensor u₁ v₁ k * vecTensor u₂ v₂ k) =
    (∑ i : Fin t₁, u₁ i * u₂ i) * ∑ j : Fin t₂, v₁ j * v₂ j
  rw [Fintype.sum_equiv finProdFinEquiv.symm
    (fun k ↦ vecTensor u₁ v₁ k * vecTensor u₂ v₂ k)
    (fun p ↦ (u₁ p.1 * v₁ p.2) * (u₂ p.1 * v₂ p.2)) (fun k ↦ by simp [vecTensor_apply])]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Multiplicativity of `⬝ᵥ` under `m`-fold vector tensor product. -/
theorem dotProduct_piVecTensor {F : Type*} [CommSemiring F] {m t : ℕ}
    (u v : Fin m → Fin t → F) :
    piVecTensor u ⬝ᵥ piVecTensor v = ∏ j : Fin m, (u j ⬝ᵥ v j) := by
  classical
  simp only [dotProduct]
  change (∑ k : Fin (t ^ m), piVecTensor u k * piVecTensor v k) =
    ∏ j : Fin m, ∑ i : Fin t, u j i * v j i
  rw [Fintype.sum_equiv (finPiFinEquiv m t).symm
    (fun k ↦ piVecTensor u k * piVecTensor v k)
    (fun f ↦ (∏ j : Fin m, u j (f j)) * (∏ j : Fin m, v j (f j)))
    (fun k ↦ by simp [piVecTensor_apply])]
  simp_rw [← Finset.prod_mul_distrib]
  symm
  exact Fintype.prod_sum (fun j i ↦ u j i * v j i)

/-- Multiplicativity of `⬝ᵥ` under `m`-fold tensor power. -/
theorem dotProduct_vecTensorPow {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (u v : Fin t → F) :
    vecTensorPow m u ⬝ᵥ vecTensorPow m v = (u ⬝ᵥ v) ^ m := by
  rw [vecTensorPow_def, vecTensorPow_def, dotProduct_piVecTensor]
  simp [Finset.prod_const]

/-- Two `m`-fold tensor products over a domain are orthogonal iff at least one coordinate pair is
orthogonal. -/
theorem areOrthogonalVec_piVecTensor_iff {F : Type*} [CommRing F] [IsDomain F] {m t : ℕ}
    (u v : Fin m → Fin t → F) :
    AreOrthogonalVec (piVecTensor u) (piVecTensor v) ↔
      ∃ j : Fin m, AreOrthogonalVec (u j) (v j) := by
  simp only [areOrthogonalVec_iff, dotProduct_piVecTensor, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and]

/-- An `m`-fold tensor product over a domain is self-orthogonal iff at least one factor is
self-orthogonal. -/
theorem isSelfOrthogonalVec_piVecTensor_iff {F : Type*} [CommRing F] [IsDomain F] {m t : ℕ}
    (u : Fin m → Fin t → F) :
    IsSelfOrthogonalVec (piVecTensor u) ↔ ∃ j : Fin m, IsSelfOrthogonalVec (u j) := by
  simpa [isSelfOrthogonalVec_iff, areOrthogonalVec_iff] using
    areOrthogonalVec_piVecTensor_iff u u

end TensorProducts

/-! ### 2. Tensor Products of Sets and Cardinality -/

section ClaimCardPow

/-- Binary tensor product `A₁ ⊗ A₂` of two finsets `A₁ : Finset (Fin t₁ → F)` and
`A₂ : Finset (Fin t₂ → F)`. -/
noncomputable def finsetVecTensor₂ {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ}
    (A₁ : Finset (Fin t₁ → F)) (A₂ : Finset (Fin t₂ → F)) :
    Finset (Fin (t₁ * t₂) → F) := by
  classical
  exact (A₁ ×ˢ A₂).image fun p ↦ vecTensor p.1 p.2

/-- Definitional membership characterization for `finsetVecTensor₂`. -/
@[simp, grind =]
lemma mem_finsetVecTensor₂_iff {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ}
    {A₁ : Finset (Fin t₁ → F)} {A₂ : Finset (Fin t₂ → F)} {w : Fin (t₁ * t₂) → F} :
    w ∈ finsetVecTensor₂ A₁ A₂ ↔ ∃ u ∈ A₁, ∃ v ∈ A₂, vecTensor u v = w := by
  classical
  simp only [finsetVecTensor₂, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hu, hv⟩, h⟩ ↦ ⟨u, hu, v, hv, h⟩,
    fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, v, ⟨hu, hv⟩, h⟩⟩

/-- Box / `m`-fold tensor product `A 0 ⊗ ... ⊗ A (m - 1)` of finsets
`A : Fin m → Finset (Fin t → F)`. -/
noncomputable def finsetVecTensor {F : Type*} [CommSemiring F] {m t : ℕ}
    (A : Fin m → Finset (Fin t → F)) : Finset (Fin (t ^ m) → F) := by
  classical
  exact (Fintype.piFinset A).image piVecTensor

/-- Membership characterization for `finsetVecTensor`. -/
@[simp, grind =]
lemma mem_finsetVecTensor_iff {F : Type*} [CommSemiring F] {m t : ℕ}
    {A : Fin m → Finset (Fin t → F)} {w : Fin (t ^ m) → F} :
    w ∈ finsetVecTensor A ↔ ∃ v : Fin m → Fin t → F, (∀ j, v j ∈ A j) ∧ piVecTensor v = w := by
  classical
  simp [finsetVecTensor]

/-- Tensor power `V^{⊗ m}` of a finset `V : Finset (Fin t → F)`. -/
noncomputable def finsetVecTensorPow {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (V : Finset (Fin t → F)) : Finset (Fin (t ^ m) → F) :=
  finsetVecTensor (fun _ : Fin m ↦ V)

/-- Definitional unfolding of `finsetVecTensorPow`. -/
lemma finsetVecTensorPow_def {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (V : Finset (Fin t → F)) :
    finsetVecTensorPow m V = finsetVecTensor (fun _ : Fin m ↦ V) := by rfl

/-- Membership characterization for `finsetVecTensorPow`. -/
@[simp, grind =]
lemma mem_finsetVecTensorPow_iff {F : Type*} [CommSemiring F] {t : ℕ} {m : ℕ}
    {V : Finset (Fin t → F)} {w : Fin (t ^ m) → F} :
    w ∈ finsetVecTensorPow m V ↔
      ∃ v : Fin m → Fin t → F, (∀ j, v j ∈ V) ∧ piVecTensor v = w := by
  simp [finsetVecTensorPow]

/-- A vector `v : Fin t → F` has first nonzero entry equal to `1` (`IsFirstNonzeroOne v`) when
there is an index `i : Fin t` with `v i = 1` and `v i' = 0` for all `i' < i`. -/
def IsFirstNonzeroOne {t : ℕ} {F : Type*} [Zero F] [One F] (v : Fin t → F) : Prop :=
  ∃ i : Fin t, v i = 1 ∧ ∀ i' : Fin t, i' < i → v i' = 0

/-- Definitional unfolding of `IsFirstNonzeroOne`. -/
lemma isFirstNonzeroOne_def {t : ℕ} {F : Type*} [Zero F] [One F] (v : Fin t → F) :
    IsFirstNonzeroOne v = (∃ i : Fin t, v i = 1 ∧ ∀ i' : Fin t, i' < i → v i' = 0) := by
  rfl

/-- Characterization of `IsFirstNonzeroOne`. -/
@[simp, grind =]
lemma isFirstNonzeroOne_iff {t : ℕ} {F : Type*} [Zero F] [One F] (v : Fin t → F) :
    IsFirstNonzeroOne v ↔ ∃ i : Fin t, v i = 1 ∧ ∀ i' : Fin t, i' < i → v i' = 0 := by
  rfl

/-- Decidability of `IsFirstNonzeroOne` over a type with `0`, `1`, and decidable equality. -/
instance instDecidableIsFirstNonzeroOne {t : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (v : Fin t → F) : Decidable (IsFirstNonzeroOne v) :=
  decidable_of_iff _ (isFirstNonzeroOne_iff v).symm

/-- Any vector satisfying `IsFirstNonzeroOne` over a `[ZeroNeOneClass F]` is nonzero. -/
theorem IsFirstNonzeroOne.ne_zero {t : ℕ} {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {v : Fin t → F} (hv : IsFirstNonzeroOne v) : v ≠ 0 := by
  obtain ⟨i, hi, _⟩ := hv
  intro h0
  rw [h0, Pi.zero_apply] at hi
  exact one_ne_zero hi.symm

/-- Uniqueness of the first nonzero index in `IsFirstNonzeroOne`. -/
theorem IsFirstNonzeroOne.unique_index {t : ℕ} {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {v : Fin t → F} {i₁ i₂ : Fin t} (h₁ : v i₁ = 1 ∧ ∀ i' < i₁, v i' = 0)
    (h₂ : v i₂ = 1 ∧ ∀ i' < i₂, v i' = 0) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := h₂.2 i₁ hlt
    rw [h₁.1] at this
    exact False.elim (one_ne_zero this)
  · rfl
  · have := h₁.2 i₂ hgt
    rw [h₂.1] at this
    exact False.elim (one_ne_zero this)

/-- Lexicographic order lemma for `finProdFinEquiv`: `(i₁, j₁) < (i₂, j₂)` in lexicographic
order implies `finProdFinEquiv (i₁, j₁) < finProdFinEquiv (i₂, j₂)`. -/
private lemma finProdFinEquiv_lt_of_fst_lt {t₁ t₂ : ℕ} {i₁ i₂ : Fin t₁} {j₁ j₂ : Fin t₂}
    (h : i₁ < i₂) : finProdFinEquiv (i₁, j₁) < finProdFinEquiv (i₂, j₂) := by
  change (j₁ : ℕ) + t₂ * (i₁ : ℕ) < (j₂ : ℕ) + t₂ * (i₂ : ℕ)
  have h1 : (j₁ : ℕ) + t₂ * (i₁ : ℕ) < t₂ * ((i₁ : ℕ) + 1) := by
    rw [mul_add, mul_one]
    omega
  have h2 : t₂ * ((i₁ : ℕ) + 1) ≤ t₂ * (i₂ : ℕ) := Nat.mul_le_mul_left t₂ h
  omega

private lemma finProdFinEquiv_lt_of_fst_eq {t₁ t₂ : ℕ} {i : Fin t₁} {j₁ j₂ : Fin t₂}
    (h : j₁ < j₂) : finProdFinEquiv (i, j₁) < finProdFinEquiv (i, j₂) := by
  change (j₁ : ℕ) + t₂ * (i : ℕ) < (j₂ : ℕ) + t₂ * (i : ℕ)
  exact Nat.add_lt_add_right h _

private lemma finProdFinEquiv_symm_lt_iff {t₁ t₂ : ℕ} (k : Fin (t₁ * t₂)) (i : Fin t₁)
    (j : Fin t₂) :
    k < finProdFinEquiv (i, j) ↔
      (finProdFinEquiv.symm k).1 < i ∨
        ((finProdFinEquiv.symm k).1 = i ∧ (finProdFinEquiv.symm k).2 < j) := by
  constructor
  · intro hk
    rcases lt_trichotomy (finProdFinEquiv.symm k).1 i with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_contra hnot
      have hge : j ≤ (finProdFinEquiv.symm k).2 := le_of_not_gt hnot
      rcases hge.eq_or_lt with hj | hj
      · have hkeq : k = finProdFinEquiv (i, j) := by
          have := finProdFinEquiv.apply_symm_apply k
          rw [← this]
          congr 1
          exact Prod.ext heq hj.symm
        exact (hkeq ▸ hk).false
      · have hk' : finProdFinEquiv (i, j) < k := by
          conv_rhs => rw [← finProdFinEquiv.apply_symm_apply k]
          have : finProdFinEquiv.symm k = (i, (finProdFinEquiv.symm k).2) :=
            Prod.ext heq rfl
          rw [this]
          exact finProdFinEquiv_lt_of_fst_eq hj
        exact lt_asymm hk hk'
    · exfalso
      have hk' : finProdFinEquiv (i, j) < k := by
        conv_rhs => rw [← finProdFinEquiv.apply_symm_apply k]
        exact finProdFinEquiv_lt_of_fst_lt hgt
      exact lt_asymm hk hk'
  · rintro (hlt | ⟨heq, hjlt⟩)
    · conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
      exact finProdFinEquiv_lt_of_fst_lt hlt
    · conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
      have : finProdFinEquiv.symm k = (i, (finProdFinEquiv.symm k).2) := Prod.ext heq rfl
      rw [this]
      exact finProdFinEquiv_lt_of_fst_eq hjlt

/-- Binary vector tensor product preserves the first-nonzero-`1` property `IsFirstNonzeroOne`. -/
theorem IsFirstNonzeroOne.vecTensor {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ}
    {u : Fin t₁ → F} {v : Fin t₂ → F} (hu : IsFirstNonzeroOne u) (hv : IsFirstNonzeroOne v) :
    IsFirstNonzeroOne (vecTensor u v) := by
  obtain ⟨i, hi, hui⟩ := hu
  obtain ⟨j, hj, hvj⟩ := hv
  refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
  · rw [vecTensor_apply_finProdFinEquiv, hi, hj, mul_one]
  · intro k hk
    rw [vecTensor_apply]
    rcases (finProdFinEquiv_symm_lt_iff k i j).mp hk with hlt | ⟨heq, hjlt⟩
    · rw [hui _ hlt, zero_mul]
    · rw [heq, hi, one_mul, hvj _ hjlt]

/-- `m`-fold tensor product preserves `IsFirstNonzeroOne`. -/
theorem IsFirstNonzeroOne.piVecTensor {F : Type*} [CommSemiring F] {m t : ℕ}
    {v : Fin m → Fin t → F} (hv : ∀ j, IsFirstNonzeroOne (v j)) :
    IsFirstNonzeroOne (Papers.arxiv_2402_08274.piVecTensor v) := by
  let i : Fin m → Fin t := fun j ↦ (hv j).choose
  have hi1 : ∀ j, v j (i j) = 1 := fun j ↦ (hv j).choose_spec.1
  have hi0 : ∀ j, ∀ idx < i j, v j idx = 0 := fun j ↦ (hv j).choose_spec.2
  refine ⟨finPiFinEquiv m t i, ?_, ?_⟩
  · rw [piVecTensor_apply_finPiFinEquiv]
    exact Finset.prod_eq_one fun j _ ↦ hi1 j
  · suffices hlt : ∀ (n : ℕ) (w : Fin n → Fin t → F) (idx : Fin n → Fin t)
        (_hw1 : ∀ j, w j (idx j) = 1) (hw0 : ∀ j, ∀ l < idx j, w j l = 0)
        (k : Fin (t ^ n)), k < finPiFinEquiv n t idx →
          Papers.arxiv_2402_08274.piVecTensor w k = 0 from
      hlt m v i hi1 hi0
    intro n
    induction n with
    | zero =>
      intro w idx _ _ k hk
      exfalso
      have hk0 : (k : ℕ) = 0 := by
        have hlt1 : (k : ℕ) < 1 := by simpa using k.isLt
        omega
      have h0 : (finPiFinEquiv 0 t idx : ℕ) = 0 := rfl
      change (k : ℕ) < (finPiFinEquiv 0 t idx : ℕ) at hk
      omega
    | succ n ih =>
      intro w idx hw1 hw0 k hk
      let k' : Fin (t * t ^ n) := finCongr (pow_succ' t n) k
      have hk' : k' < finProdFinEquiv (idx 0, finPiFinEquiv n t (fun j ↦ idx j.succ)) := by
        have hidx : idx = Fin.cons (idx 0) (fun j ↦ idx j.succ) := by
          ext j
          exact Fin.cases rfl (fun _ ↦ rfl) j
        rw [hidx, finPiFinEquiv_cons] at hk
        exact hk
      have heq_w : Papers.arxiv_2402_08274.piVecTensor w k =
          w 0 (finProdFinEquiv.symm k').1 *
            Papers.arxiv_2402_08274.piVecTensor (fun j : Fin n ↦ w j.succ)
              (finProdFinEquiv.symm k').2 := by
        have hkcast : k = finCongr (pow_succ' t n).symm k' := by simp [k']
        rw [hkcast, piVecTensor_succ_apply_finCongr, vecTensor_apply]
      rw [heq_w]
      rcases (finProdFinEquiv_symm_lt_iff k' (idx 0)
          (finPiFinEquiv n t (fun j ↦ idx j.succ))).mp hk' with hlt0 | ⟨heq0, hlttail⟩
      · rw [hw0 0 _ hlt0, zero_mul]
      · rw [heq0, hw1 0, one_mul]
        exact ih (fun j ↦ w j.succ) (fun j ↦ idx j.succ)
          (fun j ↦ hw1 j.succ) (fun j ↦ hw0 j.succ) _ hlttail

/-- On vectors satisfying `IsFirstNonzeroOne`, the binary vector tensor product `vecTensor` is
injective in the pair `(u, v)`. -/
theorem vecTensor_injective_of_isFirstNonzeroOne {F : Type*} [CommSemiring F]
    {t₁ t₂ : ℕ} {u₁ u₂ : Fin t₁ → F} {v₁ v₂ : Fin t₂ → F}
    (hu₁ : IsFirstNonzeroOne u₁) (hv₁ : IsFirstNonzeroOne v₁)
    (hu₂ : IsFirstNonzeroOne u₂) (hv₂ : IsFirstNonzeroOne v₂)
    (heq : vecTensor u₁ v₁ = vecTensor u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  classical
  have hu : u₁ = u₂ := by
    by_contra hne
    have hex : ∃ i : Fin t₁, u₁ i ≠ u₂ i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    let i := Fin.find (fun k : Fin t₁ ↦ u₁ k ≠ u₂ k) hex
    have hi : u₁ i ≠ u₂ i := Fin.find_spec (p := fun k : Fin t₁ ↦ u₁ k ≠ u₂ k) hex
    obtain ⟨j₁, hj₁1, hj₁0⟩ := hv₁
    obtain ⟨j₂, hj₂1, hj₂0⟩ := hv₂
    rcases lt_trichotomy j₁ j₂ with hjlt | rfl | hjgt
    · have hblock1 : u₁ i * v₁ j₁ = u₂ i * v₂ j₁ := by
        have h := congrFun heq (finProdFinEquiv (i, j₁))
        simpa using h
      rw [hj₁1, mul_one, hj₂0 j₁ hjlt, mul_zero] at hblock1
      have hblock2 : u₁ i * v₁ j₂ = u₂ i * v₂ j₂ := by
        have h := congrFun heq (finProdFinEquiv (i, j₂))
        simpa using h
      rw [hblock1, zero_mul, hj₂1, mul_one] at hblock2
      exact hi (hblock1.trans hblock2)
    · have hblock : u₁ i * v₁ j₁ = u₂ i * v₂ j₁ := by
        have h := congrFun heq (finProdFinEquiv (i, j₁))
        simpa using h
      rw [hj₁1, hj₂1, mul_one, mul_one] at hblock
      exact hi hblock
    · have hblock1 : u₁ i * v₁ j₂ = u₂ i * v₂ j₂ := by
        have h := congrFun heq (finProdFinEquiv (i, j₂))
        simpa using h
      rw [hj₁0 j₂ hjgt, mul_zero, hj₂1, mul_one] at hblock1
      have hblock2 : u₁ i * v₁ j₁ = u₂ i * v₂ j₁ := by
        have h := congrFun heq (finProdFinEquiv (i, j₁))
        simpa using h
      rw [hj₁1, mul_one, ← hblock1, zero_mul] at hblock2
      exact hi (hblock2.trans hblock1)
  refine ⟨hu, ?_⟩
  subst hu
  obtain ⟨i, hi1, _⟩ := hu₁
  ext j
  have h := congrFun heq (finProdFinEquiv (i, j))
  simpa [hi1] using h

/-- Cardinality of the binary tensor product of two finsets: if all vectors in `A₁` and `A₂`
satisfy `IsFirstNonzeroOne`, then `(finsetVecTensor₂ A₁ A₂).card = A₁.card * A₂.card`. -/
theorem card_finsetVecTensor₂_eq_mul {F : Type*} [CommSemiring F] {t₁ t₂ : ℕ}
    {A₁ : Finset (Fin t₁ → F)} {A₂ : Finset (Fin t₂ → F)}
    (h₁ : ∀ u ∈ A₁, IsFirstNonzeroOne u) (h₂ : ∀ v ∈ A₂, IsFirstNonzeroOne v) :
    (finsetVecTensor₂ A₁ A₂).card = A₁.card * A₂.card := by
  classical
  rw [finsetVecTensor₂, Finset.card_image_of_injOn]
  · rw [Finset.card_product]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.coe_product, Set.mem_prod] at hp₁ hp₂
    obtain ⟨hu, hv⟩ := vecTensor_injective_of_isFirstNonzeroOne
      (h₁ p₁.1 hp₁.1) (h₂ p₁.2 hp₁.2) (h₁ p₂.1 hp₂.1) (h₂ p₂.2 hp₂.2) heq
    exact Prod.ext hu hv

/-- Injectivity of `piVecTensor` on `m`-tuples of vectors satisfying `IsFirstNonzeroOne`. -/
theorem piVecTensor_injective_of_isFirstNonzeroOne {F : Type*} [CommSemiring F]
    {m t : ℕ} {u v : Fin m → Fin t → F}
    (hu : ∀ j, IsFirstNonzeroOne (u j)) (hv : ∀ j, IsFirstNonzeroOne (v j))
    (heq : piVecTensor u = piVecTensor v) : u = v := by
  induction m with
  | zero => exact funext (fun j ↦ Fin.elim0 j)
  | succ m ih =>
    have hbin : vecTensor (u 0) (piVecTensor (fun j : Fin m ↦ u j.succ)) =
        vecTensor (v 0) (piVecTensor (fun j : Fin m ↦ v j.succ)) := by
      ext k
      rw [← piVecTensor_succ_apply_finCongr u k, ← piVecTensor_succ_apply_finCongr v k, heq]
    obtain ⟨h0, htail⟩ := vecTensor_injective_of_isFirstNonzeroOne
      (hu 0) (IsFirstNonzeroOne.piVecTensor fun j ↦ hu j.succ)
      (hv 0) (IsFirstNonzeroOne.piVecTensor fun j ↦ hv j.succ) hbin
    have hsucc : (fun j : Fin m ↦ u j.succ) = (fun j : Fin m ↦ v j.succ) :=
      ih (fun j ↦ hu j.succ) (fun j ↦ hv j.succ) htail
    funext j
    refine Fin.cases h0 (fun j' ↦ congrFun hsucc j') j

/-- Cardinality of an `m`-fold tensor product of finsets: if every vector in each `A j` satisfies
`IsFirstNonzeroOne`, then `(finsetVecTensor A).card = ∏ j : Fin m, (A j).card`. -/
theorem card_finsetVecTensor_eq_prod {F : Type*} [CommSemiring F] {m t : ℕ}
    {A : Fin m → Finset (Fin t → F)} (hA : ∀ j, ∀ v ∈ A j, IsFirstNonzeroOne v) :
    (finsetVecTensor A).card = ∏ j : Fin m, (A j).card := by
  classical
  rw [finsetVecTensor, Finset.card_image_of_injOn]
  · simp [Fintype.card_piFinset]
  · intro u hu v hv heq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hu hv
    exact piVecTensor_injective_of_isFirstNonzeroOne
      (fun j ↦ hA j (u j) (hu j)) (fun j ↦ hA j (v j) (hv j)) heq

/-- Cardinality of the `m`-th tensor power of a finset: if every vector in `V` satisfies
`IsFirstNonzeroOne`, then `(finsetVecTensorPow m V).card = V.card ^ m`. -/
theorem card_finsetVecTensorPow_eq_pow {F : Type*} [CommSemiring F] {t : ℕ}
    (m : ℕ) {V : Finset (Fin t → F)} (hV : ∀ v ∈ V, IsFirstNonzeroOne v) :
    (finsetVecTensorPow m V).card = V.card ^ m := by
  rw [finsetVecTensorPow_def, card_finsetVecTensor_eq_prod (fun _ ↦ hV)]
  simp [Finset.prod_const]

end ClaimCardPow

end Papers.arxiv_2402_08274
