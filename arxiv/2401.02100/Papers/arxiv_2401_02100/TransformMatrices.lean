module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir and Michael Margaliot, "Multiplicative and additive compounds via Kronecker products and
Kronecker sums", arXiv:2401.02100, https://arxiv.org/abs/2401.02100. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_02100.LexIndex
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Transformation Matrices $M_{n,k}$ and $L_{n,k}$

This module formalizes the transformation matrices $M_{n,k}$ and $L_{n,k}$ connecting the $k$-th
multiplicative compound of an $n \times k$ matrix to $k$-fold Kronecker products of its columns,
corresponding to Section 3 (`\label{sec:main}`, subsections on $M_{n,k}$ and $L_{n,k}$) of Ofir
and Margaliot (`arXiv:2401.02100`).

## Main declarations

* `Papers.arxiv_2401_02100.basisE`, `basisW`, `basisV`: canonical bases of $R^n$,
  $R^{\binom{n}{k}}$, and $R^{n^k}$.
* `Papers.arxiv_2401_02100.matM`, `matL`: the transformation matrices $M_{n,k}$ and $L_{n,k}$
  (Definition 3, `\eqref{eq:mn_alternative}`).
* `Papers.arxiv_2401_02100.matM_eq_sum`, `matL_eq_sum`: basis outer-product expansions
  (Lemma 1).
* `Papers.arxiv_2401_02100.matL_mul_matM`: left-inverse identity $L_{n,k} M_{n,k} = I_r$
  (Lemma 2, `\eqref{eq:LM_is_Identity}`).
* `Papers.arxiv_2401_02100.matM_self`, `matL_self`, `matM_one`, `matM_two_eq_sum`,
  `matL_two_eq_sum`, `matM_two_two`, `matL_two_two`, `matM_three_two`, `matL_self_eq_div`,
  `fig_LnkMnk_three_two`: Examples 3 and 4 and Figure 2 witnesses.
* `Papers.arxiv_2401_02100.vecLex`, `vechSkew`, `vecLex_eq_matM_mulVec_vechSkew`,
  `vechSkew_eq_matL_mulVec_vecLex`, `skew_three_witness`: column-major vectorization,
  skew-symmetric half-vectorization, and Remark 1.
-/

public section

namespace Papers.arxiv_2401_02100

open scoped Matrix

/-! ### 1. Canonical bases and column-selection matrix -/

section Bases

/-- Canonical basis vector `e^i` in `Fin n → R` (`1` at coordinate `i`, `0` elsewhere). -/
def basisE (n : ℕ) {R : Type*} [Zero R] [One R] (i : Fin n) : Fin n → R :=
  Pi.single i 1

/-- Definitional expansion of `Papers.arxiv_2401_02100.basisE`. -/
theorem basisE_def (n : ℕ) {R : Type*} [Zero R] [One R] (i : Fin n) :
    (basisE n i : Fin n → R) = Pi.single i 1 := by
  rfl

/-- Entry formula for `basisE`. -/
@[simp, grind =]
theorem basisE_apply (n : ℕ) {R : Type*} [Zero R] [One R] (i j : Fin n) :
    (basisE n i : Fin n → R) j = if j = i then 1 else 0 := by
  simp [basisE_def, Pi.single_apply]

/-- Canonical basis vector `w^p(n, k)` in `Fin (n.choose k) → R`. -/
def basisW (n k : ℕ) {R : Type*} [Zero R] [One R] (p : Fin (n.choose k)) :
    Fin (n.choose k) → R :=
  Pi.single p 1

/-- Definitional expansion of `Papers.arxiv_2401_02100.basisW`. -/
theorem basisW_def (n k : ℕ) {R : Type*} [Zero R] [One R] (p : Fin (n.choose k)) :
    (basisW n k p : Fin (n.choose k) → R) = Pi.single p 1 := by
  rfl

/-- Entry formula for `basisW`. -/
@[simp, grind =]
theorem basisW_apply (n k : ℕ) {R : Type*} [Zero R] [One R] (p j : Fin (n.choose k)) :
    (basisW n k p : Fin (n.choose k) → R) j = if j = p then 1 else 0 := by
  simp [basisW_def, Pi.single_apply]

/-- Canonical basis vector `v^q(n, k)` in `Fin (n ^ k) → R`. -/
def basisV (n k : ℕ) {R : Type*} [Zero R] [One R] (q : Fin (n ^ k)) :
    Fin (n ^ k) → R :=
  Pi.single q 1

/-- Definitional expansion of `Papers.arxiv_2401_02100.basisV`. -/
theorem basisV_def (n k : ℕ) {R : Type*} [Zero R] [One R] (q : Fin (n ^ k)) :
    (basisV n k q : Fin (n ^ k) → R) = Pi.single q 1 := by
  rfl

/-- Entry formula for `basisV`. -/
@[simp, grind =]
theorem basisV_apply (n k : ℕ) {R : Type*} [Zero R] [One R] (q j : Fin (n ^ k)) :
    (basisV n k q : Fin (n ^ k) → R) j = if j = q then 1 else 0 := by
  simp [basisV_def, Pi.single_apply]

/-- The `n × k` matrix `[e^{u(0)} ... e^{u(k-1)}]` whose `j`-th column is `basisE n (u j)`. -/
def basisColsMat (n k : ℕ) (R : Type*) [Zero R] [One R] (u : Fin k → Fin n) :
    Matrix (Fin n) (Fin k) R :=
  Matrix.of fun i j ↦ basisE n (u j) i

/-- Definitional expansion of `Papers.arxiv_2401_02100.basisColsMat`. -/
theorem basisColsMat_def (n k : ℕ) (R : Type*) [Zero R] [One R] (u : Fin k → Fin n) :
    basisColsMat n k R u = Matrix.of fun i j ↦ basisE n (u j) i := by
  rfl

/-- Entry formula for `basisColsMat`. -/
@[simp, grind =]
theorem basisColsMat_apply (n k : ℕ) (R : Type*) [Zero R] [One R] (u : Fin k → Fin n)
    (i : Fin n) (j : Fin k) :
    basisColsMat n k R u i j = if i = u j then 1 else 0 := by
  simp [basisColsMat_def]

end Bases

/-! ### 2. Definitions of $M_{n,k}$ and $L_{n,k}$ and Lemma 1 -/

section Definitions

/-- **Definition 3 (`\label{def:mnln}`, `\eqref{eq:mn_alternative}`).** The transformation matrix
$M_{n,k} \in R^{n^k \times \binom{n}{k}}$. -/
noncomputable def matM (n k : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n ^ k)) (Fin (n.choose k)) R :=
  ∑ α : Fin k ↪o Fin n, ∑ σ : Equiv.Perm (Fin k),
    ((σ.sign : ℤ) : R) •
      (Matrix.replicateCol (Fin (k.choose k))
          (kronVec k (fun r ↦ (basisE n (α (σ r)) : Fin n → R))) *
        (compoundLex k (basisColsMat n k R α))ᵀ)

/-- Definitional expansion of `Papers.arxiv_2401_02100.matM`. -/
theorem matM_def (n k : ℕ) (R : Type*) [CommRing R] :
    matM n k R =
      ∑ α : Fin k ↪o Fin n, ∑ σ : Equiv.Perm (Fin k),
        ((σ.sign : ℤ) : R) •
          (Matrix.replicateCol (Fin (k.choose k))
              (kronVec k (fun r ↦ (basisE n (α (σ r)) : Fin n → R))) *
            (compoundLex k (basisColsMat n k R α))ᵀ) := by
  rfl

/-- **Definition 3 (`\label{def:mnln}`, `\eqref{eq:mn_alternative}`).** The transformation matrix
$L_{n,k} \in R^{\binom{n}{k} \times n^k}$. -/
noncomputable def matL (n k : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n.choose k)) (Fin (n ^ k)) R :=
  ∑ α : Fin k ↪o Fin n,
    compoundLex k (basisColsMat n k R α) *
      (Matrix.replicateCol (Fin (k.choose k))
        (kronVec k (fun r ↦ (basisE n (α r) : Fin n → R))))ᵀ

/-- Definitional expansion of `Papers.arxiv_2401_02100.matL`. -/
theorem matL_def (n k : ℕ) (R : Type*) [CommRing R] :
    matL n k R =
      ∑ α : Fin k ↪o Fin n,
        compoundLex k (basisColsMat n k R α) *
          (Matrix.replicateCol (Fin (k.choose k))
            (kronVec k (fun r ↦ (basisE n (α r) : Fin n → R))))ᵀ := by
  rfl

/-- The Kronecker product `e^{u_1} ⊗ ... ⊗ e^{u_k}` equals the canonical basis vector
`v^{\mathrm{ind}^R_{n,k}(u)}`. -/
theorem kronVec_basisE (n k : ℕ) (R : Type*) [CommMonoidWithZero R] (u : Fin k → Fin n) :
    kronVec k (fun r ↦ (basisE n (u r) : Fin n → R)) = basisV n k (indRZero n k u) := by
  ext q
  obtain ⟨v, rfl⟩ := (indRZero n k).surjective q
  rw [kronVec_apply, basisV_apply]
  by_cases h : v = u
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd ((indRZero n k).injective heq) h)]
    have hne : ∃ ℓ : Fin k, v ℓ ≠ u ℓ := by
      by_contra hforall
      push Not at hforall
      exact h (funext hforall)
    obtain ⟨ℓ, hℓ⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
    simp [hℓ]

private lemma orderEmb_fin_self_eq_id {k : ℕ} (β : Fin k ↪o Fin k) :
    β = OrderEmbedding.id (Fin k) := by
  have hsub : Subsingleton (Fin k ↪o Fin k) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_congr (indQZero k k),
      Fintype.card_fin, Nat.choose_self]
  exact Subsingleton.elim β (OrderEmbedding.id (Fin k))

private lemma exists_apply_ne_of_ne {n k : ℕ} {γ α : Fin k ↪o Fin n} (h : γ ≠ α) :
    ∃ a : Fin k, ∀ b : Fin k, γ a ≠ α b := by
  by_contra hnot
  push Not at hnot
  have hsub : Finset.image γ Finset.univ ⊆ Finset.image α Finset.univ := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb⟩ := hnot a
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩
  have hcard : (Finset.image α Finset.univ).card ≤ (Finset.image γ Finset.univ).card := by
    rw [Finset.card_image_of_injective _ α.injective,
      Finset.card_image_of_injective _ γ.injective]
  have himg := Finset.eq_of_subset_of_card_le hsub hcard
  exact h (Set.powersetCard.ofFinEmbEquiv.injective <| by
    ext x
    change x ∈ Set.powersetCard.ofFinEmbEquiv γ ↔ x ∈ Set.powersetCard.ofFinEmbEquiv α
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
      Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    simpa [Finset.mem_image] using Finset.ext_iff.mp himg x)

/-- For an increasing sequence `α : Fin k ↪o Fin n`, the `k`-multiplicative compound of
`[e^{α_1} ... e^{α_k}]` equals `w^{\mathrm{ind}^Q_{n,k}(α)}`. -/
theorem compoundLex_basisColsMat (n k : ℕ) (R : Type*) [CommRing R] (α : Fin k ↪o Fin n)
    (r : Fin (n.choose k)) (c : Fin (k.choose k)) :
    compoundLex k (basisColsMat n k R α) r c = if r = indQZero n k α then 1 else 0 := by
  rw [compoundLex_apply, orderEmb_fin_self_eq_id ((indQZero k k).symm c)]
  set γ := (indQZero n k).symm r
  by_cases hr : r = indQZero n k α
  · subst hr
    have hγ : γ = α := (indQZero n k).symm_apply_apply α
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), hγ]
    have hmat : (basisColsMat n k R α).submatrix α (OrderEmbedding.id (Fin k)) = 1 := by
      ext a b
      simp [Matrix.one_apply, α.injective.eq_iff]
    rw [hmat, Matrix.det_one]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hr)]
    have hne : γ ≠ α := fun h ↦ hr ((indQZero n k).symm_apply_eq.mp h)
    obtain ⟨a₀, ha₀⟩ := exists_apply_ne_of_ne hne
    refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦ ?_
    simp [Matrix.submatrix_apply, basisColsMat_apply, ha₀ b]

private lemma fin_choose_self_eq_zero {k : ℕ} (t : Fin (k.choose k)) :
    t = ⟨0, by rw [Nat.choose_self]; exact zero_lt_one⟩ := by
  ext
  have hlt : t.val < 1 := Nat.choose_self k ▸ t.isLt
  dsimp; omega

private lemma replicateCol_mul_compoundLex_transpose (n k : ℕ) (R : Type*) [CommRing R]
    (α : Fin k ↪o Fin n) (u : Fin (n ^ k) → R) :
    Matrix.replicateCol (Fin (k.choose k)) u * (compoundLex k (basisColsMat n k R α))ᵀ =
      Matrix.vecMulVec u (basisW n k (indQZero n k α)) := by
  let t₀ : Fin (k.choose k) := ⟨0, by rw [Nat.choose_self]; exact zero_lt_one⟩
  ext q c
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_eq_single t₀]
  · rw [Matrix.replicateCol_apply, Matrix.transpose_apply, compoundLex_basisColsMat,
      basisW_apply, mul_ite, mul_one, mul_zero]
  · intro t _ ht
    exact absurd (fin_choose_self_eq_zero t) ht
  · intro ht
    exact False.elim (ht (Finset.mem_univ t₀))

private lemma compoundLex_mul_replicateCol_transpose (n k : ℕ) (R : Type*) [CommRing R]
    (α : Fin k ↪o Fin n) (u : Fin (n ^ k) → R) :
    compoundLex k (basisColsMat n k R α) * (Matrix.replicateCol (Fin (k.choose k)) u)ᵀ =
      Matrix.vecMulVec (basisW n k (indQZero n k α)) u := by
  let t₀ : Fin (k.choose k) := ⟨0, by rw [Nat.choose_self]; exact zero_lt_one⟩
  ext c q
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_eq_single t₀]
  · rw [Matrix.transpose_apply, Matrix.replicateCol_apply, compoundLex_basisColsMat,
      basisW_apply, ite_mul, one_mul, zero_mul]
  · intro t _ ht
    exact absurd (fin_choose_self_eq_zero t) ht
  · intro ht
    exact False.elim (ht (Finset.mem_univ t₀))

/-- **Lemma 1.** Outer-product expansion of $M_{n,k}$ in the canonical
bases $v^q$ and $w^p$. -/
theorem matM_eq_sum (n k : ℕ) (R : Type*) [CommRing R] :
    matM n k R =
      ∑ α : Fin k ↪o Fin n, ∑ σ : Equiv.Perm (Fin k),
        ((σ.sign : ℤ) : R) •
          Matrix.vecMulVec (basisV n k (indRZero n k (α ∘ σ))) (basisW n k (indQZero n k α)) := by
  rw [matM_def]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  have hk : kronVec k (fun r ↦ (basisE n (α (σ r)) : Fin n → R)) =
      basisV n k (indRZero n k (α ∘ σ)) :=
    kronVec_basisE n k R (α ∘ σ)
  rw [hk, replicateCol_mul_compoundLex_transpose]

/-- **Lemma 1.** Outer-product expansion of $L_{n,k}$ in the canonical
bases $w^p$ and $v^q$. -/
theorem matL_eq_sum (n k : ℕ) (R : Type*) [CommRing R] :
    matL n k R =
      ∑ α : Fin k ↪o Fin n,
        Matrix.vecMulVec (basisW n k (indQZero n k α)) (basisV n k (indRZero n k α)) := by
  rw [matL_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hk : kronVec k (fun r ↦ (basisE n (α r) : Fin n → R)) = basisV n k (indRZero n k α) :=
    kronVec_basisE n k R α
  rw [hk, compoundLex_mul_replicateCol_transpose]

/-- Entrywise formula for $L_{n,k}$. -/
@[simp, grind =]
theorem matL_apply (n k : ℕ) (R : Type*) [CommRing R]
    (r : Fin (n.choose k)) (q : Fin (n ^ k)) :
    matL n k R r q = if q = indRZero n k ((indQZero n k).symm r) then 1 else 0 := by
  rw [matL_eq_sum, Matrix.sum_apply, Finset.sum_eq_single ((indQZero n k).symm r)]
  · simp [Matrix.vecMulVec_apply]
  · intro α _ hα
    have hr : r ≠ indQZero n k α := fun h ↦ hα ((indQZero n k).symm_apply_eq.mpr h).symm
    simp [Matrix.vecMulVec_apply, hr]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Entrywise formula for $M_{n,k}$. -/
@[simp, grind =]
theorem matM_apply (n k : ℕ) (R : Type*) [CommRing R]
    (q : Fin (n ^ k)) (c : Fin (n.choose k)) :
    matM n k R q c =
      ∑ σ : Equiv.Perm (Fin k),
        if q = indRZero n k (((indQZero n k).symm c) ∘ σ) then ((σ.sign : ℤ) : R) else 0 := by
  rw [matM_eq_sum, Matrix.sum_apply, Finset.sum_eq_single ((indQZero n k).symm c)]
  · simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  · intro α _ hα
    have hc : c ≠ indQZero n k α := fun h ↦ hα ((indQZero n k).symm_apply_eq.mpr h).symm
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, hc]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Entry of $M_{n,k}$ at row `indRZero n k (α ∘ σ)` and column `indQZero n k α` equals
`σ.sign`. -/
theorem matM_apply_comp_perm (n k : ℕ) (R : Type*) [CommRing R]
    (α : Fin k ↪o Fin n) (σ : Equiv.Perm (Fin k)) :
    matM n k R (indRZero n k (α ∘ σ)) (indQZero n k α) = ((σ.sign : ℤ) : R) := by
  rw [matM_apply, (indQZero n k).symm_apply_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
    have hfun : (α ∘ σ : Fin k → Fin n) = α ∘ τ := (indRZero n k).injective heq
    exact hτ (Equiv.ext fun i ↦ (α.injective (congr_fun hfun i)).symm)
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ σ))

/-- Entry of $M_{n,k}$ vanishes whenever `(indRZero n k).symm q` is not a permutation of
`(indQZero n k).symm c`. -/
theorem matM_apply_eq_zero (n k : ℕ) (R : Type*) [CommRing R]
    {q : Fin (n ^ k)} {c : Fin (n.choose k)}
    (h : ¬ ∃ σ : Equiv.Perm (Fin k), (indRZero n k).symm q = ((indQZero n k).symm c) ∘ σ) :
    matM n k R q c = 0 := by
  rw [matM_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun hq ↦ ?_
  exact False.elim (h ⟨σ, by simp [hq]⟩)

/-- Entry of $M_{n,k}$ vanishes on any non-injective `k`-tuple `u : Fin k → Fin n`. -/
theorem matM_apply_of_not_injective (n k : ℕ) (R : Type*) [CommRing R]
    {u : Fin k → Fin n} (hu : ¬ Function.Injective u) (c : Fin (n.choose k)) :
    matM n k R (indRZero n k u) c = 0 := by
  refine matM_apply_eq_zero n k R ?_
  rintro ⟨σ, hσ⟩
  rw [(indRZero n k).symm_apply_apply] at hσ
  apply hu
  rw [hσ]
  exact ((indQZero n k).symm c).injective.comp σ.injective

/-- Ring-homomorphism functoriality for $M_{n,k}$. -/
@[simp]
theorem map_matM {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n k : ℕ) :
    (matM n k R).map f = matM n k S := by
  ext q c
  simp [matM_apply, map_sum, apply_ite]

/-- Ring-homomorphism functoriality for $L_{n,k}$. -/
@[simp]
theorem map_matL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n k : ℕ) :
    (matL n k R).map f = matL n k S := by
  ext r q
  simp only [Matrix.map_apply, matL_apply]
  split_ifs <;> simp

end Definitions

/-! ### 3. Left-inverse identity `L_{n,k} M_{n,k} = I_r` (Lemma 2) and Figure 2 -/

section LeftInverse

private lemma orderEmb_comp_perm_eq_iff {n k : ℕ} (α α' : Fin k ↪o Fin n)
    (σ : Equiv.Perm (Fin k)) :
    (α' : Fin k → Fin n) = α ∘ σ ↔ α' = α ∧ σ = 1 := by
  constructor
  · intro h
    have hσ_strict : StrictMono σ := by
      intro a b hab
      have hlt : α' a < α' b := α'.strictMono hab
      rw [h] at hlt
      exact α.lt_iff_lt.mp hlt
    let e : Fin k ↪o Fin k := ⟨σ.toEmbedding, fun {a b} ↦ hσ_strict.le_iff_le⟩
    have he : e = OrderEmbedding.id (Fin k) := orderEmb_fin_self_eq_id e
    have hσ1 : σ = 1 := Equiv.ext fun i ↦ congr_fun (congr_arg DFunLike.coe he) i
    subst hσ1
    refine ⟨RelEmbedding.ext fun i ↦ congr_fun h i, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Action of `M_{n,k}` on a canonical basis vector `w^p(n, k)` (`Lemma 2` intermediate step). -/
theorem matM_mulVec_basisW (n k : ℕ) (R : Type*) [CommRing R] (p : Fin (n.choose k)) :
    matM n k R *ᵥ basisW n k p =
      ∑ σ : Equiv.Perm (Fin k),
        ((σ.sign : ℤ) : R) • basisV n k (indRZero n k (((indQZero n k).symm p) ∘ σ)) := by
  rw [basisW_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  ext q
  simp [Matrix.col_apply, matM_apply, Finset.sum_apply]

/-- Entrywise formula for `matL n k R *ᵥ y`. -/
@[simp]
theorem matL_mulVec_apply (n k : ℕ) (R : Type*) [CommRing R]
    (y : Fin (n ^ k) → R) (r : Fin (n.choose k)) :
    (matL n k R *ᵥ y) r = y (indRZero n k ((indQZero n k).symm r)) := by
  rw [Matrix.mulVec_apply, dotProduct,
    Finset.sum_eq_single (indRZero n k ((indQZero n k).symm r))]
  · simp
  · intro q _ hq
    simp [hq]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Action of `L_{n,k}` on `M_{n,k} w^p` recovers `w^p` (`Lemma 2` vector identity). -/
theorem matL_mulVec_matM_mulVec_basisW (n k : ℕ) (R : Type*) [CommRing R]
    (p : Fin (n.choose k)) :
    matL n k R *ᵥ (matM n k R *ᵥ basisW n k p) = basisW n k p := by
  rw [matM_mulVec_basisW]
  ext r
  rw [matL_mulVec_apply, Finset.sum_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul, basisV_apply,
      basisW_apply]
    by_cases hrp : r = p
    · subst hrp; simp
    · have hne : indRZero n k ((indQZero n k).symm r) ≠
          indRZero n k ((indQZero n k).symm p) := by
        intro h
        exact hrp ((indQZero n k).symm.injective (RelEmbedding.ext fun i ↦
          congr_fun ((indRZero n k).injective h) i))
      simp [hrp, hne]
  · intro σ _ hσ
    simp only [Pi.smul_apply, smul_eq_mul, basisV_apply]
    have hne : indRZero n k ((indQZero n k).symm r) ≠
        indRZero n k (((indQZero n k).symm p) ∘ σ) := by
      intro h
      have hpair := (orderEmb_comp_perm_eq_iff ((indQZero n k).symm p)
        ((indQZero n k).symm r) σ).mp ((indRZero n k).injective h)
      exact hσ hpair.2
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 1))

/-- **Lemma 2 (`\label{lemma:LM_IS_I}`, `\eqref{eq:LM_is_Identity}`).** For all `n, k : ℕ`,
$L_{n,k} M_{n,k} = I_{\binom{n}{k}}$. -/
theorem matL_mul_matM (n k : ℕ) (R : Type*) [CommRing R] :
    matL n k R * matM n k R = 1 := by
  ext r c
  have hvec := congr_fun (matL_mulVec_matM_mulVec_basisW n k R c) r
  rw [Matrix.mulVec_mulVec] at hvec
  have hL : ((matL n k R * matM n k R) *ᵥ basisW n k c) r = (matL n k R * matM n k R) r c := by
    rw [basisW_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [hL] at hvec
  simpa [Matrix.one_apply] using hvec

end LeftInverse

/-! ### 4. Examples 3 and 4 and Figure 2 -/

section Examples

private lemma univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

private lemma swap_fin_two_sign : (Equiv.swap (0 : Fin 2) 1).sign = -1 := by
  decide

private def embFinTwoThree₀₁ : Fin 2 ↪o Fin 3 :=
  ⟨⟨![0, 1], by decide⟩, fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩

private def embFinTwoThree₀₂ : Fin 2 ↪o Fin 3 :=
  ⟨⟨![0, 2], by decide⟩, fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩

private def embFinTwoThree₁₂ : Fin 2 ↪o Fin 3 :=
  ⟨⟨![1, 2], by decide⟩, fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩

private lemma indQZero_three_two :
    (indQZero 3 2 embFinTwoThree₀₁ : ℕ) = 0 ∧
      (indQZero 3 2 embFinTwoThree₀₂ : ℕ) = 1 ∧
      (indQZero 3 2 embFinTwoThree₁₂ : ℕ) = 2 := by
  have h12 : indQZero 3 2 embFinTwoThree₀₁ < indQZero 3 2 embFinTwoThree₀₂ := by
    rw [indQZero_lt_iff]
    refine ⟨1, fun j hj ↦ ?_, by decide⟩
    fin_cases j
    · rfl
    · exact False.elim (Nat.lt_irrefl 1 hj)
  have h23 : indQZero 3 2 embFinTwoThree₀₂ < indQZero 3 2 embFinTwoThree₁₂ := by
    rw [indQZero_lt_iff]
    exact ⟨0, fun j hj ↦ False.elim (Fin.not_lt_zero j hj), by decide⟩
  have hlt1 : (indQZero 3 2 embFinTwoThree₀₁ : ℕ) < (indQZero 3 2 embFinTwoThree₀₂ : ℕ) := h12
  have hlt2 : (indQZero 3 2 embFinTwoThree₀₂ : ℕ) < (indQZero 3 2 embFinTwoThree₁₂ : ℕ) := h23
  have hb3 : (indQZero 3 2 embFinTwoThree₁₂ : ℕ) < 3 := (indQZero 3 2 embFinTwoThree₁₂).isLt
  omega

private lemma indQZero_three_two_symm :
    (indQZero 3 2).symm ⟨0, by decide⟩ = embFinTwoThree₀₁ ∧
      (indQZero 3 2).symm ⟨1, by decide⟩ = embFinTwoThree₀₂ ∧
      (indQZero 3 2).symm ⟨2, by decide⟩ = embFinTwoThree₁₂ := by
  rcases indQZero_three_two with ⟨h0, h1, h2⟩
  refine ⟨(indQZero 3 2).symm_apply_eq.mpr (Fin.ext h0.symm),
    (indQZero 3 2).symm_apply_eq.mpr (Fin.ext h1.symm),
    (indQZero 3 2).symm_apply_eq.mpr (Fin.ext h2.symm)⟩

private lemma indRZero_two_val (n : ℕ) (u : Fin 2 → Fin n) :
    (indRZero n 2 u : ℕ) = (u 0 : ℕ) * n + (u 1 : ℕ) := by
  rw [indRZero_val, indRFun_def, Fin.sum_univ_two]
  simp

private lemma compoundLex_basisColsMat_id (n : ℕ) (R : Type*) [CommRing R] :
    compoundLex n (basisColsMat n n R (OrderEmbedding.id (Fin n))) = 1 := by
  have hcols : basisColsMat n n R (OrderEmbedding.id (Fin n)) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [hcols]
  ext r c
  rw [compoundLex_apply, orderEmb_fin_self_eq_id ((indQZero n n).symm r),
    orderEmb_fin_self_eq_id ((indQZero n n).symm c)]
  have hsub : Subsingleton (Fin (n.choose n)) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_fin, Nat.choose_self]
  simp [Matrix.one_apply, Subsingleton.elim r c]

/-- **Example 3.** For `k = n`, $M_{n,n}$ is the alternating sum of
permutation Kronecker products of the canonical basis vectors. -/
theorem matM_self (n : ℕ) (R : Type*) [CommRing R] :
    matM n n R =
      ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : R) •
        Matrix.replicateCol (Fin (n.choose n))
          (kronVec n (fun r ↦ (basisE n (σ r) : Fin n → R))) := by
  rw [matM_def]
  have hsub : Subsingleton (Fin n ↪o Fin n) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_congr (indQZero n n),
      Fintype.card_fin, Nat.choose_self]
  rw [Finset.sum_eq_single (OrderEmbedding.id (Fin n))]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [compoundLex_basisColsMat_id, Matrix.transpose_one, Matrix.mul_one]
    rfl
  · intro α _ hα; exact False.elim (hα (Subsingleton.elim α _))
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Example 3.** For `k = n`, $L_{n,n} = (e^1)^T \otimes \dots \otimes
(e^n)^T$. -/
theorem matL_self (n : ℕ) (R : Type*) [CommRing R] :
    matL n n R =
      Matrix.replicateRow (Fin (n.choose n))
        (kronVec n (fun r ↦ (basisE n r : Fin n → R))) := by
  rw [matL_def]
  have hsub : Subsingleton (Fin n ↪o Fin n) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_congr (indQZero n n),
      Fintype.card_fin, Nat.choose_self]
  rw [Finset.sum_eq_single (OrderEmbedding.id (Fin n))]
  · rw [compoundLex_basisColsMat_id, Matrix.one_mul, Matrix.transpose_replicateCol]; rfl
  · intro α _ hα; exact False.elim (hα (Subsingleton.elim α _))
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Example 4 (`\eqref{eq:mnn}`).** Representation of $M_{n,n}$ in the canonical basis `basisV`.
-/
theorem matM_self_basisV (n : ℕ) (R : Type*) [CommRing R] :
    matM n n R =
      ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : R) •
        Matrix.replicateCol (Fin (n.choose n)) (basisV n n (indRZero n n σ)) := by
  rw [matM_self]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [kronVec_basisE n n R σ]

/-- **Example 4 (`\eqref{eq:lnn}`).** Representation of $L_{n,n}$ in the canonical basis `basisV`.
-/
theorem matL_self_basisV (n : ℕ) (R : Type*) [CommRing R] :
    matL n n R = Matrix.replicateRow (Fin (n.choose n)) (basisV n n (indRZero n n id)) := by
  rw [matL_self]
  exact congrArg (Matrix.replicateRow (Fin (n.choose n))) (kronVec_basisE n n R id)

/-- **Example 4 (`\eqref{eq:lnn}` closed-form index).** For `n ≥ 2`, the 1-based position of
the unique `1` in $L_{n,n}$ is `(n ^ n - n) / (n - 1) ^ 2`. -/
theorem matL_self_eq_div {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    ∃ hlt : (n ^ n - n) / (n - 1) ^ 2 - 1 < n ^ n,
      1 ≤ (n ^ n - n) / (n - 1) ^ 2 ∧
        matL n n R =
          Matrix.replicateRow (Fin (n.choose n))
            (basisV n n ⟨(n ^ n - n) / (n - 1) ^ 2 - 1, hlt⟩) := by
  have hdiv : indR n n id = (n ^ n - n) / (n - 1) ^ 2 := indR_id_eq_div hn
  rw [indR_def] at hdiv
  have hge : 1 ≤ (n ^ n - n) / (n - 1) ^ 2 := by omega
  have hlt : (n ^ n - n) / (n - 1) ^ 2 - 1 < n ^ n := by
    have h0 := (indRZero n n id).isLt; omega
  refine ⟨hlt, hge, ?_⟩
  rw [matL_self_basisV]
  have hidx : (⟨(n ^ n - n) / (n - 1) ^ 2 - 1, hlt⟩ : Fin (n ^ n)) = indRZero n n id :=
    Fin.ext (by dsimp only; omega)
  rw [hidx]

private lemma indRZero_indQZero_one_val (n : ℕ) (k : Fin (n.choose 1)) :
    (indRZero n 1 ((indQZero n 1).symm k) : ℕ) = (k : ℕ) := by
  have h1 := indQ_one n ((indQZero n 1).symm k)
  rw [indQ_def, (indQZero n 1).apply_symm_apply] at h1
  rw [indRZero_one]
  change (((indQZero n 1).symm k) 0 : ℕ) = (k : ℕ)
  omega

/-- **Example 4 (`k = 1`).** Up to canonical dimension reindexing `n ^ 1 = n` and
`n.choose 1 = n`, $M_{n,1} = I_n$. -/
theorem matM_one (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.reindex (finCongr (pow_one n)) (finCongr (Nat.choose_one_right n)) (matM n 1 R) =
      1 := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, matM_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
    have hr := indRZero_indQZero_one_val n (Fin.cast (Nat.choose_one_right n).symm j)
    have hiff : Fin.cast (pow_one n).symm i =
        indRZero n 1 ((indQZero n 1).symm (Fin.cast (Nat.choose_one_right n).symm j)) ↔
        i = j := by
      simp [Fin.ext_iff, hr]
    simp [hiff]
  · intro σ _ hσ; exact False.elim (hσ (Subsingleton.elim σ 1))
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 1))

/-- **Example 4 (`k = 1` for `L`).** Up to canonical dimension reindexing, $L_{n,1} = I_n$. -/
theorem matL_one (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.reindex (finCongr (Nat.choose_one_right n)) (finCongr (pow_one n)) (matL n 1 R) =
      1 := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, matL_apply, Matrix.one_apply]
  have hr := indRZero_indQZero_one_val n (Fin.cast (Nat.choose_one_right n).symm i)
  have hiff : Fin.cast (pow_one n).symm j =
      indRZero n 1 ((indQZero n 1).symm (Fin.cast (Nat.choose_one_right n).symm i)) ↔
      i = j := by
    simp [Fin.ext_iff, hr, eq_comm]
  simp [hiff]

/-- **Example 4 (`\eqref{eq:M_n,2}`).** Explicit expansion of $M_{n,2}$ over pairs
`α : Fin 2 ↪o Fin n`. -/
theorem matM_two_eq_sum (n : ℕ) (R : Type*) [CommRing R] :
    matM n 2 R =
      ∑ α : Fin 2 ↪o Fin n,
        (Matrix.vecMulVec
            (basisV n 2 (Fin.cast (sq n).symm (finProdFinEquiv (α 0, α 1))))
            (basisW n 2 (indQZero n 2 α)) -
          Matrix.vecMulVec
            (basisV n 2 (Fin.cast (sq n).symm (finProdFinEquiv (α 1, α 0))))
            (basisW n 2 (indQZero n 2 α))) := by
  rw [matM_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [univ_perm_fin_two, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  have h1 : indRZero n 2 (α ∘ (1 : Equiv.Perm (Fin 2))) =
      Fin.cast (sq n).symm (finProdFinEquiv (α 0, α 1)) := by
    ext; rw [indRZero_two_val]; simp [finProdFinEquiv, add_comm, mul_comm]
  have h2 : indRZero n 2 (α ∘ Equiv.swap 0 1) =
      Fin.cast (sq n).symm (finProdFinEquiv (α 1, α 0)) := by
    ext; rw [indRZero_two_val]; simp [finProdFinEquiv, add_comm, mul_comm]
  rw [h1, h2, Equiv.Perm.sign_one, swap_fin_two_sign]
  simp [sub_eq_add_neg]

/-- **Example 4 ($L_{n,2}$).** Explicit expansion of $L_{n,2}$ over pairs `α : Fin 2 ↪o Fin n`. -/
theorem matL_two_eq_sum (n : ℕ) (R : Type*) [CommRing R] :
    matL n 2 R =
      ∑ α : Fin 2 ↪o Fin n,
        Matrix.vecMulVec (basisW n 2 (indQZero n 2 α))
          (basisV n 2 (Fin.cast (sq n).symm (finProdFinEquiv (α 0, α 1)))) := by
  rw [matL_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 : indRZero n 2 α = Fin.cast (sq n).symm (finProdFinEquiv (α 0, α 1)) := by
    ext; rw [indRZero_two_val]; simp [finProdFinEquiv, add_comm, mul_comm]
  rw [h1]

/-- **Example 4 (`M_{2,2}`).** Explicit `4 × 1` matrix $M_{2,2} = [0, 1, -1, 0]^T$. -/
theorem matM_two_two (R : Type*) [CommRing R] :
    matM 2 2 R = !![0; 1; -1; 0] := by
  have hα : (indQZero 2 2).symm ⟨0, by decide⟩ = OrderEmbedding.id (Fin 2) :=
    orderEmb_fin_self_eq_id _
  ext q c
  fin_cases c
  rw [matM_apply, hα, univ_perm_fin_two,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  have hr1 : indRZero 2 2 ((OrderEmbedding.id (Fin 2) : Fin 2 → Fin 2) ∘
      (1 : Equiv.Perm (Fin 2))) = 1 := by ext; rw [indRZero_two_val]; decide
  have hr2 : indRZero 2 2 ((OrderEmbedding.id (Fin 2) : Fin 2 → Fin 2) ∘
      Equiv.swap 0 1) = 2 := by ext; rw [indRZero_two_val]; decide
  rw [hr1, hr2, Equiv.Perm.sign_one, swap_fin_two_sign]
  fin_cases q <;> simp <;> rfl

/-- **Example 4 (`L_{2,2}`).** Explicit `1 × 4` matrix $L_{2,2} = [0, 1, 0, 0]$. -/
theorem matL_two_two (R : Type*) [CommRing R] :
    matL 2 2 R = !![0, 1, 0, 0] := by
  have hα : (indQZero 2 2).symm ⟨0, by decide⟩ = OrderEmbedding.id (Fin 2) :=
    orderEmb_fin_self_eq_id _
  have hr1 : indRZero 2 2 (OrderEmbedding.id (Fin 2)) = 1 := by ext; rw [indRZero_two_val]; decide
  ext r q
  fin_cases r
  rw [matL_apply, hα, hr1]
  fin_cases q <;> simp <;> rfl

/-- **Example 4 (`L_{2,2} M_{2,2} = I_1`).** Explicit `1 × 1` identity product. -/
theorem matL_two_two_mul_matM_two_two (R : Type*) [CommRing R] :
    matL 2 2 R * matM 2 2 R = !![1] := by
  rw [matL_mul_matM]
  ext i j
  fin_cases i; fin_cases j; rfl

private lemma indRZero_three_two_embs :
    indRZero 3 2 embFinTwoThree₀₁ = 1 ∧ indRZero 3 2 embFinTwoThree₀₂ = 2 ∧
      indRZero 3 2 embFinTwoThree₁₂ = 5 ∧
      indRZero 3 2 ((embFinTwoThree₀₁ : Fin 2 → Fin 3) ∘ Equiv.swap 0 1) = 3 ∧
      indRZero 3 2 ((embFinTwoThree₀₂ : Fin 2 → Fin 3) ∘ Equiv.swap 0 1) = 6 ∧
      indRZero 3 2 ((embFinTwoThree₁₂ : Fin 2 → Fin 3) ∘ Equiv.swap 0 1) = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext; rw [indRZero_two_val]; decide)

private lemma three_two_mulVec_witness {R : Type*} [CommRing R] (a b c : R) :
    (!![(0 : R), 0, 0; 1, 0, 0; 0, 1, 0; -1, 0, 0; 0, 0, 0; 0, 0, 1;
        0, -1, 0; 0, 0, -1; 0, 0, 0] : Matrix (Fin 9) (Fin 3) R) *ᵥ ![a, b, c] =
      ![0, a, b, -a, 0, c, -b, -c, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]

/-- **Example 4 (`\eqref{eq:M_3,2}`).** Explicit `9 × 3` matrix $M_{3,2}$. -/
theorem matM_three_two (R : Type*) [CommRing R] :
    matM 3 2 R =
      !![ 0,  0,  0; 1,  0,  0; 0,  1,  0;
         -1,  0,  0; 0,  0,  0; 0,  0,  1;
          0, -1,  0; 0,  0, -1; 0,  0,  0] := by
  rcases indQZero_three_two_symm with ⟨h0, h1, h2⟩
  rcases indRZero_three_two_embs with ⟨r01, r02, r12, s01, s02, s12⟩
  ext q c
  rw [matM_apply, univ_perm_fin_two,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    Equiv.Perm.sign_one, swap_fin_two_sign]
  fin_cases c
  · rw [h0]; erw [r01, s01]; fin_cases q <;> simp <;> rfl
  · rw [h1]; erw [r02, s02]; fin_cases q <;> simp <;> rfl
  · rw [h2]; erw [r12, s12]; fin_cases q <;> simp <;> rfl

/-- Explicit `3 × 9` matrix $L_{3,2}$ appearing in Figure 2. -/
theorem matL_three_two (R : Type*) [CommRing R] :
    matL 3 2 R =
      !![0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 1, 0, 0, 0] := by
  rcases indQZero_three_two_symm with ⟨h0, h1, h2⟩
  rcases indRZero_three_two_embs with ⟨r01, r02, r12, -⟩
  ext r q
  rw [matL_apply]
  fin_cases r
  · rw [h0, r01]; fin_cases q <;> simp <;> rfl
  · rw [h1, r02]; fin_cases q <;> simp <;> rfl
  · rw [h2, r12]; fin_cases q <;> simp <;> rfl

/-- **Figure 2.** Concrete actions of $M_{3,2}$, $L_{3,2}$, and
$L_{3,2} M_{3,2}$ on arbitrary vectors `[a, b, c]` and `[a, b, c, d, e, f, g, h, i]`. -/
theorem fig_LnkMnk_three_two {R : Type*} [CommRing R] (a b c d e f g h i : R) :
    matM 3 2 R *ᵥ (![a, b, c] : Fin 3 → R) = ![0, a, b, -a, 0, c, -b, -c, 0] ∧
      matL 3 2 R *ᵥ (![a, b, c, d, e, f, g, h, i] : Fin 9 → R) = (![b, c, f] : Fin 3 → R) ∧
      matL 3 2 R *ᵥ (matM 3 2 R *ᵥ (![a, b, c] : Fin 3 → R)) = (![a, b, c] : Fin 3 → R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matM_three_two]; exact three_two_mulVec_witness a b c
  · rcases indQZero_three_two_symm with ⟨h0, h1, h2⟩
    rcases indRZero_three_two_embs with ⟨r01, r02, r12, -⟩
    ext r
    rw [matL_mulVec_apply]
    fin_cases r
    · rw [h0, r01]; rfl
    · rw [h1, r02]; rfl
    · rw [h2, r12]; rfl
  · erw [Matrix.mulVec_mulVec, matL_mul_matM, Matrix.one_mulVec]

end Examples

/-! ### 5. Vectorization and half-vectorization of skew-symmetric matrices (Remark 1) -/

section SkewVec

/-- Column-major vectorization `vec(A)` of `A : Matrix (Fin m) (Fin n) R`, stacking columns of `A`
from left to right via `Matrix.vec` and `finProdFinEquiv`. -/
def vecLex {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R) : Fin (n * m) → R :=
  A.vec ∘ finProdFinEquiv.symm

/-- Definitional expansion of `Papers.arxiv_2401_02100.vecLex`. -/
theorem vecLex_def {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R) :
    vecLex A = A.vec ∘ finProdFinEquiv.symm := by
  rfl

/-- Entry formula for `vecLex`: index `finProdFinEquiv (j, i)` gives `A i j`. -/
@[simp, grind =]
theorem vecLex_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (i : Fin m) :
    vecLex A (finProdFinEquiv (j, i)) = A i j := by
  simp [vecLex_def, Matrix.vec]

/-- **Section 1 vectorization example.** Stacking columns of a `3 × 2` matrix. -/
theorem vecLex_three_two_witness {R : Type*} (a₁₁ a₁₂ a₂₁ a₂₂ a₃₁ a₃₂ : R) :
    vecLex !![a₁₁, a₁₂; a₂₁, a₂₂; a₃₁, a₃₂] = ![a₁₁, a₂₁, a₃₁, a₁₂, a₂₂, a₃₂] := by
  ext q; fin_cases q <;> rfl

/-- Half-vectorization `vech(A)` of a square matrix `A : Matrix (Fin n) (Fin n) R`, stacking the
strictly lower-triangular entries `A (α 1) (α 0)` column by column in lexicographical order
`indQZero n 2 α`. -/
noncomputable def vechSkew {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    Fin (n.choose 2) → R :=
  fun r ↦ A ((indQZero n 2).symm r 1) ((indQZero n 2).symm r 0)

/-- Definitional expansion of `Papers.arxiv_2401_02100.vechSkew`. -/
theorem vechSkew_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    vechSkew A = fun r ↦ A ((indQZero n 2).symm r 1) ((indQZero n 2).symm r 0) := by
  rfl

/-- Entry formula for `vechSkew` at `indQZero n 2 α`. -/
@[simp, grind =]
theorem vechSkew_apply {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (α : Fin 2 ↪o Fin n) :
    vechSkew A (indQZero n 2 α) = A (α 1) (α 0) := by
  simp [vechSkew_def]

private lemma vecLex_cast_indRZero {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (u : Fin 2 → Fin n) :
    vecLex A (Fin.cast (sq n) (indRZero n 2 u)) = A (u 1) (u 0) := by
  have hcast : Fin.cast (sq n) (indRZero n 2 u) = finProdFinEquiv (u 0, u 1) := by
    ext
    rw [Fin.val_cast, indRZero_two_val]
    simp [finProdFinEquiv, add_comm, mul_comm]
  rw [hcast, vecLex_apply]

/-- **Remark 1 (`\label{rem:Ln_Mn_vec}`, `\eqref{eq:vec_and_vech}` part 2).** For any square
matrix `A : Matrix (Fin n) (Fin n) R`, `vech(A) = L_{n,2} vec(A)`. -/
theorem vechSkew_eq_matL_mulVec_vecLex {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    vechSkew A = matL n 2 R *ᵥ (vecLex A ∘ Fin.cast (sq n)) := by
  ext r
  rw [matL_mulVec_apply, Function.comp_apply, vecLex_cast_indRZero, vechSkew_def]

private def mkOrderEmbFinTwo {n : ℕ} (i j : Fin n) (hij : i < j) : Fin 2 ↪o Fin n :=
  ⟨⟨![i, j], fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (hij.ne h) |
        exact False.elim (hij.ne' h)⟩,
    fun {a b} ↦ by
      change ![i, j] a ≤ ![i, j] b ↔ a ≤ b
      fin_cases a <;> fin_cases b <;> simp [hij.le, hij.not_ge]⟩

private lemma perm_fin_two_eq_one {σ : Equiv.Perm (Fin 2)} (h : σ 0 < σ 1) : σ = 1 := by
  have h1 : (σ 0 : ℕ) < (σ 1 : ℕ) := h
  have h2 := (σ 1).isLt
  ext i; fin_cases i
  · change (σ 0 : ℕ) = 0; omega
  · change (σ 1 : ℕ) = 1; omega

private lemma perm_fin_two_eq_swap {σ : Equiv.Perm (Fin 2)} (h : σ 1 < σ 0) :
    σ = Equiv.swap 0 1 := by
  have h1 : (σ 1 : ℕ) < (σ 0 : ℕ) := h
  have h2 := (σ 0).isLt
  ext i; fin_cases i
  · change (σ 0 : ℕ) = 1; omega
  · change (σ 1 : ℕ) = 0; omega

/-- **Remark 1 (`\label{rem:Ln_Mn_vec}`, `\eqref{eq:vec_and_vech}` part 1, general ring with
vanishing diagonal).** Over any `CommRing R`, if `A + Aᵀ = 0` and every diagonal entry of `A` is
`0`, then `vec(A) = M_{n,2} vech(A)`. -/
theorem vecLex_eq_matM_mulVec_vechSkew_of_diag_zero {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hskew : A + Aᵀ = 0) (hdiag : ∀ i, A i i = 0) :
    vecLex A ∘ Fin.cast (sq n) = matM n 2 R *ᵥ vechSkew A := by
  have hanti : ∀ i j, A i j = -A j i := fun i j ↦ by
    have h := congr_fun (congr_fun hskew j) i
    simpa [Matrix.add_apply, Matrix.transpose_apply] using eq_neg_of_add_eq_zero_right h
  ext q
  obtain ⟨u, rfl⟩ := (indRZero n 2).surjective q
  rw [Function.comp_apply, vecLex_cast_indRZero, Matrix.mulVec_apply, dotProduct]
  rcases lt_trichotomy (u 0) (u 1) with hlt | heq | hgt
  · let α := mkOrderEmbFinTwo (u 0) (u 1) hlt
    have hα : (α : Fin 2 → Fin n) = u := by ext i; fin_cases i <;> rfl
    rw [Finset.sum_eq_single (indQZero n 2 α)]
    · have h1 : indRZero n 2 u = indRZero n 2 (α ∘ (1 : Equiv.Perm (Fin 2))) := by simp [hα]
      rw [Matrix.row_apply, h1, matM_apply_comp_perm, Equiv.Perm.sign_one, Units.val_one,
        Int.cast_one, one_mul, vechSkew_apply]
      rfl
    · intro c _ hc
      have h0 : matM n 2 R (indRZero n 2 u) c = 0 := by
        refine matM_apply_eq_zero n 2 R ?_
        rintro ⟨σ, hσ⟩
        rw [(indRZero n 2).symm_apply_apply] at hσ
        let β := (indQZero n 2).symm c
        have hβ : (β : Fin 2 → Fin n) ∘ σ = u := hσ.symm
        have hσ1 : σ = 1 := perm_fin_two_eq_one <| β.lt_iff_lt.mp <| by
          rw [← Function.comp_apply (f := β), ← Function.comp_apply (f := β), hβ]; exact hlt
        subst hσ1
        exact hc ((indQZero n 2).symm_apply_eq.mp (RelEmbedding.ext fun i ↦ by
          rw [hα]; exact congr_fun hβ i))
      rw [Matrix.row_apply, h0, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have h0 : ∀ c : Fin (n.choose 2), matM n 2 R (indRZero n 2 u) c = 0 := fun c ↦
      matM_apply_of_not_injective n 2 R
        (fun hinj ↦ absurd (hinj heq) (by decide : (0 : Fin 2) ≠ 1)) c
    rw [heq, hdiag]
    symm
    exact Finset.sum_eq_zero fun c _ ↦ by rw [Matrix.row_apply, h0 c, zero_mul]
  · let α := mkOrderEmbFinTwo (u 1) (u 0) hgt
    have hα : (α : Fin 2 → Fin n) ∘ Equiv.swap 0 1 = u := by ext i; fin_cases i <;> rfl
    rw [Finset.sum_eq_single (indQZero n 2 α)]
    · have h1 : indRZero n 2 u = indRZero n 2 (α ∘ Equiv.swap 0 1) := by rw [hα]
      rw [Matrix.row_apply, h1, matM_apply_comp_perm, swap_fin_two_sign, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, vechSkew_apply]
      change A (u 1) (u 0) = -A (u 0) (u 1)
      exact hanti (u 1) (u 0)
    · intro c _ hc
      have h0 : matM n 2 R (indRZero n 2 u) c = 0 := by
        refine matM_apply_eq_zero n 2 R ?_
        rintro ⟨σ, hσ⟩
        rw [(indRZero n 2).symm_apply_apply] at hσ
        let β := (indQZero n 2).symm c
        have hβ : (β : Fin 2 → Fin n) ∘ σ = u := hσ.symm
        have hσsw : σ = Equiv.swap 0 1 := perm_fin_two_eq_swap <| β.lt_iff_lt.mp <| by
          rw [← Function.comp_apply (f := β), ← Function.comp_apply (f := β), hβ]; exact hgt
        subst hσsw
        have hβα : β = α := RelEmbedding.ext fun i ↦ by
          fin_cases i
          · have h1 := congr_fun hβ 1
            simp only [Function.comp_apply, Equiv.swap_apply_right] at h1
            exact h1
          · have h0' := congr_fun hβ 0
            simp only [Function.comp_apply, Equiv.swap_apply_left] at h0'
            exact h0'
        exact hc ((indQZero n 2).symm_apply_eq.mp hβα)
      rw [Matrix.row_apply, h0, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Remark 1 (`\label{rem:Ln_Mn_vec}`, `\eqref{eq:vec_and_vech}` part 1).** Over any additive
torsion-free commutative ring `R` (such as `ℝ` or `ℤ`), every skew-symmetric matrix `A + Aᵀ = 0`
satisfies `vec(A) = M_{n,2} vech(A)`. -/
theorem vecLex_eq_matM_mulVec_vechSkew {n : ℕ} {R : Type*} [CommRing R] [IsAddTorsionFree R]
    {A : Matrix (Fin n) (Fin n) R} (hskew : A + Aᵀ = 0) :
    vecLex A ∘ Fin.cast (sq n) = matM n 2 R *ᵥ vechSkew A := by
  refine vecLex_eq_matM_mulVec_vechSkew_of_diag_zero hskew fun i ↦ ?_
  have h := congr_fun (congr_fun hskew i) i
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
  have h2 : (2 : ℕ) • A i i = (2 : ℕ) • (0 : R) := by
    rw [two_nsmul, two_nsmul, add_zero]
    exact h
  exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (by decide : 2 ≠ 0)
    (AddCommute.zero_right (A i i)) h2

/-- Real specialization of `vecLex_eq_matM_mulVec_vechSkew` (`\eqref{eq:vec_and_vech}`). -/
theorem vecLex_eq_matM_mulVec_vechSkew_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hskew : A + Aᵀ = 0) :
    vecLex A ∘ Fin.cast (sq n) = matM n 2 ℝ *ᵥ vechSkew A :=
  vecLex_eq_matM_mulVec_vechSkew hskew

/-- **Remark 1 (`\eqref{eq:A33_skew}` witness).** Explicit verification of skew-symmetry,
half-vectorization, vectorization, and `M_{3,2} vech(A_3) = vec(A_3)` for `A_3`. -/
theorem skew_three_witness {R : Type*} [CommRing R] (a₁₂ a₁₃ a₂₃ : R) :
    let A₃ : Matrix (Fin 3) (Fin 3) R :=
      !![0, a₁₂, a₁₃; -a₁₂, 0, a₂₃; -a₁₃, -a₂₃, 0]
    A₃ + A₃ᵀ = 0 ∧
      vechSkew A₃ = (![-a₁₂, -a₁₃, -a₂₃] : Fin 3 → R) ∧
      vecLex A₃ = ![0, -a₁₂, -a₁₃, a₁₂, 0, -a₂₃, a₁₃, a₂₃, 0] ∧
      matM 3 2 R *ᵥ vechSkew A₃ = vecLex A₃ ∘ Fin.cast (sq 3) := by
  intro A₃
  have hskew : A₃ + A₃ᵀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₃]
  have hdiag : ∀ i : Fin 3, A₃ i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hvech : vechSkew A₃ = (![-a₁₂, -a₁₃, -a₂₃] : Fin 3 → R) := by
    rcases indQZero_three_two_symm with ⟨h0, h1, h2⟩
    ext r
    fin_cases r
    · change A₃ ((indQZero 3 2).symm ⟨0, by decide⟩ 1) ((indQZero 3 2).symm ⟨0, by decide⟩ 0) = _
      rw [h0]; rfl
    · change A₃ ((indQZero 3 2).symm ⟨1, by decide⟩ 1) ((indQZero 3 2).symm ⟨1, by decide⟩ 0) = _
      rw [h1]; rfl
    · change A₃ ((indQZero 3 2).symm ⟨2, by decide⟩ 1) ((indQZero 3 2).symm ⟨2, by decide⟩ 0) = _
      rw [h2]; rfl
  have hvec : vecLex A₃ = ![0, -a₁₂, -a₁₃, a₁₂, 0, -a₂₃, a₁₃, a₂₃, 0] := by
    ext q; fin_cases q <;> rfl
  exact ⟨hskew, hvech, hvec, (vecLex_eq_matM_mulVec_vechSkew_of_diag_zero hskew hdiag).symm⟩

end SkewVec

end Papers.arxiv_2401_02100
