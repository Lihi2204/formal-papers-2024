module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Fintype.Perm

/-!
# Magical Squares $\mathcal{M}(n, r)$, Enumeration $H(n, r)$, and Uniform Measure

This module formalizes the foundational objects of Section 1 of Souvik Ray,
*Component Spectrum of Large Sparse Uniformly Random Magical Squares* (`arXiv:2410.10334v1`):

1. **Magical-square predicate and submatrix calculus**: `MagicSquare.IsMagicSquare r A`
   for nonnegative integer matrices `A : Matrix ι κ ℕ` with every row and column sum equal to `r`,
   entry bounds `A i j ≤ r`, transpose/reindex invariance, and complementary submatrix closure.
2. **Bundled magical squares $\mathcal{M}(n, r)$ and $H(n, r)$**: `MagicSquare n r`, `Fintype`,
   `Nonempty`, `MeasurableSpace`, enumeration `MagicSquare.magicSquareCount n r`, exact counts
   `H(0, r) = 1`, `H(n, 0) = 1`, `magicSquareOneEquivPerm : MagicSquare n 1 ≃ Equiv.Perm (Fin n)`,
   and `H(n, 1) = n!`.
3. **Uniform probability measure**: `MagicSquare.uniformMagicSquare n r` with event and singleton
   probabilities.

## Main declarations

* `Papers.arxiv_2410_10334.MagicSquare.IsMagicSquare`, `isMagicSquare_def`, `isMagicSquare_iff`,
  `IsMagicSquare.transpose`, `IsMagicSquare.reindex`, `IsMagicSquare.submatrix_compl`.
* `Papers.arxiv_2410_10334.MagicSquare`, `MagicSquare.scalarOne`, `MagicSquare.transpose`,
  `MagicSquare.magicSquareCount`, `MagicSquare.magicSquareCount_pos`,
  `MagicSquare.magicSquareCount_zero_dim`, `MagicSquare.magicSquareCount_zero_sum`,
  `MagicSquare.magicSquareOneEquivPerm`, `MagicSquare.magicSquareCount_one`.
* `Papers.arxiv_2410_10334.MagicSquare.uniformMagicSquare`,
  `MagicSquare.isProbabilityMeasure_uniformMagicSquare`,
  `MagicSquare.uniformMagicSquare_apply`, `MagicSquare.uniformMagicSquare_singleton`,
  `MagicSquare.uniformMagicSquare_real_apply`, `MagicSquare.uniformMagicSquare_real_singleton`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 1):

* Equation `\label{def}`: `MagicSquare.IsMagicSquare`, `MagicSquare`,
  `MagicSquare.magicSquareCount`, `MagicSquare.magicSquareCount_zero_sum`,
  `MagicSquare.magicSquareOneEquivPerm`, `MagicSquare.magicSquareCount_one`,
  `MagicSquare.uniformMagicSquare`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_10334

namespace MagicSquare

/-! ### 1. Magical Squares Predicate and Submatrix Calculus -/

section IsMagicSquare

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix `A : Matrix ι κ ℕ` is a magical square with line sum `r` if every row sum and every
column sum of `A` equals `r`. -/
def IsMagicSquare (r : ℕ) (A : Matrix ι κ ℕ) : Prop :=
  (∀ i : ι, ∑ j : κ, A i j = r) ∧ (∀ j : κ, ∑ i : ι, A i j = r)

theorem isMagicSquare_def (r : ℕ) (A : Matrix ι κ ℕ) :
    IsMagicSquare r A ↔ (∀ i : ι, ∑ j : κ, A i j = r) ∧ (∀ j : κ, ∑ i : ι, A i j = r) :=
  Iff.rfl

@[simp, grind =]
theorem isMagicSquare_iff (r : ℕ) (A : Matrix ι κ ℕ) :
    IsMagicSquare r A ↔ (∀ i : ι, ∑ j : κ, A i j = r) ∧ (∀ j : κ, ∑ i : ι, A i j = r) :=
  Iff.rfl

/-- Decidability of `MagicSquare.IsMagicSquare`. -/
instance instDecidableIsMagicSquare (r : ℕ) (A : Matrix ι κ ℕ) :
    Decidable (IsMagicSquare r A) :=
  inferInstanceAs
    (Decidable ((∀ i : ι, ∑ j : κ, A i j = r) ∧ (∀ j : κ, ∑ i : ι, A i j = r)))

/-- Every row of a magical square sums to `r`. -/
theorem IsMagicSquare.rowSum {r : ℕ} {A : Matrix ι κ ℕ} (h : IsMagicSquare r A) (i : ι) :
    ∑ j : κ, A i j = r :=
  h.1 i

/-- Every column of a magical square sums to `r`. -/
theorem IsMagicSquare.colSum {r : ℕ} {A : Matrix ι κ ℕ} (h : IsMagicSquare r A) (j : κ) :
    ∑ i : ι, A i j = r :=
  h.2 j

/-- Every entry of a magical square with line sum `r` is at most `r`. -/
theorem IsMagicSquare.entry_le {r : ℕ} {A : Matrix ι κ ℕ} (h : IsMagicSquare r A)
    (i : ι) (j : κ) : A i j ≤ r := by
  rw [← h.rowSum i]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Transposing a magical square preserves the line sum `r`. -/
theorem IsMagicSquare.transpose {r : ℕ} {A : Matrix ι κ ℕ} (h : IsMagicSquare r A) :
    IsMagicSquare r Aᵀ :=
  ⟨h.2, h.1⟩

theorem isMagicSquare_transpose_iff (r : ℕ) (A : Matrix ι κ ℕ) :
    IsMagicSquare r Aᵀ ↔ IsMagicSquare r A :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Reindexing rows and columns by equivalences preserves `MagicSquare.IsMagicSquare`. -/
theorem IsMagicSquare.reindex {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {r : ℕ}
    {A : Matrix ι κ ℕ} (h : IsMagicSquare r A) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    IsMagicSquare r (A.submatrix e₁ e₂) := by
  refine ⟨fun i' ↦ ?_, fun j' ↦ ?_⟩
  · simp only [Matrix.submatrix_apply]
    exact (Equiv.sum_comp e₂ (fun j ↦ A (e₁ i') j)).trans (h.rowSum (e₁ i'))
  · simp only [Matrix.submatrix_apply]
    exact (Equiv.sum_comp e₁ (fun i ↦ A i (e₂ j'))).trans (h.colSum (e₂ j'))

/-- When `A` and its submatrix on `S × T` both have line sum `r`, entries in rows `S` and columns
outside `T` vanish. -/
theorem IsMagicSquare.eq_zero_of_mem_of_notMem_submatrix {r : ℕ}
    {A : Matrix ι κ ℕ} (hA : IsMagicSquare r A) {S : Finset ι} {T : Finset κ}
    (hsub : IsMagicSquare r (A.submatrix (Subtype.val : S → ι) (Subtype.val : T → κ)))
    {i : ι} (hi : i ∈ S) {j : κ} (hj : j ∉ T) : A i j = 0 := by
  classical
  have hrow : ∑ k ∈ T, A i k = r := by
    have hr := hsub.rowSum ⟨i, hi⟩
    simp_rw [Matrix.submatrix_apply] at hr
    rwa [Finset.sum_coe_sort T (fun k ↦ A i k)] at hr
  have hsplit : ∑ k ∈ T, A i k + ∑ k ∈ Tᶜ, A i k = r := by
    rw [Finset.sum_add_sum_compl, hA.rowSum i]
  have hcompl : ∑ k ∈ Tᶜ, A i k = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hcompl) j (Finset.mem_compl.mpr hj)

/-- When `A` and its submatrix on `S × T` both have line sum `r`, entries in rows outside `S` and
columns `T` vanish. -/
theorem IsMagicSquare.eq_zero_of_notMem_of_mem_submatrix {r : ℕ}
    {A : Matrix ι κ ℕ} (hA : IsMagicSquare r A) {S : Finset ι} {T : Finset κ}
    (hsub : IsMagicSquare r (A.submatrix (Subtype.val : S → ι) (Subtype.val : T → κ)))
    {i : ι} (hi : i ∉ S) {j : κ} (hj : j ∈ T) : A i j = 0 := by
  classical
  have hcol : ∑ k ∈ S, A k j = r := by
    have hc := hsub.colSum ⟨j, hj⟩
    simp_rw [Matrix.submatrix_apply] at hc
    rwa [Finset.sum_coe_sort S (fun k ↦ A k j)] at hc
  have hsplit : ∑ k ∈ S, A k j + ∑ k ∈ Sᶜ, A k j = r := by
    rw [Finset.sum_add_sum_compl, hA.colSum j]
  have hcompl : ∑ k ∈ Sᶜ, A k j = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hcompl) i (Finset.mem_compl.mpr hi)

/-- When `A` and its submatrix on `S × T` both have line sum `r`, the complementary submatrix on
`(Sᶜ, Tᶜ)` also satisfies `MagicSquare.IsMagicSquare r`. -/
theorem IsMagicSquare.submatrix_compl [DecidableEq ι] [DecidableEq κ] {r : ℕ}
    {A : Matrix ι κ ℕ} (hA : IsMagicSquare r A) {S : Finset ι} {T : Finset κ}
    (hsub : IsMagicSquare r (A.submatrix (Subtype.val : S → ι) (Subtype.val : T → κ))) :
    IsMagicSquare r
      (A.submatrix (Subtype.val : (Sᶜ : Finset ι) → ι)
        (Subtype.val : (Tᶜ : Finset κ) → κ)) := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · have hT0 : ∑ k ∈ T, A i k = 0 := Finset.sum_eq_zero fun k hk ↦
      hA.eq_zero_of_notMem_of_mem_submatrix hsub (Finset.mem_compl.mp hi) hk
    have hsplit : ∑ k ∈ T, A i k + ∑ k ∈ Tᶜ, A i k = r := by
      rw [Finset.sum_add_sum_compl, hA.rowSum i]
    have htarget : ∑ k ∈ Tᶜ, A i k = r := by omega
    simp_rw [Matrix.submatrix_apply]
    rwa [Finset.sum_coe_sort Tᶜ (fun k ↦ A i k)]
  · have hS0 : ∑ k ∈ S, A k j = 0 := Finset.sum_eq_zero fun k hk ↦
      hA.eq_zero_of_mem_of_notMem_submatrix hsub hk (Finset.mem_compl.mp hj)
    have hsplit : ∑ k ∈ S, A k j + ∑ k ∈ Sᶜ, A k j = r := by
      rw [Finset.sum_add_sum_compl, hA.colSum j]
    have htarget : ∑ k ∈ Sᶜ, A k j = r := by omega
    simp_rw [Matrix.submatrix_apply]
    rwa [Finset.sum_coe_sort Sᶜ (fun k ↦ A k j)]

end IsMagicSquare

/-- The scalar matrix `r • 1 : Matrix (Fin n) (Fin n) ℕ` is a magical square with line sum `r`. -/
theorem isMagicSquare_smul_one (n r : ℕ) :
    IsMagicSquare r (r • (1 : Matrix (Fin n) (Fin n) ℕ)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Matrix.smul_apply, Matrix.one_apply]
  · simp [Matrix.smul_apply, Matrix.one_apply, eq_comm]

/-- The `n × n` zero matrix is a magical square with line sum `0`. -/
theorem isMagicSquare_zero (n : ℕ) : IsMagicSquare 0 (0 : Matrix (Fin n) (Fin n) ℕ) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Any permutation-indicator matrix `if σ i = j then 1 else 0` is a magical square with line
sum `1`. -/
theorem isMagicSquare_permMatrixOf {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsMagicSquare 1 (Matrix.of fun i j : Fin n ↦ if σ i = j then 1 else 0) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp
  · rw [← Equiv.sum_comp σ.symm (fun i ↦ Matrix.of (fun a b ↦ if σ a = b then 1 else 0) i j)]
    simp

end MagicSquare

/-! ### 2. Bundled Magical Squares $\mathcal{M}(n, r)$ and $H(n, r)$ -/

/-- The finite set $\mathcal{M}(n, r)$ of `n × n` magical squares with line sum `r`: nonnegative
integer matrices whose row sums and column sums all equal `r`. -/
def MagicSquare (n r : ℕ) : Type :=
  { A : Matrix (Fin n) (Fin n) ℕ // MagicSquare.IsMagicSquare r A }

namespace MagicSquare

section Bundled

/-- Extensionality for magical squares via equality of underlying matrices. -/
@[ext]
theorem ext {n r : ℕ} {A B : MagicSquare n r} (h : A.1 = B.1) : A = B :=
  Subtype.ext h

/-- Entrywise extensionality for magical squares. -/
theorem ext_apply {n r : ℕ} {A B : MagicSquare n r} (h : ∀ i j : Fin n, A.1 i j = B.1 i j) :
    A = B :=
  ext (Matrix.ext h)

instance instDecidableEq (n r : ℕ) : DecidableEq (MagicSquare n r) :=
  fun A B ↦ decidable_of_iff (A.1 = B.1) Subtype.ext_iff.symm

/-- Canonical equivalence from `MagicSquare n r` to bounded grids `Fin n × Fin n → Fin (r + 1)`
satisfying `IsMagicSquare r`. -/
def equivBoundedMatrix (n r : ℕ) :
    MagicSquare n r ≃
      { f : Fin n × Fin n → Fin (r + 1) //
        IsMagicSquare r (Matrix.of fun i j ↦ (f (i, j) : ℕ)) } where
  toFun A := ⟨fun p ↦ ⟨A.1 p.1 p.2, Nat.lt_succ_of_le (A.2.entry_le p.1 p.2)⟩, A.2⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.1 (i, j) : ℕ), f.2⟩
  left_inv A := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)

instance instFintype (n r : ℕ) : Fintype (MagicSquare n r) :=
  Fintype.ofEquiv _ (equivBoundedMatrix n r).symm

/-- The diagonal magical square `r • 1 : MagicSquare n r`. -/
def scalarOne (n r : ℕ) : MagicSquare n r :=
  ⟨r • (1 : Matrix (Fin n) (Fin n) ℕ), isMagicSquare_smul_one n r⟩

theorem scalarOne_def (n r : ℕ) :
    scalarOne n r = ⟨r • (1 : Matrix (Fin n) (Fin n) ℕ), isMagicSquare_smul_one n r⟩ :=
  rfl

@[simp, grind =]
theorem scalarOne_apply (n r : ℕ) (i j : Fin n) :
    (scalarOne n r).1 i j = if i = j then r else 0 := by
  simp only [scalarOne, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

instance instNonempty (n r : ℕ) : Nonempty (MagicSquare n r) :=
  ⟨scalarOne n r⟩

instance instMeasurableSpace (n r : ℕ) : MeasurableSpace (MagicSquare n r) := ⊤

instance instMeasurableSingletonClass (n r : ℕ) : MeasurableSingletonClass (MagicSquare n r) :=
  ⟨fun _ ↦ trivial⟩

/-- Transpose of a magical square. -/
def transpose {n r : ℕ} (A : MagicSquare n r) : MagicSquare n r :=
  ⟨(A.1)ᵀ, A.2.transpose⟩

theorem transpose_def {n r : ℕ} (A : MagicSquare n r) :
    A.transpose = ⟨(A.1)ᵀ, A.2.transpose⟩ :=
  rfl

@[simp, grind =]
theorem transpose_apply {n r : ℕ} (A : MagicSquare n r) (i j : Fin n) :
    A.transpose.1 i j = A.1 j i :=
  rfl

/-- The number $H(n, r) = \lvert \mathcal{M}(n, r) \rvert$ of `n × n` magical squares with line
sum `r`. -/
def magicSquareCount (n r : ℕ) : ℕ :=
  Fintype.card (MagicSquare n r)

theorem magicSquareCount_def (n r : ℕ) :
    magicSquareCount n r = Fintype.card (MagicSquare n r) :=
  rfl

/-- Every `(n, r)` admits at least one magical square, so `0 < magicSquareCount n r`. -/
theorem magicSquareCount_pos (n r : ℕ) : 0 < magicSquareCount n r :=
  Fintype.card_pos

/-- There is a unique `0 × 0` magical square for every line sum `r`: $H(0, r) = 1$. -/
theorem magicSquareCount_zero_dim (r : ℕ) : magicSquareCount 0 r = 1 := by
  have hsub : Subsingleton (MagicSquare 0 r) := ⟨fun A B ↦ by ext i; exact Fin.elim0 i⟩
  rw [magicSquareCount_def, Fintype.card_eq_one_iff]
  exact ⟨scalarOne 0 r, fun A ↦ Subsingleton.elim A _⟩

/-- The `n × n` zero matrix is the unique magical square with line sum `0`: $H(n, 0) = 1$. -/
theorem magicSquareCount_zero_sum (n : ℕ) : magicSquareCount n 0 = 1 := by
  rw [magicSquareCount_def, Fintype.card_eq_one_iff]
  exact ⟨⟨0, isMagicSquare_zero n⟩, fun A ↦ by
    ext i j; exact Nat.eq_zero_of_le_zero (A.2.entry_le i j)⟩

/-- If a family `f : Fin n → ℕ` sums to `1`, there is a unique index `i` with `f i = 1`. -/
theorem existsUnique_entry_eq_one_of_sum_eq_one {n : ℕ} {f : Fin n → ℕ}
    (hf : ∑ i : Fin n, f i = 1) : ∃! i : Fin n, f i = 1 := by
  have hne : ∃ i : Fin n, f i ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hf
  obtain ⟨i₀, hi₀⟩ := hne
  have hle : f i₀ ≤ 1 := by
    rw [← hf]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  refine ⟨i₀, by omega, fun i hi ↦ ?_⟩
  by_contra hne_i
  have hsum := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ ({i, i₀} : Finset _))
  rw [Finset.sum_pair hne_i] at hsum
  omega

/-- Permutation associated to a line-sum-`1` magical square `A : MagicSquare n 1`. -/
noncomputable def permOfMagicSquareOne {n : ℕ} (A : MagicSquare n 1) :
    Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i ↦
    (existsUnique_entry_eq_one_of_sum_eq_one (A.2.rowSum i)).choose
  have hf1 : ∀ i, A.1 i (f i) = 1 := fun i ↦
    (existsUnique_entry_eq_one_of_sum_eq_one (A.2.rowSum i)).choose_spec.1
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
    have hcol := (existsUnique_entry_eq_one_of_sum_eq_one (A.2.colSum (f i₁))).choose_spec.2
    exact (hcol i₁ (hf1 i₁)).trans (hcol i₂ (h ▸ hf1 i₂)).symm
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private theorem apply_permOfMagicSquareOne_entry {n : ℕ} (A : MagicSquare n 1) (i j : Fin n) :
    A.1 i j = if permOfMagicSquareOne A i = j then 1 else 0 := by
  have hspec := (existsUnique_entry_eq_one_of_sum_eq_one (A.2.rowSum i)).choose_spec
  change A.1 i j = if (existsUnique_entry_eq_one_of_sum_eq_one (A.2.rowSum i)).choose = j
    then 1 else 0
  split_ifs with h
  · exact h ▸ hspec.1
  · have hle := A.2.entry_le i j
    by_contra hnz
    exact h (hspec.2 j (by omega)).symm

/-- Canonical equivalence between `n × n` magical squares of line sum `1` and permutations of
`Fin n`, sending `σ` to the permutation matrix `(if σ i = j then 1 else 0)`. -/
noncomputable def magicSquareOneEquivPerm (n : ℕ) : MagicSquare n 1 ≃ Equiv.Perm (Fin n) where
  toFun := permOfMagicSquareOne
  invFun σ := ⟨Matrix.of (fun i j ↦ if σ i = j then 1 else 0), isMagicSquare_permMatrixOf σ⟩
  left_inv A := by ext i j; exact (apply_permOfMagicSquareOne_entry A i j).symm
  right_inv σ := by
    ext i
    let B : MagicSquare n 1 :=
      ⟨Matrix.of (fun a b ↦ if σ a = b then 1 else 0), isMagicSquare_permMatrixOf σ⟩
    have h1 : B.1 i (permOfMagicSquareOne B i) = 1 := by
      rw [apply_permOfMagicSquareOne_entry]; simp
    simp only [B, Matrix.of_apply, ite_eq_left_iff] at h1
    by_contra hne
    exact one_ne_zero (h1 fun heq ↦ hne (congrArg Fin.val heq.symm)).symm

@[simp, grind =]
theorem magicSquareOneEquivPerm_symm_apply_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((magicSquareOneEquivPerm n).symm σ).1 i j = if σ i = j then 1 else 0 :=
  rfl

/-- Entrywise characterization of `A : MagicSquare n 1` via its associated permutation. -/
theorem apply_magicSquareOneEquivPerm_eq_ite {n : ℕ} (A : MagicSquare n 1) (i j : Fin n) :
    A.1 i j = if magicSquareOneEquivPerm n A i = j then 1 else 0 :=
  apply_permOfMagicSquareOne_entry A i j

@[simp]
theorem magicSquareOneEquivPerm_apply_eq_one {n : ℕ} (A : MagicSquare n 1) (i : Fin n) :
    A.1 i (magicSquareOneEquivPerm n A i) = 1 := by
  rw [apply_magicSquareOneEquivPerm_eq_ite]; simp

/-- The number of `n × n` magical squares with line sum `1` is `n!`: $H(n, 1) = n!$. -/
theorem magicSquareCount_one (n : ℕ) : magicSquareCount n 1 = n.factorial := by
  rw [magicSquareCount_def, Fintype.card_congr (magicSquareOneEquivPerm n),
    Fintype.card_perm, Fintype.card_fin]

/-! ### 3. Uniform Probability Measure on $\mathcal{M}(n, r)$ -/

/-- The uniform probability measure on the finite nonempty space `MagicSquare n r`. -/
noncomputable def uniformMagicSquare (n r : ℕ) : MeasureTheory.Measure (MagicSquare n r) :=
  ProbabilityTheory.uniformOn Set.univ

theorem uniformMagicSquare_def (n r : ℕ) :
    uniformMagicSquare n r = ProbabilityTheory.uniformOn Set.univ :=
  rfl

/-- `uniformMagicSquare n r` is a probability measure for all `n, r : ℕ`. -/
instance isProbabilityMeasure_uniformMagicSquare (n r : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformMagicSquare n r) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- Extended-real evaluation of `uniformMagicSquare n r` on an arbitrary event `s`. -/
theorem uniformMagicSquare_apply {n r : ℕ} (s : Set (MagicSquare n r)) :
    uniformMagicSquare n r s = (s.ncard : ENNReal) / (magicSquareCount n r : ENNReal) := by
  have hs : s.Finite := Set.toFinite s
  rw [uniformMagicSquare_def, ProbabilityTheory.uniformOn_univ, magicSquareCount_def,
    MeasureTheory.Measure.count_apply_finite s hs, Set.ncard_eq_toFinset_card s hs]

/-- Extended-real singleton probability under `uniformMagicSquare n r`:
$\mathbb{P}(\{A\}) = 1 / H(n, r)$. -/
theorem uniformMagicSquare_singleton {n r : ℕ} (A : MagicSquare n r) :
    uniformMagicSquare n r {A} = (magicSquareCount n r : ENNReal)⁻¹ := by
  rw [uniformMagicSquare_apply, Set.ncard_singleton, Nat.cast_one, one_div]

/-- Real-valued probability of an event `s` under `uniformMagicSquare n r`:
$\mathbb{P}(s) = |s| / H(n, r)$. -/
theorem uniformMagicSquare_real_apply {n r : ℕ} (s : Set (MagicSquare n r)) :
    (uniformMagicSquare n r).real s = (s.ncard : ℝ) / (magicSquareCount n r : ℝ) := by
  rw [MeasureTheory.Measure.real_def, uniformMagicSquare_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Real-valued singleton probability under `uniformMagicSquare n r`:
$\mathbb{P}(\{A\}) = (H(n, r))^{-1}$. -/
theorem uniformMagicSquare_real_singleton {n r : ℕ} (A : MagicSquare n r) :
    (uniformMagicSquare n r).real {A} = (magicSquareCount n r : ℝ)⁻¹ := by
  rw [uniformMagicSquare_real_apply, Set.ncard_singleton, Nat.cast_one, one_div]

end Bundled

end MagicSquare

end Papers.arxiv_2410_10334
