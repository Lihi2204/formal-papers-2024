module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2408_02428.TestMatrices

import Mathlib.Analysis.Matrix.Normed

/-!
# Low-Dimensional Sign-Regularity Preservers

Complete classification of linear operators preserving sign regularity and strict sign regularity in
the low-dimensional regimes `2 × 2` (`m = n = 2`) and `min m n = 1`:

* Generator sets `sr1PreserverGenFinTwo`, `ssrPreserverGenFinTwo`, and
  `sr1PreserverGenMinOne`, together with explicit action and `Matrix.IsDiag`
  characterizations.
* Entry-permutation endomorphisms `entryPermLin` and the complete `2 × 2` permutation
  analysis: generation of all `24` permutations of `Fin 2 × Fin 2` from row exchange,
  transposition, and bottom-row swap; exact characterization of the `8` permutations preserving the
  diagonal/off-diagonal partition `{(0, 0), (1, 1)}` vs `{(0, 1), (1, 0)}` via row exchange and
  transposition alone; and vanishing determinant of Hadamard-scaled images of `[[1, 2], [2, 1]]`
  under any singular weight matrix and any of the remaining `16` permutations.
* Complete `2 × 2` classifications for `IsSignRegular`, `IsSignRegularOfOrder 1`,
  `IsStrictlySignRegularOfOrder 1`, and `IsStrictlySignRegular`, together with explicit normal
  forms.
* Complete five-way `min m n = 1` classification across `IsSignRegular`, `IsSignRegularOfOrder 1`,
  `IsStrictlySignRegular`, and `IsStrictlySignRegularOfOrder 1`.
* Concrete non-identity preserver witnesses and separation between `2 × 2` `SR` and `SSR`
  preservers.

## Main declarations

* Generator sets & characterizations: `sr1PreserverGenFinTwo`,
  `mem_sr1PreserverGenFinTwo_iff`, `mem_sr1PreserverGenFinTwo_iff_action`,
  `ssrPreserverGenFinTwo`, `mem_ssrPreserverGenFinTwo_iff`,
  `mem_ssrPreserverGenFinTwo_iff_isDiag`,
  `ssrPreserverGenFinTwo_subset_sr1PreserverGenFinTwo`,
  `sr1PreserverGenMinOne`, `mem_sr1PreserverGenMinOne_iff`,
  `mem_sr1PreserverGenMinOne_iff_isDiag`.
* `2 × 2` entry permutations & partition dichotomy: `entryPermLin`,
  `entryPermLin_isCompOf_finTwo`, `exists_isCompOf_finTwo_entryPerm`,
  `entryPermLin_isCompOf_exchange_transpose_iff`,
  `det_hadamardLin_entryPermLin_alt_eq_zero`.
* `2 × 2` sign-regular and order-`1` preserver classifications:
  `preserves_isSignRegular_finTwo_tfae`,
  `preserves_isStrictlySignRegularOfOrder_one_finTwo_tfae`,
  `isCompOf_sr1PreserverGenFinTwo_iff_normalForm`.
* `2 × 2` strictly sign-regular preserver classification:
  `preserves_isStrictlySignRegular_finTwo_iff`,
  `isCompOf_ssrPreserverGenFinTwo_iff_normalForm`.
* `min m n = 1` preserver classification:
  `preserves_isSignRegular_of_min_eq_one_tfae`.
* Separation & non-vacuity witnesses:
  `swapBottomRowLin_preserves_sr_not_ssr_finTwo`,
  `neg_diagEquivLin_leftExchange_transpose_preserves_ssr_finTwo`,
  `exists_nontrivial_sr1Preserver_min_eq_one`.

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Section 1 `min{m, n} = 1` remark -> `sr1PreserverGenMinOne`,
    `preserves_isSignRegular_of_min_eq_one_tfae`
  - `\label{thrmSR_1}`,
    `\label{SR_1preserver-3}` -> `sr1PreserverGenFinTwo`, `entryPermLin`,
    `entryPermLin_isCompOf_finTwo`, `exists_isCompOf_finTwo_entryPerm`,
    `preserves_isSignRegular_finTwo_tfae`,
    `preserves_isStrictlySignRegularOfOrder_one_finTwo_tfae`,
    `isCompOf_sr1PreserverGenFinTwo_iff_normalForm`
  - `\label{Theorem_SSR2}` -> `ssrPreserverGenFinTwo`,
    `entryPermLin_isCompOf_exchange_transpose_iff`,
    `det_hadamardLin_entryPermLin_alt_eq_zero`,
    `preserves_isStrictlySignRegular_finTwo_iff`,
    `isCompOf_ssrPreserverGenFinTwo_iff_normalForm`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Elementary generator sets for low-dimensional preservers -/

section GeneratorSets

/-- Elementary generator set for linear preservers of `2 × 2` sign-regular (`SR`, `SR₁`, and
`SSR₁`) matrices: entrywise positive Hadamard scaling, negation, left multiplication by the `2 × 2`
exchange matrix, transposition, and swapping the two bottom-row entries. -/
def sr1PreserverGenFinTwo : Set (Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
  {T | (∃ H : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < H i j) ∧ T = hadamardLin H) ∨
    T = -LinearMap.id ∨ T = leftExchangeLin 2 2 ∨ T = castTransposeLin rfl ∨
    T = swapBottomRowLin}

theorem sr1PreserverGenFinTwo_def :
    sr1PreserverGenFinTwo =
      {T | (∃ H : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < H i j) ∧ T = hadamardLin H) ∨
        T = -LinearMap.id ∨ T = leftExchangeLin 2 2 ∨ T = castTransposeLin rfl ∨
        T = swapBottomRowLin} := rfl

@[simp, grind =] theorem mem_sr1PreserverGenFinTwo_iff
    (T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    T ∈ sr1PreserverGenFinTwo ↔
      (∃ H : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < H i j) ∧ T = hadamardLin H) ∨
        T = -LinearMap.id ∨ T = leftExchangeLin 2 2 ∨ T = castTransposeLin rfl ∨
        T = swapBottomRowLin := Iff.rfl

/-- Pointwise matrix-action characterization of membership in `sr1PreserverGenFinTwo`. -/
theorem mem_sr1PreserverGenFinTwo_iff_action
    (T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    T ∈ sr1PreserverGenFinTwo ↔
      (∃ H : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < H i j) ∧ ∀ A, T A = Matrix.hadamard H A) ∨
        (∀ A, T A = -A) ∨
        (∀ A, T A = Matrix.exchangeMatrix 2 ℝ * A) ∨
        (∀ A, T A = Aᵀ) ∨
        (∀ A, T A = Matrix.of fun i j ↦ if i = 1 then A 1 (Fin.rev j) else A i j) := by
  rw [mem_sr1PreserverGenFinTwo_iff]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · refine exists_congr fun H ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun h A ↦ by rw [h, hadamardLin_def], fun h ↦ LinearMap.ext fun A ↦ h A⟩
  · exact ⟨fun h A ↦ by rw [h]; rfl, fun h ↦ LinearMap.ext h⟩
  · exact ⟨fun h A ↦ by rw [h, leftExchangeLin_def], fun h ↦ LinearMap.ext h⟩
  · exact ⟨fun h A ↦ by rw [h, castTransposeLin_rfl_apply], fun h ↦ LinearMap.ext h⟩
  · exact ⟨fun h A ↦ by rw [h, swapBottomRowLin_def], fun h ↦ LinearMap.ext h⟩

/-- Elementary generator set for linear preservers of `2 × 2` strictly sign-regular (`SSR`)
matrices: two-sided positive diagonal equivalence, negation, left multiplication by the `2 × 2`
exchange matrix, and transposition. -/
def ssrPreserverGenFinTwo : Set (Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
  {T | (∃ (d₁ d₂ : Fin 2 → ℝ), (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
    T = -LinearMap.id ∨ T = leftExchangeLin 2 2 ∨ T = castTransposeLin rfl}

theorem ssrPreserverGenFinTwo_def :
    ssrPreserverGenFinTwo =
      {T | (∃ (d₁ d₂ : Fin 2 → ℝ), (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
        T = -LinearMap.id ∨ T = leftExchangeLin 2 2 ∨ T = castTransposeLin rfl} := rfl

@[simp, grind =] theorem mem_ssrPreserverGenFinTwo_iff
    (T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    T ∈ ssrPreserverGenFinTwo ↔
      (∃ (d₁ d₂ : Fin 2 → ℝ), (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
        T = -LinearMap.id ∨ T = leftExchangeLin 2 2 ∨ T = castTransposeLin rfl := Iff.rfl

/-- Characterization of `ssrPreserverGenFinTwo` in terms of positive diagonal matrices
(`Matrix.IsDiag`) and `A ↦ Aᵀ`. -/
theorem mem_ssrPreserverGenFinTwo_iff_isDiag
    (T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    T ∈ ssrPreserverGenFinTwo ↔
      (∃ F E : Matrix (Fin 2) (Fin 2) ℝ,
          F.IsDiag ∧ E.IsDiag ∧ (∀ i, 0 < F i i) ∧ (∀ j, 0 < E j j) ∧ ∀ A, T A = F * A * E) ∨
        (∀ A, T A = -A) ∨
        (∀ A, T A = Matrix.exchangeMatrix 2 ℝ * A) ∨
        (∀ A, T A = Aᵀ) := by
  rw [mem_ssrPreserverGenFinTwo_iff]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · rw [exists_pos_diagEquivLin_iff_exists_diag]
    exact exists_congr fun F ↦ exists_congr fun E ↦ Iff.rfl
  · exact ⟨fun h A ↦ by rw [h]; rfl, fun h ↦ LinearMap.ext h⟩
  · exact ⟨fun h A ↦ by rw [h, leftExchangeLin_def], fun h ↦ LinearMap.ext h⟩
  · exact ⟨fun h A ↦ by rw [h, castTransposeLin_rfl_apply], fun h ↦ LinearMap.ext h⟩

/-- Every `2 × 2` `SSR`-preserver generator is also a `2 × 2` `SR₁`-preserver generator. -/
theorem ssrPreserverGenFinTwo_subset_sr1PreserverGenFinTwo :
    ssrPreserverGenFinTwo ⊆ sr1PreserverGenFinTwo := by
  intro T hT
  rw [mem_ssrPreserverGenFinTwo_iff] at hT
  rw [mem_sr1PreserverGenFinTwo_iff]
  rcases hT with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl
  · refine Or.inl ⟨Matrix.of fun i j ↦ d₁ i * d₂ j, fun i j ↦ mul_pos (hd₁ i) (hd₂ j), ?_⟩
    ext A i j
    simp only [diagEquivLin_apply, hadamardLin_apply, of_apply]
    ring
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- Elementary generator set for linear sign-regularity preservers on `m × n` real matrices when
`min m n = 1`: two-sided positive diagonal equivalence, negation, left multiplication by an `m × m`
permutation matrix, and right multiplication by an `n × n` permutation matrix. -/
def sr1PreserverGenMinOne (m n : ℕ) :
    Set (Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :=
  {T | (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
      (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
    T = -LinearMap.id ∨ (∃ σ : Equiv.Perm (Fin m), T = leftPermLin n σ) ∨
    (∃ τ : Equiv.Perm (Fin n), T = rightPermLin m τ)}

theorem sr1PreserverGenMinOne_def (m n : ℕ) :
    sr1PreserverGenMinOne m n =
      {T | (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
          (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
        T = -LinearMap.id ∨ (∃ σ : Equiv.Perm (Fin m), T = leftPermLin n σ) ∨
        (∃ τ : Equiv.Perm (Fin n), T = rightPermLin m τ)} := rfl

@[simp, grind =] theorem mem_sr1PreserverGenMinOne_iff (m n : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    T ∈ sr1PreserverGenMinOne m n ↔
      (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
          (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
        T = -LinearMap.id ∨ (∃ σ : Equiv.Perm (Fin m), T = leftPermLin n σ) ∨
        (∃ τ : Equiv.Perm (Fin n), T = rightPermLin m τ) := Iff.rfl

/-- Characterization of `sr1PreserverGenMinOne` in terms of positive diagonal matrices
(`Matrix.IsDiag`) and permutation-matrix multiplication. -/
theorem mem_sr1PreserverGenMinOne_iff_isDiag (m n : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    T ∈ sr1PreserverGenMinOne m n ↔
      (∃ (F : Matrix (Fin m) (Fin m) ℝ) (E : Matrix (Fin n) (Fin n) ℝ),
          F.IsDiag ∧ E.IsDiag ∧ (∀ i, 0 < F i i) ∧ (∀ j, 0 < E j j) ∧ ∀ A, T A = F * A * E) ∨
        (∀ A, T A = -A) ∨
        (∃ σ : Equiv.Perm (Fin m), ∀ A, T A = σ.toPEquiv.toMatrix * A) ∨
        (∃ τ : Equiv.Perm (Fin n), ∀ A, T A = A * τ.toPEquiv.toMatrix) := by
  rw [mem_sr1PreserverGenMinOne_iff]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · rw [exists_pos_diagEquivLin_iff_exists_diag]
    exact exists_congr fun F ↦ exists_congr fun E ↦ Iff.rfl
  · exact ⟨fun h A ↦ by rw [h]; rfl, fun h ↦ LinearMap.ext h⟩
  · exact exists_congr fun σ ↦
      ⟨fun h A ↦ by rw [h, leftPermLin_def], fun h ↦ LinearMap.ext h⟩
  · exact exists_congr fun τ ↦
      ⟨fun h A ↦ by rw [h, rightPermLin_def], fun h ↦ LinearMap.ext h⟩

end GeneratorSets

/-! ### 2. Entry permutations on `Fin 2 × Fin 2` and the 8-vs-16 partition dichotomy -/

section EntryPermutations

/-- Linear endomorphism permuting standard matrix units via `σ : Equiv.Perm (Fin m × Fin n)`,
sending `Matrix.single i j 1` to `Matrix.single (σ (i, j)).1 (σ (i, j)).2 1`. -/
def entryPermLin {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n)) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := Matrix.of fun p q ↦ A (σ.symm (p, q)).1 (σ.symm (p, q)).2
  map_add' A B := by ext p q; simp
  map_smul' c A := by ext p q; simp

theorem entryPermLin_def {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    entryPermLin σ A = Matrix.of fun p q ↦ A (σ.symm (p, q)).1 (σ.symm (p, q)).2 := rfl

@[simp, grind =] theorem entryPermLin_apply {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m) (q : Fin n) :
    entryPermLin σ A p q = A (σ.symm (p, q)).1 (σ.symm (p, q)).2 := rfl

@[simp] theorem entryPermLin_single {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (i : Fin m) (j : Fin n) (c : ℝ) :
    entryPermLin σ (Matrix.single i j c) = Matrix.single (σ (i, j)).1 (σ (i, j)).2 c := by
  ext p q
  simp only [entryPermLin_apply, single_apply]
  have hiff : (i = (σ.symm (p, q)).1 ∧ j = (σ.symm (p, q)).2) ↔
      ((σ (i, j)).1 = p ∧ (σ (i, j)).2 = q) :=
    calc
      (i = (σ.symm (p, q)).1 ∧ j = (σ.symm (p, q)).2) ↔ (i, j) = σ.symm (p, q) :=
        (Prod.ext_iff (x := (i, j)) (y := σ.symm (p, q))).symm
      _ ↔ σ (i, j) = (p, q) := σ.eq_symm_apply
      _ ↔ ((σ (i, j)).1 = p ∧ (σ (i, j)).2 = q) := Prod.ext_iff
  simp [hiff]

@[simp] theorem entryPermLin_one (m n : ℕ) :
    entryPermLin (1 : Equiv.Perm (Fin m × Fin n)) = LinearMap.id := by
  ext A p q; rfl

@[simp] theorem entryPermLin_mul {m n : ℕ} (σ τ : Equiv.Perm (Fin m × Fin n)) :
    entryPermLin (σ * τ) = (entryPermLin σ).comp (entryPermLin τ) := by
  ext A p q; rfl

@[simp] theorem entryPermLin_comp_symm {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n)) :
    (entryPermLin σ).comp (entryPermLin σ.symm) = LinearMap.id ∧
      (entryPermLin σ.symm).comp (entryPermLin σ) = LinearMap.id := by
  constructor <;> · ext A p q; simp

/-- `entryPermLin` is injective in the permutation `σ`. -/
theorem entryPermLin_injective {m n : ℕ} :
    Function.Injective (entryPermLin (m := m) (n := n)) := by
  intro σ τ h
  refine Equiv.ext fun ⟨i, j⟩ ↦ ?_
  have heq := LinearMap.congr_fun h (Matrix.single i j (1 : ℝ))
  rw [entryPermLin_single, entryPermLin_single] at heq
  have hval := congrFun (congrFun heq (σ (i, j)).1) (σ (i, j)).2
  simp only [single_apply, and_self, ↓reduceIte] at hval
  have hpair : (τ (i, j)).1 = (σ (i, j)).1 ∧ (τ (i, j)).2 = (σ (i, j)).2 := by
    by_contra hnot
    simp [hnot] at hval
  exact Prod.ext hpair.1.symm hpair.2.symm

/-- Commutation relation between `entryPermLin` and `hadamardLin`. -/
theorem entryPermLin_comp_hadamardLin {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (H : Matrix (Fin m) (Fin n) ℝ) :
    (entryPermLin σ).comp (hadamardLin H) =
      (hadamardLin (entryPermLin σ H)).comp (entryPermLin σ) := by
  ext A p q; rfl

private lemma monomial_eq_hadamardLin_comp_entryPermLin {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) :
    L = (hadamardLin (Matrix.of fun p q ↦ w (σ.symm (p, q)))).comp (entryPermLin σ) := by
  ext A p q
  rw [monomial_apply_of_single_eq hact, LinearMap.comp_apply, hadamardLin_apply, of_apply,
    entryPermLin_apply]

private def rowExchangePermFinTwo : Equiv.Perm (Fin 2 × Fin 2) where
  toFun u := (Fin.rev u.1, u.2)
  invFun u := (Fin.rev u.1, u.2)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

private lemma entryPermLin_rowExchangePermFinTwo :
    entryPermLin rowExchangePermFinTwo = leftExchangeLin 2 2 := by
  ext A p q; simp [rowExchangePermFinTwo]

private lemma entryPermLin_swap_transpose :
    entryPermLin (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) (1, 0)) = castTransposeLin rfl := by
  ext A p q
  fin_cases p <;> fin_cases q <;> simp [Equiv.swap_apply_def]

private lemma entryPermLin_swap_bottom :
    entryPermLin (Equiv.swap ((1 : Fin 2), (0 : Fin 2)) (1, 1)) = swapBottomRowLin := by
  ext A p q
  fin_cases p <;> fin_cases q <;> simp [Equiv.swap_apply_def]

private lemma entryPermLin_swap_top :
    entryPermLin (Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (0, 1)) =
      (leftExchangeLin 2 2).comp (swapBottomRowLin.comp (leftExchangeLin 2 2)) := by
  ext A p q
  fin_cases p <;> fin_cases q <;> simp [Equiv.swap_apply_def]

private lemma id_isCompOf_exchange_transpose :
    IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl}
      (LinearMap.id : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← leftExchangeLin_comp_self 2 2]
  exact (IsCompOf.single (by simp)).comp (IsCompOf.single (by simp))

private lemma entryPermLin_swap_isCompOf_finTwo (u v : Fin 2 × Fin 2) (huv : u ≠ v) :
    IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl, swapBottomRowLin}
      (entryPermLin (Equiv.swap u v)) := by
  let G : Set (Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
    {leftExchangeLin 2 2, castTransposeLin rfl, swapBottomRowLin}
  let s₀ : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (0, 0) (0, 1)
  let s₁ : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (0, 1) (1, 0)
  let s₂ : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (1, 0) (1, 1)
  have hs₀ : IsCompOf G (entryPermLin s₀) := by
    rw [show s₀ = Equiv.swap (0, 0) (0, 1) from rfl, entryPermLin_swap_top]
    exact (IsCompOf.single (by simp [G])).comp
      ((IsCompOf.single (by simp [G])).comp (IsCompOf.single (by simp [G])))
  have hs₁ : IsCompOf G (entryPermLin s₁) := by
    rw [show s₁ = Equiv.swap (0, 1) (1, 0) from rfl, entryPermLin_swap_transpose]
    exact IsCompOf.single (by simp [G])
  have hs₂ : IsCompOf G (entryPermLin s₂) := by
    rw [show s₂ = Equiv.swap (1, 0) (1, 1) from rfl, entryPermLin_swap_bottom]
    exact IsCompOf.single (by simp [G])
  have hs₀₁₀ : IsCompOf G (entryPermLin (s₀ * s₁ * s₀)) := by
    rw [entryPermLin_mul, entryPermLin_mul]
    exact (hs₀.comp hs₁).comp hs₀
  have hs₁₂₁ : IsCompOf G (entryPermLin (s₁ * s₂ * s₁)) := by
    rw [entryPermLin_mul, entryPermLin_mul]
    exact (hs₁.comp hs₂).comp hs₁
  have hs₀₁₂₁₀ : IsCompOf G (entryPermLin (s₀ * s₁ * s₂ * s₁ * s₀)) := by
    rw [entryPermLin_mul, entryPermLin_mul, entryPermLin_mul, entryPermLin_mul]
    exact (((hs₀.comp hs₁).comp hs₂).comp hs₁).comp hs₀
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one]
  · exact absurd rfl huv
  · exact hs₀
  · rw [show Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (1, 0) = s₀ * s₁ * s₀ by decide]
    exact hs₀₁₀
  · rw [show Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (1, 1) = s₀ * s₁ * s₂ * s₁ * s₀ by decide]
    exact hs₀₁₂₁₀
  · rw [Equiv.swap_comm]; exact hs₀
  · exact absurd rfl huv
  · exact hs₁
  · rw [show Equiv.swap ((0 : Fin 2), (1 : Fin 2)) (1, 1) = s₁ * s₂ * s₁ by decide]
    exact hs₁₂₁
  · rw [Equiv.swap_comm,
      show Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (1, 0) = s₀ * s₁ * s₀ by decide]
    exact hs₀₁₀
  · rw [Equiv.swap_comm]; exact hs₁
  · exact absurd rfl huv
  · exact hs₂
  · rw [Equiv.swap_comm,
      show Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (1, 1) = s₀ * s₁ * s₂ * s₁ * s₀ by decide]
    exact hs₀₁₂₁₀
  · rw [Equiv.swap_comm,
      show Equiv.swap ((0 : Fin 2), (1 : Fin 2)) (1, 1) = s₁ * s₂ * s₁ by decide]
    exact hs₁₂₁
  · rw [Equiv.swap_comm]; exact hs₂
  · exact absurd rfl huv

/-- Every permutation `σ` of the four `2 × 2` matrix entries is generated by row exchange,
transposition, and bottom-row swap. -/
theorem entryPermLin_isCompOf_finTwo (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl, swapBottomRowLin} (entryPermLin σ) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [entryPermLin_one]
    exact id_isCompOf_exchange_transpose.mono fun g hg ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;> simp
  | swap_mul τ u v huv ih =>
    rw [entryPermLin_mul]
    exact (entryPermLin_swap_isCompOf_finTwo u v huv).comp ih

/-- Every permutation `σ : Equiv.Perm (Fin 2 × Fin 2)` of the four standard `2 × 2` matrix units
is realized by a nonempty composition of `leftExchangeLin 2 2`, `castTransposeLin rfl`, and
`swapBottomRowLin`. -/
theorem exists_isCompOf_finTwo_entryPerm (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl, swapBottomRowLin} B ∧
        B = entryPermLin σ ∧
        ∀ i j : Fin 2,
          B (Matrix.single i j 1) = Matrix.single (σ (i, j)).1 (σ (i, j)).2 1 :=
  ⟨entryPermLin σ, entryPermLin_isCompOf_finTwo σ, rfl, fun i j ↦ entryPermLin_single σ i j 1⟩

private def diagPartPred (σ : Equiv.Perm (Fin 2 × Fin 2)) : Prop :=
  (σ (0, 0) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ∧
      σ (1, 1) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) ∨
    (σ (0, 0) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ∧
      σ (1, 1) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)))

private lemma mem_diag_or_offDiag_finTwo (u : Fin 2 × Fin 2) :
    u ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ∨
      u ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) := by
  rcases u with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

private lemma diagPartPred_rowExchange_mul (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    diagPartPred (rowExchangePermFinTwo * σ) ↔ diagPartPred σ := by
  have hswap : ∀ u : Fin 2 × Fin 2,
      (rowExchangePermFinTwo u ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ↔
        u ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2))) ∧
      (rowExchangePermFinTwo u ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ↔
        u ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [rowExchangePermFinTwo]
  dsimp [diagPartPred]
  simp only [(hswap _).1, (hswap _).2]
  exact or_comm

private lemma diagPartPred_transpose_mul (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    diagPartPred (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) (1, 0) * σ) ↔ diagPartPred σ := by
  have hpres : ∀ u : Fin 2 × Fin 2,
      (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) (1, 0) u ∈
          ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ↔
        u ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) ∧
      (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) (1, 0) u ∈
          ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ↔
        u ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2))) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  dsimp [diagPartPred]
  simp only [(hpres _).1, (hpres _).2]

private lemma entryPermLin_isCompOf_of_fixes_diag {σ : Equiv.Perm (Fin 2 × Fin 2)}
    (h00 : σ (0, 0) = (0, 0)) (h11 : σ (1, 1) = (1, 1)) :
    IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl} (entryPermLin σ) := by
  have h01_mem : σ (0, 1) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) := by
    rcases mem_diag_or_offDiag_finTwo (σ (0, 1)) with hdiag | hoff
    · rcases hdiag with h | h
      · exact absurd (σ.injective (h.trans h00.symm)) (by decide)
      · have h1 : σ (0, 1) = (1, 1) := h
        exact absurd (σ.injective (h1.trans h11.symm)) (by decide)
    · exact hoff
  rcases h01_mem with h01 | h01
  · have h10 : σ (1, 0) = (1, 0) := by
      rcases mem_diag_or_offDiag_finTwo (σ (1, 0)) with (h | h) | (h | h)
      · exact absurd (σ.injective (h.trans h00.symm)) (by decide)
      · exact absurd (σ.injective (h.trans h11.symm)) (by decide)
      · exact absurd (σ.injective (h.trans h01.symm)) (by decide)
      · exact h
    have hσ : σ = 1 := by
      refine Equiv.ext fun ⟨i, j⟩ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp_all
    rw [hσ, entryPermLin_one]
    exact id_isCompOf_exchange_transpose
  · have h01' : σ (0, 1) = (1, 0) := h01
    have h10 : σ (1, 0) = (0, 1) := by
      rcases mem_diag_or_offDiag_finTwo (σ (1, 0)) with (h | h) | (h | h)
      · exact absurd (σ.injective (h.trans h00.symm)) (by decide)
      · exact absurd (σ.injective (h.trans h11.symm)) (by decide)
      · exact h
      · exact absurd (σ.injective (h.trans h01'.symm)) (by decide)
    have hσ : σ = Equiv.swap (0, 1) (1, 0) := by
      refine Equiv.ext fun ⟨i, j⟩ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def]
    rw [hσ, entryPermLin_swap_transpose]
    exact IsCompOf.single (by simp)

private lemma entryPermLin_isCompOf_of_mem_diag {σ : Equiv.Perm (Fin 2 × Fin 2)}
    (h00 : σ (0, 0) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)))
    (h11 : σ (1, 1) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) :
    IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl} (entryPermLin σ) := by
  rcases h00 with h00_eq | h00_eq
  · rcases h11 with h11_eq | h11_eq
    · exact absurd (σ.injective (h00_eq.trans h11_eq.symm)) (by decide)
    · exact entryPermLin_isCompOf_of_fixes_diag h00_eq h11_eq
  · have h00_11 : σ (0, 0) = (1, 1) := h00_eq
    rcases h11 with h11_eq | h11_eq
    · let τ_tr : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (0, 1) (1, 0)
      let β : Equiv.Perm (Fin 2 × Fin 2) :=
        rowExchangePermFinTwo * (τ_tr * (rowExchangePermFinTwo * τ_tr))
      have hβ_comp : IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl} (entryPermLin β) := by
        dsimp [β]
        rw [entryPermLin_mul, entryPermLin_mul, entryPermLin_mul,
          entryPermLin_rowExchangePermFinTwo, entryPermLin_swap_transpose]
        exact (IsCompOf.single (by simp)).comp
          ((IsCompOf.single (by simp)).comp
            ((IsCompOf.single (by simp)).comp
              (IsCompOf.single (by simp))))
      have hβ_inv : β * β = 1 := by
        refine Equiv.ext fun ⟨i, j⟩ ↦ ?_
        fin_cases i <;> fin_cases j <;> decide
      have hβ00 : (β * σ) (0, 0) = (0, 0) := by
        change β (σ (0, 0)) = (0, 0)
        rw [h00_11]; decide
      have hβ11 : (β * σ) (1, 1) = (1, 1) := by
        change β (σ (1, 1)) = (1, 1)
        rw [h11_eq]; decide
      have hσ_eq : σ = β * (β * σ) := by rw [← mul_assoc, hβ_inv, one_mul]
      rw [hσ_eq, entryPermLin_mul]
      exact hβ_comp.comp (entryPermLin_isCompOf_of_fixes_diag hβ00 hβ11)
    · exact absurd (σ.injective (h00_11.trans h11_eq.symm)) (by decide)

/-- A `2 × 2` entry permutation `entryPermLin σ` is a composition of `leftExchangeLin 2 2` and
`castTransposeLin rfl` if and only if `σ` maps the diagonal pair `{(0, 0), (1, 1)}` setwise onto
either `{(0, 0), (1, 1)}` or `{(0, 1), (1, 0)}`. -/
theorem entryPermLin_isCompOf_exchange_transpose_iff (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl} (entryPermLin σ) ↔
      (σ (0, 0) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ∧
          σ (1, 1) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) ∨
        (σ (0, 0) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ∧
          σ (1, 1) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2))) := by
  change IsCompOf {leftExchangeLin 2 2, castTransposeLin rfl} (entryPermLin σ) ↔ diagPartPred σ
  constructor
  · rintro ⟨l, _, hl_mem, hfold⟩
    have hind : ∀ l' : List (Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ),
        (∀ g ∈ l', g ∈ ({leftExchangeLin 2 2, castTransposeLin rfl} : Set _)) →
        ∃ τ : Equiv.Perm (Fin 2 × Fin 2), diagPartPred τ ∧
          l'.foldr LinearMap.comp LinearMap.id = entryPermLin τ := by
      intro l' hl'
      induction l' with
      | nil => exact ⟨1, Or.inl ⟨by simp, by simp⟩, (entryPermLin_one 2 2).symm⟩
      | cons g tl ih =>
        obtain ⟨τ, hτ, htl⟩ := ih fun h hh ↦ hl' h (List.mem_cons_of_mem g hh)
        have hg := hl' g List.mem_cons_self
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl
        · refine ⟨rowExchangePermFinTwo * τ, (diagPartPred_rowExchange_mul τ).mpr hτ, ?_⟩
          simp only [List.foldr_cons, htl, entryPermLin_mul, entryPermLin_rowExchangePermFinTwo]
        · refine ⟨Equiv.swap (0, 1) (1, 0) * τ, (diagPartPred_transpose_mul τ).mpr hτ, ?_⟩
          simp only [List.foldr_cons, htl, entryPermLin_mul, entryPermLin_swap_transpose]
    obtain ⟨τ, hτ, hτ_eq⟩ := hind l hl_mem
    have hστ : τ = σ := entryPermLin_injective (hτ_eq.symm.trans hfold)
    exact hστ ▸ hτ
  · rintro (⟨h00, h11⟩ | ⟨h00, h11⟩)
    · exact entryPermLin_isCompOf_of_mem_diag h00 h11
    · have h00' : (rowExchangePermFinTwo * σ) (0, 0) ∈
          ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by
        rcases h00 with h | h <;> (change rowExchangePermFinTwo (σ (0, 0)) ∈ _; rw [h]; simp
          [rowExchangePermFinTwo])
      have h11' : (rowExchangePermFinTwo * σ) (1, 1) ∈
          ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by
        rcases h11 with h | h <;> (change rowExchangePermFinTwo (σ (1, 1)) ∈ _; rw [h]; simp
          [rowExchangePermFinTwo])
      have hinv : rowExchangePermFinTwo * (rowExchangePermFinTwo * σ) = σ := by
        refine Equiv.ext fun ⟨i, j⟩ ↦ ?_
        simp [rowExchangePermFinTwo]
      rw [← hinv, entryPermLin_mul, entryPermLin_rowExchangePermFinTwo]
      exact (IsCompOf.single (by simp)).comp
        (entryPermLin_isCompOf_of_mem_diag h00' h11')

private lemma mem_diag_of_offDiag_images {τ : Equiv.Perm (Fin 2 × Fin 2)} {u : Fin 2 × Fin 2}
    (hu00 : u ≠ (0, 0)) (hu11 : u ≠ (1, 1))
    (h00 : τ (0, 0) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)))
    (h11 : τ (1, 1) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2))) :
    τ u ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by
  rcases mem_diag_or_offDiag_finTwo (τ u) with hdiag | hoff
  · exact hdiag
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h00 h11 hoff
    rcases h00 with h0 | h0 <;> rcases h11 with h1 | h1 <;> rcases hoff with hm | hm
    · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    · exact absurd (τ.injective (hm.trans h0.symm)) hu00
    · exact absurd (τ.injective (hm.trans h1.symm)) hu11
    · exact absurd (τ.injective (hm.trans h1.symm)) hu11
    · exact absurd (τ.injective (hm.trans h0.symm)) hu00
    · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)

private lemma diagPartPred_symm_iff (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    diagPartPred σ.symm ↔ diagPartPred σ := by
  have fwd : ∀ τ : Equiv.Perm (Fin 2 × Fin 2), diagPartPred τ → diagPartPred τ.symm := by
    intro τ hτ
    rcases hτ with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h00 h11
      rcases h00 with h00_eq | h00_eq <;> rcases h11 with h11_eq | h11_eq
      · exact absurd (τ.injective (h00_eq.trans h11_eq.symm)) (by decide)
      · have hs0 : τ.symm (0, 0) = (0, 0) := τ.symm_apply_eq.mpr h00_eq.symm
        have hs1 : τ.symm (1, 1) = (1, 1) := τ.symm_apply_eq.mpr h11_eq.symm
        exact Or.inl ⟨by simp [hs0], by simp [hs1]⟩
      · have hs1 : τ.symm (1, 1) = (0, 0) := τ.symm_apply_eq.mpr h00_eq.symm
        have hs0 : τ.symm (0, 0) = (1, 1) := τ.symm_apply_eq.mpr h11_eq.symm
        exact Or.inl ⟨by simp [hs0], by simp [hs1]⟩
      · exact absurd (τ.injective (h00_eq.trans h11_eq.symm)) (by decide)
    · have h01_mem : τ (0, 1) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) :=
        mem_diag_of_offDiag_images (by decide) (by decide) h00 h11
      have h10_mem : τ (1, 0) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) :=
        mem_diag_of_offDiag_images (by decide) (by decide) h00 h11
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h01_mem h10_mem
      rcases h01_mem with h01_eq | h01_eq <;> rcases h10_mem with h10_eq | h10_eq
      · exact absurd (τ.injective (h01_eq.trans h10_eq.symm)) (by decide)
      · have hs0 : τ.symm (0, 0) = (0, 1) := τ.symm_apply_eq.mpr h01_eq.symm
        have hs1 : τ.symm (1, 1) = (1, 0) := τ.symm_apply_eq.mpr h10_eq.symm
        exact Or.inr ⟨by simp [hs0], by simp [hs1]⟩
      · have hs1 : τ.symm (1, 1) = (0, 1) := τ.symm_apply_eq.mpr h01_eq.symm
        have hs0 : τ.symm (0, 0) = (1, 0) := τ.symm_apply_eq.mpr h10_eq.symm
        exact Or.inr ⟨by simp [hs0], by simp [hs1]⟩
      · exact absurd (τ.injective (h01_eq.trans h10_eq.symm)) (by decide)
  exact ⟨fun h ↦ by simpa using fwd σ.symm h, fwd σ⟩

private def altFinTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 2

private lemma altFinTwoMatrix_val_of_mem_diag {u : Fin 2 × Fin 2}
    (hu : u ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) :
    altFinTwoMatrix u.1 u.2 = 1 := by
  rcases hu with rfl | rfl <;> simp [altFinTwoMatrix]

private lemma altFinTwoMatrix_val_of_mem_offDiag {u : Fin 2 × Fin 2}
    (hu : u ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2))) :
    altFinTwoMatrix u.1 u.2 = 2 := by
  rcases hu with rfl | rfl <;> simp [altFinTwoMatrix]

/-- For any permutation `σ` outside the `8` diagonal/off-diagonal partition preservers and any
singular `2 × 2` matrix `H` (`H 0 0 * H 1 1 = H 0 1 * H 1 0`), applying `hadamardLin H` after
`entryPermLin σ` to the strictly sign-regular matrix `[[1, 2], [2, 1]]` produces a matrix of
determinant `0`. -/
theorem det_hadamardLin_entryPermLin_alt_eq_zero {σ : Equiv.Perm (Fin 2 × Fin 2)}
    (hσ : ¬((σ (0, 0) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ∧
        σ (1, 1) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) ∨
      (σ (0, 0) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ∧
        σ (1, 1) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)))))
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H 0 0 * H 1 1 = H 0 1 * H 1 0) :
    (hadamardLin H (entryPermLin σ (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 2))).det
      = 0 := by
  change (hadamardLin H (entryPermLin σ altFinTwoMatrix)).det = 0
  have hnot_symm : ¬diagPartPred σ.symm := fun h ↦ hσ ((diagPartPred_symm_iff σ).mp h)
  have hprod_diag : altFinTwoMatrix (σ.symm (0, 0)).1 (σ.symm (0, 0)).2 *
      altFinTwoMatrix (σ.symm (1, 1)).1 (σ.symm (1, 1)).2 = 2 := by
    rcases mem_diag_or_offDiag_finTwo (σ.symm (0, 0)) with h0 | h0 <;>
      rcases mem_diag_or_offDiag_finTwo (σ.symm (1, 1)) with h1 | h1
    · exact absurd (Or.inl ⟨h0, h1⟩) hnot_symm
    · rw [altFinTwoMatrix_val_of_mem_diag h0, altFinTwoMatrix_val_of_mem_offDiag h1]; ring
    · rw [altFinTwoMatrix_val_of_mem_offDiag h0, altFinTwoMatrix_val_of_mem_diag h1]; ring
    · exact absurd (Or.inr ⟨h0, h1⟩) hnot_symm
  have hnot_off : ¬((σ.symm (0, 1) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ∧
        σ.symm (1, 0) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) ∨
      (σ.symm (0, 1) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ∧
        σ.symm (1, 0) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)))) := by
    let τ_ex : Equiv.Perm (Fin 2 × Fin 2) := σ.symm * rowExchangePermFinTwo
    intro hoff
    have hτ : diagPartPred τ_ex := by
      dsimp [diagPartPred, τ_ex, rowExchangePermFinTwo]
      simpa [and_comm] using hoff
    have hsymm : diagPartPred τ_ex.symm := (diagPartPred_symm_iff τ_ex).mpr hτ
    have hid : τ_ex.symm = rowExchangePermFinTwo * σ := by
      refine Equiv.ext fun v ↦ τ_ex.symm_apply_eq.mpr ?_
      change v = σ.symm (rowExchangePermFinTwo (rowExchangePermFinTwo (σ v)))
      have hrev2 : rowExchangePermFinTwo (rowExchangePermFinTwo (σ v)) = σ v := by
        rcases σ v with ⟨a, b⟩; simp [rowExchangePermFinTwo]
      rw [hrev2, σ.symm_apply_apply]
    rw [hid] at hsymm
    exact hσ ((diagPartPred_rowExchange_mul σ).mp hsymm)
  have hprod_off : altFinTwoMatrix (σ.symm (0, 1)).1 (σ.symm (0, 1)).2 *
      altFinTwoMatrix (σ.symm (1, 0)).1 (σ.symm (1, 0)).2 = 2 := by
    rcases mem_diag_or_offDiag_finTwo (σ.symm (0, 1)) with h0 | h0 <;>
      rcases mem_diag_or_offDiag_finTwo (σ.symm (1, 0)) with h1 | h1
    · exact absurd (Or.inl ⟨h0, h1⟩) hnot_off
    · rw [altFinTwoMatrix_val_of_mem_diag h0, altFinTwoMatrix_val_of_mem_offDiag h1]; ring
    · rw [altFinTwoMatrix_val_of_mem_offDiag h0, altFinTwoMatrix_val_of_mem_diag h1]; ring
    · exact absurd (Or.inr ⟨h0, h1⟩) hnot_off
  rw [det_fin_two]
  simp only [hadamardLin_apply, entryPermLin_apply]
  calc
    (H 0 0 * altFinTwoMatrix (σ.symm (0, 0)).1 (σ.symm (0, 0)).2) *
        (H 1 1 * altFinTwoMatrix (σ.symm (1, 1)).1 (σ.symm (1, 1)).2) -
      (H 0 1 * altFinTwoMatrix (σ.symm (0, 1)).1 (σ.symm (0, 1)).2) *
        (H 1 0 * altFinTwoMatrix (σ.symm (1, 0)).1 (σ.symm (1, 0)).2)
      = (H 0 0 * H 1 1) *
          (altFinTwoMatrix (σ.symm (0, 0)).1 (σ.symm (0, 0)).2 *
            altFinTwoMatrix (σ.symm (1, 1)).1 (σ.symm (1, 1)).2) -
        (H 0 1 * H 1 0) *
          (altFinTwoMatrix (σ.symm (0, 1)).1 (σ.symm (0, 1)).2 *
            altFinTwoMatrix (σ.symm (1, 0)).1 (σ.symm (1, 0)).2) := by
        ring
    _ = (H 0 0 * H 1 1) * 2 - (H 0 1 * H 1 0) * 2 := by rw [hprod_diag, hprod_off]
    _ = 0 := by rw [hH]; ring

end EntryPermutations

/-! ### 3. Classification of `2 × 2` sign-regular and order-`1` preservers -/

section FinTwoSR1Preservers

private lemma setOf_isSignRegular_finTwo_eq :
    {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSignRegular} = {A | A.IsSignRegularOfOrder 1} :=
  Set.ext fun A ↦ isSignRegular_finTwo_iff_isSignRegularOfOrder_one A

private lemma image_closure_eq_matrix {m n : ℕ} {S : Set (Matrix (Fin m) (Fin n) ℝ)}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ} (hL : L '' S = S) :
    L '' closure S = closure S := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.normedSpace
  exact image_closure_eq_of_image_eq hL

private lemma neg_comp_preserves_isSignRegularOfOrder_and_nonneg {m n r : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (hnp : ∀ i j p q, L (Matrix.single i j 1) p q ≤ 0) :
    ((-LinearMap.id).comp L) '' {A | A.IsSignRegularOfOrder r} =
        {A | A.IsSignRegularOfOrder r} ∧
      (∀ i j p q, 0 ≤ ((-LinearMap.id).comp L) (Matrix.single i j 1) p q) ∧
      L = (-LinearMap.id).comp ((-LinearMap.id).comp L) :=
  ⟨(image_isSignRegularOfOrder_neg_comp_iff L).mpr hL,
   fun i j p q ↦ by change 0 ≤ -(L (Matrix.single i j 1) p q); linarith [hnp i j p q],
   by ext A i j; simp⟩

private lemma isCompOf_sr1PreserverGenFinTwo_of_nonneg
    {T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T '' {A | A.IsSignRegularOfOrder 1} = {A | A.IsSignRegularOfOrder 1})
    (hnn : ∀ i j p q, 0 ≤ T (Matrix.single i j 1) p q) :
    IsCompOf sr1PreserverGenFinTwo T := by
  obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
    isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder
      (by decide) (by decide) le_rfl hT hnn
  rw [monomial_eq_hadamardLin_comp_entryPermLin hact]
  have hH : hadamardLin (Matrix.of fun p q ↦ w (σ.symm (p, q))) ∈ sr1PreserverGenFinTwo :=
    Or.inl ⟨_, fun p q ↦ hw (σ.symm (p, q)), rfl⟩
  have hperm : IsCompOf sr1PreserverGenFinTwo (entryPermLin σ) :=
    (entryPermLin_isCompOf_finTwo σ).mono fun g hg ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl <;> simp
  exact (IsCompOf.single hH).comp hperm

/-- Classification of linear preservers of `2 × 2` sign-regular (`SR`) and order-`1` sign-regular
(`SR₁`) real matrices: both preserver sets coincide with compositions of
`sr1PreserverGenFinTwo`. -/
theorem preserves_isSignRegular_finTwo_tfae
    (L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    List.TFAE
      [L '' {A | A.IsSignRegular} = {A | A.IsSignRegular},
       L '' {A | A.IsSignRegularOfOrder 1} = {A | A.IsSignRegularOfOrder 1},
       IsCompOf sr1PreserverGenFinTwo L] := by
  tfae_have 1 ↔ 2 := by rw [setOf_isSignRegular_finTwo_eq]
  tfae_have 3 → 2 := by
    refine IsCompOf.image_eq_of_forall fun g hg ↦ ?_
    rw [mem_sr1PreserverGenFinTwo_iff] at hg
    rcases hg with ⟨H, hH, rfl⟩ | rfl | rfl | rfl | rfl
    · exact image_hadamardLin_isSignRegularOfOrder_one hH
    · exact image_neg_id_isSignRegularOfOrder 2 2 1
    · exact image_leftExchangeLin_isSignRegularOfOrder 2 2 1
    · exact image_castTransposeLin_isSignRegularOfOrder rfl 1
    · exact image_swapBottomRowLin_isSignRegularOfOrder_one
  tfae_have 2 → 3 := by
    intro hL
    rcases single_image_same_sign_of_preserves_isSignRegularOfOrder le_rfl hL with hnn | hnp
    · exact isCompOf_sr1PreserverGenFinTwo_of_nonneg hL hnn
    · obtain ⟨hT, hT_nn, hL_eq⟩ := neg_comp_preserves_isSignRegularOfOrder_and_nonneg hL hnp
      rw [hL_eq]
      exact (IsCompOf.single (by simp)).comp
        (isCompOf_sr1PreserverGenFinTwo_of_nonneg hT hT_nn)
  tfae_finish

/-- Strict order-`1` counterpart on `2 × 2` real matrices: preserving `IsSignRegular`, preserving
`IsStrictlySignRegularOfOrder 1`, and belonging to `IsCompOf sr1PreserverGenFinTwo` are
equivalent. -/
theorem preserves_isStrictlySignRegularOfOrder_one_finTwo_tfae
    (L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    List.TFAE
      [L '' {A | A.IsSignRegular} = {A | A.IsSignRegular},
       L '' {A | A.IsStrictlySignRegularOfOrder 1} = {A | A.IsStrictlySignRegularOfOrder 1},
       IsCompOf sr1PreserverGenFinTwo L] := by
  have hsr := preserves_isSignRegular_finTwo_tfae L
  tfae_have 1 ↔ 3 := hsr.out 1 3
  tfae_have 3 → 2 := by
    refine IsCompOf.image_eq_of_forall fun g hg ↦ ?_
    rw [mem_sr1PreserverGenFinTwo_iff] at hg
    rcases hg with ⟨H, hH, rfl⟩ | rfl | rfl | rfl | rfl
    · exact image_hadamardLin_isStrictlySignRegularOfOrder_one hH
    · exact image_neg_id_isStrictlySignRegularOfOrder 2 2 1
    · exact image_leftExchangeLin_isStrictlySignRegularOfOrder 2 2 1
    · exact image_castTransposeLin_isStrictlySignRegularOfOrder rfl 1
    · exact image_swapBottomRowLin_isStrictlySignRegularOfOrder_one
  tfae_have 2 → 1 := by
    intro hL
    have hcl := image_closure_eq_matrix hL
    rw [closure_isStrictlySignRegularOfOrder 2 2 1, ← setOf_isSignRegular_finTwo_eq] at hcl
    exact hcl
  tfae_finish

/-- Explicit normal-form characterization of compositions in `sr1PreserverGenFinTwo`: every
such operator is, up to an optional overall sign, an entrywise positive Hadamard scaling composed
with one of the `24` entry permutations of `Fin 2 × Fin 2`. -/
theorem isCompOf_sr1PreserverGenFinTwo_iff_normalForm
    (L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    IsCompOf sr1PreserverGenFinTwo L ↔
      ∃ (neg : Bool) (H : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2 × Fin 2)),
        (∀ i j, 0 < H i j) ∧
          L = (if neg then -LinearMap.id else LinearMap.id).comp
            ((hadamardLin H).comp (entryPermLin σ)) := by
  constructor
  · intro hcomp
    have hL : L '' {A | A.IsSignRegularOfOrder 1} = {A | A.IsSignRegularOfOrder 1} :=
      ((preserves_isSignRegular_finTwo_tfae L).out 3 2).mp hcomp
    rcases single_image_same_sign_of_preserves_isSignRegularOfOrder le_rfl hL with hnn | hnp
    · obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
        isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder
          (by decide) (by decide) le_rfl hL hnn
      refine ⟨false, Matrix.of fun p q ↦ w (σ.symm (p, q)), σ, fun p q ↦ hw _, ?_⟩
      simpa using monomial_eq_hadamardLin_comp_entryPermLin hact
    · obtain ⟨hT, hT_nn, hL_eq⟩ := neg_comp_preserves_isSignRegularOfOrder_and_nonneg hL hnp
      obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
        isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder
          (by decide) (by decide) le_rfl hT hT_nn
      refine ⟨true, Matrix.of fun p q ↦ w (σ.symm (p, q)), σ, fun p q ↦ hw _, ?_⟩
      rw [← monomial_eq_hadamardLin_comp_entryPermLin hact]
      exact hL_eq
  · rintro ⟨neg, H, σ, hH, rfl⟩
    have hbase : IsCompOf sr1PreserverGenFinTwo ((hadamardLin H).comp (entryPermLin σ)) := by
      refine (IsCompOf.single (Or.inl ⟨H, hH, rfl⟩)).comp ?_
      exact (entryPermLin_isCompOf_finTwo σ).mono fun g hg ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl <;> simp
    cases neg
    · simpa using hbase
    · exact (IsCompOf.single (by simp)).comp hbase

end FinTwoSR1Preservers

/-! ### 4. Classification of `2 × 2` strictly sign-regular preservers -/

section FinTwoSSRPreservers

private lemma isStrictlySignRegular_finTwo_of_pos_of_det_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : ∀ i j, 0 < A i j) (hdet : A.det ≠ 0) : A.IsStrictlySignRegular := by
  let ε₂ : ℤˣ := if 0 < A.det then 1 else -1
  refine ⟨fun k ↦ if k = 2 then ε₂ else 1, (isStrictlySignRegularWith_finTwo_iff _ A).mpr ⟨?_, ?_⟩⟩
  · intro i j; simpa using hpos i j
  · rcases lt_or_gt_of_ne hdet with hneg | hgt
    · have hnot : ¬ 0 < A.det := not_lt.mpr hneg.le
      simp only [↓reduceIte, ε₂, hnot, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith
    · simp only [↓reduceIte, ε₂, hgt, Units.val_one, Int.cast_one, one_mul]

private lemma det_ne_zero_of_isStrictlySignRegular_finTwo {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsStrictlySignRegular) : A.det ≠ 0 := by
  obtain ⟨ε, hε⟩ := hA
  have h2 := ((isStrictlySignRegularWith_finTwo_iff ε A).mp hε).2
  intro hzero
  rw [hzero, mul_zero] at h2
  exact lt_irrefl 0 h2

private lemma isStrictlySignRegular_altFinTwo :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 2).IsStrictlySignRegular := by
  refine isStrictlySignRegular_finTwo_of_pos_of_det_ne_zero (fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> norm_num
  · rw [det_fin_two]; norm_num

private lemma hadamard_singular_of_preserves_ssr_finTwo {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : ∀ i j, 0 < H i j) (σ : Equiv.Perm (Fin 2 × Fin 2))
    (hT : ((hadamardLin H).comp (entryPermLin σ)) ''
        {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegular}) :
    H 0 0 * H 1 1 = H 0 1 * H 1 0 := by
  by_contra hne
  let α : ℝ := (H 0 1 * H 1 0) / (H 0 0 * H 1 1)
  have hden_pos : 0 < H 0 0 * H 1 1 := mul_pos (hH 0 0) (hH 1 1)
  have hα_pos : 0 < α := div_pos (mul_pos (hH 0 1) (hH 1 0)) hden_pos
  have hα_ne_one : α ≠ 1 := by
    intro h1
    have heq : H 0 1 * H 1 0 = H 0 0 * H 1 1 := by
      simpa [α] using (div_eq_iff hden_pos.ne').mp h1
    exact hne heq.symm
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then α else 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := entryPermLin σ.symm X
  have hA_pos : ∀ i j, 0 < A i j := fun i j ↦ by
    simp only [A, entryPermLin_apply, Equiv.symm_symm, X, of_apply]
    split_ifs <;> linarith
  have hA_det : A.det ≠ 0 := by
    let u₀ : Fin 2 × Fin 2 := σ.symm (0, 0)
    have hA_eq : A = Matrix.of fun i j ↦ if i = u₀.1 ∧ j = u₀.2 then α else 1 := by
      ext i j
      simp only [A, entryPermLin_apply, Equiv.symm_symm, X, of_apply]
      have hiff : ((σ (i, j)).1 = 0 ∧ (σ (i, j)).2 = 0) ↔ (i = u₀.1 ∧ j = u₀.2) :=
        calc
          ((σ (i, j)).1 = 0 ∧ (σ (i, j)).2 = 0) ↔ σ (i, j) = (0, 0) :=
            (Prod.ext_iff (x := σ (i, j)) (y := (0, 0))).symm
          _ ↔ (i, j) = u₀ := σ.eq_symm_apply.symm
          _ ↔ (i = u₀.1 ∧ j = u₀.2) := Prod.ext_iff
      simp [hiff]
    rw [hA_eq, det_fin_two]
    intro h
    rcases u₀ with ⟨p₀, q₀⟩
    fin_cases p₀ <;> fin_cases q₀ <;>
      simp only [Fin.zero_eta, Fin.mk_one, of_apply, and_self, zero_ne_one, one_ne_zero,
        and_false, and_true, ↓reduceIte, mul_one, one_mul] at h <;>
      exact hα_ne_one (by linarith)
  have hA_ssr : A.IsStrictlySignRegular :=
    isStrictlySignRegular_finTwo_of_pos_of_det_ne_zero hA_pos hA_det
  have hTA_ssr : ((hadamardLin H).comp (entryPermLin σ) A).IsStrictlySignRegular := by
    have hmem : (hadamardLin H).comp (entryPermLin σ) A ∈
        ((hadamardLin H).comp (entryPermLin σ)) '' {M | M.IsStrictlySignRegular} := ⟨A, hA_ssr, rfl⟩
    rwa [hT] at hmem
  have hTA_eq : (hadamardLin H).comp (entryPermLin σ) A = hadamardLin H X := by
    change hadamardLin H (((entryPermLin σ).comp (entryPermLin σ.symm)) X) = hadamardLin H X
    rw [(entryPermLin_comp_symm σ).1, LinearMap.id_apply]
  have hTA_det_zero : (hadamardLin H X).det = 0 := by
    rw [det_fin_two]
    simp only [hadamardLin_apply, X, of_apply, and_self, one_ne_zero, and_false, false_and,
      ↓reduceIte, mul_one]
    have hmul : H 0 0 * α * H 1 1 = H 0 1 * H 1 0 :=
      calc
        H 0 0 * α * H 1 1 = α * (H 0 0 * H 1 1) := by ring
        _ = H 0 1 * H 1 0 := div_mul_cancel₀ _ hden_pos.ne'
    linarith
  exact det_ne_zero_of_isStrictlySignRegular_finTwo (hTA_eq ▸ hTA_ssr) hTA_det_zero

private lemma hadamardLin_eq_diagEquivLin_of_singular_finTwo {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : ∀ i j, 0 < H i j) (hsing : H 0 0 * H 1 1 = H 0 1 * H 1 0) :
    hadamardLin H = diagEquivLin ![H 0 0, H 1 0] ![1, H 1 1 / H 1 0] := by
  have h10_ne : H 1 0 ≠ 0 := (hH 1 0).ne'
  ext A i j
  fin_cases i <;> fin_cases j <;> simp only [hadamardLin_apply, diagEquivLin_apply,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · ring
  · calc
      H 0 1 * A 0 1 = ((H 0 1 * H 1 0) / H 1 0) * A 0 1 := by
        rw [mul_div_cancel_right₀ _ h10_ne]
      _ = ((H 0 0 * H 1 1) / H 1 0) * A 0 1 := by rw [hsing]
      _ = H 0 0 * A 0 1 * (H 1 1 / H 1 0) := by ring
  · ring
  · calc
      H 1 1 * A 1 1 = H 1 0 * (H 1 1 / H 1 0) * A 1 1 := by
        rw [mul_div_cancel₀ _ h10_ne]
      _ = H 1 0 * A 1 1 * (H 1 1 / H 1 0) := by ring

private lemma exists_diag_and_perm_of_preserves_ssr_of_nonneg
    {T : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hT_ssr : T '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular})
    (hT_nn : ∀ i j p q, 0 ≤ T (Matrix.single i j 1) p q) :
    ∃ (d₁ d₂ : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2 × Fin 2)),
      (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ diagPartPred σ ∧
        T = (diagEquivLin d₁ d₂).comp (entryPermLin σ) := by
  have hT_sr : T '' {A | A.IsSignRegular} = {A | A.IsSignRegular} := by
    have hcl := image_closure_eq_matrix hT_ssr
    rwa [closure_isStrictlySignRegular 2 2] at hcl
  obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
    isPosMonomial_and_exists_perm_of_preserves_isSignRegular (by decide) (by decide) hT_sr hT_nn
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun p q ↦ w (σ.symm (p, q))
  have hH_pos : ∀ i j, 0 < H i j := fun i j ↦ hw (σ.symm (i, j))
  have hT_eq : T = (hadamardLin H).comp (entryPermLin σ) :=
    monomial_eq_hadamardLin_comp_entryPermLin hact
  have hsing : H 0 0 * H 1 1 = H 0 1 * H 1 0 :=
    hadamard_singular_of_preserves_ssr_finTwo hH_pos σ (hT_eq ▸ hT_ssr)
  have hpart : diagPartPred σ := by
    by_contra hnot
    have hmem : T altFinTwoMatrix ∈ T '' {M | M.IsStrictlySignRegular} :=
      ⟨altFinTwoMatrix, isStrictlySignRegular_altFinTwo, rfl⟩
    rw [hT_ssr] at hmem
    exact det_ne_zero_of_isStrictlySignRegular_finTwo hmem
      (by rw [hT_eq, LinearMap.comp_apply];
          exact det_hadamardLin_entryPermLin_alt_eq_zero hnot hsing)
  refine ⟨![H 0 0, H 1 0], ![1, H 1 1 / H 1 0], σ,
    fun i ↦ by fin_cases i <;> simp [hH_pos 0 0, hH_pos 1 0],
    fun j ↦ by fin_cases j <;> simp [div_pos (hH_pos 1 1) (hH_pos 1 0)], hpart, ?_⟩
  rw [← hadamardLin_eq_diagEquivLin_of_singular_finTwo hH_pos hsing]
  exact hT_eq

private lemma isCompOf_ssrPreserverGenFinTwo_of_diag_and_perm
    {d₁ d₂ : Fin 2 → ℝ} {σ : Equiv.Perm (Fin 2 × Fin 2)}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) (hpart : diagPartPred σ) :
    IsCompOf ssrPreserverGenFinTwo ((diagEquivLin d₁ d₂).comp (entryPermLin σ)) := by
  have hperm : IsCompOf ssrPreserverGenFinTwo (entryPermLin σ) :=
    ((entryPermLin_isCompOf_exchange_transpose_iff σ).mpr hpart).mono fun g hg ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;> simp
  exact (IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)).comp hperm

private lemma neg_comp_preserves_ssr_and_nonneg
    {L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hL : L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular})
    (hnp : ∀ i j p q, L (Matrix.single i j 1) p q ≤ 0) :
    ((-LinearMap.id).comp L) '' {A | A.IsStrictlySignRegular} =
        {A | A.IsStrictlySignRegular} ∧
      (∀ i j p q, 0 ≤ ((-LinearMap.id).comp L) (Matrix.single i j 1) p q) ∧
      L = (-LinearMap.id).comp ((-LinearMap.id).comp L) := by
  refine ⟨?_, fun i j p q ↦ ?_, by ext A i j; simp⟩
  · rw [LinearMap.coe_comp, Set.image_comp, hL, image_neg_id_isStrictlySignRegular 2 2]
  · change 0 ≤ -(L (Matrix.single i j 1) p q); linarith [hnp i j p q]

/-- Classification of linear preservers of `2 × 2` strictly sign-regular (`SSR`) real matrices:
`L` maps `{A | A.IsStrictlySignRegular}` onto itself if and only if `L` is a nonempty composition
of generators from `ssrPreserverGenFinTwo`. -/
theorem preserves_isStrictlySignRegular_finTwo_iff
    (L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} ↔
      IsCompOf ssrPreserverGenFinTwo L := by
  constructor
  · intro hL
    have hL_sr : L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} := by
      have hcl := image_closure_eq_matrix hL
      rwa [closure_isStrictlySignRegular 2 2] at hcl
    rcases single_image_same_sign_of_preserves_isSignRegular (by decide) (by decide) hL_sr with
        hnn | hnp
    · obtain ⟨d₁, d₂, σ, hd₁, hd₂, hpart, rfl⟩ :=
        exists_diag_and_perm_of_preserves_ssr_of_nonneg hL hnn
      exact isCompOf_ssrPreserverGenFinTwo_of_diag_and_perm hd₁ hd₂ hpart
    · obtain ⟨hT_ssr, hT_nn, hL_eq⟩ := neg_comp_preserves_ssr_and_nonneg hL hnp
      obtain ⟨d₁, d₂, σ, hd₁, hd₂, hpart, hT_eq⟩ :=
        exists_diag_and_perm_of_preserves_ssr_of_nonneg hT_ssr hT_nn
      rw [hL_eq, hT_eq]
      exact (IsCompOf.single (by simp)).comp
        (isCompOf_ssrPreserverGenFinTwo_of_diag_and_perm hd₁ hd₂ hpart)
  · refine IsCompOf.image_eq_of_forall fun g hg ↦ ?_
    rw [mem_ssrPreserverGenFinTwo_iff] at hg
    rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl
    · exact image_diagEquivLin_isStrictlySignRegular hd₁ hd₂
    · exact image_neg_id_isStrictlySignRegular 2 2
    · exact image_leftExchangeLin_isStrictlySignRegular 2 2
    · exact image_castTransposeLin_isStrictlySignRegular rfl

/-- Explicit normal-form characterization of compositions in `ssrPreserverGenFinTwo`: every
such operator is, up to an optional overall sign, a positive two-sided diagonal scaling composed
with one of the `8` diagonal/off-diagonal partition-preserving entry permutations. -/
theorem isCompOf_ssrPreserverGenFinTwo_iff_normalForm
    (L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    IsCompOf ssrPreserverGenFinTwo L ↔
      ∃ (neg : Bool) (d₁ d₂ : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2 × Fin 2)),
        (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧
          ((σ (0, 0) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ∧
              σ (1, 1) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2))) ∨
            (σ (0, 0) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) ∧
              σ (1, 1) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)))) ∧
          L = (if neg then -LinearMap.id else LinearMap.id).comp
            ((diagEquivLin d₁ d₂).comp (entryPermLin σ)) := by
  constructor
  · intro hcomp
    have hL_ssr : L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} :=
      (preserves_isStrictlySignRegular_finTwo_iff L).mpr hcomp
    have hL_sr : L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} := by
      have hcl := image_closure_eq_matrix hL_ssr
      rwa [closure_isStrictlySignRegular 2 2] at hcl
    rcases single_image_same_sign_of_preserves_isSignRegular (by decide) (by decide) hL_sr with
        hnn | hnp
    · obtain ⟨d₁, d₂, σ, hd₁, hd₂, hpart, hL_eq⟩ :=
        exists_diag_and_perm_of_preserves_ssr_of_nonneg hL_ssr hnn
      exact ⟨false, d₁, d₂, σ, hd₁, hd₂, hpart, by simpa using hL_eq⟩
    · obtain ⟨hT_ssr, hT_nn, hL_eq⟩ := neg_comp_preserves_ssr_and_nonneg hL_ssr hnp
      obtain ⟨d₁, d₂, σ, hd₁, hd₂, hpart, hT_eq⟩ :=
        exists_diag_and_perm_of_preserves_ssr_of_nonneg hT_ssr hT_nn
      refine ⟨true, d₁, d₂, σ, hd₁, hd₂, hpart, ?_⟩
      rw [← hT_eq]
      exact hL_eq
  · rintro ⟨neg, d₁, d₂, σ, hd₁, hd₂, hpart, rfl⟩
    have hbase := isCompOf_ssrPreserverGenFinTwo_of_diag_and_perm hd₁ hd₂ hpart
    cases neg
    · simpa using hbase
    · exact (IsCompOf.single (by simp)).comp hbase

end FinTwoSSRPreservers

/-! ### 5. Classification of sign-regularity preservers when `min m n = 1` -/

section MinOnePreservers

private lemma isCompOf_sr1PreserverGenMinOne_of_nonneg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmin : min m n = 1) {T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hT : T '' {A | A.IsSignRegularOfOrder 1} = {A | A.IsSignRegularOfOrder 1})
    (hnn : ∀ i j p q, 0 ≤ T (Matrix.single i j 1) p q) :
    IsCompOf (sr1PreserverGenMinOne m n) T := by
  obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
    isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder hm hn le_rfl hT hnn
  have hdim : m = 1 ∨ n = 1 := by omega
  rcases hdim with hm1 | hn1
  · let i₀ : Fin m := ⟨0, hm⟩
    have hi_eq : ∀ i : Fin m, i = i₀ := fun i ↦ Fin.ext (by omega)
    let eCol : Fin n ≃ Fin m × Fin n :=
      { toFun := fun j ↦ (i₀, j)
        invFun := Prod.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨i, _⟩ ↦ Prod.ext (hi_eq i).symm rfl }
    let τ : Equiv.Perm (Fin n) := (eCol.trans (σ.symm.trans eCol.symm)).symm
    let d₁ : Fin m → ℝ := fun _ ↦ 1
    let d₂ : Fin n → ℝ := fun q ↦ w (σ.symm (i₀, q))
    have hT_eq : T = (diagEquivLin d₁ d₂).comp (rightPermLin m τ) := by
      ext A p q
      rw [monomial_apply_of_single_eq hact, LinearMap.comp_apply, diagEquivLin_apply,
        rightPermLin_apply]
      have hp : p = i₀ := hi_eq p
      have hp' : (σ.symm (i₀, q)).1 = i₀ := hi_eq _
      have hτ : τ.symm q = (σ.symm (i₀, q)).2 := rfl
      rw [hp, hp', hτ]
      dsimp [d₁, d₂]
      ring
    rw [hT_eq]
    refine (IsCompOf.single
      (Or.inl ⟨d₁, d₂, fun _ ↦ zero_lt_one, fun q ↦ hw _, rfl⟩)).comp ?_
    exact IsCompOf.single (Or.inr (Or.inr (Or.inr ⟨τ, rfl⟩)))
  · let j₀ : Fin n := ⟨0, hn⟩
    have hj_eq : ∀ j : Fin n, j = j₀ := fun j ↦ Fin.ext (by omega)
    let eRow : Fin m ≃ Fin m × Fin n :=
      { toFun := fun i ↦ (i, j₀)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, j⟩ ↦ Prod.ext rfl (hj_eq j).symm }
    let σ' : Equiv.Perm (Fin m) := eRow.trans (σ.symm.trans eRow.symm)
    let d₁ : Fin m → ℝ := fun p ↦ w (σ.symm (p, j₀))
    let d₂ : Fin n → ℝ := fun _ ↦ 1
    have hT_eq : T = (diagEquivLin d₁ d₂).comp (leftPermLin n σ') := by
      ext A p q
      rw [monomial_apply_of_single_eq hact, LinearMap.comp_apply, diagEquivLin_apply,
        leftPermLin_apply]
      have hq : q = j₀ := hj_eq q
      have hq' : (σ.symm (p, j₀)).2 = j₀ := hj_eq _
      have hσ' : σ' p = (σ.symm (p, j₀)).1 := rfl
      rw [hq, hq', hσ']
      dsimp [d₁, d₂]
      ring
    rw [hT_eq]
    refine (IsCompOf.single
      (Or.inl ⟨d₁, d₂, fun p ↦ hw _, fun _ ↦ zero_lt_one, rfl⟩)).comp ?_
    exact IsCompOf.single (Or.inr (Or.inr (Or.inl ⟨σ', rfl⟩)))

/-- Five-way classification of linear preservers on `m × n` real matrices when `min m n = 1`
(`1 ≤ m`, `1 ≤ n`): preserving `IsSignRegular`, `IsSignRegularOfOrder 1`,
`IsStrictlySignRegular`, or `IsStrictlySignRegularOfOrder 1` is equivalent to belonging to
`IsCompOf (sr1PreserverGenMinOne m n)`. -/
theorem preserves_isSignRegular_of_min_eq_one_tfae {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmin : min m n = 1) (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    List.TFAE
      [L '' {A | A.IsSignRegular} = {A | A.IsSignRegular},
       L '' {A | A.IsSignRegularOfOrder 1} = {A | A.IsSignRegularOfOrder 1},
       L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular},
       L '' {A | A.IsStrictlySignRegularOfOrder 1} = {A | A.IsStrictlySignRegularOfOrder 1},
       IsCompOf (sr1PreserverGenMinOne m n) L] := by
  have hset_sr : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder 1} := by
    ext A; simp only [Set.mem_ofPred_eq, ← isSignRegularOfOrder_min_iff, hmin]
  have hset_ssr : {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegularOfOrder 1} := by
    ext A; simp only [Set.mem_ofPred_eq, ← isStrictlySignRegularOfOrder_min_iff, hmin]
  tfae_have 1 ↔ 2 := by rw [hset_sr]
  tfae_have 3 ↔ 4 := by rw [hset_ssr]
  tfae_have 4 → 2 := by
    intro hL
    have hcl := image_closure_eq_matrix hL
    rwa [closure_isStrictlySignRegularOfOrder m n 1] at hcl
  tfae_have 5 → 4 := by
    refine IsCompOf.image_eq_of_forall fun g hg ↦ ?_
    rw [mem_sr1PreserverGenMinOne_iff] at hg
    rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | ⟨σ, rfl⟩ | ⟨τ, rfl⟩
    · exact image_diagEquivLin_isStrictlySignRegularOfOrder hd₁ hd₂
    · exact image_neg_id_isStrictlySignRegularOfOrder m n 1
    · exact image_leftPermLin_isStrictlySignRegularOfOrder_one n σ
    · exact image_rightPermLin_isStrictlySignRegularOfOrder_one m τ
  tfae_have 2 → 5 := by
    intro hL
    rcases single_image_same_sign_of_preserves_isSignRegularOfOrder le_rfl hL with hnn | hnp
    · exact isCompOf_sr1PreserverGenMinOne_of_nonneg hm hn hmin hL hnn
    · obtain ⟨hT, hT_nn, hL_eq⟩ := neg_comp_preserves_isSignRegularOfOrder_and_nonneg hL hnp
      rw [hL_eq]
      exact (IsCompOf.single (by simp)).comp
        (isCompOf_sr1PreserverGenMinOne_of_nonneg hm hn hmin hT hT_nn)
  tfae_finish

end MinOnePreservers

/-! ### 6. Intended-domain non-vacuity and separation checks -/

section SeparationAndNonVacuity

/-- Swapping the two bottom-row entries of a `2 × 2` real matrix maps the class of sign-regular
matrices onto itself, yet fails to map the class of strictly sign-regular matrices onto itself. -/
theorem swapBottomRowLin_preserves_sr_not_ssr_finTwo :
    swapBottomRowLin '' {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSignRegular} =
        {A | A.IsSignRegular} ∧
      swapBottomRowLin '' {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsStrictlySignRegular} ≠
        {A | A.IsStrictlySignRegular} := by
  refine ⟨image_swapBottomRowLin_isSignRegular, fun hssr ↦ ?_⟩
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hmem : swapBottomRowLin A₀ ∈ swapBottomRowLin '' {A | A.IsStrictlySignRegular} :=
    ⟨A₀, isStrictlySignRegular_altFinTwo, rfl⟩
  rw [hssr] at hmem
  have hdet0 : (swapBottomRowLin A₀).det = 0 := by
    rw [det_fin_two]
    norm_num [A₀, swapBottomRowLin_apply]
  exact det_ne_zero_of_isStrictlySignRegular_finTwo hmem hdet0

/-- Concrete non-identity linear preserver of `2 × 2` strictly sign-regular matrices combining
negation, positive two-sided diagonal scaling, row exchange, and transposition. -/
theorem neg_diagEquivLin_leftExchange_transpose_preserves_ssr_finTwo :
    let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      -(diagEquivLin ![2, 5] ![3, 7] ∘ₗ leftExchangeLin 2 2 ∘ₗ castTransposeLin rfl)
    L ≠ LinearMap.id ∧
      IsCompOf ssrPreserverGenFinTwo L ∧
      L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} := by
  intro L
  have hcomp : IsCompOf ssrPreserverGenFinTwo L := by
    have hL_eq : L = (-LinearMap.id).comp
        ((diagEquivLin ![2, 5] ![3, 7]).comp
          ((leftExchangeLin 2 2).comp (castTransposeLin rfl))) := by
      ext A i j; simp [L]
    rw [hL_eq]
    have hd₁ : ∀ i : Fin 2, 0 < (![2, 5] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
    have hd₂ : ∀ j : Fin 2, 0 < (![3, 7] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
    exact (IsCompOf.single (by simp)).comp
      ((IsCompOf.single (Or.inl ⟨![2, 5], ![3, 7], hd₁, hd₂, rfl⟩)).comp
        ((IsCompOf.single (by simp)).comp
          (IsCompOf.single (by simp))))
  have hne : L ≠ LinearMap.id := by
    intro hid
    have hval := congrFun (congrFun (LinearMap.congr_fun hid 1) 0) 0
    norm_num [L] at hval
  exact ⟨hne, hcomp, (preserves_isStrictlySignRegular_finTwo_iff L).mpr hcomp⟩

/-- Concrete non-identity intended-domain preserver witness for `min m n = 1` on `3 × 1` real
matrices using a non-exchange `3 × 3` row permutation (`Equiv.swap 0 1`) and positive scaling. -/
theorem exists_nontrivial_sr1Preserver_min_eq_one :
    ∃ L : Matrix (Fin 3) (Fin 1) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 1) ℝ,
      L ≠ LinearMap.id ∧
        (∀ d₁ d₂, L ≠ diagEquivLin d₁ d₂) ∧
        IsCompOf (sr1PreserverGenMinOne 3 1) L ∧
        L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} ∧
        L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let d₁ : Fin 3 → ℝ := ![2, 3, 5]
  let d₂ : Fin 1 → ℝ := ![7]
  let L : Matrix (Fin 3) (Fin 1) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 1) ℝ :=
    (diagEquivLin d₁ d₂).comp (leftPermLin 1 σ)
  have hd₁ : ∀ i : Fin 3, 0 < d₁ i := fun i ↦ by fin_cases i <;> norm_num [d₁]
  have hd₂ : ∀ j : Fin 1, 0 < d₂ j := fun j ↦ by fin_cases j; norm_num [d₂]
  have hcomp : IsCompOf (sr1PreserverGenMinOne 3 1) L :=
    (IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)).comp
      (IsCompOf.single (Or.inr (Or.inr (Or.inl ⟨σ, rfl⟩))))
  have htfae := preserves_isSignRegular_of_min_eq_one_tfae (m := 3) (n := 1)
    (by decide) (by decide) (by decide) L
  have hne_id : L ≠ LinearMap.id := by
    intro hid
    have hval := congrFun (congrFun (LinearMap.congr_fun hid (Matrix.single 1 0 1)) 0) 0
    simp [L, d₁, d₂, σ] at hval
  have hne_diag : ∀ u₁ u₂, L ≠ diagEquivLin u₁ u₂ := by
    intro u₁ u₂ heq
    have hval := congrFun (congrFun (LinearMap.congr_fun heq (Matrix.single 1 0 1)) 0) 0
    simp [L, d₁, d₂, σ] at hval
  exact ⟨L, hne_id, hne_diag, hcomp, (htfae.out 5 1).mp hcomp, (htfae.out 5 3).mp hcomp⟩

end SeparationAndNonVacuity

end Papers.arxiv_2408_02428
