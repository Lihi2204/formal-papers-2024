module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cyclic subgroups of GL$(2, q)$",
   arXiv:2409.07244 (v1), https://arxiv.org/abs/2409.07244v1,
   DOI: https://doi.org/10.1080/00927872.2023.2179634.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index

/-!
# Diagonal Pair Helpers and the Monomial Subgroup $M(2, F)$

This module builds on `TauCeti.diagonalTorus`, `TauCeti.diagGL`, and `TauCeti.permutationGL` to
provide two-dimensional diagonal-pair API and the monomial subgroup $M(2, F) = D(2, F) \rtimes S_2$
inside $\mathrm{GL}(2, F)$ over a field $F$:

1. Two-coordinate helpers for `TauCeti.diagGL ![d₁, d₂]` inside `TauCeti.diagonalTorus F 2`
   (multiplication, inversion, powers, injectivity, and order $\mathrm{lcm}(o(d_1), o(d_2))$).
2. The coordinate-swap matrix `swapGL`, the permutation action `permActDiagonalTorus` on
   `TauCeti.diagonalTorus F 2`, the monomial subgroup `monomialSubgroup`, its identification with
   `Subgroup.normalizer (TauCeti.diagonalTorus F 2 : Set (GL (Fin 2) F))` when `Fˣ` is nontrivial,
   the internal complement decomposition $M(2, F) = D(2, F) \langle a \rangle$, the semidirect
   product isomorphism $D(2, F) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2) \simeq^* M(2, F)$, index
   $[M(2, F) : D(2, F)] = 2$, and finite-field cardinality $|M(2, F)| = 2 (|F| - 1)^2$.

## Main declarations

* `Papers.arxiv_2409_07244.orderOf_diagGL_pair`: multiplicative order of
  `TauCeti.diagGL ![d₁, d₂]`.
* `Papers.arxiv_2409_07244.mem_diagonalTorus_two_iff_exists_diagGL`: characterization of
  $D(2, F)$ via `TauCeti.diagGL ![d₁, d₂]`.
* `Papers.arxiv_2409_07244.swapGL`: coordinate-swap matrix
  `TauCeti.permutationGL (k := F) (Equiv.swap 0 1)`.
* `Papers.arxiv_2409_07244.monomialSubgroup`: subgroup
  $M(2, F) \le \mathrm{GL}(\mathrm{Fin}\,2, F)$.
* `Papers.arxiv_2409_07244.monomialSemidirectMulEquiv`: semidirect product isomorphism
  $D(2, F) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2) \simeq^* M(2, F)$.
* `Papers.arxiv_2409_07244.index_diagonalTorus_in_monomialSubgroup`: index
  $[M(2, F) : D(2, F)] = 2$.
* `Papers.arxiv_2409_07244.card_monomialSubgroup`: finite-field cardinality of $M(2, F)$.

## Source correspondence

* `main.tex` (`arXiv:2409.07244v1`), Section 1, lines 224 and
  244–248 ($D(2, q)$, $\mathrm{dia}(d_1, d_2)$, and
  $M(2, q) = D(2, q) \rtimes S_2 = D(2, q) \rtimes \langle a \rangle$).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_07244

open Matrix

/-! ### Two-coordinate helpers for `TauCeti.diagGL` and `TauCeti.diagonalTorus` -/

section DiagGLTwo

variable {F : Type*} [Field F]

/-- Top-left diagonal entry of `TauCeti.diagGL ![d₁, d₂]`. -/
theorem diagGL_pair_val_zero_zero (d₁ d₂ : Fˣ) :
    (TauCeti.diagGL ![d₁, d₂] : GL (Fin 2) F).val 0 0 = d₁.val := by
  simp [TauCeti.diagGL_apply]

/-- Bottom-right diagonal entry of `TauCeti.diagGL ![d₁, d₂]`. -/
theorem diagGL_pair_val_one_one (d₁ d₂ : Fˣ) :
    (TauCeti.diagGL ![d₁, d₂] : GL (Fin 2) F).val 1 1 = d₂.val := by
  simp [TauCeti.diagGL_apply]

/-- Upper-right entry of `TauCeti.diagGL ![d₁, d₂]` vanishes. -/
theorem diagGL_pair_val_zero_one (d₁ d₂ : Fˣ) :
    (TauCeti.diagGL ![d₁, d₂] : GL (Fin 2) F).val 0 1 = 0 := by
  simp [TauCeti.diagGL_apply]

/-- Lower-left entry of `TauCeti.diagGL ![d₁, d₂]` vanishes. -/
theorem diagGL_pair_val_one_zero (d₁ d₂ : Fˣ) :
    (TauCeti.diagGL ![d₁, d₂] : GL (Fin 2) F).val 1 0 = 0 := by
  simp [TauCeti.diagGL_apply]

@[simp]
theorem diagGL_pair_one_one :
    TauCeti.diagGL ![(1 : Fˣ), (1 : Fˣ)] = 1 := by
  have h : ![(1 : Fˣ), (1 : Fˣ)] = (1 : Fin 2 → Fˣ) := by
    ext i
    fin_cases i <;> rfl
  rw [h, map_one]

@[simp]
theorem diagGL_pair_mul (d₁ d₂ e₁ e₂ : Fˣ) :
    TauCeti.diagGL ![d₁, d₂] * TauCeti.diagGL ![e₁, e₂] =
      TauCeti.diagGL ![d₁ * e₁, d₂ * e₂] := by
  rw [← map_mul]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
theorem diagGL_pair_inv (d₁ d₂ : Fˣ) :
    (TauCeti.diagGL ![d₁, d₂])⁻¹ = TauCeti.diagGL ![d₁⁻¹, d₂⁻¹] := by
  rw [← map_inv]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
theorem diagGL_pair_pow (d₁ d₂ : Fˣ) (n : ℕ) :
    TauCeti.diagGL ![d₁, d₂] ^ n = TauCeti.diagGL ![d₁ ^ n, d₂ ^ n] := by
  rw [← map_pow]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
theorem diagGL_pair_zpow (d₁ d₂ : Fˣ) (z : ℤ) :
    TauCeti.diagGL ![d₁, d₂] ^ z = TauCeti.diagGL ![d₁ ^ z, d₂ ^ z] := by
  rw [← map_zpow]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
theorem diagGL_pair_inj {d₁ d₂ e₁ e₂ : Fˣ} :
    TauCeti.diagGL ![d₁, d₂] = TauCeti.diagGL ![e₁, e₂] ↔ d₁ = e₁ ∧ d₂ = e₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have hfun := TauCeti.diagGL_injective h
  exact ⟨congrFun hfun 0, congrFun hfun 1⟩

/-- Every $2 \times 2$ diagonal unit matrix `TauCeti.diagGL ![d₁, d₂]` belongs to
`TauCeti.diagonalTorus F 2`. -/
theorem diagGL_pair_mem_diagonalTorus (d₁ d₂ : Fˣ) :
    TauCeti.diagGL ![d₁, d₂] ∈ TauCeti.diagonalTorus F 2 := by
  exact TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨![d₁, d₂], rfl⟩

/-- An element of $\mathrm{GL}(\mathrm{Fin}\,2, F)$ lies in `TauCeti.diagonalTorus F 2` if and
only if it equals `TauCeti.diagGL ![d₁, d₂]` for some units $d_1, d_2 \in F^\times$. -/
theorem mem_diagonalTorus_two_iff_exists_diagGL {g : GL (Fin 2) F} :
    g ∈ TauCeti.diagonalTorus F 2 ↔ ∃ d₁ d₂ : Fˣ, g = TauCeti.diagGL ![d₁, d₂] := by
  rw [TauCeti.mem_diagonalTorus_iff_exists_diagGL]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t 0, t 1, ?_⟩, fun ⟨d₁, d₂, h⟩ ↦ ⟨![d₁, d₂], h.symm⟩⟩
  rw [← ht]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The multiplicative order of `TauCeti.diagGL ![d₁, d₂]` in $\mathrm{GL}(\mathrm{Fin}\,2, F)$ is
the least common multiple of the orders of $d_1$ and $d_2$. -/
theorem orderOf_diagGL_pair (d₁ d₂ : Fˣ) :
    orderOf (TauCeti.diagGL ![d₁, d₂]) = Nat.lcm (orderOf d₁) (orderOf d₂) := by
  rw [orderOf_injective (TauCeti.diagGL (k := F) (ι := Fin 2)) TauCeti.diagGL_injective]
  let e : (Fin 2 → Fˣ) ≃* Fˣ × Fˣ :=
    { toFun := fun t ↦ (t 0, t 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun t ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  rw [← orderOf_injective e.toMonoidHom e.injective ![d₁, d₂]]
  exact Prod.orderOf_mk

end DiagGLTwo

/-- Over a finite field $F$, `TauCeti.diagonalTorus F 2` has strictly positive cardinality. -/
theorem card_diagonalTorus_pos (F : Type*) [Field F] [Finite F] :
    0 < Nat.card (TauCeti.diagonalTorus F 2) := by
  rw [TauCeti.natCard_diagonalTorus]
  exact pow_pos (Nat.sub_pos_of_lt Finite.one_lt_card) 2

/-! ### Coordinate-swap matrix $a$ and the monomial subgroup $M(2, F)$ -/

/-- The coordinate-swap matrix $a = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in
$\mathrm{GL}(\mathrm{Fin}\,2, F)$, defined via `TauCeti.permutationGL`. -/
def swapGL (F : Type*) [Field F] : GL (Fin 2) F :=
  TauCeti.permutationGL (k := F) (Equiv.swap 0 1)

/-- Definition of `swapGL F` as `TauCeti.permutationGL (k := F) (Equiv.swap 0 1)`. -/
theorem swapGL_def (F : Type*) [Field F] :
    swapGL F = TauCeti.permutationGL (k := F) (Equiv.swap 0 1) := by
  rfl

@[simp]
theorem swapGL_val_zero_zero {F : Type*} [Field F] : (swapGL F).val 0 0 = 0 := by
  rw [swapGL_def]
  change ((TauCeti.permutationGL (k := F) (Equiv.swap 0 1) : GL (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F) 0 0 = 0
  rw [TauCeti.permutationGL_coe]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

@[simp]
theorem swapGL_val_zero_one {F : Type*} [Field F] : (swapGL F).val 0 1 = 1 := by
  rw [swapGL_def]
  change ((TauCeti.permutationGL (k := F) (Equiv.swap 0 1) : GL (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F) 0 1 = 1
  rw [TauCeti.permutationGL_coe]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

@[simp]
theorem swapGL_val_one_zero {F : Type*} [Field F] : (swapGL F).val 1 0 = 1 := by
  rw [swapGL_def]
  change ((TauCeti.permutationGL (k := F) (Equiv.swap 0 1) : GL (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F) 1 0 = 1
  rw [TauCeti.permutationGL_coe]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

@[simp]
theorem swapGL_val_one_one {F : Type*} [Field F] : (swapGL F).val 1 1 = 0 := by
  rw [swapGL_def]
  change ((TauCeti.permutationGL (k := F) (Equiv.swap 0 1) : GL (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F) 1 1 = 0
  rw [TauCeti.permutationGL_coe]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

@[simp]
theorem swapGL_mul_self (F : Type*) [Field F] : swapGL F * swapGL F = 1 := by
  rw [swapGL_def, ← map_mul, Equiv.swap_mul_self, map_one]

@[simp]
theorem swapGL_sq (F : Type*) [Field F] : swapGL F ^ 2 = 1 := by
  rw [sq, swapGL_mul_self]

@[simp]
theorem swapGL_inv (F : Type*) [Field F] : (swapGL F)⁻¹ = swapGL F := by
  rw [swapGL_def, ← map_inv, Equiv.swap_inv]

@[simp]
theorem swapGL_mul_diagGL_pair_mul_swapGL {F : Type*} [Field F] (d₁ d₂ : Fˣ) :
    swapGL F * TauCeti.diagGL ![d₁, d₂] * swapGL F = TauCeti.diagGL ![d₂, d₁] := by
  rw [swapGL_def]
  conv_lhs =>
    arg 2
    rw [← swapGL_def, ← swapGL_inv, swapGL_def]
  rw [TauCeti.permutationGL_mul_diagGL_mul_inv]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Conjugating `TauCeti.diagGL ![d₁, d₂]` by `swapGL F` swaps its diagonal entries. -/
theorem swapGL_mul_diagGL_pair_mul_swapGL_inv {F : Type*} [Field F] (d₁ d₂ : Fˣ) :
    swapGL F * TauCeti.diagGL ![d₁, d₂] * (swapGL F)⁻¹ = TauCeti.diagGL ![d₂, d₁] := by
  rw [swapGL_inv, swapGL_mul_diagGL_pair_mul_swapGL]

private theorem perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0
  · refine Or.inl (Equiv.ext fun i ↦ ?_)
    fin_cases i
    · exact h0
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      generalize hy : σ 1 = y at hne
      fin_cases y
      · exact (hne rfl).elim
      · exact hy
  · refine Or.inr (Equiv.ext fun i ↦ ?_)
    have h01 : σ 0 = 1 := by
      generalize hx : σ 0 = x at h0 ⊢
      fin_cases x
      · exact (h0 rfl).elim
      · rfl
    fin_cases i
    · exact h01
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h01] at hne
      generalize hy : σ 1 = y at hne
      fin_cases y
      · exact hy
      · exact (hne rfl).elim

/-- Conjugation action of $\mathrm{Perm}(\mathrm{Fin}\,2)$ on `TauCeti.diagonalTorus F 2` via
`TauCeti.permutationGL`. -/
def permActDiagonalTorus (F : Type*) [Field F] :
    Equiv.Perm (Fin 2) →* MulAut (TauCeti.diagonalTorus F 2) where
  toFun σ :=
    { toFun := fun d ↦
        ⟨TauCeti.permutationGL (k := F) σ * d.1 * (TauCeti.permutationGL (k := F) σ)⁻¹, by
          have hmem := TauCeti.permutationGL_mem_normalizer (k := F) (n := 2) σ
          exact (Subgroup.mem_normalizer_iff.mp hmem d.1).mp d.2⟩
      invFun := fun d ↦
        ⟨TauCeti.permutationGL (k := F) σ⁻¹ * d.1 * (TauCeti.permutationGL (k := F) σ⁻¹)⁻¹, by
          have hmem := TauCeti.permutationGL_mem_normalizer (k := F) (n := 2) σ⁻¹
          exact (Subgroup.mem_normalizer_iff.mp hmem d.1).mp d.2⟩
      left_inv := fun d ↦ by ext : 1; simp [mul_assoc]
      right_inv := fun d ↦ by ext : 1; simp [mul_assoc]
      map_mul' := fun d₁ d₂ ↦ by ext : 1; simp [mul_assoc] }
  map_one' := by ext d : 2; simp
  map_mul' σ τ := by ext d : 2; simp [mul_assoc]

@[simp]
theorem permActDiagonalTorus_apply_coe {F : Type*} [Field F] (σ : Equiv.Perm (Fin 2))
    (d : TauCeti.diagonalTorus F 2) :
    (permActDiagonalTorus F σ d : GL (Fin 2) F) =
      TauCeti.permutationGL (k := F) σ * d.1 * (TauCeti.permutationGL (k := F) σ)⁻¹ := by
  rfl

/-- Canonical homomorphism from the semidirect product
`TauCeti.diagonalTorus F 2 ⋊ Equiv.Perm (Fin 2)` into $\mathrm{GL}(\mathrm{Fin}\,2, F)$. -/
def monomialLiftHom (F : Type*) [Field F] :
    TauCeti.diagonalTorus F 2 ⋊[permActDiagonalTorus F] Equiv.Perm (Fin 2) →* GL (Fin 2) F :=
  SemidirectProduct.lift
    (TauCeti.diagonalTorus F 2).subtype
    (TauCeti.permutationGL (k := F) (ι := Fin 2))
    (fun σ ↦ by ext d : 2; rfl)

@[simp]
theorem monomialLiftHom_apply {F : Type*} [Field F]
    (x : TauCeti.diagonalTorus F 2 ⋊[permActDiagonalTorus F] Equiv.Perm (Fin 2)) :
    monomialLiftHom F x = x.left.1 * TauCeti.permutationGL (k := F) x.right := by
  rfl

/-- The subgroup $M(2, F) = D(2, F) \rtimes S_2$ of invertible $2 \times 2$ monomial matrices over a
field $F$, realized as the image of `monomialLiftHom F`. -/
def monomialSubgroup (F : Type*) [Field F] : Subgroup (GL (Fin 2) F) :=
  (monomialLiftHom F).range

/-- Membership in `monomialSubgroup F` in terms of `TauCeti.diagGL` and
`TauCeti.permutationGL`. -/
theorem mem_monomialSubgroup_iff_exists {F : Type*} [Field F] {g : GL (Fin 2) F} :
    g ∈ monomialSubgroup F ↔
      ∃ d : Fin 2 → Fˣ, ∃ σ : Equiv.Perm (Fin 2),
        g = TauCeti.diagGL d * TauCeti.permutationGL (k := F) σ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨d, σ⟩, rfl⟩
    obtain ⟨t, ht⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp d.2
    exact ⟨t, σ, by rw [monomialLiftHom_apply, ht]⟩
  · rintro ⟨t, σ, rfl⟩
    refine ⟨⟨⟨TauCeti.diagGL t, TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t, rfl⟩⟩, σ⟩,
      ?_⟩
    rfl

/-- The diagonal torus $D(2, F)$ is contained in the monomial subgroup $M(2, F)$. -/
theorem diagonalTorus_le_monomialSubgroup (F : Type*) [Field F] :
    TauCeti.diagonalTorus F 2 ≤ monomialSubgroup F := by
  intro d hd
  exact ⟨SemidirectProduct.inl ⟨d, hd⟩, by simp⟩

/-- The coordinate-swap matrix $a$ belongs to $M(2, F)$. -/
theorem swapGL_mem_monomialSubgroup (F : Type*) [Field F] :
    swapGL F ∈ monomialSubgroup F := by
  exact ⟨SemidirectProduct.inr (Equiv.swap 0 1), by simp [swapGL_def]⟩

/-- An element of $\mathrm{GL}(\mathrm{Fin}\,2, F)$ lies in $M(2, F)$ if and only if it belongs to
$D(2, F)$ or to the coset $D(2, F) \cdot a$. -/
theorem mem_monomialSubgroup_iff_diag_or_mul_swap {F : Type*} [Field F] {g : GL (Fin 2) F} :
    g ∈ monomialSubgroup F ↔
      g ∈ TauCeti.diagonalTorus F 2 ∨
        ∃ d ∈ TauCeti.diagonalTorus F 2, g = d * swapGL F := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rcases hg with ⟨⟨d, σ⟩, rfl⟩
    rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
    · exact Or.inl (by simp [d.2])
    · exact Or.inr ⟨d.1, d.2, by simp [swapGL_def]⟩
  · rintro (hg | ⟨d, hd, rfl⟩)
    · exact diagonalTorus_le_monomialSubgroup F hg
    · exact (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F hd)
        (swapGL_mem_monomialSubgroup F)

/-- Entrywise characterization of `monomialSubgroup F`: an invertible $2 \times 2$ matrix is
monomial iff either its off-diagonal entries vanish or its diagonal entries vanish. -/
theorem mem_monomialSubgroup_iff {F : Type*} [Field F] {g : GL (Fin 2) F} :
    g ∈ monomialSubgroup F ↔
      (g.val 0 1 = 0 ∧ g.val 1 0 = 0) ∨ (g.val 0 0 = 0 ∧ g.val 1 1 = 0) := by
  refine ⟨fun hg ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_monomialSubgroup_iff_diag_or_mul_swap.mp hg with hd | ⟨d, hd, rfl⟩
    · have hdiag := TauCeti.mem_diagonalTorus_iff.mp hd
      exact Or.inl ⟨hdiag (by decide), hdiag (by decide)⟩
    · obtain ⟨d₁, d₂, rfl⟩ := mem_diagonalTorus_two_iff_exists_diagGL.mp hd
      refine Or.inr ⟨?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · exact diagonalTorus_le_monomialSubgroup F <|
        TauCeti.mem_diagonalTorus_iff.mpr fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all
    · have hswap : g * swapGL F ∈ TauCeti.diagonalTorus F 2 := by
        refine TauCeti.mem_diagonalTorus_iff.mpr fun i j hij ↦ ?_
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h00]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
        · exact absurd rfl hij
      exact mem_monomialSubgroup_iff_diag_or_mul_swap.mpr <|
        Or.inr ⟨g * swapGL F, hswap, by rw [mul_assoc, swapGL_mul_self, mul_one]⟩

/-- When $F^\times$ is nontrivial, `monomialSubgroup F` coincides with the normalizer of
`TauCeti.diagonalTorus F 2` in $\mathrm{GL}(\mathrm{Fin}\,2, F)$. -/
theorem monomialSubgroup_eq_normalizer_diagonalTorus (F : Type*) [Field F] [Nontrivial Fˣ] :
    monomialSubgroup F =
      Subgroup.normalizer (TauCeti.diagonalTorus F 2 : Set (GL (Fin 2) F)) := by
  ext g
  rw [mem_monomialSubgroup_iff_exists, TauCeti.mem_normalizer_diagonalTorus_iff_exists]

/-- The coordinate-swap matrix $a$ does not belong to `TauCeti.diagonalTorus F 2`. -/
theorem not_mem_diagonalTorus_swapGL (F : Type*) [Field F] :
    swapGL F ∉ TauCeti.diagonalTorus F 2 := by
  intro h
  have hdiag : (swapGL F).val 0 1 = 0 :=
    TauCeti.mem_diagonalTorus_iff.mp h (by decide : (0 : Fin 2) ≠ 1)
  exact one_ne_zero (swapGL_val_zero_one.symm.trans hdiag)

/-- For every $d \in D(2, F)$, the anti-diagonal coset element $d \cdot a$ does not belong to
`TauCeti.diagonalTorus F 2`. -/
theorem diagonalTorus_mul_swap_disjoint {F : Type*} [Field F] {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) : d * swapGL F ∉ TauCeti.diagonalTorus F 2 := by
  intro h
  have hswap : swapGL F ∈ TauCeti.diagonalTorus F 2 := by
    have hmul := (TauCeti.diagonalTorus F 2).mul_mem ((TauCeti.diagonalTorus F 2).inv_mem hd) h
    rwa [inv_mul_cancel_left] at hmul
  exact not_mem_diagonalTorus_swapGL F hswap

/-- The cyclic subgroup generated by `swapGL F` consists precisely of `1` and `swapGL F`. -/
theorem mem_zpowers_swapGL_iff {F : Type*} [Field F] {g : GL (Fin 2) F} :
    g ∈ Subgroup.zpowers (swapGL F) ↔ g = 1 ∨ g = swapGL F := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    change swapGL F ^ z = 1 ∨ swapGL F ^ z = swapGL F
    have hz : z = 2 * (z / 2) + z % 2 := by omega
    have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rw [hz, _root_.zpow_add, _root_.zpow_mul, zpow_two, swapGL_mul_self, _root_.one_zpow, one_mul]
    rcases hmod with h0 | h1
    · rw [h0, _root_.zpow_zero]
      exact Or.inl rfl
    · rw [h1, _root_.zpow_one]
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- Conjugating an element of $D(2, F)$ by any element of $M(2, F)$ yields an element of
$D(2, F)$. -/
theorem conj_mem_diagonalTorus_of_mem_monomialSubgroup {F : Type*} [Field F]
    {g n : GL (Fin 2) F} (hg : g ∈ monomialSubgroup F) (hn : n ∈ TauCeti.diagonalTorus F 2) :
    g * n * g⁻¹ ∈ TauCeti.diagonalTorus F 2 := by
  obtain ⟨t, ht⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hn
  obtain ⟨d, σ, rfl⟩ := mem_monomialSubgroup_iff_exists.mp hg
  rw [← ht, TauCeti.diagGL_mul_permutationGL_mul_diagGL_mul_inv]
  exact TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩

/-- The diagonal torus $D(2, F)$ is normal in the monomial subgroup $M(2, F)$. -/
instance instNormalDiagonalTorusOfMonomialSubgroup (F : Type*) [Field F] :
    ((TauCeti.diagonalTorus F 2).subgroupOf (monomialSubgroup F)).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact conj_mem_diagonalTorus_of_mem_monomialSubgroup g.2 hn

/-- Inside $M(2, F)$, the diagonal torus $D(2, F)$ and the cyclic subgroup $\langle a \rangle$
generated by `swapGL F` are complementary subgroups. -/
theorem isComplement'_diagonalTorus_swapGL (F : Type*) [Field F] :
    Subgroup.IsComplement'
      ((TauCeti.diagonalTorus F 2).subgroupOf (monomialSubgroup F))
      ((Subgroup.zpowers (swapGL F)).subgroupOf (monomialSubgroup F)) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨d₁, hd₁⟩, ⟨a₁, ha₁⟩⟩ ⟨⟨d₂, hd₂⟩, ⟨a₂, ha₂⟩⟩ h
    have hval : d₁.1 * a₁.1 = d₂.1 * a₂.1 := congrArg Subtype.val h
    have hd₁' : d₁.1 ∈ TauCeti.diagonalTorus F 2 := hd₁
    have hd₂' : d₂.1 ∈ TauCeti.diagonalTorus F 2 := hd₂
    have ha₁' : a₁.1 ∈ Subgroup.zpowers (swapGL F) := ha₁
    have ha₂' : a₂.1 ∈ Subgroup.zpowers (swapGL F) := ha₂
    rcases mem_zpowers_swapGL_iff.mp ha₁' with ha₁_eq | ha₁_eq <;>
      rcases mem_zpowers_swapGL_iff.mp ha₂' with ha₂_eq | ha₂_eq
    · rw [ha₁_eq, ha₂_eq, mul_one, mul_one] at hval
      exact Prod.ext (Subtype.ext (Subtype.ext hval))
        (Subtype.ext (Subtype.ext (ha₁_eq.trans ha₂_eq.symm)))
    · exfalso
      rw [ha₁_eq, ha₂_eq, mul_one] at hval
      exact diagonalTorus_mul_swap_disjoint hd₂' (hval ▸ hd₁')
    · exfalso
      rw [ha₁_eq, ha₂_eq, mul_one] at hval
      exact diagonalTorus_mul_swap_disjoint hd₁' (hval.symm ▸ hd₂')
    · rw [ha₁_eq, ha₂_eq] at hval
      exact Prod.ext (Subtype.ext (Subtype.ext (mul_right_cancel hval)))
        (Subtype.ext (Subtype.ext (ha₁_eq.trans ha₂_eq.symm)))
  · intro m
    rcases mem_monomialSubgroup_iff_diag_or_mul_swap.mp m.2 with hm | ⟨d, hd, hm_eq⟩
    · refine ⟨(⟨m, hm⟩, 1), by simp⟩
    · refine ⟨(⟨⟨d, diagonalTorus_le_monomialSubgroup F hd⟩, hd⟩,
        ⟨⟨swapGL F, swapGL_mem_monomialSubgroup F⟩, Subgroup.mem_zpowers (swapGL F)⟩), ?_⟩
      ext : 1
      exact hm_eq.symm

/-- Injectivity of `monomialLiftHom F`. -/
theorem monomialLiftHom_injective (F : Type*) [Field F] :
    Function.Injective (monomialLiftHom F) := by
  intro ⟨d₁, σ₁⟩ ⟨d₂, σ₂⟩ h
  have hval : d₁.1 * TauCeti.permutationGL (k := F) σ₁ =
      d₂.1 * TauCeti.permutationGL (k := F) σ₂ := h
  rcases perm_fin_two_eq_one_or_swap σ₁ with rfl | rfl <;>
    rcases perm_fin_two_eq_one_or_swap σ₂ with rfl | rfl
  · simp only [map_one, mul_one] at hval
    exact SemidirectProduct.ext (Subtype.ext hval) rfl
  · exfalso
    rw [map_one, mul_one, ← swapGL_def] at hval
    exact diagonalTorus_mul_swap_disjoint d₂.2 (hval ▸ d₁.2)
  · exfalso
    rw [map_one, mul_one, ← swapGL_def] at hval
    exact diagonalTorus_mul_swap_disjoint d₁.2 (hval.symm ▸ d₂.2)
  · exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel hval)) rfl

/-- Explicit semidirect product isomorphism
$D(2, F) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2) \simeq^* M(2, F)$. -/
noncomputable def monomialSemidirectMulEquiv (F : Type*) [Field F] :
    TauCeti.diagonalTorus F 2 ⋊[permActDiagonalTorus F] Equiv.Perm (Fin 2) ≃*
      monomialSubgroup F :=
  MonoidHom.ofInjective (monomialLiftHom_injective F)

@[simp]
theorem monomialSemidirectMulEquiv_apply_coe {F : Type*} [Field F]
    (x : TauCeti.diagonalTorus F 2 ⋊[permActDiagonalTorus F] Equiv.Perm (Fin 2)) :
    (monomialSemidirectMulEquiv F x : GL (Fin 2) F) =
      x.left.1 * TauCeti.permutationGL (k := F) x.right := by
  exact MonoidHom.ofInjective_apply (monomialLiftHom_injective F)

/-- The monomial subgroup $M(2, F)$ decomposes as the disjoint union of $D(2, F)$ and the coset
$D(2, F) \cdot a$, parameterized bijectively by `TauCeti.diagonalTorus F 2 × Bool`. -/
noncomputable def monomialCosetEquiv (F : Type*) [Field F] :
    TauCeti.diagonalTorus F 2 × Bool ≃ monomialSubgroup F := by
  classical
  exact
    { toFun := fun p ↦
        if p.2 then
          ⟨p.1.1 * swapGL F,
            (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F p.1.2)
              (swapGL_mem_monomialSubgroup F)⟩
        else
          ⟨p.1.1, diagonalTorus_le_monomialSubgroup F p.1.2⟩
      invFun := fun m ↦
        if hm : m.1 ∈ TauCeti.diagonalTorus F 2 then
          (⟨m.1, hm⟩, false)
        else
          (⟨m.1 * swapGL F, by
            rcases mem_monomialSubgroup_iff_diag_or_mul_swap.mp m.2 with h | ⟨d, hd, h_eq⟩
            · exact (hm h).elim
            · rw [h_eq, mul_assoc, swapGL_mul_self, mul_one]
              exact hd⟩, true)
      left_inv := by
        rintro ⟨d, b⟩
        cases b
        · simp [d.2]
        · have hnot : d.1 * swapGL F ∉ TauCeti.diagonalTorus F 2 :=
            diagonalTorus_mul_swap_disjoint d.2
          simp [hnot, mul_assoc]
      right_inv := fun m ↦ by
        by_cases hm : m.1 ∈ TauCeti.diagonalTorus F 2
        · simp [hm]
        · simp [hm, mul_assoc] }

@[simp]
theorem monomialCosetEquiv_false {F : Type*} [Field F] (d : TauCeti.diagonalTorus F 2) :
    (monomialCosetEquiv F (d, false) : GL (Fin 2) F) = d.1 := by
  rfl

@[simp]
theorem monomialCosetEquiv_true {F : Type*} [Field F] (d : TauCeti.diagonalTorus F 2) :
    (monomialCosetEquiv F (d, true) : GL (Fin 2) F) = d.1 * swapGL F := by
  rfl

/-- The index of $D(2, F)$ inside $M(2, F)$ is $2$ over any field $F$. -/
theorem index_diagonalTorus_in_monomialSubgroup (F : Type*) [Field F] :
    ((TauCeti.diagonalTorus F 2).subgroupOf (monomialSubgroup F)).index = 2 := by
  rw [(isComplement'_diagonalTorus_swapGL F).symm.index_eq_card]
  let A := (Subgroup.zpowers (swapGL F)).subgroupOf (monomialSubgroup F)
  have hbij : Function.Bijective (fun b : Bool ↦
      if b then (⟨⟨swapGL F, swapGL_mem_monomialSubgroup F⟩, Subgroup.mem_zpowers (swapGL F)⟩ : A)
      else (1 : A)) := by
    refine ⟨fun b₁ b₂ hb ↦ ?_, fun ⟨⟨g, _⟩, hg_zpow⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h1 : (1 : GL (Fin 2) F) = swapGL F := congrArg (fun x : A ↦ x.1.1) hb
        have h00 : (1 : GL (Fin 2) F).val 0 0 = (swapGL F).val 0 0 :=
          congrArg (fun M : GL (Fin 2) F ↦ M.val 0 0) h1
        rw [swapGL_val_zero_zero] at h00
        exact one_ne_zero h00
      · exfalso
        have h1 : swapGL F = (1 : GL (Fin 2) F) := congrArg (fun x : A ↦ x.1.1) hb
        have h00 : (swapGL F).val 0 0 = (1 : GL (Fin 2) F).val 0 0 :=
          congrArg (fun M : GL (Fin 2) F ↦ M.val 0 0) h1
        rw [swapGL_val_zero_zero] at h00
        exact one_ne_zero h00.symm
      · rfl
    · rcases mem_zpowers_swapGL_iff.mp hg_zpow with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), hbool]

/-- Over any field $F$, the monomial subgroup $M(2, F)$ has cardinality $2 (|F| - 1)^2$ (with
both sides $0$ if $F$ is infinite). -/
theorem card_monomialSubgroup (F : Type*) [Field F] :
    Nat.card (monomialSubgroup F) = 2 * (Nat.card F - 1) ^ 2 := by
  rw [Nat.card_congr (monomialSemidirectMulEquiv F).symm.toEquiv, SemidirectProduct.card,
    TauCeti.natCard_diagonalTorus]
  have hperm : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hperm, mul_comm]

end Papers.arxiv_2409_07244
