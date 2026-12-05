/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Anti-Diagonal Matrix Slices, Lower-Left Corner Minors, and Triangular Transformations

This module formalizes the matrix-theoretic and rational-function foundations for equidimensional
quiver $U$-invariants following A. N. Panov, *Equidimensional quiver representations and their
$U$-invariants* (`arXiv:2405.07254`):

1. **Entry Precedence Order (`Matrix.EntryPrec`)**: the strict total well-founded order $\prec$ on
   matrix index pairs `Fin n × Fin n` comparing columns left-to-right and rows bottom-to-top within
   each column.
2. **Anti-Diagonal and Anti-Triangular Subspaces**: the predicates `Matrix.IsAntiDiag`,
   `Matrix.IsUpperAntiTriangular`, and `Matrix.IsLowerAntiTriangular`, the corresponding submodules
   `Matrix.antiDiagSubmodule` ($\Lambda(n)$), `Matrix.upperAntiTriangularSubmodule`
   ($\mathcal{S}^+(n)$), and `Matrix.lowerAntiTriangularSubmodule` ($\mathcal{S}^-(n)$), their
   intersection $\mathcal{S}^+(n) \cap \mathcal{S}^-(n) = \Lambda(n)$, one-sided stability under
   upper-triangular and upper-unitriangular multiplication, and the anti-diagonal unit matrix
   `Matrix.antiDiagOne`.
3. **Lower-Left Corner Minors (`Matrix.lowerLeftMinor`)**: the $(n - k) \times (n - k)$ lower-left
   submatrices `Matrix.lowerLeftSubmatrix` and minors $D_k(X)$ (`Matrix.lowerLeftMinor`), boundary
   evaluations $D_1(X) = \det X$ and $D_n(X) = x_{n,1}$, ring-homomorphism naturality, left and
   right $\mathrm{UT}(n)$-invariance, and the exact signed anti-diagonal product formula on
   $\mathcal{S}^+(n)$ and $\mathcal{S}^-(n)$.
4. **Anti-Diagonal Gauss–Bruhat Elimination**: over any commutative ring $R$, every $n \times n$
   matrix $X$ whose lower-left corner minors are units admits upper-unitriangular group elements
   $u_1, u_2 \in \mathrm{UT}(n, R)$ with $u_1 X u_2^{-1} \in \Lambda(n)$, implying one-sided
   reductions $u_1 X \in \mathcal{S}^-(n)$ and $X u_2^{-1} \in \mathcal{S}^+(n)$.
5. **Triangular Transformations of Rational Function Generators**: general triangular transformation
   systems (`Matrix.IsTriangularTransformSystem`), polynomial systems obtained by triangular
   transformation from matrix variables (`Matrix.IsTriangularTransformFromVars`), equality of
   generated intermediate fields, and transcendence-basis, algebraic-independence, and $K$-algebra
   automorphism consequences on $K(X)$.

## Main declarations

- **Entry precedence order**:
  `Matrix.EntryPrec`, `Matrix.entryPrec_def`, `Matrix.entryPrec_iff`,
  `Matrix.instDecidableRelEntryPrec`, `Matrix.entryPrec_irrefl`, `Matrix.entryPrec_trans`,
  `Matrix.entryPrec_asymm`, `Matrix.entryPrec_trichotomous`,
  `Matrix.instIsStrictTotalOrderEntryPrec`, `Matrix.wellFounded_entryPrec`,
  `Matrix.instWellFoundedEntryPrec`, `Matrix.instIsWellOrderEntryPrec`,
  `Matrix.entryPrec_antiDiag_of_lt`.
- **Anti-diagonal and anti-triangular subspaces**:
  `Matrix.IsAntiDiag`, `Matrix.IsUpperAntiTriangular`, `Matrix.IsLowerAntiTriangular`,
  `Matrix.isAntiDiag_iff_upper_and_lower`, `Matrix.antiDiagSubmodule`,
  `Matrix.upperAntiTriangularSubmodule`, `Matrix.lowerAntiTriangularSubmodule`,
  `Matrix.upperAntiTriangularSubmodule_inf_lowerAntiTriangularSubmodule`,
  `Matrix.IsUpperAntiTriangular.mul_left_of_isUpperTriangular`,
  `Matrix.IsLowerAntiTriangular.mul_right_of_isUpperTriangular`,
  `Matrix.mul_mem_upperAntiTriangularSubmodule_of_upperUnitriangularGroup`,
  `Matrix.mul_mem_lowerAntiTriangularSubmodule_of_upperUnitriangularGroup`,
  `Matrix.antiDiagOne`.
- **Lower-left corner minors**:
  `Matrix.lowerLeftSubmatrix`, `Matrix.lowerLeftMinor`, `Matrix.lowerLeftMinor_zero`,
  `Matrix.lowerLeftMinor_last`, `Matrix.lowerLeftMinor_map`,
  `Matrix.lowerLeftMinor_mul_left_of_isUpperUnitriangular`,
  `Matrix.lowerLeftMinor_mul_right_of_isUpperUnitriangular`,
  `Matrix.lowerLeftMinor_conj_upperUnitriangularGroup`,
  `Matrix.lowerLeftMinor_of_isUpperAntiTriangular`,
  `Matrix.lowerLeftMinor_of_isLowerAntiTriangular`,
  `Matrix.lowerLeftMinor_antiDiagOne`, `Matrix.isUnit_lowerLeftMinor_antiDiagOne`,
  `Matrix.lowerLeftMinor_antiDiagOne_ne_zero`.
- **Anti-diagonal Gauss–Bruhat elimination**:
  `Matrix.exists_upperUnitriangularGroup_mul_inv_mem_antiDiag`,
  `Matrix.exists_upperUnitriangularGroup_mul_inv_mem_antiDiag_of_ne_zero`,
  `Matrix.mul_mem_lowerAntiTriangularSubmodule_of_mul_inv_mem_antiDiag`,
  `Matrix.mul_inv_mem_upperAntiTriangularSubmodule_of_mul_inv_mem_antiDiag`.
- **Triangular transformations on rational function fields**:
  `Matrix.IsTriangularTransformSystem`, `Matrix.IsTriangularTransformSystem.adjoin_range_eq`,
  `Matrix.IsTriangularTransformFromVars`, `Matrix.isTriangularTransformFromVars_iff_vars`,
  `Matrix.adjoin_range_of_isTriangularTransformFromVars`,
  `Matrix.isTranscendenceBasis_of_isTriangularTransformFromVars`,
  `Matrix.algebraicIndependent_of_isTriangularTransformFromVars`,
  `AlgebraicIndependent.aevalEquivFieldTop`,
  `Matrix.algEquivOfIsTriangularTransformFromVars`,
  `Matrix.algEquivOfIsTriangularTransformFromVars_fractionRingX`,
  `Matrix.algEquivOfIsTriangularTransformFromVars_algebraMap`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1, lines 126–133 (symmetric index $i'$ and lower-left corner minors $D_k(X)$ together
  with $\mathrm{UT}(n)$-invariance): `Matrix.lowerLeftSubmatrix`, `Matrix.lowerLeftMinor`,
  `Matrix.lowerLeftMinor_zero`, `Matrix.lowerLeftMinor_last`,
  `Matrix.lowerLeftMinor_mul_left_of_isUpperUnitriangular`,
  `Matrix.lowerLeftMinor_mul_right_of_isUpperUnitriangular`,
  `Matrix.lowerLeftMinor_conj_upperUnitriangularGroup`,
  `Matrix.lowerLeftMinor_of_isUpperAntiTriangular`,
  `Matrix.lowerLeftMinor_of_isLowerAntiTriangular`.
- Section 1, lines 135–136 (subspaces $\Lambda(n)$, $\mathcal{S}^+(n)$, and $\mathcal{S}^-(n)$):
  `Matrix.IsAntiDiag`, `Matrix.IsUpperAntiTriangular`, `Matrix.IsLowerAntiTriangular`,
  `Matrix.antiDiagSubmodule`, `Matrix.upperAntiTriangularSubmodule`,
  `Matrix.lowerAntiTriangularSubmodule`,
  `Matrix.upperAntiTriangularSubmodule_inf_lowerAntiTriangularSubmodule`.
- Section 1, lines 138–139 (linear order $\prec$ on index pairs):
  `Matrix.EntryPrec`, `Matrix.instIsStrictTotalOrderEntryPrec`, `Matrix.wellFounded_entryPrec`.
- Section 1, Definition & Remark, lines 141–145 (triangular transformations and free generation of
  $K(X)$): `Matrix.IsTriangularTransformSystem`, `Matrix.IsTriangularTransformFromVars`,
  `Matrix.isTriangularTransformFromVars_iff_vars`,
  `Matrix.adjoin_range_of_isTriangularTransformFromVars`,
  `Matrix.isTranscendenceBasis_of_isTriangularTransformFromVars`,
  `Matrix.algebraicIndependent_of_isTriangularTransformFromVars`,
  `Matrix.algEquivOfIsTriangularTransformFromVars`.
- Section 2, Proposition 2.1 (`\label{section}`, lines 183–193, matrix Bruhat reduction to
  $\Lambda(n)$, $\mathcal{S}^-(n)$, and $\mathcal{S}^+(n)$):
  `Matrix.exists_upperUnitriangularGroup_mul_inv_mem_antiDiag`,
  `Matrix.exists_upperUnitriangularGroup_mul_inv_mem_antiDiag_of_ne_zero`,
  `Matrix.mul_mem_lowerAntiTriangularSubmodule_of_mul_inv_mem_antiDiag`,
  `Matrix.mul_inv_mem_upperAntiTriangularSubmodule_of_mul_inv_mem_antiDiag`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Cardinal

namespace Papers.arxiv_2405_07254.Matrix

/-! ### 1. Entry Precedence Order on `Fin n × Fin n` -/

section EntryPrec

/-- Strict precedence order $\prec$ on `n × n` matrix index pairs `Fin n × Fin n`:
`(a, b) ≺ (i, k)` holds when `b < k`, or `b = k` and `i < a` (columns ordered left-to-right, rows
ordered bottom-to-top within each column). -/
def EntryPrec {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 < p.1

/-- Definitional expansion of `Matrix.EntryPrec`. -/
theorem entryPrec_def {n : ℕ} (p q : Fin n × Fin n) :
    EntryPrec p q ↔ p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 < p.1 :=
  Iff.rfl

@[simp, grind =]
theorem entryPrec_iff {n : ℕ} (p q : Fin n × Fin n) :
    EntryPrec p q ↔ p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 < p.1 :=
  Iff.rfl

/-- Decidability of `Matrix.EntryPrec`. -/
instance instDecidableRelEntryPrec {n : ℕ} : DecidableRel (@EntryPrec n) :=
  fun p q ↦ inferInstanceAs (Decidable (p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 < p.1))

/-- Irreflexivity of `Matrix.EntryPrec`. -/
theorem entryPrec_irrefl {n : ℕ} (p : Fin n × Fin n) : ¬ EntryPrec p p := by
  rw [entryPrec_iff]
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- Transitivity of `Matrix.EntryPrec`. -/
theorem entryPrec_trans {n : ℕ} {p q r : Fin n × Fin n}
    (hpq : EntryPrec p q) (hqr : EntryPrec q r) : EntryPrec p r := by
  rw [entryPrec_iff] at hpq hqr ⊢
  rcases hpq with hpq | ⟨hc1, hr1⟩ <;> rcases hqr with hqr | ⟨hc2, hr2⟩
  · exact Or.inl (hpq.trans hqr)
  · exact Or.inl (hc2 ▸ hpq)
  · exact Or.inl (hc1.symm ▸ hqr)
  · exact Or.inr ⟨hc1.trans hc2, hr2.trans hr1⟩

/-- Asymmetry of `Matrix.EntryPrec`. -/
theorem entryPrec_asymm {n : ℕ} {p q : Fin n × Fin n} (hpq : EntryPrec p q) :
    ¬ EntryPrec q p :=
  fun hqp ↦ entryPrec_irrefl p (entryPrec_trans hpq hqp)

/-- Trichotomy of `Matrix.EntryPrec` on `Fin n × Fin n`. -/
theorem entryPrec_trichotomous {n : ℕ} (p q : Fin n × Fin n) :
    EntryPrec p q ∨ p = q ∨ EntryPrec q p := by
  rcases lt_trichotomy p.2 q.2 with hcol | hcol | hcol
  · exact Or.inl (Or.inl hcol)
  · rcases lt_trichotomy q.1 p.1 with hrow | hrow | hrow
    · exact Or.inl (Or.inr ⟨hcol, hrow⟩)
    · exact Or.inr (Or.inl (Prod.ext hrow.symm hcol))
    · exact Or.inr (Or.inr (Or.inr ⟨hcol.symm, hrow⟩))
  · exact Or.inr (Or.inr (Or.inl hcol))

/-- `Matrix.EntryPrec` equips `Fin n × Fin n` with a strict total order. -/
instance instIsStrictTotalOrderEntryPrec {n : ℕ} :
    IsStrictTotalOrder (Fin n × Fin n) EntryPrec where
  irrefl := entryPrec_irrefl
  trans _ _ _ := entryPrec_trans
  trichotomous a b hab hba := (entryPrec_trichotomous a b).resolve_left hab |>.resolve_right hba

private def entryRank {n : ℕ} (p : Fin n × Fin n) : ℕ :=
  p.2.1 * n + (n - 1 - p.1.1)

private lemma entryRank_lt_of_entryPrec {n : ℕ} {p q : Fin n × Fin n} (h : EntryPrec p q) :
    entryRank p < entryRank q := by
  have hp1 : p.1.1 < n := p.1.isLt
  have hq1 : q.1.1 < n := q.1.isLt
  rcases h with hcol | ⟨hcol, hrow⟩
  · have hle : (p.2.1 + 1) * n ≤ q.2.1 * n := Nat.mul_le_mul_right n hcol
    rw [Nat.add_one_mul] at hle
    dsimp only [entryRank]
    omega
  · have hc : p.2.1 = q.2.1 := congrArg Fin.val hcol
    have hr : q.1.1 < p.1.1 := hrow
    dsimp only [entryRank]
    rw [hc]
    omega

/-- Well-foundedness of `Matrix.EntryPrec` on `Fin n × Fin n`. -/
theorem wellFounded_entryPrec {n : ℕ} : WellFounded (@EntryPrec n) :=
  Subrelation.wf (r := InvImage (· < ·) entryRank)
    (fun h ↦ entryRank_lt_of_entryPrec h)
    (InvImage.wf entryRank wellFounded_lt)

/-- Typeclass instance witnessing `WellFounded` for `Matrix.EntryPrec`. -/
instance instWellFoundedEntryPrec {n : ℕ} : WellFounded (@EntryPrec n) :=
  wellFounded_entryPrec

/-- `Matrix.EntryPrec` is a strict well-order on `Fin n × Fin n`. -/
instance instIsWellOrderEntryPrec {n : ℕ} : IsWellOrder (Fin n × Fin n) EntryPrec where

/-- Along the anti-diagonal, a strictly larger row index `k < i` has strictly smaller column index
`i.rev < k.rev`, so `(i, i.rev) ≺ (k, k.rev)`. -/
theorem entryPrec_antiDiag_of_lt {n : ℕ} {k i : Fin n} (h : k < i) :
    EntryPrec (i, i.rev) (k, k.rev) :=
  Or.inl (Fin.rev_lt_rev.mpr h)

end EntryPrec

/-! ### 2. Anti-Diagonal and Anti-Triangular Matrix Subspaces -/

section AntiTriangularPredicates

variable {n : ℕ} {R : Type*} [Zero R]

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is **anti-diagonal** if all entries outside the
anti-diagonal `j = i.rev` vanish. -/
def IsAntiDiag (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≠ i.rev → A i j = 0

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is **upper anti-triangular** ($\mathcal{S}^+(n)$) if all
entries strictly below the anti-diagonal (`i.rev < j`) vanish. -/
def IsUpperAntiTriangular (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i.rev < j → A i j = 0

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is **lower anti-triangular** ($\mathcal{S}^-(n)$) if all
entries strictly above the anti-diagonal (`j < i.rev`) vanish. -/
def IsLowerAntiTriangular (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i.rev → A i j = 0

/-- Definitional expansion of `IsAntiDiag`. -/
theorem isAntiDiag_def (A : Matrix (Fin n) (Fin n) R) :
    IsAntiDiag A ↔ ∀ i j : Fin n, j ≠ i.rev → A i j = 0 :=
  Iff.rfl

/-- Definitional expansion of `IsUpperAntiTriangular`. -/
theorem isUpperAntiTriangular_def (A : Matrix (Fin n) (Fin n) R) :
    IsUpperAntiTriangular A ↔ ∀ i j : Fin n, i.rev < j → A i j = 0 :=
  Iff.rfl

/-- Definitional expansion of `IsLowerAntiTriangular`. -/
theorem isLowerAntiTriangular_def (A : Matrix (Fin n) (Fin n) R) :
    IsLowerAntiTriangular A ↔ ∀ i j : Fin n, j < i.rev → A i j = 0 :=
  Iff.rfl

/-- Every anti-diagonal matrix is upper anti-triangular. -/
theorem IsAntiDiag.isUpperAntiTriangular {A : Matrix (Fin n) (Fin n) R} (hA : IsAntiDiag A) :
    IsUpperAntiTriangular A :=
  fun i j h ↦ hA i j h.ne'

/-- Every anti-diagonal matrix is lower anti-triangular. -/
theorem IsAntiDiag.isLowerAntiTriangular {A : Matrix (Fin n) (Fin n) R} (hA : IsAntiDiag A) :
    IsLowerAntiTriangular A :=
  fun i j h ↦ hA i j h.ne

/-- A matrix is anti-diagonal if and only if it is both upper anti-triangular and lower
anti-triangular. -/
theorem isAntiDiag_iff_upper_and_lower {A : Matrix (Fin n) (Fin n) R} :
    IsAntiDiag A ↔ IsUpperAntiTriangular A ∧ IsLowerAntiTriangular A :=
  ⟨fun h ↦ ⟨IsAntiDiag.isUpperAntiTriangular h, IsAntiDiag.isLowerAntiTriangular h⟩,
    fun ⟨hu, hl⟩ i j hne ↦ hne.lt_or_gt.elim (hl i j) (hu i j)⟩

end AntiTriangularPredicates

section AntiTriangularSubmodules

/-- The $R$-submodule $\Lambda(n)$ of anti-diagonal `n × n` matrices over a semiring `R`. -/
def antiDiagSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | IsAntiDiag A}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]

/-- The $R$-submodule $\mathcal{S}^+(n)$ of upper anti-triangular `n × n` matrices over a semiring
`R`. -/
def upperAntiTriangularSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | IsUpperAntiTriangular A}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]

/-- The $R$-submodule $\mathcal{S}^-(n)$ of lower anti-triangular `n × n` matrices over a semiring
`R`. -/
def lowerAntiTriangularSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | IsLowerAntiTriangular A}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]

@[simp, grind =]
theorem mem_antiDiagSubmodule_iff {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ antiDiagSubmodule R n ↔ IsAntiDiag A :=
  Iff.rfl

@[simp, grind =]
theorem mem_upperAntiTriangularSubmodule_iff {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ upperAntiTriangularSubmodule R n ↔ IsUpperAntiTriangular A :=
  Iff.rfl

@[simp, grind =]
theorem mem_lowerAntiTriangularSubmodule_iff {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ lowerAntiTriangularSubmodule R n ↔ IsLowerAntiTriangular A :=
  Iff.rfl

/-- The intersection $\mathcal{S}^+(n) \cap \mathcal{S}^-(n)$ of the upper and lower anti-triangular
matrix submodules equals the anti-diagonal submodule $\Lambda(n)$. -/
theorem upperAntiTriangularSubmodule_inf_lowerAntiTriangularSubmodule
    (R : Type*) [Semiring R] (n : ℕ) :
    upperAntiTriangularSubmodule R n ⊓ lowerAntiTriangularSubmodule R n =
      antiDiagSubmodule R n := by
  ext A
  simp [isAntiDiag_iff_upper_and_lower]

/-- The anti-diagonal submodule $\Lambda(n)$ is contained in the upper anti-triangular submodule
$\mathcal{S}^+(n)$. -/
theorem antiDiagSubmodule_le_upperAntiTriangularSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    antiDiagSubmodule R n ≤ upperAntiTriangularSubmodule R n :=
  fun _ hA ↦ IsAntiDiag.isUpperAntiTriangular hA

/-- The anti-diagonal submodule $\Lambda(n)$ is contained in the lower anti-triangular submodule
$\mathcal{S}^-(n)$. -/
theorem antiDiagSubmodule_le_lowerAntiTriangularSubmodule (R : Type*) [Semiring R] (n : ℕ) :
    antiDiagSubmodule R n ≤ lowerAntiTriangularSubmodule R n :=
  fun _ hA ↦ IsAntiDiag.isLowerAntiTriangular hA

/-- Left multiplication by an upper-triangular matrix preserves upper anti-triangularity
($\mathcal{S}^+(n)$). -/
theorem IsUpperAntiTriangular.mul_left_of_isUpperTriangular {n : ℕ} {R : Type*} [Semiring R]
    {U A : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular) (hA : IsUpperAntiTriangular A) :
    IsUpperAntiTriangular (U * A) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k < i
  · rw [hU hki, zero_mul]
  · have hik : i ≤ k := not_lt.mp hki
    have hkr : k.rev ≤ i.rev := Fin.rev_le_rev.mpr hik
    rw [hA k j (hkr.trans_lt hij), mul_zero]

/-- Right multiplication by an upper-triangular matrix preserves lower anti-triangularity
($\mathcal{S}^-(n)$). -/
theorem IsLowerAntiTriangular.mul_right_of_isUpperTriangular {n : ℕ} {R : Type*} [Semiring R]
    {A U : Matrix (Fin n) (Fin n) R} (hA : IsLowerAntiTriangular A) (hU : U.IsUpperTriangular) :
    IsLowerAntiTriangular (A * U) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hjk : j < k
  · rw [hU hjk, mul_zero]
  · have hkj : k ≤ j := not_lt.mp hjk
    rw [hA i k (hkj.trans_lt hij), zero_mul]

/-- Left multiplication by an element of the upper-unitriangular group preserves membership in
`upperAntiTriangularSubmodule`. -/
theorem mul_mem_upperAntiTriangularSubmodule_of_upperUnitriangularGroup {R : Type*} [Ring R]
    {n : ℕ} (u : TauCeti.upperUnitriangularGroup (Fin n) R) {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ upperAntiTriangularSubmodule R n) :
    ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * A ∈ upperAntiTriangularSubmodule R n :=
  IsUpperAntiTriangular.mul_left_of_isUpperTriangular
    (TauCeti.UpperUnitriangularGroup.isUpperTriangular u) hA

/-- Right multiplication by an element of the upper-unitriangular group preserves membership in
`lowerAntiTriangularSubmodule`. -/
theorem mul_mem_lowerAntiTriangularSubmodule_of_upperUnitriangularGroup {R : Type*} [Ring R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ lowerAntiTriangularSubmodule R n)
    (u : TauCeti.upperUnitriangularGroup (Fin n) R) :
    A * ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ∈ lowerAntiTriangularSubmodule R n :=
  IsLowerAntiTriangular.mul_right_of_isUpperTriangular hA
    (TauCeti.UpperUnitriangularGroup.isUpperTriangular u)

end AntiTriangularSubmodules

section AntiDiagOne

/-- The `n × n` anti-diagonal unit matrix having `1` along the anti-diagonal `j = i.rev` and `0`
elsewhere. -/
def antiDiagOne (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if j = i.rev then 1 else 0

/-- Definitional expansion of `antiDiagOne`. -/
theorem antiDiagOne_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    antiDiagOne R n = fun i j ↦ if j = i.rev then 1 else 0 :=
  rfl

@[simp, grind =]
theorem antiDiagOne_apply (R : Type*) [Zero R] [One R] {n : ℕ} (i j : Fin n) :
    antiDiagOne R n i j = if j = i.rev then 1 else 0 :=
  rfl

/-- `antiDiagOne R n` is an anti-diagonal matrix. -/
theorem isAntiDiag_antiDiagOne (R : Type*) [Zero R] [One R] (n : ℕ) :
    IsAntiDiag (antiDiagOne R n) := by
  intro i j hij
  simp [hij]

/-- `antiDiagOne R n` belongs to `antiDiagSubmodule R n`. -/
theorem mem_antiDiagSubmodule_antiDiagOne (R : Type*) [Semiring R] (n : ℕ) :
    antiDiagOne R n ∈ antiDiagSubmodule R n :=
  isAntiDiag_antiDiagOne R n

private theorem mul_antiDiagOne {n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) :
    M * antiDiagOne R n = M.submatrix id Fin.rev := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Finset.sum_eq_single j.rev]
  · simp
  · intro l _ hl
    have hne : j ≠ l.rev := fun h ↦ hl (by rw [h, Fin.rev_rev])
    simp [hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private theorem antiDiagOne_mul_antiDiagOne (R : Type*) [Semiring R] (n : ℕ) :
    antiDiagOne R n * antiDiagOne R n = 1 := by
  classical
  rw [mul_antiDiagOne]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, antiDiagOne_apply, Matrix.one_apply, Fin.rev_inj,
    eq_comm]

private theorem det_antiDiagOne (R : Type*) [CommRing R] (n : ℕ) :
    (antiDiagOne R n).det = (-1 : R) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    simp
  | succ d ih =>
    have hrev0 : (0 : Fin (d + 1)).rev = Fin.last d := by
      ext
      simp
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last d)]
    · have hsub :
          (antiDiagOne R (d + 1)).submatrix Fin.succ (Fin.last d).succAbove = antiDiagOne R d := by
        ext r c
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, antiDiagOne_apply]
        have hiff : c.castSucc = r.succ.rev ↔ c = r.rev := by
          simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
          omega
        simp [hiff]
      rw [hsub, ih, antiDiagOne_apply, hrev0]
      simp only [↓reduceIte, Fin.val_last, mul_one, ← pow_add]
      congr 1
      have hexp : (d + 1) * d = d * (d - 1) + 2 * d := by
        cases d with
        | zero => rfl
        | succ d =>
          simp only [Nat.add_sub_cancel]
          ring
      rw [Nat.add_sub_cancel, hexp, Nat.add_mul_div_left _ _ (by positivity), add_comm]
    · intro j _ hj
      simp [hrev0, hj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private theorem det_eq_sign_mul_det_submatrix_rev {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    M.det = (-1 : R) ^ (n * (n - 1) / 2) * (M.submatrix id Fin.rev).det := by
  have hM : M = M.submatrix id Fin.rev * antiDiagOne R n := by
    rw [← mul_antiDiagOne, Matrix.mul_assoc, antiDiagOne_mul_antiDiagOne, Matrix.mul_one]
  conv_lhs => rw [hM]
  rw [Matrix.det_mul, det_antiDiagOne, mul_comm]

private theorem det_of_isUpperAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperAntiTriangular M) :
    M.det = (-1 : R) ^ (n * (n - 1) / 2) * ∏ i : Fin n, M i i.rev := by
  rw [det_eq_sign_mul_det_submatrix_rev M]
  have htri : (M.submatrix id Fin.rev).IsUpperTriangular :=
    fun i j hji ↦ hM i j.rev (Fin.rev_lt_rev.mpr hji)
  rw [Matrix.det_of_isUpperTriangular htri]
  rfl

private theorem det_of_isLowerAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsLowerAntiTriangular M) :
    M.det = (-1 : R) ^ (n * (n - 1) / 2) * ∏ i : Fin n, M i i.rev := by
  rw [det_eq_sign_mul_det_submatrix_rev M]
  have htri : (M.submatrix id Fin.rev).IsLowerTriangular :=
    fun i j hij ↦ hM i j.rev (Fin.rev_lt_rev.mpr hij)
  rw [Matrix.det_of_isLowerTriangular _ htri]
  rfl

end AntiDiagOne

/-! ### 3. Lower-Left Corner Minors $D_k(X)$ -/

section LowerLeftMinor

/-- The `(n - k) × (n - k)` lower-left corner submatrix of `X : Matrix (Fin n) (Fin n) R` formed by
rows `k, k + 1, ..., n - 1` and columns `0, 1, ..., n - k - 1`. -/
def lowerLeftSubmatrix {n : ℕ} {R : Type*} (k : Fin n) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n - k.1)) (Fin (n - k.1)) R :=
  X.submatrix (fun r ↦ ⟨k.1 + r.1, by omega⟩) (fun c ↦ ⟨c.1, by omega⟩)

/-- Definitional expansion of `Matrix.lowerLeftSubmatrix`. -/
theorem lowerLeftSubmatrix_def {n : ℕ} {R : Type*} (k : Fin n) (X : Matrix (Fin n) (Fin n) R) :
    lowerLeftSubmatrix k X =
      X.submatrix (fun r ↦ ⟨k.1 + r.1, by omega⟩) (fun c ↦ ⟨c.1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem lowerLeftSubmatrix_apply {n : ℕ} {R : Type*} (k : Fin n) (X : Matrix (Fin n) (Fin n) R)
    (r c : Fin (n - k.1)) :
    lowerLeftSubmatrix k X r c = X ⟨k.1 + r.1, by omega⟩ ⟨c.1, by omega⟩ :=
  rfl

/-- The lower-left corner minor $D_k(X)$ of order `n - k.1` for `X : Matrix (Fin n) (Fin n) R`. -/
def lowerLeftMinor {n : ℕ} {R : Type*} [CommRing R] (k : Fin n) (X : Matrix (Fin n) (Fin n) R) :
    R :=
  (lowerLeftSubmatrix k X).det

/-- Definitional expansion of `Matrix.lowerLeftMinor`. -/
theorem lowerLeftMinor_def {n : ℕ} {R : Type*} [CommRing R] (k : Fin n)
    (X : Matrix (Fin n) (Fin n) R) :
    lowerLeftMinor k X = (lowerLeftSubmatrix k X).det :=
  rfl

/-- At `k = 0`, the lower-left corner minor `Matrix.lowerLeftMinor 0 X` is the full determinant
`X.det`. -/
theorem lowerLeftMinor_zero {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    lowerLeftMinor 0 X = X.det := by
  let e : Fin (n + 1) ≃ Fin (n + 1 - (0 : Fin (n + 1)).1) := finCongr (by simp)
  have hsub : (lowerLeftSubmatrix 0 X).submatrix e e = X := by
    ext i j
    simp only [Matrix.submatrix_apply, lowerLeftSubmatrix_apply, e]
    refine congrArg₂ X ?_ ?_ <;> (ext; simp; rfl)
  rw [lowerLeftMinor_def, ← Matrix.det_submatrix_equiv_self e, hsub]

/-- At `k = Fin.last n`, the `1 × 1` lower-left corner minor `Matrix.lowerLeftMinor (Fin.last n) X`
evaluates to the bottom-left entry `X (Fin.last n) 0`. -/
theorem lowerLeftMinor_last {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    lowerLeftMinor (Fin.last n) X = X (Fin.last n) 0 := by
  let e : Fin 1 ≃ Fin (n + 1 - (Fin.last n).1) := finCongr (by simp)
  rw [lowerLeftMinor_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]
  simp only [Matrix.submatrix_apply, lowerLeftSubmatrix_apply, e]
  refine congrArg₂ X ?_ ?_ <;> (ext; simp)

/-- Ring homomorphisms commute with `Matrix.lowerLeftMinor`. -/
theorem lowerLeftMinor_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (k : Fin n) (X : Matrix (Fin n) (Fin n) R) :
    f (lowerLeftMinor k X) = lowerLeftMinor k (X.map f) := by
  rw [lowerLeftMinor_def, lowerLeftMinor_def, RingHom.map_det]
  congr 1

/-- Left multiplication by an upper-unitriangular matrix leaves every lower-left corner minor
invariant. -/
theorem lowerLeftMinor_mul_left_of_isUpperUnitriangular {n : ℕ} {R : Type*} [CommRing R]
    {U X : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperUnitriangular) (k : Fin n) :
    lowerLeftMinor k (U * X) = lowerLeftMinor k X := by
  let rowEmb : Fin (n - k.1) → Fin n := fun r ↦ ⟨k.1 + r.1, by omega⟩
  have hMono : StrictMono rowEmb := fun a b hab ↦ by
    simp only [Fin.lt_def, rowEmb]
    omega
  have hmul :
      lowerLeftSubmatrix k (U * X) = U.submatrix rowEmb rowEmb * lowerLeftSubmatrix k X := by
    ext r c
    simp only [lowerLeftSubmatrix_apply, Matrix.mul_apply, Matrix.submatrix_apply, rowEmb]
    symm
    refine Fintype.sum_of_injective rowEmb hMono.injective _ _ ?_ (fun _ ↦ rfl)
    intro j hj
    have hjk : j.1 < k.1 := by
      by_contra hge
      exact hj ⟨⟨j.1 - k.1, by omega⟩, by ext; simp [rowEmb]; omega⟩
    have hlt : j < ⟨k.1 + r.1, by omega⟩ := by
      simp only [Fin.lt_def]
      omega
    rw [hU.isUpperTriangular hlt, zero_mul]
  rw [lowerLeftMinor_def, lowerLeftMinor_def, hmul, Matrix.det_mul,
    (hU.submatrix hMono).det_eq_one, one_mul]

/-- Right multiplication by an upper-unitriangular matrix leaves every lower-left corner minor
invariant. -/
theorem lowerLeftMinor_mul_right_of_isUpperUnitriangular {n : ℕ} {R : Type*} [CommRing R]
    {X U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperUnitriangular) (k : Fin n) :
    lowerLeftMinor k (X * U) = lowerLeftMinor k X := by
  let colEmb : Fin (n - k.1) → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hMono : StrictMono colEmb := fun a b hab ↦ hab
  have hmul :
      lowerLeftSubmatrix k (X * U) = lowerLeftSubmatrix k X * U.submatrix colEmb colEmb := by
    ext r c
    simp only [lowerLeftSubmatrix_apply, Matrix.mul_apply, Matrix.submatrix_apply, colEmb]
    symm
    refine Fintype.sum_of_injective colEmb hMono.injective _ _ ?_ (fun _ ↦ rfl)
    intro j hj
    have hjk : n - k.1 ≤ j.1 := by
      by_contra hlt
      exact hj ⟨⟨j.1, by omega⟩, by ext; rfl⟩
    have hlt : (⟨c.1, by omega⟩ : Fin n) < j := by
      simp only [Fin.lt_def]
      omega
    rw [hU.isUpperTriangular hlt, mul_zero]
  rw [lowerLeftMinor_def, lowerLeftMinor_def, hmul, Matrix.det_mul,
    (hU.submatrix hMono).det_eq_one, mul_one]

/-- Two-sided action `(u₁, u₂) ↦ u₁ X u₂⁻¹` of `TauCeti.upperUnitriangularGroup` preserves all
lower-left corner minors. -/
theorem lowerLeftMinor_conj_upperUnitriangularGroup {n : ℕ} {R : Type*} [CommRing R]
    (u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (k : Fin n) :
    lowerLeftMinor k
        (((u₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
          (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R)) =
      lowerLeftMinor k X := by
  rw [lowerLeftMinor_mul_right_of_isUpperUnitriangular
      (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular u₂⁻¹),
    lowerLeftMinor_mul_left_of_isUpperUnitriangular
      (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular u₁)]

private theorem prod_lowerLeftSubmatrix_antiDiag {n : ℕ} {R : Type*} [CommMonoid R] (k : Fin n)
    (X : Matrix (Fin n) (Fin n) R) :
    (∏ r : Fin (n - k.1), lowerLeftSubmatrix k X r r.rev) =
      ∏ i : Fin n with k ≤ i, X i i.rev := by
  refine Finset.prod_bij (fun (r : Fin (n - k.1)) _ ↦ (⟨k.1 + r.1, by omega⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · intro r₁ _ r₂ _ h
    have hv : k.1 + r₁.1 = k.1 + r₂.1 := congrArg Fin.val h
    ext
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
    exact ⟨⟨i.1 - k.1, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
  · intro r _
    simp only [lowerLeftSubmatrix_apply]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega

/-- On an upper anti-triangular matrix `X ∈ 𝒮⁺(n)`, each lower-left corner minor
`lowerLeftMinor k X` equals the signed product of the anti-diagonal entries in rows `i ≥ k`. -/
theorem lowerLeftMinor_of_isUpperAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} (hX : IsUpperAntiTriangular X) (k : Fin n) :
    lowerLeftMinor k X =
      (-1 : R) ^ ((n - k.1) * (n - k.1 - 1) / 2) * ∏ i : Fin n with k ≤ i, X i i.rev := by
  have hsub : IsUpperAntiTriangular (lowerLeftSubmatrix k X) := by
    intro r c hrc
    simp only [lowerLeftSubmatrix_apply]
    refine hX ⟨k.1 + r.1, by omega⟩ ⟨c.1, by omega⟩ ?_
    have hr : r.rev.1 < c.1 := hrc
    simp only [Fin.lt_def, Fin.val_rev] at hr ⊢
    omega
  rw [lowerLeftMinor_def, det_of_isUpperAntiTriangular hsub, prod_lowerLeftSubmatrix_antiDiag]

/-- On a lower anti-triangular matrix `X ∈ 𝒮⁻(n)`, each lower-left corner minor `lowerLeftMinor k X`
equals the signed product of the anti-diagonal entries in rows `i ≥ k`. -/
theorem lowerLeftMinor_of_isLowerAntiTriangular {n : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} (hX : IsLowerAntiTriangular X) (k : Fin n) :
    lowerLeftMinor k X =
      (-1 : R) ^ ((n - k.1) * (n - k.1 - 1) / 2) * ∏ i : Fin n with k ≤ i, X i i.rev := by
  have hsub : IsLowerAntiTriangular (lowerLeftSubmatrix k X) := by
    intro r c hcr
    simp only [lowerLeftSubmatrix_apply]
    refine hX ⟨k.1 + r.1, by omega⟩ ⟨c.1, by omega⟩ ?_
    have hr : c.1 < r.rev.1 := hcr
    simp only [Fin.lt_def, Fin.val_rev] at hr ⊢
    omega
  rw [lowerLeftMinor_def, det_of_isLowerAntiTriangular hsub, prod_lowerLeftSubmatrix_antiDiag]

/-- Each lower-left corner minor of the anti-diagonal unit matrix `Matrix.antiDiagOne R n` evaluates
to `(-1) ^ ((n - k.1) * (n - k.1 - 1) / 2)`. -/
theorem lowerLeftMinor_antiDiagOne (R : Type*) [CommRing R] {n : ℕ} (k : Fin n) :
    lowerLeftMinor k (antiDiagOne R n) = (-1 : R) ^ ((n - k.1) * (n - k.1 - 1) / 2) := by
  rw [lowerLeftMinor_of_isUpperAntiTriangular (isAntiDiag_antiDiagOne R n).isUpperAntiTriangular]
  have hprod : (∏ i : Fin n with k ≤ i, antiDiagOne R n i i.rev) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp
  rw [hprod, mul_one]

/-- Every lower-left corner minor of `Matrix.antiDiagOne R n` is a unit in `R`. -/
theorem isUnit_lowerLeftMinor_antiDiagOne (R : Type*) [CommRing R] {n : ℕ} (k : Fin n) :
    IsUnit (lowerLeftMinor k (antiDiagOne R n)) := by
  rw [lowerLeftMinor_antiDiagOne]
  exact ( isUnit_one.neg ).pow _

/-- Over a nontrivial commutative ring `R`, every lower-left corner minor of
`Matrix.antiDiagOne R n` is nonzero (`[Nontrivial]` non-vacuity witness for the minor locus). -/
theorem lowerLeftMinor_antiDiagOne_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (k : Fin n) :
    lowerLeftMinor k (antiDiagOne R n) ≠ 0 :=
  (isUnit_lowerLeftMinor_antiDiagOne R k).ne_zero

end LowerLeftMinor

/-! ### 4. Anti-Diagonal Gauss–Bruhat Elimination -/

section GaussBruhat

private def liftTopLeft {n : ℕ} {R : Type*} [Zero R] [One R]
    (V : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then V ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then 1 else 0

private def liftBotRight {n : ℕ} {R : Type*} [Zero R] [One R]
    (V : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦
    if hi : 0 < i.1 then
      if hj : 0 < j.1 then V ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
    else
      if i = j then 1 else 0

private theorem isUpperUnitriangular_liftTopLeft {n : ℕ} {R : Type*} [Zero R] [One R]
    {V : Matrix (Fin n) (Fin n) R} (hV : V.IsUpperUnitriangular) :
    (liftTopLeft V).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · have hjlt : j.1 < i.1 := hji
    dsimp only [liftTopLeft]
    split_ifs with hi hj heq
    · exact hV.isUpperTriangular hjlt
    · omega
    · exact absurd heq hji.ne'
    · rfl
  · by_cases hi : i.1 < n <;> simp [liftTopLeft, hi, hV.apply_diag]

private theorem isUpperUnitriangular_liftBotRight {n : ℕ} {R : Type*} [Zero R] [One R]
    {V : Matrix (Fin n) (Fin n) R} (hV : V.IsUpperUnitriangular) :
    (liftBotRight V).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · have hjlt : j.1 < i.1 := hji
    dsimp only [liftBotRight]
    split_ifs with hi hj heq
    · refine hV.isUpperTriangular ?_
      change (⟨j.1 - 1, _⟩ : Fin n) < ⟨i.1 - 1, _⟩
      simp only [Fin.lt_def]
      omega
    · rfl
    · exact absurd heq hji.ne'
    · rfl
  · by_cases hi : 0 < i.1 <;> simp [liftBotRight, hi, hV.apply_diag]

private theorem exists_border_clear_firstCol_lastRow {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hX : ∀ k : Fin (n + 1), IsUnit (lowerLeftMinor k X)) :
    ∃ L₀ R₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      L₀.IsUpperUnitriangular ∧ R₀.IsUpperUnitriangular ∧
        (∀ i : Fin n, (L₀ * X * R₀) i.castSucc 0 = 0) ∧
        (∀ j : Fin n, (L₀ * X * R₀) (Fin.last n) j.succ = 0) ∧
        ∀ k : Fin n, IsUnit
          (lowerLeftMinor k (Matrix.of fun i j : Fin n ↦ (L₀ * X * R₀) i.castSucc j.succ)) := by
  have hd : IsUnit (X (Fin.last n) 0) := by
    rw [← lowerLeftMinor_last X]
    exact hX (Fin.last n)
  let dInv : R := ↑hd.unit⁻¹
  have hd_mul : dInv * X (Fin.last n) 0 = 1 := hd.val_inv_mul
  have hd_mul' : X (Fin.last n) 0 * dInv = 1 := hd.mul_val_inv
  let L₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j ↦
    if i = j then 1 else if i < Fin.last n ∧ j = Fin.last n then -(X i 0 * dInv) else 0
  have hL₀ : L₀.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp [L₀]⟩
    have hne : i ≠ j := ne_of_gt hji
    have hnotlast : ¬ j = Fin.last n := fun hj ↦ (Fin.le_last i).not_gt (hj ▸ hji)
    simp [L₀, hne, hnotlast]
  have hX₁_last : ∀ j : Fin (n + 1), (L₀ * X) (Fin.last n) j = X (Fin.last n) j := fun j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [L₀]
    · intro l _ hl
      simp [L₀, hl.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hX₁_col0 : ∀ i : Fin n, (L₀ * X) i.castSucc 0 = 0 := fun i ↦ by
    have hilast : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
    have hne : i.castSucc ≠ Fin.last n := hilast.ne
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (Fin.last n)⟩)]
    have hrest :
        ∑ l ∈ (Finset.univ.erase i.castSucc).erase (Fin.last n), L₀ i.castSucc l * X l 0 = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        simp [L₀, ((Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1).symm,
          (Finset.mem_erase.mp hl).1]
    rw [hrest, add_zero]
    simp only [L₀, ↓reduceIte, hne, hilast, and_self]
    rw [one_mul, neg_mul, mul_assoc, hd_mul, mul_one, add_neg_cancel]
  let R₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j ↦
    if i = j then 1 else if i = 0 ∧ 0 < j then -(dInv * (L₀ * X) (Fin.last n) j) else 0
  have hR₀ : R₀.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp [R₀]⟩
    have hne : i ≠ j := ne_of_gt hji
    have hi0 : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hji).ne'
    simp [R₀, hne, hi0]
  have hX₂_col0 : ∀ i : Fin (n + 1), (L₀ * X * R₀) i 0 = (L₀ * X) i 0 := fun i ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [R₀]
    · intro l _ hl
      simp [R₀, hl]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hX₂_last_succ : ∀ j : Fin n, (L₀ * X * R₀) (Fin.last n) j.succ = 0 := fun j ↦ by
    have hj0 : (0 : Fin (n + 1)) < j.succ := Fin.succ_pos j
    have hne : (0 : Fin (n + 1)) ≠ j.succ := hj0.ne
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ,
        (L₀ * X) (Fin.last n) l * R₀ l j.succ = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        simp [R₀, (Finset.mem_erase.mp hl).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
    rw [hrest, add_zero]
    simp only [R₀, ↓reduceIte, hne, hj0, and_self, hX₁_last 0, mul_one, mul_neg, ← mul_assoc,
      hd_mul', one_mul, neg_add_cancel]
  refine ⟨L₀, R₀, hL₀, hR₀, fun i ↦ (hX₂_col0 i.castSucc).trans (hX₁_col0 i), hX₂_last_succ,
    fun k ↦ ?_⟩
  have hk_unit : IsUnit (lowerLeftMinor k.castSucc (L₀ * X * R₀)) := by
    rw [lowerLeftMinor_mul_right_of_isUpperUnitriangular hR₀,
      lowerLeftMinor_mul_left_of_isUpperUnitriangular hL₀]
    exact hX k.castSucc
  let m : ℕ := n - k.1
  let e : Fin (m + 1) ≃ Fin ((n + 1) - k.castSucc.1) := finCongr (by simp [m]; omega)
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (lowerLeftSubmatrix k.castSucc (L₀ * X * R₀)).submatrix e e
  have hB_laplace : B.det = (-1 : R) ^ m * X (Fin.last n) 0 *
      lowerLeftMinor k (Matrix.of fun i j : Fin n ↦ (L₀ * X * R₀) i.castSucc j.succ) := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last m)]
    · have hBlast : B (Fin.last m) 0 = X (Fin.last n) 0 := by
        simp only [B, Matrix.submatrix_apply, lowerLeftSubmatrix_apply, e]
        have hr : (⟨k.castSucc.1 + (e (Fin.last m)).1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
          ext; simp [e, m]
        have hc : (⟨(e 0).1, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp [e]
        rw [hr, hc, hX₂_col0, hX₁_last]
      have hBsub : B.submatrix (Fin.last m).succAbove Fin.succ =
          lowerLeftSubmatrix k (Matrix.of fun i j : Fin n ↦ (L₀ * X * R₀) i.castSucc j.succ) := by
        ext r c
        simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, lowerLeftSubmatrix_apply,
          Matrix.of_apply, e]
        refine congrArg₂ (L₀ * X * R₀) ?_ ?_ <;> (ext; rfl)
      rw [Fin.val_last, hBlast, hBsub, ← lowerLeftMinor_def]
    · intro r _ hr
      have hrlast : r.1 < m := Nat.lt_of_le_of_ne (Fin.le_last r) (Fin.val_ne_of_ne hr)
      have hB0 : B r 0 = 0 := by
        simp only [B, Matrix.submatrix_apply, lowerLeftSubmatrix_apply, e]
        have hr' : (⟨k.castSucc.1 + (e r).1, by omega⟩ : Fin (n + 1)) =
            (⟨k.1 + r.1, by omega⟩ : Fin n).castSucc := by ext; simp [e]
        have hc' : (⟨(e 0).1, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp [e]
        rw [hr', hc', hX₂_col0, hX₁_col0]
      rw [hB0, mul_zero, zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [lowerLeftMinor_def,
    ← Matrix.det_submatrix_equiv_self e (lowerLeftSubmatrix k.castSucc (L₀ * X * R₀)),
    hB_laplace] at hk_unit
  exact isUnit_of_mul_isUnit_right hk_unit

private theorem isAntiDiag_liftTopLeft_mul_liftBotRight {R : Type*} [Semiring R] {n : ℕ}
    {V₁ V₂ : Matrix (Fin n) (Fin n) R} {X₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hcol0 : ∀ i : Fin n, X₂ i.castSucc 0 = 0)
    (hlast : ∀ j : Fin n, X₂ (Fin.last n) j.succ = 0)
    (hVY : IsAntiDiag (V₁ * Matrix.of (fun i j : Fin n ↦ X₂ i.castSucc j.succ) * V₂)) :
    IsAntiDiag (liftTopLeft V₁ * X₂ * liftBotRight V₂) := by
  let Y : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ X₂ i.castSucc j.succ
  have hmid_col0 : ∀ i : Fin n, (liftTopLeft V₁ * X₂) i.castSucc 0 = 0 := fun i ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ Fin.lastCases ?_ (fun l' ↦ ?_) l
    · simp [liftTopLeft]
    · rw [hcol0, mul_zero]
  have hmid_last_succ : ∀ j : Fin n, (liftTopLeft V₁ * X₂) (Fin.last n) j.succ = 0 := fun j ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ Fin.lastCases ?_ (fun l' ↦ ?_) l
    · rw [hlast, mul_zero]
    · simp [liftTopLeft, (Fin.castSucc_lt_last l').ne']
  have hmid_block : ∀ i j : Fin n,
      (liftTopLeft V₁ * X₂) i.castSucc j.succ = (V₁ * Y) i j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have h0 : liftTopLeft V₁ i.castSucc (Fin.last n) = 0 := by simp [liftTopLeft]
    rw [h0, zero_mul, add_zero, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [liftTopLeft, Y]
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · intro hij
      refine False.elim (hij ?_)
      ext
      simp
    · intro _
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have h0j : liftBotRight V₂ 0 j'.succ = 0 := by simp [liftBotRight, (Fin.succ_pos j').ne]
      rw [h0j, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hmid_last_succ, zero_mul]
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · intro _
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hmid_col0, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hl0 : liftBotRight V₂ l.succ 0 = 0 := by simp [liftBotRight]
      rw [hl0, mul_zero]
    · intro hij
      have hij' : j' ≠ i'.rev := fun heq ↦ hij (by ext; simp [heq]; omega)
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hmid_col0, zero_mul, zero_add]
      have hblk :
          (∑ l : Fin n,
            (liftTopLeft V₁ * X₂) i'.castSucc l.succ * liftBotRight V₂ l.succ j'.succ) =
            (V₁ * Y * V₂) i' j' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hmid_block]
        have hbr : liftBotRight V₂ l.succ j'.succ = V₂ l j' := by simp [liftBotRight]
        rw [hbr]
      rw [hblk]
      exact hVY i' j' hij'

private theorem exists_isUpperUnitriangular_mul_mem_antiDiag {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (X : Matrix (Fin n) (Fin n) R),
      (∀ k : Fin n, IsUnit (lowerLeftMinor k X)) →
      ∃ M₁ M₂ : Matrix (Fin n) (Fin n) R,
        M₁.IsUpperUnitriangular ∧ M₂.IsUpperUnitriangular ∧ IsAntiDiag (M₁ * X * M₂)
  | 0, _, _ =>
    ⟨1, 1, Matrix.isUpperUnitriangular_one, Matrix.isUpperUnitriangular_one,
      fun i ↦ Fin.elim0 i⟩
  | n + 1, X, hX => by
    obtain ⟨L₀, R₀, hL₀, hR₀, hcol0, hlast, hY_minors⟩ :=
      exists_border_clear_firstCol_lastRow X hX
    obtain ⟨V₁, V₂, hV₁, hV₂, hVY⟩ :=
      exists_isUpperUnitriangular_mul_mem_antiDiag
        (Matrix.of fun i j : Fin n ↦ (L₀ * X * R₀) i.castSucc j.succ) hY_minors
    refine ⟨liftTopLeft V₁ * L₀, R₀ * liftBotRight V₂,
      (isUpperUnitriangular_liftTopLeft hV₁).mul hL₀,
      hR₀.mul (isUpperUnitriangular_liftBotRight hV₂), ?_⟩
    have hassoc :
        (liftTopLeft V₁ * L₀) * X * (R₀ * liftBotRight V₂) =
          liftTopLeft V₁ * (L₀ * X * R₀) * liftBotRight V₂ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact isAntiDiag_liftTopLeft_mul_liftBotRight hcol0 hlast hVY

/-- **Anti-Diagonal Gauss–Bruhat Elimination**: over any commutative ring `R`, if all lower-left
corner minors of `X : Matrix (Fin n) (Fin n) R` are units, there exist upper-unitriangular group
elements `u₁, u₂ : TauCeti.upperUnitriangularGroup (Fin n) R` such that `u₁ * X * u₂⁻¹` lies in the
anti-diagonal submodule `Matrix.antiDiagSubmodule R n`. -/
theorem exists_upperUnitriangularGroup_mul_inv_mem_antiDiag {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (hX : ∀ k : Fin n, IsUnit (lowerLeftMinor k X)) :
    ∃ u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) R,
      ((u₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
        (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) ∈ antiDiagSubmodule R n := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hanti⟩ := exists_isUpperUnitriangular_mul_mem_antiDiag X hX
  let u₁ : TauCeti.upperUnitriangularGroup (Fin n) R :=
    ⟨hM₁.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM₁⟩
  let g₂ : TauCeti.upperUnitriangularGroup (Fin n) R :=
    ⟨hM₂.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM₂⟩
  refine ⟨u₁, g₂⁻¹, ?_⟩
  rw [inv_inv, mem_antiDiagSubmodule_iff]
  simpa [u₁, g₂] using hanti

/-- Over a field `K`, any `n × n` matrix `X` whose lower-left corner minors are all nonzero can be
reduced into `Matrix.antiDiagSubmodule K n` by two-sided `UT(n)` multiplication `u₁ * X * u₂⁻¹`. -/
theorem exists_upperUnitriangularGroup_mul_inv_mem_antiDiag_of_ne_zero
    {K : Type*} [Field K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (hX : ∀ k : Fin n, lowerLeftMinor k X ≠ 0) :
    ∃ u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) K,
      ((u₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) ∈ antiDiagSubmodule K n :=
  exists_upperUnitriangularGroup_mul_inv_mem_antiDiag X fun k ↦ (hX k).isUnit

/-- If `u₁ * X * u₂⁻¹ ∈ antiDiagSubmodule R n`, then `u₁ * X ∈ lowerAntiTriangularSubmodule R n`. -/
theorem mul_mem_lowerAntiTriangularSubmodule_of_mul_inv_mem_antiDiag {R : Type*} [Ring R] {n : ℕ}
    {u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) R} {X : Matrix (Fin n) (Fin n) R}
    (h : ((u₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
      (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) ∈ antiDiagSubmodule R n) :
    ((u₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X ∈ lowerAntiTriangularSubmodule R n := by
  have hmul := mul_mem_lowerAntiTriangularSubmodule_of_upperUnitriangularGroup
    (antiDiagSubmodule_le_lowerAntiTriangularSubmodule R n h) u₂
  have hinv_mul :
      (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) *
        ((u₂ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
    change ↑((u₂⁻¹ * u₂ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) =
      (1 : Matrix (Fin n) (Fin n) R)
    rw [inv_mul_cancel, OneMemClass.coe_one, Units.val_one]
  rwa [Matrix.mul_assoc, hinv_mul, Matrix.mul_one] at hmul

/-- If `u₁ * X * u₂⁻¹ ∈ antiDiagSubmodule R n`, then `X * u₂⁻¹ ∈ upperAntiTriangularSubmodule R n`.
-/
theorem mul_inv_mem_upperAntiTriangularSubmodule_of_mul_inv_mem_antiDiag {R : Type*} [Ring R]
    {n : ℕ} {u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) R} {X : Matrix (Fin n) (Fin n) R}
    (h : ((u₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
      (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) ∈ antiDiagSubmodule R n) :
    X * (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) ∈ upperAntiTriangularSubmodule R n := by
  have hmul := mul_mem_upperAntiTriangularSubmodule_of_upperUnitriangularGroup u₁⁻¹
    (antiDiagSubmodule_le_upperAntiTriangularSubmodule R n h)
  have hinv_mul :
      (((u₁⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) *
        ((u₁ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
    change ↑((u₁⁻¹ * u₁ : TauCeti.upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) =
      (1 : Matrix (Fin n) (Fin n) R)
    rw [inv_mul_cancel, OneMemClass.coe_one, Units.val_one]
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul] at hmul

end GaussBruhat

/-! ### 5. Triangular Transformations and Rational Function Field Generators -/

section TriangularTransform

/-- A family `g : Fin n × Fin n → A` in a commutative `K`-algebra `A` is obtained by a **triangular
transformation** over `K` from `f : Fin n × Fin n → A` if for every index `p`, `g p = f p * s + r`
where `s ≠ 0` and `r` are `K`-polynomial expressions in `{f q | q ≺ p}`. -/
def IsTriangularTransformSystem {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (f g : Fin n × Fin n → A) : Prop :=
  ∀ p : Fin n × Fin n,
    ∃ S R : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
      MvPolynomial.aeval (fun q ↦ f q.1) S ≠ 0 ∧
        g p = f p * MvPolynomial.aeval (fun q ↦ f q.1) S +
          MvPolynomial.aeval (fun q ↦ f q.1) R

/-- Definitional expansion of `Matrix.IsTriangularTransformSystem`. -/
theorem isTriangularTransformSystem_def {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (f g : Fin n × Fin n → A) :
    IsTriangularTransformSystem (K := K) f g ↔
      ∀ p : Fin n × Fin n,
        ∃ S R : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
          MvPolynomial.aeval (fun q ↦ f q.1) S ≠ 0 ∧
            g p = f p * MvPolynomial.aeval (fun q ↦ f q.1) S +
              MvPolynomial.aeval (fun q ↦ f q.1) R :=
  Iff.rfl

/-- Pushing a triangular transformation system forward along an injective `K`-algebra homomorphism
preserves `Matrix.IsTriangularTransformSystem`. -/
theorem IsTriangularTransformSystem.map_of_injective {K A B : Type*} [Field K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] {n : ℕ} {f g : Fin n × Fin n → A}
    (hfg : IsTriangularTransformSystem (K := K) f g) (φ : A →ₐ[K] B) (hφ : Function.Injective φ) :
    IsTriangularTransformSystem (K := K) (fun p ↦ φ (f p)) (fun p ↦ φ (g p)) := by
  intro p
  obtain ⟨S, R, hS0, hgp⟩ := hfg p
  have haeval : ∀ P : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
      φ (MvPolynomial.aeval (fun q ↦ f q.1) P) = MvPolynomial.aeval (fun q ↦ φ (f q.1)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X P₁ q h₁ => simp [map_mul, h₁]
  refine ⟨S, R, ?_, ?_⟩
  · rw [← haeval]
    exact (map_ne_zero_iff φ hφ).mpr hS0
  · apply_fun φ at hgp
    simpa [map_add, map_mul, haeval] using hgp

private lemma aeval_mem_intermediateField {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (F : IntermediateField K E) (P : MvPolynomial ι K) (v : ι → E) (hv : ∀ i, v i ∈ F) :
    MvPolynomial.aeval v P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact algebraMap_mem F c
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add]
    exact add_mem h₁ h₂
  | mul_X P₁ i h₁ =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem h₁ (hv i)

/-- In any field extension `E / K`, if `g` is obtained from `f` by a triangular transformation over
`K`, then `f` and `g` generate the exact same intermediate field over `K`. -/
theorem IsTriangularTransformSystem.adjoin_range_eq {K E : Type*} [Field K] [Field E]
    [Algebra K E] {n : ℕ} {f g : Fin n × Fin n → E}
    (hfg : IsTriangularTransformSystem (K := K) f g) :
    IntermediateField.adjoin K (Set.range g) = IntermediateField.adjoin K (Set.range f) := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    obtain ⟨S, R, -, hgp⟩ := hfg p
    have hmem : ∀ r : Fin n × Fin n, f r ∈ IntermediateField.adjoin K (Set.range f) :=
      fun r ↦ SetLike.mem_coe.mp (IntermediateField.subset_adjoin K (Set.range f) ⟨r, rfl⟩)
    have hs : MvPolynomial.aeval (fun q ↦ f q.1) S ∈ IntermediateField.adjoin K (Set.range f) :=
      aeval_mem_intermediateField (IntermediateField.adjoin K (Set.range f)) S
        (fun q ↦ f q.1) (fun q ↦ hmem q.1)
    have hr : MvPolynomial.aeval (fun q ↦ f q.1) R ∈ IntermediateField.adjoin K (Set.range f) :=
      aeval_mem_intermediateField (IntermediateField.adjoin K (Set.range f)) R
        (fun q ↦ f q.1) (fun q ↦ hmem q.1)
    rw [hgp]
    exact add_mem (mul_mem (hmem p) hs) hr
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    refine wellFounded_entryPrec.induction
      (C := fun p ↦ f p ∈ IntermediateField.adjoin K (Set.range g)) p fun p ih ↦ ?_
    obtain ⟨S, R, hS0, hgp⟩ := hfg p
    have hs : MvPolynomial.aeval (fun q ↦ f q.1) S ∈ IntermediateField.adjoin K (Set.range g) :=
      aeval_mem_intermediateField (IntermediateField.adjoin K (Set.range g)) S
        (fun q ↦ f q.1) (fun q ↦ ih q.1 q.2)
    have hr : MvPolynomial.aeval (fun q ↦ f q.1) R ∈ IntermediateField.adjoin K (Set.range g) :=
      aeval_mem_intermediateField (IntermediateField.adjoin K (Set.range g)) R
        (fun q ↦ f q.1) (fun q ↦ ih q.1 q.2)
    have hg : g p ∈ IntermediateField.adjoin K (Set.range g) :=
      SetLike.mem_coe.mp (IntermediateField.subset_adjoin K (Set.range g) ⟨p, rfl⟩)
    have hfp :
        f p = (g p - MvPolynomial.aeval (fun q ↦ f q.1) R) /
          MvPolynomial.aeval (fun q ↦ f q.1) S := by
      rw [hgp, add_sub_cancel_right, mul_div_cancel_right₀ _ hS0]
    rw [hfp]
    exact div_mem (sub_mem hg hr) hs

/-- A polynomial system `f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K` is obtained by a
**triangular transformation from the coordinate variables** `MvPolynomial.X` if
`IsTriangularTransformSystem MvPolynomial.X f` holds over `K`. -/
def IsTriangularTransformFromVars {K : Type*} [Field K] {n : ℕ}
    (f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K) : Prop :=
  IsTriangularTransformSystem (K := K) MvPolynomial.X f

/-- Definitional expansion of `Matrix.IsTriangularTransformFromVars`. -/
theorem isTriangularTransformFromVars_def {K : Type*} [Field K] {n : ℕ}
    (f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K) :
    IsTriangularTransformFromVars f ↔ IsTriangularTransformSystem (K := K) MvPolynomial.X f :=
  Iff.rfl

private lemma aeval_congr_of_vars {K σ A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {g₁ g₂ : σ → A} {u : MvPolynomial σ K} (h : ∀ q ∈ u.vars, g₁ q = g₂ q) :
    MvPolynomial.aeval g₁ u = MvPolynomial.aeval g₂ u := by
  classical
  rw [u.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  dsimp only
  rw [h q (MvPolynomial.support_subset_vars_of_mem_support hm hq)]

/-- Characterization of `Matrix.IsTriangularTransformFromVars` in terms of polynomial variable
supports `MvPolynomial.vars`: `f` is obtained by a triangular transformation from `MvPolynomial.X`
if and only if each `f p = X_p * s + r` with `s ≠ 0` and all variables of `s` and `r` strictly
preceding `p` under `Matrix.EntryPrec`. -/
theorem isTriangularTransformFromVars_iff_vars {K : Type*} [Field K] {n : ℕ}
    (f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K) :
    IsTriangularTransformFromVars f ↔
      ∀ p : Fin n × Fin n,
        ∃ s r : MvPolynomial (Fin n × Fin n) K,
          s ≠ 0 ∧
            (∀ q ∈ s.vars, EntryPrec q p) ∧
            (∀ q ∈ r.vars, EntryPrec q p) ∧
            f p = MvPolynomial.X p * s + r := by
  classical
  refine ⟨fun hf p ↦ ?_, fun hf p ↦ ?_⟩
  · obtain ⟨S, R, hS0, hfp⟩ := hf p
    have hvars : ∀ P : MvPolynomial {q : Fin n × Fin n // EntryPrec q p} K,
        ∀ q ∈ (MvPolynomial.aeval
          (fun q' : {q // EntryPrec q p} ↦
            (MvPolynomial.X q'.1 : MvPolynomial (Fin n × Fin n) K)) P).vars,
          EntryPrec q p := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add P₁ P₂ h₁ h₂ =>
        intro q hq
        rw [map_add] at hq
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hq) with h | h
        · exact h₁ q h
        · exact h₂ q h
      | mul_X P₁ q' h₁ =>
        intro q hq
        rw [map_mul, MvPolynomial.aeval_X] at hq
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hq) with h | h
        · exact h₁ q h
        · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h
          exact h ▸ q'.2
    exact ⟨_, _, hS0, hvars S, hvars R, hfp⟩
  · obtain ⟨s, r, hs0, hs, hr, hfp⟩ := hf p
    let π : MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial {q // EntryPrec q p} K :=
      MvPolynomial.aeval fun q ↦ if hq : EntryPrec q p then MvPolynomial.X ⟨q, hq⟩ else 0
    have hcomp : ∀ u : MvPolynomial (Fin n × Fin n) K,
        MvPolynomial.aeval (fun q' : {q // EntryPrec q p} ↦ MvPolynomial.X q'.1) (π u) =
          MvPolynomial.aeval
            (fun q : Fin n × Fin n ↦
              if EntryPrec q p then (MvPolynomial.X q : MvPolynomial (Fin n × Fin n) K) else 0)
            u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C c => simp [π]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, ih₁, ih₂]
      | mul_X u₁ q ih₁ =>
        rw [map_mul, map_mul, map_mul, ih₁]
        simp only [π, MvPolynomial.aeval_X]
        split_ifs with hq <;> simp
    have hsec : ∀ {u : MvPolynomial (Fin n × Fin n) K}, (∀ q ∈ u.vars, EntryPrec q p) →
        MvPolynomial.aeval (fun q' : {q // EntryPrec q p} ↦ MvPolynomial.X q'.1) (π u) = u := by
      intro u hu
      rw [hcomp u, aeval_congr_of_vars (K := K) (g₂ := MvPolynomial.X) fun q hq ↦ by
        split_ifs with h
        · rfl
        · exact absurd (hu q hq) h]
      simp
    refine ⟨π s, π r, ?_, ?_⟩
    · rw [hsec hs]
      exact hs0
    · rw [hsec hs, hsec hr]
      exact hfp

/-- If `f` is obtained by a triangular transformation from the matrix variables `MvPolynomial.X`,
then the rational images of `f` generate the entire rational function field
`FractionRing (MvPolynomial (Fin n × Fin n) K)` over `K`. -/
theorem adjoin_range_of_isTriangularTransformFromVars {K : Type*} [Field K] {n : ℕ}
    {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K} (hf : IsTriangularTransformFromVars f) :
    IntermediateField.adjoin K
        (Set.range fun p ↦
          algebraMap (MvPolynomial (Fin n × Fin n) K)
            (FractionRing (MvPolynomial (Fin n × Fin n) K)) (f p)) = ⊤ := by
  let ι := Fin n × Fin n
  let φ : MvPolynomial ι K →ₐ[K] FractionRing (MvPolynomial ι K) :=
    IsScalarTower.toAlgHom K (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  have hφ : Function.Injective φ :=
    IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  have hsys :
      IsTriangularTransformSystem (K := K) (MvPolynomial.fractionRingX K ι)
        (fun p ↦
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (f p)) :=
    hf.map_of_injective φ hφ
  rw [hsys.adjoin_range_eq, MvPolynomial.adjoin_range_fractionRingX_eq_top]

/-- If `f` is obtained by a triangular transformation from the matrix variables `MvPolynomial.X`,
then the rational images of `f` form a transcendence basis of
`FractionRing (MvPolynomial (Fin n × Fin n) K)` over `K`. -/
theorem isTranscendenceBasis_of_isTriangularTransformFromVars.{u} {K : Type u} [Field K] {n : ℕ}
    {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K} (hf : IsTriangularTransformFromVars f) :
    IsTranscendenceBasis K
      (fun p ↦
        algebraMap (MvPolynomial (Fin n × Fin n) K)
          (FractionRing (MvPolynomial (Fin n × Fin n) K)) (f p)) := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let ι := Fin n × Fin n
  let L := FractionRing (MvPolynomial ι K)
  let fRat : ι → L := fun p ↦ algebraMap (MvPolynomial ι K) L (f p)
  have hadj : IntermediateField.adjoin K (Set.range fRat) = ⊤ :=
    adjoin_range_of_isTriangularTransformFromVars hf
  have halg_top : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range fRat)) L := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ IntermediateField.adjoin K (Set.range fRat) := hadj ▸ trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin K (Set.range fRat))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fRat)) L :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin K (Set.range fRat))
      (IntermediateField.adjoin K (Set.range fRat)) L
  refine Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K fRat ?_
  rw [MvPolynomial.trdeg_fractionRing K ι]
  simp

/-- If `f` is obtained by a triangular transformation from the matrix variables `MvPolynomial.X`,
then the rational images of `f` are algebraically independent over `K`. -/
theorem algebraicIndependent_of_isTriangularTransformFromVars {K : Type*} [Field K] {n : ℕ}
    {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K} (hf : IsTriangularTransformFromVars f) :
    AlgebraicIndependent K
      (fun p ↦
        algebraMap (MvPolynomial (Fin n × Fin n) K)
          (FractionRing (MvPolynomial (Fin n × Fin n) K)) (f p)) :=
  (isTranscendenceBasis_of_isTriangularTransformFromVars hf).1

/-- Canonical `F`-algebra isomorphism `FractionRing (MvPolynomial ι F) ≃ₐ[F] E` induced by an
algebraically independent family `X : ι → E` that generates the entire field extension `E / F`. -/
noncomputable def aevalEquivFieldTop {F E ι : Type*} [Field F]
    [Field E] [Algebra F E] {X : ι → E} (hX : AlgebraicIndependent F X)
    (hadj : IntermediateField.adjoin F (Set.range X) = ⊤) :
    FractionRing (MvPolynomial ι F) ≃ₐ[F] E :=
  hX.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)

/-- Definitional expansion of `aevalEquivFieldTop`. -/
theorem aevalEquivFieldTop_def {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] {X : ι → E} (hX : AlgebraicIndependent F X)
    (hadj : IntermediateField.adjoin F (Set.range X) = ⊤) :
    aevalEquivFieldTop hX hadj =
      hX.aevalEquivField.trans
        ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv) :=
  rfl

private lemma aevalEquivFieldTop_fractionRingX_aux {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] {X : ι → E} (hX : AlgebraicIndependent F X)
    (hadj : IntermediateField.adjoin F (Set.range X) = ⊤) (p : ι) :
    aevalEquivFieldTop hX hadj (MvPolynomial.fractionRingX F ι p) = X p := by
  rw [aevalEquivFieldTop_def, MvPolynomial.fractionRingX_def]
  exact (hX.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X p)).trans
    (MvPolynomial.aeval_X X p)

/-- Evaluation of `aevalEquivFieldTop` on a canonical coordinate
`MvPolynomial.fractionRingX F ι p`. -/
theorem aevalEquivFieldTop_fractionRingX {F E ι : Type*} [Field F]
    [Field E] [Algebra F E] {X : ι → E} (hX : AlgebraicIndependent F X)
    (hadj : IntermediateField.adjoin F (Set.range X) = ⊤) (p : ι) :
    aevalEquivFieldTop hX hadj (MvPolynomial.fractionRingX F ι p) = X p :=
  aevalEquivFieldTop_fractionRingX_aux hX hadj p

/-- The `K`-algebra automorphism of `FractionRing (MvPolynomial (Fin n × Fin n) K)` induced by a
polynomial system `f` obtained via a triangular transformation from `MvPolynomial.X`, sending each
canonical coordinate `MvPolynomial.fractionRingX K (Fin n × Fin n) p` to the image of `f p`. -/
noncomputable def algEquivOfIsTriangularTransformFromVars {K : Type*} [Field K] {n : ℕ}
    {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K} (hf : IsTriangularTransformFromVars f) :
    FractionRing (MvPolynomial (Fin n × Fin n) K) ≃ₐ[K]
      FractionRing (MvPolynomial (Fin n × Fin n) K) :=
  aevalEquivFieldTop (algebraicIndependent_of_isTriangularTransformFromVars hf)
    (adjoin_range_of_isTriangularTransformFromVars hf)

/-- Definitional expansion of `algEquivOfIsTriangularTransformFromVars`. -/
theorem algEquivOfIsTriangularTransformFromVars_def {K : Type*} [Field K] {n : ℕ}
    {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K} (hf : IsTriangularTransformFromVars f) :
    algEquivOfIsTriangularTransformFromVars hf =
      aevalEquivFieldTop
        (X := fun p ↦
          algebraMap (MvPolynomial (Fin n × Fin n) K)
            (FractionRing (MvPolynomial (Fin n × Fin n) K)) (f p))
        (algebraicIndependent_of_isTriangularTransformFromVars hf)
        (adjoin_range_of_isTriangularTransformFromVars hf) :=
  rfl

private lemma algEquivOfIsTriangularTransformFromVars_fractionRingX_aux {K : Type*} [Field K]
    {n : ℕ} {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K}
    (hf : IsTriangularTransformFromVars f) (p : Fin n × Fin n) :
    algEquivOfIsTriangularTransformFromVars hf
        (MvPolynomial.fractionRingX K (Fin n × Fin n) p) =
      algebraMap (MvPolynomial (Fin n × Fin n) K)
        (FractionRing (MvPolynomial (Fin n × Fin n) K)) (f p) := by
  rw [algEquivOfIsTriangularTransformFromVars_def]
  exact aevalEquivFieldTop_fractionRingX _ _ p

attribute [irreducible] algEquivOfIsTriangularTransformFromVars

/-- On canonical coordinates `MvPolynomial.fractionRingX K (Fin n × Fin n) p`,
`algEquivOfIsTriangularTransformFromVars hf` evaluates to the image of `f p`. -/
theorem algEquivOfIsTriangularTransformFromVars_fractionRingX {K : Type*} [Field K] {n : ℕ}
    {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K} (hf : IsTriangularTransformFromVars f)
    (p : Fin n × Fin n) :
    algEquivOfIsTriangularTransformFromVars hf
        (MvPolynomial.fractionRingX K (Fin n × Fin n) p) =
      algebraMap (MvPolynomial (Fin n × Fin n) K)
        (FractionRing (MvPolynomial (Fin n × Fin n) K)) (f p) :=
  algEquivOfIsTriangularTransformFromVars_fractionRingX_aux hf p

/-- On polynomial elements `P : MvPolynomial (Fin n × Fin n) K`,
`algEquivOfIsTriangularTransformFromVars hf` evaluates `P` at the rational images of `f`. -/
@[simp, grind =]
theorem algEquivOfIsTriangularTransformFromVars_algebraMap {K : Type*} [Field K] {n : ℕ}
    {f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K} (hf : IsTriangularTransformFromVars f)
    (P : MvPolynomial (Fin n × Fin n) K) :
    algEquivOfIsTriangularTransformFromVars hf
        (algebraMap (MvPolynomial (Fin n × Fin n) K)
          (FractionRing (MvPolynomial (Fin n × Fin n) K)) P) =
      MvPolynomial.aeval
        (fun p ↦
          algebraMap (MvPolynomial (Fin n × Fin n) K)
            (FractionRing (MvPolynomial (Fin n × Fin n) K)) (f p)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    conv_lhs =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
  | mul_X P₁ p h₁ =>
    simp only [map_mul, h₁, MvPolynomial.aeval_X, ← MvPolynomial.fractionRingX_apply,
      algEquivOfIsTriangularTransformFromVars_fractionRingX]

end TriangularTransform

end Papers.arxiv_2405_07254.Matrix
