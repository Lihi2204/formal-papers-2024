module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic Nijenhuis Operators, Nijenhuis Eigenbases, and General Characterization

Core definitions, Theorem 1 (equivalence between admitting a regular semisimple algebraic
Nijenhuis operator and admitting a Nijenhuis eigenbasis), commuting spaces of algebraic Nijenhuis
operators, and Examples 1–3 from Section 1 and Section 3 of:

* Zhikhareva Ekaterina Sergeevna,
  *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*,
  `arXiv:2410.10536` (2024).

## Main declarations

* `Papers.arxiv_2410_10536.IsAlgebraicNijenhuis`: vanishing Nijenhuis torsion for a linear
  endomorphism on a Lie algebra, defined via
  `LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket K L)`.
* `Papers.arxiv_2410_10536.IsRegularSemisimple`: diagonalizability with pairwise distinct
  eigenvalues (existence of an eigenbasis with injective eigenvalue family).
* `Papers.arxiv_2410_10536.IsNijenhuisEigenbasis`: a finite basis `b : Module.Basis (Fin n) K L`
  such that `⁅b i, b j⁆ ∈ Submodule.span K {b i, b j}` for all `i, j`, equivalently every pair
  `b i, b j` spans a two-dimensional Lie subalgebra.
* `Papers.arxiv_2410_10536.AdmitsRegularSemisimpleNijenhuis`,
  `Papers.arxiv_2410_10536.AdmitsNijenhuisEigenbasis`: existence predicates invariant under
  `LieEquiv`.
* `Papers.arxiv_2410_10536.admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis`:
  Theorem 1, proved over any field of characteristic `0` (in particular `ℝ` and
  `ℂ`).
* `Papers.arxiv_2410_10536.diagOp`,
  `Papers.arxiv_2410_10536.isAlgebraicNijenhuis_diagOp_of_isNijenhuisEigenbasis`,
  `Papers.arxiv_2410_10536.commute_diagOp`: diagonal Nijenhuis operators from a Nijenhuis
  eigenbasis and their pairwise commutativity.
* `Papers.arxiv_2410_10536.sokolovNijenhuisOp`,
  `Papers.arxiv_2410_10536.isAlgebraicNijenhuis_sokolovNijenhuisOp`: Example 1 on
  $\mathfrak{gl}(n)$.
* `Papers.arxiv_2410_10536.centralExtNijenhuisOp`,
  `Papers.arxiv_2410_10536.isAlgebraicNijenhuis_centralExtNijenhuisOp`: Example 2 on a
  one-dimensional central extension $\mathfrak{g} \oplus \mathfrak{c}$.
* `Papers.arxiv_2410_10536.isLieAbelian_of_isNilpotent_of_isNijenhuisEigenbasis`,
  `Papers.arxiv_2410_10536.isLieAbelian_of_isNilpotent_of_admitsRegularSemisimpleNijenhuis`:
  Example 3 (a nilpotent Lie algebra admitting a Nijenhuis eigenbasis or regular semisimple
  algebraic Nijenhuis operator is abelian).

## Source correspondence

* Section 1, equation `\eqref{def}`: `IsAlgebraicNijenhuis`.
* Section 1, Example 1 (`main.tex:81-93`): `sokolovNijenhuisOp`,
  `isAlgebraicNijenhuis_sokolovNijenhuisOp`.
* Section 1, Example 2 (`main.tex:95-109`): `centralExtNijenhuisOp`,
  `isAlgebraicNijenhuis_centralExtNijenhuisOp`, `centralExtNijenhuisOp_sq_eq_zero`,
  `isAlgebraicNijenhuis_of_range_le_center_of_sq_eq_zero`.
* Section 1, Theorem 1 (`\label{t1}`, `main.tex:115-127`) and Section 3:
  `IsRegularSemisimple`, `IsNijenhuisEigenbasis`, `isNijenhuisEigenbasis_iff_exists_coeffs`,
  `isNijenhuisEigenbasis_iff_lieSubalgebra`,
  `isNijenhuisEigenbasis_of_isAlgebraicNijenhuis_eigenvectors`,
  `admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis`,
  `admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real`,
  `admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex`.
* Section 1, commuting operators remark (`main.tex:132-134`): `diagOp`, `commute_diagOp`,
  `isAlgebraicNijenhuis_diagOp_of_isNijenhuisEigenbasis`, `eq_diagOp_of_commute_diagOp`.
* Section 1, Example 3 (`main.tex:136-146`):
  `isLieAbelian_of_isNilpotent_of_isNijenhuisEigenbasis`,
  `isLieAbelian_of_isNilpotent_of_admitsRegularSemisimpleNijenhuis`.

## Formalization Notes

None in Sections 1 and 3.
-/

public section

namespace Papers.arxiv_2410_10536

/-! ### 1. Algebraic Nijenhuis Operators and Basic Properties -/

section BasicDefs

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- An `K`-linear endomorphism `T : Module.End K L` of a Lie algebra `L` is an *algebraic
Nijenhuis operator* if its Nijenhuis torsion identically vanishes:
`T ⁅T x, y⁆ + T ⁅x, T y⁆ - ⁅T x, T y⁆ - T (T ⁅x, y⁆) = 0` for all `x, y : L`.

Defined directly via the canonical `LinearMap.nijenhuisTorsion` on `LieAlgebra.lieBracket K L`. -/
def IsAlgebraicNijenhuis (T : Module.End K L) : Prop :=
  LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket K L) T = 0

/-- Definitional unfolding of `IsAlgebraicNijenhuis`. -/
theorem isAlgebraicNijenhuis_def (T : Module.End K L) :
    IsAlgebraicNijenhuis (K := K) T =
      (LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket K L) T = 0) := by
  rfl

/-- Elementwise characterization of an algebraic Nijenhuis operator matching equation `\eqref{def}`:
`T ⁅T x, y⁆ + T ⁅x, T y⁆ - ⁅T x, T y⁆ - T (T ⁅x, y⁆) = 0` for all `x, y : L`. -/
@[simp]
theorem isAlgebraicNijenhuis_iff {T : Module.End K L} :
    IsAlgebraicNijenhuis (K := K) T ↔
      ∀ x y : L, T ⁅T x, y⁆ + T ⁅x, T y⁆ - ⁅T x, T y⁆ - T (T ⁅x, y⁆) = 0 := by
  rw [isAlgebraicNijenhuis_def]
  constructor
  · intro h x y
    have hxy := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    simp only [LinearMap.nijenhuisTorsion_apply, LieAlgebra.lieBracket_apply,
      LinearMap.zero_apply] at hxy
    have hneg : -(⁅T x, T y⁆ - T ⁅T x, y⁆ - T ⁅x, T y⁆ + T (T ⁅x, y⁆)) = 0 := by
      rw [hxy, neg_zero]
    convert hneg using 1
    abel
  · intro h
    ext x y
    simp only [LinearMap.nijenhuisTorsion_apply, LieAlgebra.lieBracket_apply,
      LinearMap.zero_apply]
    have hneg : -(T ⁅T x, y⁆ + T ⁅x, T y⁆ - ⁅T x, T y⁆ - T (T ⁅x, y⁆)) = 0 := by
      rw [h x y, neg_zero]
    convert hneg using 1
    abel

/-- Every linear endomorphism of an abelian Lie algebra is an algebraic Nijenhuis operator. -/
theorem isAlgebraicNijenhuis_of_isLieAbelian [IsLieAbelian L] (T : Module.End K L) :
    IsAlgebraicNijenhuis (K := K) T := by
  rw [isAlgebraicNijenhuis_iff]
  intro x y
  simp [trivial_lie_zero]

/-- Transport of the algebraic Nijenhuis condition along a Lie algebra isomorphism. -/
theorem isAlgebraicNijenhuis_conj {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') {T : Module.End K L} :
    IsAlgebraicNijenhuis (K := K) (e.toLinearEquiv.conj T) ↔ IsAlgebraicNijenhuis (K := K) T := by
  have hsymm : ∀ z : L', e.toLinearEquiv.symm z = e.symm z := fun _ ↦ rfl
  have hconj : ∀ z : L', (e.toLinearEquiv.conj T) z = e (T (e.symm z)) := fun z ↦ by
    simp [LinearEquiv.conj_apply, hsymm]
  simp only [isAlgebraicNijenhuis_iff, hconj]
  constructor
  · intro h x y
    have hxy := h (e x) (e y)
    simp only [LieEquiv.symm_apply_apply, ← LieEquiv.map_lie] at hxy
    exact e.injective (by simpa [map_sub, map_add, LieEquiv.map_lie] using hxy)
  · intro h x y
    have hxy := h (e.symm x) (e.symm y)
    have hmap : e (T ⁅T (e.symm x), e.symm y⁆ + T ⁅e.symm x, T (e.symm y)⁆ -
        ⁅T (e.symm x), T (e.symm y)⁆ - T (T ⁅e.symm x, e.symm y⁆)) = 0 := by
      rw [hxy, map_zero]
    have hbr : ∀ u v : L', e.symm ⁅u, v⁆ = ⁅e.symm u, e.symm v⁆ := fun u v ↦ e.symm.map_lie u v
    simpa only [map_sub, map_add, LieEquiv.map_lie, hbr, LieEquiv.symm_apply_apply] using hmap

/-- The diagonal endomorphism with eigenvalue family `lam` in a finite basis `b`. -/
noncomputable def diagOp {n : ℕ} (b : Module.Basis (Fin n) K L) (lam : Fin n → K) :
    Module.End K L :=
  b.constr K fun i ↦ lam i • b i

/-- Definitional unfolding of `diagOp`. -/
theorem diagOp_def {n : ℕ} (b : Module.Basis (Fin n) K L) (lam : Fin n → K) :
    diagOp b lam = b.constr K fun i ↦ lam i • b i := by
  rfl

/-- Action of `diagOp b lam` on a basis vector `b i`. -/
@[simp]
theorem diagOp_apply_basis {n : ℕ} (b : Module.Basis (Fin n) K L) (lam : Fin n → K) (i : Fin n) :
    diagOp b lam (b i) = lam i • b i := by
  simp [diagOp_def]

/-- Any two diagonal operators in the same basis pairwise commute. -/
theorem commute_diagOp {n : ℕ} (b : Module.Basis (Fin n) K L) (lam μ : Fin n → K) :
    Commute (diagOp b lam) (diagOp b μ) := by
  change diagOp b lam ∘ₗ diagOp b μ = diagOp b μ ∘ₗ diagOp b lam
  apply b.ext
  intro i
  simp [LinearMap.comp_apply, smul_smul, mul_comm]

/-- A finite-dimensional linear endomorphism `T : Module.End K L` is *regular semisimple* if it
admits an eigenbasis `b : Module.Basis (Fin (Module.finrank K L)) K L` with pairwise distinct
eigenvalues `lam : Fin (Module.finrank K L) → K`. -/
def IsRegularSemisimple (T : Module.End K L) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank K L)) K L) (lam : Fin (Module.finrank K L) → K),
    Function.Injective lam ∧ ∀ i, T (b i) = lam i • b i

/-- Definitional unfolding of `IsRegularSemisimple`. -/
theorem isRegularSemisimple_def (T : Module.End K L) :
    IsRegularSemisimple (K := K) T =
      (∃ (b : Module.Basis (Fin (Module.finrank K L)) K L) (lam : Fin (Module.finrank K L) → K),
        Function.Injective lam ∧ ∀ i, T (b i) = lam i • b i) := by
  rfl

/-- Characterization of `IsRegularSemisimple`. -/
@[simp]
theorem isRegularSemisimple_iff {T : Module.End K L} :
    IsRegularSemisimple (K := K) T ↔
      ∃ (b : Module.Basis (Fin (Module.finrank K L)) K L) (lam : Fin (Module.finrank K L) → K),
        Function.Injective lam ∧ ∀ i, T (b i) = lam i • b i :=
  Iff.rfl

/-- A basis `b : Module.Basis (Fin n) K L` is a *Nijenhuis eigenbasis* if the bracket of any two
basis vectors lies in their linear span: `⁅b i, b j⁆ ∈ Submodule.span K {b i, b j}`. -/
def IsNijenhuisEigenbasis {n : ℕ} (b : Module.Basis (Fin n) K L) : Prop :=
  ∀ i j : Fin n, ⁅b i, b j⁆ ∈ Submodule.span K ({b i, b j} : Set L)

/-- Definitional unfolding of `IsNijenhuisEigenbasis`. -/
theorem isNijenhuisEigenbasis_def {n : ℕ} (b : Module.Basis (Fin n) K L) :
    IsNijenhuisEigenbasis b =
      (∀ i j : Fin n, ⁅b i, b j⁆ ∈ Submodule.span K ({b i, b j} : Set L)) := by
  rfl

/-- Explicit coefficient form of `IsNijenhuisEigenbasis`:
`⁅b i, b j⁆ = α • b i + β • b j` for all `i, j`. -/
theorem isNijenhuisEigenbasis_iff_exists_coeffs {n : ℕ} (b : Module.Basis (Fin n) K L) :
    IsNijenhuisEigenbasis b ↔ ∀ i j : Fin n, ∃ α β : K, ⁅b i, b j⁆ = α • b i + β • b j := by
  simp only [isNijenhuisEigenbasis_def, Submodule.mem_span_pair, eq_comm]

/-- A Nijenhuis eigenbasis is invariant under checking only `i < j` (by skew-symmetry). -/
theorem isNijenhuisEigenbasis_iff_lt {n : ℕ} (b : Module.Basis (Fin n) K L) :
    IsNijenhuisEigenbasis b ↔ ∀ i j : Fin n, i < j →
      ∃ α β : K, ⁅b i, b j⁆ = α • b i + β • b j := by
  rw [isNijenhuisEigenbasis_iff_exists_coeffs]
  constructor
  · intro h i j _
    exact h i j
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · refine ⟨0, 0, ?_⟩
      simp
    · obtain ⟨α, β, hbr⟩ := h j i hji
      refine ⟨-β, -α, ?_⟩
      rw [← lie_skew, hbr]
      simp [add_comm]

/-- Every basis of an abelian Lie algebra is a Nijenhuis eigenbasis. -/
theorem isNijenhuisEigenbasis_of_isLieAbelian [IsLieAbelian L] {n : ℕ}
    (b : Module.Basis (Fin n) K L) : IsNijenhuisEigenbasis b := by
  intro i j
  rw [trivial_lie_zero]
  exact Submodule.zero_mem _

/-- Mapping a Nijenhuis eigenbasis through a Lie algebra isomorphism preserves the Nijenhuis
eigenbasis property. -/
theorem isNijenhuisEigenbasis_map {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') {n : ℕ} (b : Module.Basis (Fin n) K L) :
    IsNijenhuisEigenbasis (b.map e.toLinearEquiv) ↔ IsNijenhuisEigenbasis b := by
  simp only [isNijenhuisEigenbasis_iff_exists_coeffs, Module.Basis.map_apply,
    LieEquiv.coe_toLinearEquiv]
  constructor
  · intro h i j
    obtain ⟨α, β, hab⟩ := h i j
    refine ⟨α, β, e.injective ?_⟩
    simpa [LieEquiv.map_lie, map_add, map_smul] using hab
  · intro h i j
    obtain ⟨α, β, hab⟩ := h i j
    refine ⟨α, β, ?_⟩
    rw [← LieEquiv.map_lie, hab, map_add, map_smul, map_smul]

/-- Rescaling a Nijenhuis eigenbasis by units `c : Fin n → Kˣ` preserves the Nijenhuis eigenbasis
property. -/
theorem isNijenhuisEigenbasis_unitsSMul {n : ℕ} (b : Module.Basis (Fin n) K L)
    (c : Fin n → Kˣ) :
    IsNijenhuisEigenbasis (b.unitsSMul c) ↔ IsNijenhuisEigenbasis b := by
  simp only [isNijenhuisEigenbasis_iff_exists_coeffs, Module.Basis.unitsSMul_apply]
  constructor
  · intro h i j
    obtain ⟨α, β, hab⟩ := h i j
    let ciInv : K := ((c i)⁻¹ : Kˣ)
    let cjInv : K := ((c j)⁻¹ : Kˣ)
    refine ⟨cjInv * α, ciInv * β, ?_⟩
    have h1 : (c i : K) • ((c j : K) • ⁅b i, b j⁆) =
        α • ((c i : K) • b i) + β • ((c j : K) • b j) := by
      have hab' : (c j : K) • ((c i : K) • ⁅b i, b j⁆) =
          α • ((c i : K) • b i) + β • ((c j : K) • b j) := by
        simpa [Units.smul_def, smul_lie, lie_smul] using hab
      rw [smul_comm] at hab'
      exact hab'
    have h2 : ciInv • (cjInv • ((c i : K) • ((c j : K) • ⁅b i, b j⁆))) =
        ciInv • (cjInv • (α • ((c i : K) • b i) + β • ((c j : K) • b j))) :=
      congrArg (fun v ↦ ciInv • (cjInv • v)) h1
    have hci : ciInv * (c i : K) = 1 := Units.inv_mul (c i)
    have hcj : cjInv * (c j : K) = 1 := Units.inv_mul (c j)
    have hlhs : ciInv • (cjInv • ((c i : K) • ((c j : K) • ⁅b i, b j⁆))) = ⁅b i, b j⁆ := by
      rw [smul_smul, smul_smul, smul_smul]
      have hmul : ciInv * cjInv * (c i : K) * (c j : K) = 1 := by
        calc
          ciInv * cjInv * (c i : K) * (c j : K)
              = (ciInv * (c i : K)) * (cjInv * (c j : K)) := by ring
          _ = 1 * 1 := by rw [hci, hcj]
          _ = 1 := one_mul 1
      rw [hmul, one_smul]
    rw [hlhs] at h2
    rw [h2, smul_add, smul_add]
    congr 1
    · rw [smul_smul, smul_smul, smul_smul]
      congr 1
      calc
        ciInv * cjInv * α * (c i : K)
            = (ciInv * (c i : K)) * (cjInv * α) := by ring
        _ = 1 * (cjInv * α) := by rw [hci]
        _ = cjInv * α := one_mul _
    · rw [smul_smul, smul_smul, smul_smul]
      congr 1
      calc
        ciInv * cjInv * β * (c j : K)
            = (cjInv * (c j : K)) * (ciInv * β) := by ring
        _ = 1 * (ciInv * β) := by rw [hcj]
        _ = ciInv * β := one_mul _
  · intro h i j
    obtain ⟨α, β, hab⟩ := h i j
    refine ⟨(c j : K) * α, (c i : K) * β, ?_⟩
    simp only [Units.smul_def, smul_lie, lie_smul, hab, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring

end BasicDefs

section AdmitsDefs

/-- A Lie algebra `L` *admits a regular semisimple algebraic Nijenhuis operator* if there exists
`T : Module.End K L` which is both regular semisimple and an algebraic Nijenhuis operator. -/
def AdmitsRegularSemisimpleNijenhuis (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    Prop :=
  ∃ T : Module.End K L, IsRegularSemisimple (K := K) T ∧ IsAlgebraicNijenhuis (K := K) T

/-- Definitional unfolding of `AdmitsRegularSemisimpleNijenhuis`. -/
theorem admitsRegularSemisimpleNijenhuis_def {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] :
    AdmitsRegularSemisimpleNijenhuis K L =
      (∃ T : Module.End K L, IsRegularSemisimple (K := K) T ∧ IsAlgebraicNijenhuis (K := K) T) := by
  rfl

/-- A Lie algebra `L` *admits a Nijenhuis eigenbasis* if there exists a basis
`b : Module.Basis (Fin (Module.finrank K L)) K L` satisfying `IsNijenhuisEigenbasis b`. -/
def AdmitsNijenhuisEigenbasis (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank K L)) K L, IsNijenhuisEigenbasis b

/-- Definitional unfolding of `AdmitsNijenhuisEigenbasis`. -/
theorem admitsNijenhuisEigenbasis_def {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    AdmitsNijenhuisEigenbasis K L =
      (∃ b : Module.Basis (Fin (Module.finrank K L)) K L, IsNijenhuisEigenbasis b) := by
  rfl

end AdmitsDefs

/-! ### 2. Lie Equivalence Invariance and Two-Dimensional Subalgebra Characterization -/

section FieldBasic

variable {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieRing L'] [LieAlgebra K L']

/-- A basis `b` of a Lie algebra `L` over a field `K` is a Nijenhuis eigenbasis if and only if
every pair of distinct basis vectors `b i, b j` spans a two-dimensional Lie subalgebra of `L`. -/
theorem isNijenhuisEigenbasis_iff_lieSubalgebra {n : ℕ} (b : Module.Basis (Fin n) K L) :
    IsNijenhuisEigenbasis b ↔
      ∀ i j : Fin n, i ≠ j →
        ∃ S : LieSubalgebra K L,
          (S : Submodule K L) = Submodule.span K ({b i, b j} : Set L) ∧
            Module.finrank K S = 2 := by
  constructor
  · intro hb i j hij
    let V : Submodule K L := Submodule.span K ({b i, b j} : Set L)
    have hclosed : ∀ x ∈ V, ∀ y ∈ V, ⁅x, y⁆ ∈ V := by
      intro x hx y hy
      rw [Submodule.mem_span_pair] at hx hy
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨c₁, c₂, rfl⟩ := hy
      have hbr :
          ⁅a₁ • b i + a₂ • b j, c₁ • b i + c₂ • b j⁆ =
            (a₁ * c₂ - a₂ * c₁) • ⁅b i, b j⁆ := by
        have hji : ⁅b j, b i⁆ = -⁅b i, b j⁆ := by rw [← lie_skew]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
          hji, smul_neg, smul_smul, sub_smul]
        rw [mul_comm c₂ a₁, mul_comm c₁ a₂]
        abel
      rw [hbr]
      exact Submodule.smul_mem V _ (hb i j)
    let S : LieSubalgebra K L :=
      { toSubmodule := V
        lie_mem' := fun {x y} hx hy ↦ hclosed x hx y hy }
    refine ⟨S, rfl, ?_⟩
    have hli : LinearIndependent K ![b i, b j] := by
      have hinj : Function.Injective (fun k : Fin 2 ↦ if k = 0 then i else j) := by
        intro k₁ k₂ h
        fin_cases k₁ <;> fin_cases k₂
        · rfl
        · exact absurd h hij
        · exact absurd h.symm hij
        · rfl
      have hcomp := b.linearIndependent.comp (fun k : Fin 2 ↦ if k = 0 then i else j) hinj
      convert hcomp using 1
      ext k
      fin_cases k <;> rfl
    have hrange : Set.range ![b i, b j] = ({b i, b j} : Set L) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    change Module.finrank K V = 2
    rw [show V = Submodule.span K (Set.range ![b i, b j]) by rw [hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  · intro h i j
    by_cases hij : i = j
    · subst hij
      rw [lie_self]
      exact Submodule.zero_mem _
    · obtain ⟨S, hS, -⟩ := h i j hij
      have hbi : b i ∈ S := by
        change b i ∈ (S : Submodule K L)
        rw [hS]
        exact Submodule.subset_span (Set.mem_insert _ _)
      have hbj : b j ∈ S := by
        change b j ∈ (S : Submodule K L)
        rw [hS]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hmem : ⁅b i, b j⁆ ∈ (S : Submodule K L) := S.lie_mem hbi hbj
      rwa [hS] at hmem

/-- `AdmitsNijenhuisEigenbasis` is invariant under Lie algebra isomorphism. -/
theorem admitsNijenhuisEigenbasis_congr (e : L ≃ₗ⁅K⁆ L') :
    AdmitsNijenhuisEigenbasis K L ↔ AdmitsNijenhuisEigenbasis K L' := by
  have hdim : Module.finrank K L = Module.finrank K L' := e.toLinearEquiv.finrank_eq
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(b.map e.toLinearEquiv).reindex (finCongr hdim), ?_⟩
    intro i j
    have hmap := (isNijenhuisEigenbasis_map e b).mpr hb
      ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    simpa [Module.Basis.reindex_apply] using hmap
  · rintro ⟨b, hb⟩
    refine ⟨(b.map e.symm.toLinearEquiv).reindex (finCongr hdim.symm), ?_⟩
    intro i j
    have hmap := (isNijenhuisEigenbasis_map e.symm b).mpr hb
      ((finCongr hdim.symm).symm i) ((finCongr hdim.symm).symm j)
    simpa [Module.Basis.reindex_apply] using hmap

/-- `AdmitsRegularSemisimpleNijenhuis` is invariant under Lie algebra isomorphism. -/
theorem admitsRegularSemisimpleNijenhuis_congr (e : L ≃ₗ⁅K⁆ L') :
    AdmitsRegularSemisimpleNijenhuis K L ↔ AdmitsRegularSemisimpleNijenhuis K L' := by
  have hdim : Module.finrank K L = Module.finrank K L' := e.toLinearEquiv.finrank_eq
  constructor
  · rintro ⟨T, ⟨b, lam, hinj, heig⟩, hnij⟩
    refine ⟨e.toLinearEquiv.conj T, ?_, (isAlgebraicNijenhuis_conj e).mpr hnij⟩
    refine ⟨(b.map e.toLinearEquiv).reindex (finCongr hdim), lam ∘ (finCongr hdim).symm,
      hinj.comp (finCongr hdim).symm.injective, ?_⟩
    intro i
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.conj_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Function.comp_apply]
    rw [heig, map_smul]
  · rintro ⟨T, ⟨b, lam, hinj, heig⟩, hnij⟩
    refine ⟨e.symm.toLinearEquiv.conj T, ?_, (isAlgebraicNijenhuis_conj e.symm).mpr hnij⟩
    refine ⟨(b.map e.symm.toLinearEquiv).reindex (finCongr hdim.symm),
      lam ∘ (finCongr hdim.symm).symm,
      hinj.comp (finCongr hdim.symm).symm.injective, ?_⟩
    intro i
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.conj_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Function.comp_apply]
    rw [heig, map_smul]

end FieldBasic

/-! ### 3. Proof of Theorem 1 (Section 3) -/

section TheoremOne

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The key algebraic identity from Section 3: for eigenvectors `u, v` of `T` with eigenvalues
`μ, ν`, the Nijenhuis torsion equals `-(T - μ · id)(T - ν · id) ⁅u, v⁆`. -/
theorem nijenhuis_apply_eigenvectors {T : Module.End K L} {u v : L} {μ ν : K}
    (hu : T u = μ • u) (hv : T v = ν • v) :
    T ⁅T u, v⁆ + T ⁅u, T v⁆ - ⁅T u, T v⁆ - T (T ⁅u, v⁆) =
      -((T - μ • (LinearMap.id : Module.End K L))
        ((T - ν • (LinearMap.id : Module.End K L)) ⁅u, v⁆)) := by
  rw [hu, hv]
  simp only [smul_lie, lie_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, smul_sub, smul_smul]
  abel

/-- Coordinate formula for an operator `T` diagonal in a basis `b`. -/
private theorem repr_apply_of_eigenvectors {n : ℕ} {T : Module.End K L}
    (b : Module.Basis (Fin n) K L) (lam : Fin n → K) (heig : ∀ i, T (b i) = lam i • b i)
    (x : L) (k : Fin n) : b.repr (T x) k = lam k * b.repr x k := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, map_smul, heig, smul_smul, Module.Basis.repr_self,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Necessity in Theorem 1 (Section 3): if `T` is an algebraic Nijenhuis operator with eigenbasis
`b` and pairwise distinct eigenvalues `lam`, then `b` is a Nijenhuis eigenbasis. -/
theorem isNijenhuisEigenbasis_of_isAlgebraicNijenhuis_eigenvectors {n : ℕ}
    {T : Module.End K L} (hT : IsAlgebraicNijenhuis (K := K) T)
    (b : Module.Basis (Fin n) K L) (lam : Fin n → K) (hinj : Function.Injective lam)
    (heig : ∀ i, T (b i) = lam i • b i) : IsNijenhuisEigenbasis b := by
  intro i j
  have hzero :
      (T - lam i • (LinearMap.id : Module.End K L))
        ((T - lam j • (LinearMap.id : Module.End K L)) ⁅b i, b j⁆) = 0 := by
    have h1 := (isAlgebraicNijenhuis_iff.mp hT) (b i) (b j)
    rw [nijenhuis_apply_eigenvectors (heig i) (heig j), neg_eq_zero] at h1
    exact h1
  let w : L := ⁅b i, b j⁆
  have hT_coord := repr_apply_of_eigenvectors b lam heig
  have hcoord : ∀ k : Fin n, (lam k - lam i) * (lam k - lam j) * b.repr w k = 0 := by
    intro k
    have hzero_k :
        b.repr ((T - lam i • (LinearMap.id : Module.End K L))
          ((T - lam j • (LinearMap.id : Module.End K L)) w)) k = 0 := by
      rw [hzero, map_zero, Finsupp.zero_apply]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hT_coord] at hzero_k
    linear_combination hzero_k
  have hw_eq : w = b.repr w i • b i + b.repr w j • b j := by
    by_cases hij : i = j
    · subst hij
      have hw0 : w = 0 := lie_self (b i)
      simp [hw0]
    · conv_lhs => rw [← b.sum_repr w]
      have hterm : ∀ k : Fin n, k ≠ i → k ≠ j → b.repr w k = 0 := by
        intro k hki hkj
        have h1 : lam k - lam i ≠ 0 := sub_ne_zero.mpr (hinj.ne hki)
        have h2 : lam k - lam j ≠ 0 := sub_ne_zero.mpr (hinj.ne hkj)
        have h12 : (lam k - lam i) * (lam k - lam j) ≠ 0 := mul_ne_zero h1 h2
        exact (mul_eq_zero.mp (hcoord k)).resolve_left h12
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
      · rw [Finset.sum_pair hij]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hterm k hk.1 hk.2]
  rw [show ⁅b i, b j⁆ = w from rfl, hw_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Sufficiency in Theorem 1 (Section 3): given a Nijenhuis eigenbasis `b` and any scalar family
`lam : Fin n → K` (not necessarily distinct), the diagonal operator `diagOp b lam` is an algebraic
Nijenhuis operator. -/
theorem isAlgebraicNijenhuis_diagOp_of_isNijenhuisEigenbasis {n : ℕ}
    {b : Module.Basis (Fin n) K L} (hb : IsNijenhuisEigenbasis b) (lam : Fin n → K) :
    IsAlgebraicNijenhuis (K := K) (diagOp b lam) := by
  rw [isAlgebraicNijenhuis_def]
  apply b.ext
  intro i
  apply b.ext
  intro j
  simp only [LinearMap.nijenhuisTorsion_apply, LieAlgebra.lieBracket_apply, LinearMap.zero_apply]
  obtain ⟨α, β, hbr⟩ := (isNijenhuisEigenbasis_iff_exists_coeffs b).mp hb i j
  have h1 :
      diagOp b lam ⁅diagOp b lam (b i), b j⁆ + diagOp b lam ⁅b i, diagOp b lam (b j)⁆ -
        ⁅diagOp b lam (b i), diagOp b lam (b j)⁆ -
        diagOp b lam (diagOp b lam ⁅b i, b j⁆) = 0 := by
    rw [nijenhuis_apply_eigenvectors (diagOp_apply_basis b lam i) (diagOp_apply_basis b lam j),
      hbr]
    have hstep1 :
        (diagOp b lam - lam j • (LinearMap.id : Module.End K L)) (α • b i + β • b j) =
          (α * (lam i - lam j)) • b i := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul, diagOp_apply_basis, sub_self, smul_zero, add_zero, smul_sub, smul_smul,
        mul_sub, sub_smul]
    rw [hstep1]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      diagOp_apply_basis, sub_self, smul_zero, neg_zero]
  have hneg : -(diagOp b lam ⁅diagOp b lam (b i), b j⁆ + diagOp b lam ⁅b i, diagOp b lam (b j)⁆ -
      ⁅diagOp b lam (b i), diagOp b lam (b j)⁆ -
      diagOp b lam (diagOp b lam ⁅b i, b j⁆)) = 0 := by
    rw [h1, neg_zero]
  convert hneg using 1
  abel

/-- Every endomorphism commuting with a regular semisimple operator `diagOp b lam` (with injective
`lam`) is diagonal in `b`, hence is itself an algebraic Nijenhuis operator when `b` is a Nijenhuis
eigenbasis. This formalizes the Section 1 remark on spaces of commuting algebraic Nijenhuis
operators. -/
theorem eq_diagOp_of_commute_diagOp {n : ℕ} {b : Module.Basis (Fin n) K L} {lam : Fin n → K}
    (hinj : Function.Injective lam) {S : Module.End K L}
    (hcomm : Commute S (diagOp b lam)) :
    ∃ μ : Fin n → K, S = diagOp b μ := by
  refine ⟨fun i ↦ b.repr (S (b i)) i, ?_⟩
  apply b.ext
  intro i
  rw [diagOp_apply_basis]
  have hS : diagOp b lam (S (b i)) = lam i • S (b i) := by
    have h1 : (S ∘ₗ diagOp b lam) (b i) = (diagOp b lam ∘ₗ S) (b i) :=
      LinearMap.congr_fun hcomm (b i)
    simpa [LinearMap.comp_apply, map_smul] using h1.symm
  have hT_coord := repr_apply_of_eigenvectors b lam (diagOp_apply_basis b lam)
  have hzero_off : ∀ k : Fin n, k ≠ i → b.repr (S (b i)) k = 0 := by
    intro k hki
    have hk := congrArg (fun x ↦ b.repr x k) hS
    rw [hT_coord, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
    have hdiff : (lam k - lam i) * b.repr (S (b i)) k = 0 := by linear_combination hk
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hinj.ne hki))
  conv_lhs => rw [← b.sum_repr (S (b i))]
  rw [Finset.sum_eq_single i]
  · intro k _ hki
    simp [hzero_off k hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Theorem 1**: Over any field `K` of characteristic `0` (in particular `ℝ` or
`ℂ`), a Lie algebra `L` admits a regular semisimple algebraic Nijenhuis operator if and only if it
admits a Nijenhuis eigenbasis. -/
theorem admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis [CharZero K] :
    AdmitsRegularSemisimpleNijenhuis K L ↔ AdmitsNijenhuisEigenbasis K L := by
  constructor
  · rintro ⟨T, ⟨b, lam, hinj, heig⟩, hnij⟩
    exact ⟨b, isNijenhuisEigenbasis_of_isAlgebraicNijenhuis_eigenvectors hnij b lam hinj heig⟩
  · rintro ⟨b, hb⟩
    let lam : Fin (Module.finrank K L) → K := fun i ↦ (i.val : K)
    have hlam : Function.Injective lam := by
      intro i j hij
      exact Fin.ext (Nat.cast_injective hij)
    refine ⟨diagOp b lam, ⟨b, lam, hlam, diagOp_apply_basis b lam⟩,
      isAlgebraicNijenhuis_diagOp_of_isNijenhuisEigenbasis hb lam⟩

end TheoremOne

/-- Specialization of Theorem 1 to real Lie algebras. -/
theorem admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_real
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    AdmitsRegularSemisimpleNijenhuis ℝ L ↔ AdmitsNijenhuisEigenbasis ℝ L :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis

/-- Specialization of Theorem 1 to complex Lie algebras. -/
theorem admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis_complex
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] :
    AdmitsRegularSemisimpleNijenhuis ℂ L ↔ AdmitsNijenhuisEigenbasis ℂ L :=
  admitsRegularSemisimpleNijenhuis_iff_admitsNijenhuisEigenbasis

/-! ### 4. Examples 1–3 from Section 1 -/

section Examples

/-- **Example 1** (`main.tex:81-93`, Odesskii–Sokolov operator on an associative algebra, in
particular $\mathfrak{gl}(n) = \mathrm{Mat}_n(K)$): given `A₀, B₀` with `A₀^2 = 1` and `B₀^2 = 1`,
the linear operator `X ↦ A₀ * X * B₀ + B₀ * A₀ * X + B₀ * X - X * B₀`. -/
def sokolovNijenhuisOp {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (A₀ B₀ : A) :
    Module.End K A where
  toFun X := A₀ * X * B₀ + B₀ * A₀ * X + B₀ * X - X * B₀
  map_add' X Y := by noncomm_ring
  map_smul' c X := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, smul_sub]

/-- Evaluation formula for `sokolovNijenhuisOp`. -/
@[simp]
theorem sokolovNijenhuisOp_apply {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (A₀ B₀ X : A) :
    sokolovNijenhuisOp (K := K) A₀ B₀ X = A₀ * X * B₀ + B₀ * A₀ * X + B₀ * X - X * B₀ := by
  rfl

/-- **Example 1** (`main.tex:81-93`): For any pair of involutions `A₀^2 = 1`, `B₀^2 = 1` in an
associative `K`-algebra `A` (in particular `A = Matrix (Fin n) (Fin n) K`, i.e., $\mathfrak{gl}(n)$
equipped with the commutator bracket), `sokolovNijenhuisOp A₀ B₀` is an algebraic Nijenhuis
operator. -/
theorem isAlgebraicNijenhuis_sokolovNijenhuisOp {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {A₀ B₀ : A} (hA : A₀ * A₀ = 1) (hB : B₀ * B₀ = 1) :
    let : LieRing A := LieRing.ofAssociativeRing
    let : LieAlgebra K A := LieAlgebra.ofAssociativeAlgebra
    IsAlgebraicNijenhuis (K := K) (sokolovNijenhuisOp (K := K) A₀ B₀) := by
  let _ : LieRing A := LieRing.ofAssociativeRing
  let _ : LieAlgebra K A := LieAlgebra.ofAssociativeAlgebra
  rw [isAlgebraicNijenhuis_iff]
  intro X Y
  change
    sokolovNijenhuisOp (K := K) A₀ B₀
        (sokolovNijenhuisOp (K := K) A₀ B₀ X * Y - Y * sokolovNijenhuisOp (K := K) A₀ B₀ X) +
      sokolovNijenhuisOp (K := K) A₀ B₀
        (X * sokolovNijenhuisOp (K := K) A₀ B₀ Y - sokolovNijenhuisOp (K := K) A₀ B₀ Y * X) -
      (sokolovNijenhuisOp (K := K) A₀ B₀ X * sokolovNijenhuisOp (K := K) A₀ B₀ Y -
        sokolovNijenhuisOp (K := K) A₀ B₀ Y * sokolovNijenhuisOp (K := K) A₀ B₀ X) -
      sokolovNijenhuisOp (K := K) A₀ B₀
        (sokolovNijenhuisOp (K := K) A₀ B₀ (X * Y - Y * X)) = 0
  simp only [sokolovNijenhuisOp_apply]
  have h1 : ∀ u : A, A₀ * (A₀ * u) = u := fun u ↦ by rw [← mul_assoc, hA, one_mul]
  have h2 : ∀ u : A, B₀ * (B₀ * u) = u := fun u ↦ by rw [← mul_assoc, hB, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hB, mul_one, h1, h2]
  abel

/-- **Example 2 (general center principle)**: If an endomorphism `T` of a Lie algebra `L` has
image in `LieAlgebra.center K L` and satisfies `T ∘ₗ T = 0`, then `T` is an algebraic Nijenhuis
operator. This covers arbitrary one-dimensional central extensions `L` of a Lie algebra. -/
theorem isAlgebraicNijenhuis_of_range_le_center_of_sq_eq_zero {K L : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] {T : Module.End K L}
    (hrange : ∀ x : L, T x ∈ LieAlgebra.center K L)
    (hsq : T ∘ₗ T = 0) : IsAlgebraicNijenhuis (K := K) T := by
  rw [isAlgebraicNijenhuis_iff]
  intro x y
  have hx : ⁅T x, y⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K L L (T x)).mp (hrange x) y, neg_zero]
  have hy : ⁅x, T y⁆ = 0 := (LieModule.mem_maxTrivSubmodule K L L (T y)).mp (hrange y) x
  have hxy : ⁅T x, T y⁆ = 0 := (LieModule.mem_maxTrivSubmodule K L L (T y)).mp (hrange y) (T x)
  have hTT : T (T ⁅x, y⁆) = 0 := by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hsq ⁅x, y⁆
  simp [hx, hy, hxy, hTT]

/-- **Example 2** (`main.tex:95-109`): On the one-dimensional central extension `L × K`
(with `K` equipped with the trivial abelian Lie bracket), for any functional
`a : Module.Dual K L` and central element `η : K`, the operator `L (ξ, t) = (0, a ξ * η)`
maps `(ξ, 0) ↦ (0, a ξ * η)` and `(0, η) ↦ (0, 0)`. -/
def centralExtNijenhuisOp {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    (a : Module.Dual K L) (η : K) : Module.End K (L × K) where
  toFun p := (0, a p.1 * η)
  map_add' p q := by simp [add_mul]
  map_smul' c p := by simp [mul_assoc]

/-- Evaluation formula for `centralExtNijenhuisOp`. -/
@[simp]
theorem centralExtNijenhuisOp_apply {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    (a : Module.Dual K L) (η : K) (p : L × K) :
    centralExtNijenhuisOp a η p = (0, a p.1 * η) := by
  rfl

/-- `centralExtNijenhuisOp` has square zero (`L^2 = 0`). -/
theorem centralExtNijenhuisOp_sq_eq_zero {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    (a : Module.Dual K L) (η : K) :
    centralExtNijenhuisOp a η ∘ₗ centralExtNijenhuisOp a η = 0 := by
  ext p <;> simp

/-- **Example 2** (`main.tex:95-109`): For any Lie algebra `L`, any abelian Lie algebra `C`
(such as a one-dimensional center), any functional `a : Module.Dual K L`, and any `η : C`,
the operator `(ξ, c) ↦ (0, a ξ • η)` is an algebraic Nijenhuis operator on `L × C`. -/
theorem isAlgebraicNijenhuis_centralExtNijenhuisOp {K L C : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieRing C] [LieAlgebra K C] [IsLieAbelian C]
    (a : Module.Dual K L) (η : C) :
    IsAlgebraicNijenhuis (K := K)
      (LinearMap.inr K L C ∘ₗ (LinearMap.smulRight a η).comp (LinearMap.fst K L C)) := by
  apply isAlgebraicNijenhuis_of_range_le_center_of_sq_eq_zero
  · intro p
    rw [LieModule.mem_maxTrivSubmodule]
    intro q
    apply Prod.ext
    · simp
    · simp [trivial_lie_zero]
  · ext p <;> simp

/-- **Example 3** (`main.tex:136-146`, key 2D nilpotent lemma): If `x, y` satisfy
`⁅x, y⁆ ∈ Submodule.span K {x, y}` in a nilpotent Lie algebra over a field, then `⁅x, y⁆ = 0`. -/
theorem lie_eq_zero_of_isNilpotent_of_mem_span_pair {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieRing.IsNilpotent L] {x y : L}
    (h : ⁅x, y⁆ ∈ Submodule.span K ({x, y} : Set L)) : ⁅x, y⁆ = 0 := by
  obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp h
  have hxy : ⁅x, y⁆ = α • x + β • y := hab.symm
  have hiter_x : ∀ k : ℕ, (LieAlgebra.ad K L x)^[k + 1] y = β ^ k • ⁅x, y⁆ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, LieAlgebra.ad_apply, lie_smul, hxy, lie_add,
        lie_smul, lie_smul, lie_self, smul_zero, zero_add, ← hxy, smul_smul, pow_succ]
  have hiter_y : ∀ k : ℕ, (LieAlgebra.ad K L y)^[k + 1] x = (-α) ^ k • ⁅y, x⁆ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hyx : ⁅y, x⁆ = (-α) • x + (-β) • y := by
        rw [← lie_skew, hxy, neg_add, neg_smul, neg_smul]
      rw [Function.iterate_succ_apply', ih, LieAlgebra.ad_apply, lie_smul, hyx, lie_add,
        lie_smul, lie_smul, lie_self, smul_zero, add_zero, ← hyx, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent K L L
  have hmem_x : (LieAlgebra.ad K L x)^[k + 1] y ∈ LieModule.lowerCentralSeries K L L (k + 1) :=
    LieModule.iterate_toEnd_mem_lowerCentralSeries K L L x y (k + 1)
  have hmem_y : (LieAlgebra.ad K L y)^[k + 1] x ∈ LieModule.lowerCentralSeries K L L (k + 1) :=
    LieModule.iterate_toEnd_mem_lowerCentralSeries K L L y x (k + 1)
  have hbot : LieModule.lowerCentralSeries K L L (k + 1) = ⊥ := by
    have hle := LieModule.antitone_lowerCentralSeries K L L (Nat.le_succ k)
    rw [hk] at hle
    exact le_bot_iff.mp hle
  rw [hbot, LieSubmodule.mem_bot, hiter_x] at hmem_x
  rw [hbot, LieSubmodule.mem_bot, hiter_y] at hmem_y
  by_contra hne
  have hβ0 : β = 0 := by
    rcases smul_eq_zero.mp hmem_x with hβ | h0
    · exact eq_zero_of_pow_eq_zero hβ
    · exact absurd h0 hne
  have hα0 : α = 0 := by
    have hne' : ⁅y, x⁆ ≠ 0 := by
      intro h0
      exact hne (by rw [← lie_skew, h0, neg_zero])
    rcases smul_eq_zero.mp hmem_y with hα | h0
    · exact neg_eq_zero.mp (eq_zero_of_pow_eq_zero hα)
    · exact absurd h0 hne'
  exact hne (by simp [hxy, hα0, hβ0])

/-- **Example 3** (`main.tex:136-146`): Any nilpotent Lie algebra over a field admitting a
Nijenhuis eigenbasis is abelian (commutative). -/
theorem isLieAbelian_of_isNilpotent_of_isNijenhuisEigenbasis {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieRing.IsNilpotent L] {n : ℕ} {b : Module.Basis (Fin n) K L}
    (hb : IsNijenhuisEigenbasis b) : IsLieAbelian L := by
  constructor
  intro x y
  rw [← b.sum_repr x, ← b.sum_repr y, sum_lie]
  apply Finset.sum_eq_zero
  intro i _
  rw [lie_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [smul_lie, lie_smul, lie_eq_zero_of_isNilpotent_of_mem_span_pair (hb i j),
    smul_zero, smul_zero]

/-- **Example 3** (`main.tex:136-146`): Any nilpotent Lie algebra over a field admitting a regular
semisimple algebraic Nijenhuis operator is abelian (commutative). -/
theorem isLieAbelian_of_isNilpotent_of_admitsRegularSemisimpleNijenhuis {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing.IsNilpotent L]
    (h : AdmitsRegularSemisimpleNijenhuis K L) : IsLieAbelian L := by
  obtain ⟨T, ⟨b, lam, hinj, heig⟩, hnij⟩ := h
  exact isLieAbelian_of_isNilpotent_of_isNijenhuisEigenbasis
    (isNijenhuisEigenbasis_of_isAlgebraicNijenhuis_eigenvectors hnij b lam hinj heig)

end Examples

/-! ### 5. Equivalence Relations on Nijenhuis Eigenbases (Sections 2 & 6) -/

section EquivalenceDefs

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Two ordered bases `b₁, b₂` are *rescaling-equivalent* (Section 2, `main.tex:195-197`) if
there exist units `c : Fin n → Kˣ` such that `b₂ i = (c i : K) • b₁ i` for all `i`. -/
def RescaleEquiv {n : ℕ} (b₁ b₂ : Module.Basis (Fin n) K L) : Prop :=
  ∃ c : Fin n → Kˣ, ∀ i, b₂ i = (c i : K) • b₁ i

/-- Definitional unfolding of `RescaleEquiv`. -/
theorem rescaleEquiv_def {n : ℕ} (b₁ b₂ : Module.Basis (Fin n) K L) :
    RescaleEquiv b₁ b₂ = (∃ c : Fin n → Kˣ, ∀ i, b₂ i = (c i : K) • b₁ i) := by
  rfl

/-- `RescaleEquiv` is an equivalence relation on ordered bases. -/
theorem equivalence_rescaleEquiv (n : ℕ) :
    Equivalence (RescaleEquiv (K := K) (L := L) (n := n)) where
  refl b := ⟨fun _ ↦ 1, fun _ ↦ by simp⟩
  symm := by
    rintro b₁ b₂ ⟨c, hc⟩
    refine ⟨fun i ↦ (c i)⁻¹, fun i ↦ ?_⟩
    rw [hc i, ← Units.smul_def, ← Units.smul_def, inv_smul_smul]
  trans := by
    rintro b₁ b₂ b₃ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨fun i ↦ d i * c i, fun i ↦ ?_⟩
    rw [hd i, hc i, Units.val_mul, mul_smul]

/-- Two ordered bases `b₁, b₂` are *automorphism-rescaling equivalent* (Section 6,
`main.tex:397-399`) if there exist a Lie algebra automorphism `Φ : L ≃ₗ⁅K⁆ L` and nonzero scalars
(units) `μ : Fin n → Kˣ` such that `b₂ i = (μ i : K) • Φ (b₁ i)` for all `i`. -/
def AutRescaleEquiv {n : ℕ} (b₁ b₂ : Module.Basis (Fin n) K L) : Prop :=
  ∃ (Φ : L ≃ₗ⁅K⁆ L) (μ : Fin n → Kˣ), ∀ i, b₂ i = (μ i : K) • Φ (b₁ i)

/-- Definitional unfolding of `AutRescaleEquiv`. -/
theorem autRescaleEquiv_def {n : ℕ} (b₁ b₂ : Module.Basis (Fin n) K L) :
    AutRescaleEquiv b₁ b₂ =
      (∃ (Φ : L ≃ₗ⁅K⁆ L) (μ : Fin n → Kˣ), ∀ i, b₂ i = (μ i : K) • Φ (b₁ i)) := by
  rfl

/-- `AutRescaleEquiv` is an equivalence relation on ordered bases. -/
theorem equivalence_autRescaleEquiv (n : ℕ) :
    Equivalence (AutRescaleEquiv (K := K) (L := L) (n := n)) where
  refl b := ⟨LieEquiv.refl, fun _ ↦ 1, fun _ ↦ by simp⟩
  symm := by
    rintro b₁ b₂ ⟨Φ, μ, h⟩
    refine ⟨Φ.symm, fun i ↦ (μ i)⁻¹, fun i ↦ ?_⟩
    have h1 : Φ.symm (b₂ i) = (μ i : K) • b₁ i := by
      have := congrArg Φ.symm (h i)
      simpa [map_smul] using this
    rw [h1, ← Units.smul_def, ← Units.smul_def, inv_smul_smul]
  trans := by
    rintro b₁ b₂ b₃ ⟨Φ, μ, h₁⟩ ⟨Ψ, ν, h₂⟩
    refine ⟨Φ.trans Ψ, fun i ↦ ν i * μ i, fun i ↦ ?_⟩
    rw [h₂ i, h₁ i, map_smul, LieEquiv.trans_apply, Units.val_mul, mul_smul]

/-- Two regular semisimple algebraic Nijenhuis operators `T₁, T₂` are *equivalent* (Section 6,
`main.tex:397-399`) if they admit Nijenhuis eigenbases `b₁, b₂` related by `AutRescaleEquiv`. -/
def NijenhuisOpEquiv (T₁ T₂ : Module.End K L) : Prop :=
  ∃ (b₁ b₂ : Module.Basis (Fin (Module.finrank K L)) K L)
    (lam₁ lam₂ : Fin (Module.finrank K L) → K),
    Function.Injective lam₁ ∧ (∀ i, T₁ (b₁ i) = lam₁ i • b₁ i) ∧
    Function.Injective lam₂ ∧ (∀ i, T₂ (b₂ i) = lam₂ i • b₂ i) ∧
    AutRescaleEquiv b₁ b₂

/-- Definitional unfolding of `NijenhuisOpEquiv`. -/
theorem nijenhuisOpEquiv_def (T₁ T₂ : Module.End K L) :
    NijenhuisOpEquiv (K := K) T₁ T₂ =
      (∃ (b₁ b₂ : Module.Basis (Fin (Module.finrank K L)) K L)
        (lam₁ lam₂ : Fin (Module.finrank K L) → K),
        Function.Injective lam₁ ∧ (∀ i, T₁ (b₁ i) = lam₁ i • b₁ i) ∧
        Function.Injective lam₂ ∧ (∀ i, T₂ (b₂ i) = lam₂ i • b₂ i) ∧
        AutRescaleEquiv b₁ b₂) := by
  rfl

end EquivalenceDefs

end Papers.arxiv_2410_10536
