module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "WEAK
   $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$", arXiv:2402.13986,
   https://arxiv.org/abs/2402.13986, DOI: https://doi.org/10.1007/s10468-024-10309-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.Graded
public import PaperLib.Algebra.PolynomialIdentity.GroupAction.Basic
public import PaperLib.Algebra.PolynomialIdentity.GroupAction.Duality
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.List.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Weak $\mathbb{Z}_2$-Graded Polynomial Identities for $(M_2(D), \mathfrak{sl}_2(D))$

This module formalizes the basis of weak $\mathbb{Z}_2$-graded polynomial identities for the
associative-Lie pair $(M_2(D), \mathfrak{sl}_2(D))$ over an infinite integral domain `D`, where
$M_2(D) = M^{(0)} \oplus M^{(1)}$ is equipped with its natural $\mathbb{Z}_2$-grading into
diagonal and off-diagonal matrices:

1. **Natural $\mathbb{Z}_2$-grading (`natZ2Grading`)**: defines the diagonal (`0`) and
   off-diagonal (`1`) submodules of `Matrix (Fin 2) (Fin 2) D` indexed by
   `Additive (Multiplicative (ZMod 2))`, establishes `SetLike.GradedMonoid` and `GradedAlgebra`
   instances, and proves that `LieAlgebra.SpecialLinear.sl (Fin 2) D` is homogeneous for this
   grading.
2. **Graded variables and weak $\mathbb{Z}_2$-graded basis (`evenVar`, `oddVar`,
   `sl2Z2GradedBasis`)**: defines the even and odd variables in
   `FreeAlgebra D (ℕ × Multiplicative (ZMod 2))` and the three-element basis
   `sl2Z2GradedBasis D` inside the canonical `GradedAlgebra.weakGradedTIdeal` /
   `FreeAlgebra.weakGradedTIdealSpan` framework.
3. **Basis theorem (`sl2WeakZ2GradedIdeal_eq_span`)**: proves over any infinite integral
   domain `D` that `GradedAlgebra.weakGradedTIdeal D ℕ (natZ2Grading D)` of
   `LieAlgebra.SpecialLinear.sl (Fin 2) D` equals
   `FreeAlgebra.weakGradedTIdealSpan D (sl2Z2GradedBasis D)` via soundness, normal-form reduction,
   and linear independence of normal forms over `MvPolynomial (Fin 3 × ℕ) D`.

## Main declarations

- `natZ2Grading`, `instSetLikeGradedMonoidNatZ2Grading`,
  `instGradedAlgebraNatZ2Grading`, `isHomogeneous_sl_natZ2Grading`.
- `evenVar`, `oddVar`, `sl2Z2GradedBasis`, `Z2NormalWord`, `listMultideg`.
- `sl2WeakZ2GradedIdeal_eq_span`.

## Source correspondence

- `\label{Prop}` (`main.tex`, `arXiv:2402.13986v1`):
  `sl2WeakZ2GradedIdeal_eq_span`.

## Formalization notes

None.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2402_13986

open Matrix

/-! ### 1. Natural $\mathbb{Z}_2$-grading on $M_2(D)$ and homogeneity of $\mathfrak{sl}_2(D)$ -/

section NatZ2GradingIndex

/-- The degree-`0` (even) index in `Additive (Multiplicative (ZMod 2))`. -/
abbrev z2Even : Additive (Multiplicative (ZMod 2)) :=
  Additive.ofMul (1 : Multiplicative (ZMod 2))

/-- The degree-`1` (odd) index in `Additive (Multiplicative (ZMod 2))`. -/
abbrev z2Odd : Additive (Multiplicative (ZMod 2)) :=
  Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))

/-- Case analysis on `Additive (Multiplicative (ZMod 2))`: every element is either `0` or
`z2Odd`. -/
theorem eq_zero_or_eq_z2Odd (g : Additive (Multiplicative (ZMod 2))) :
    g = 0 ∨ g = z2Odd := by
  have h : (Additive.toMul g).toAdd = 0 ∨ (Additive.toMul g).toAdd = 1 := by
    generalize (Additive.toMul g).toAdd = z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h
  · left
    have h1 : Additive.toMul g = 1 := by rw [← ofAdd_toAdd (Additive.toMul g), h, ofAdd_zero]
    rw [← ofMul_toMul g, h1, ofMul_one]
  · right
    have h1 : Additive.toMul g = Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [← ofAdd_toAdd (Additive.toMul g), h]
    rw [← ofMul_toMul g, h1]

private theorem z2Odd_ne_zero : z2Odd ≠ (0 : Additive (Multiplicative (ZMod 2))) := by
  intro h
  have := congrArg (fun x ↦ (Additive.toMul x).toAdd) h
  simp [z2Odd] at this

private theorem z2Odd_add_z2Odd : z2Odd + z2Odd = 0 := by
  apply Additive.toMul.injective
  apply Multiplicative.toAdd.injective
  change (1 : ZMod 2) + 1 = 0
  decide

end NatZ2GradingIndex

section NatZ2GradingExplicit

variable (D : Type*) [CommRing D]

/-- The natural $\mathbb{Z}_2$-grading on `Matrix (Fin 2) (Fin 2) D`: grade `0` consists of
diagonal matrices and grade `1` consists of off-diagonal matrices. -/
def natZ2Grading (g : Additive (Multiplicative (ZMod 2))) :
    Submodule D (Matrix (Fin 2) (Fin 2) D) :=
  if g = 0 then
    { carrier := {A : Matrix (Fin 2) (Fin 2) D | A 0 1 = 0 ∧ A 1 0 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ⟨h01, h10⟩ ⟨h01', h10'⟩ ↦ ⟨by simp [h01, h01'], by simp [h10, h10']⟩
      smul_mem' := fun _ _ ⟨h01, h10⟩ ↦ ⟨by simp [h01], by simp [h10]⟩ }
  else
    { carrier := {A : Matrix (Fin 2) (Fin 2) D | A 0 0 = 0 ∧ A 1 1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ⟨h00, h11⟩ ⟨h00', h11'⟩ ↦ ⟨by simp [h00, h00'], by simp [h11, h11']⟩
      smul_mem' := fun _ _ ⟨h00, h11⟩ ↦ ⟨by simp [h00], by simp [h11]⟩ }

/-- Carrier characterization of `natZ2Grading` at degree `0`. -/
theorem natZ2Grading_zero_def :
    (natZ2Grading D 0 : Set (Matrix (Fin 2) (Fin 2) D)) =
      {A : Matrix (Fin 2) (Fin 2) D | A 0 1 = 0 ∧ A 1 0 = 0} := rfl

/-- Carrier characterization of `natZ2Grading` at degree `1`. -/
theorem natZ2Grading_odd_def :
    (natZ2Grading D z2Odd : Set (Matrix (Fin 2) (Fin 2) D)) =
      {A : Matrix (Fin 2) (Fin 2) D | A 0 0 = 0 ∧ A 1 1 = 0} := by
  simp [natZ2Grading]

end NatZ2GradingExplicit

section NatZ2GradingImplicit

variable {D : Type*} [CommRing D]

@[simp, grind =]
theorem mem_natZ2Grading_zero_iff {A : Matrix (Fin 2) (Fin 2) D} :
    A ∈ natZ2Grading D 0 ↔ A 0 1 = 0 ∧ A 1 0 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_natZ2Grading_odd_iff {A : Matrix (Fin 2) (Fin 2) D} :
    A ∈ natZ2Grading D z2Odd ↔ A 0 0 = 0 ∧ A 1 1 = 0 := by
  simp [natZ2Grading]

/-- Multiplicative grading instance `SetLike.GradedMonoid` on `natZ2Grading D`. -/
instance instSetLikeGradedMonoidNatZ2Grading : SetLike.GradedMonoid (natZ2Grading D) where
  one_mem := ⟨by simp, by simp⟩
  mul_mem i j A B hA hB := by
    rcases eq_zero_or_eq_z2Odd i with rfl | rfl <;>
      rcases eq_zero_or_eq_z2Odd j with rfl | rfl
    · rw [zero_add, mem_natZ2Grading_zero_iff]
      rw [mem_natZ2Grading_zero_iff] at hA hB
      exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hB.1],
             by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2, hB.2]⟩
    · rw [zero_add, mem_natZ2Grading_odd_iff]
      rw [mem_natZ2Grading_zero_iff] at hA; rw [mem_natZ2Grading_odd_iff] at hB
      exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hB.1],
             by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2, hB.2]⟩
    · rw [add_zero, mem_natZ2Grading_odd_iff]
      rw [mem_natZ2Grading_odd_iff] at hA; rw [mem_natZ2Grading_zero_iff] at hB
      exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hB.2],
             by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2, hB.1]⟩
    · rw [z2Odd_add_z2Odd, mem_natZ2Grading_zero_iff]
      rw [mem_natZ2Grading_odd_iff] at hA hB
      exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hB.2],
             by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2, hB.1]⟩

/-- Diagonal projection of a $2 \times 2$ matrix. -/
def diagPart (A : Matrix (Fin 2) (Fin 2) D) : Matrix (Fin 2) (Fin 2) D :=
  Matrix.of fun i j ↦ if i = j then A i j else 0

/-- Definitional characterization of `diagPart`. -/
theorem diagPart_def (A : Matrix (Fin 2) (Fin 2) D) :
    diagPart A = Matrix.of fun i j ↦ if i = j then A i j else 0 := rfl

@[simp, grind =]
theorem diagPart_apply (A : Matrix (Fin 2) (Fin 2) D) (i j : Fin 2) :
    diagPart A i j = if i = j then A i j else 0 := rfl

/-- Off-diagonal projection of a $2 \times 2$ matrix. -/
def offDiagPart (A : Matrix (Fin 2) (Fin 2) D) : Matrix (Fin 2) (Fin 2) D :=
  Matrix.of fun i j ↦ if i = j then 0 else A i j

/-- Definitional characterization of `offDiagPart`. -/
theorem offDiagPart_def (A : Matrix (Fin 2) (Fin 2) D) :
    offDiagPart A = Matrix.of fun i j ↦ if i = j then 0 else A i j := rfl

@[simp, grind =]
theorem offDiagPart_apply (A : Matrix (Fin 2) (Fin 2) D) (i j : Fin 2) :
    offDiagPart A i j = if i = j then 0 else A i j := rfl

/-- Every `diagPart A` belongs to the even (diagonal) component `natZ2Grading D 0`. -/
theorem diagPart_mem_natZ2Grading (A : Matrix (Fin 2) (Fin 2) D) :
    diagPart A ∈ natZ2Grading D 0 := ⟨by simp, by simp⟩

/-- Every `offDiagPart A` belongs to the odd (off-diagonal) component `natZ2Grading D z2Odd`. -/
theorem offDiagPart_mem_natZ2Grading (A : Matrix (Fin 2) (Fin 2) D) :
    offDiagPart A ∈ natZ2Grading D z2Odd := ⟨by simp, by simp⟩

private theorem diagPart_add_offDiagPart (A : Matrix (Fin 2) (Fin 2) D) :
    diagPart A + offDiagPart A = A := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Additive decomposition homomorphism `Matrix (Fin 2) (Fin 2) D →+ ⨁ g, natZ2Grading D g`
splitting a matrix into its diagonal and off-diagonal parts. -/
def natZ2DecomposeAddHom :
    Matrix (Fin 2) (Fin 2) D →+ ⨁ g, natZ2Grading D g where
  toFun A :=
    DirectSum.of (fun g ↦ natZ2Grading D g) 0 ⟨diagPart A, diagPart_mem_natZ2Grading A⟩ +
      DirectSum.of (fun g ↦ natZ2Grading D g) z2Odd
        ⟨offDiagPart A, offDiagPart_mem_natZ2Grading A⟩
  map_zero' := by
    have h0 : (⟨diagPart (0 : Matrix (Fin 2) (Fin 2) D),
        diagPart_mem_natZ2Grading 0⟩ : natZ2Grading D 0) = 0 := Subtype.ext (by ext i j; simp)
    have h1 : (⟨offDiagPart (0 : Matrix (Fin 2) (Fin 2) D),
        offDiagPart_mem_natZ2Grading 0⟩ : natZ2Grading D z2Odd) = 0 :=
      Subtype.ext (by ext i j; simp)
    rw [h0, h1, map_zero, map_zero, add_zero]
  map_add' A B := by
    have h0 : (⟨diagPart (A + B), diagPart_mem_natZ2Grading (A + B)⟩ : natZ2Grading D 0) =
        ⟨diagPart A, diagPart_mem_natZ2Grading A⟩ + ⟨diagPart B, diagPart_mem_natZ2Grading B⟩ :=
      Subtype.ext (by ext i j; by_cases h : i = j <;> simp [h])
    have h1 : (⟨offDiagPart (A + B), offDiagPart_mem_natZ2Grading (A + B)⟩ :
        natZ2Grading D z2Odd) =
        ⟨offDiagPart A, offDiagPart_mem_natZ2Grading A⟩ +
          ⟨offDiagPart B, offDiagPart_mem_natZ2Grading B⟩ :=
      Subtype.ext (by ext i j; by_cases h : i = j <;> simp [h])
    rw [h0, h1, map_add, map_add]; abel

@[simp, grind =]
theorem natZ2DecomposeAddHom_apply (A : Matrix (Fin 2) (Fin 2) D) :
    natZ2DecomposeAddHom A =
      DirectSum.of (fun g ↦ natZ2Grading D g) 0 ⟨diagPart A, diagPart_mem_natZ2Grading A⟩ +
        DirectSum.of (fun g ↦ natZ2Grading D g) z2Odd
          ⟨offDiagPart A, offDiagPart_mem_natZ2Grading A⟩ := rfl

/-- Definitional characterization of `natZ2DecomposeAddHom`. -/
theorem natZ2DecomposeAddHom_def :
    (natZ2DecomposeAddHom : Matrix (Fin 2) (Fin 2) D →+ ⨁ g, natZ2Grading D g) =
      { toFun := fun A ↦
          DirectSum.of (fun g ↦ natZ2Grading D g) 0 ⟨diagPart A, diagPart_mem_natZ2Grading A⟩ +
            DirectSum.of (fun g ↦ natZ2Grading D g) z2Odd
              ⟨offDiagPart A, offDiagPart_mem_natZ2Grading A⟩
        map_zero' := natZ2DecomposeAddHom.map_zero'
        map_add' := natZ2DecomposeAddHom.map_add' } := rfl

/-- Internal `Additive (Multiplicative (ZMod 2))`-graded algebra structure on
`Matrix (Fin 2) (Fin 2) D` via `natZ2Grading D`. -/
instance instGradedAlgebraNatZ2Grading : GradedAlgebra (natZ2Grading D) :=
  { instSetLikeGradedMonoidNatZ2Grading,
    DirectSum.Decomposition.ofAddHom (ℳ := natZ2Grading D) natZ2DecomposeAddHom
      (by ext1 A; simp [diagPart_add_offDiagPart])
      (by
        ext g x : 2
        simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply,
          natZ2DecomposeAddHom_apply]
        rcases eq_zero_or_eq_z2Odd g with rfl | rfl
        · have hx : (x : Matrix (Fin 2) (Fin 2) D) 0 1 = 0 ∧
              (x : Matrix (Fin 2) (Fin 2) D) 1 0 = 0 := x.2
          have hd : (⟨diagPart x.1, diagPart_mem_natZ2Grading x.1⟩ : natZ2Grading D 0) = x :=
            Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [hx.1, hx.2])
          have ho : (⟨offDiagPart x.1, offDiagPart_mem_natZ2Grading x.1⟩ :
              natZ2Grading D z2Odd) = 0 :=
            Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [hx.1, hx.2])
          rw [hd, ho, map_zero, add_zero]
        · have hx : (x : Matrix (Fin 2) (Fin 2) D) 0 0 = 0 ∧
              (x : Matrix (Fin 2) (Fin 2) D) 1 1 = 0 := x.2
          have hd : (⟨diagPart x.1, diagPart_mem_natZ2Grading x.1⟩ : natZ2Grading D 0) = 0 :=
            Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [hx.1, hx.2])
          have ho : (⟨offDiagPart x.1, offDiagPart_mem_natZ2Grading x.1⟩ :
              natZ2Grading D z2Odd) = x :=
            Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [hx.1, hx.2])
          rw [hd, ho, map_zero, zero_add]) with }

@[simp, grind =]
theorem decompose_natZ2Grading_zero (A : Matrix (Fin 2) (Fin 2) D) :
    (DirectSum.decompose (natZ2Grading D) A 0 : Matrix (Fin 2) (Fin 2) D) = diagPart A := by
  have h : DirectSum.decompose (natZ2Grading D) A 0 = (natZ2DecomposeAddHom A) 0 := rfl
  rw [h, natZ2DecomposeAddHom_apply, DirectSum.add_apply, DirectSum.of_eq_same,
    DirectSum.of_eq_of_ne _ _ _ z2Odd_ne_zero.symm, add_zero]

@[simp, grind =]
theorem decompose_natZ2Grading_odd (A : Matrix (Fin 2) (Fin 2) D) :
    (DirectSum.decompose (natZ2Grading D) A z2Odd : Matrix (Fin 2) (Fin 2) D) = offDiagPart A := by
  have h : DirectSum.decompose (natZ2Grading D) A z2Odd = (natZ2DecomposeAddHom A) z2Odd := rfl
  rw [h, natZ2DecomposeAddHom_apply, DirectSum.add_apply,
    DirectSum.of_eq_of_ne _ _ _ z2Odd_ne_zero, DirectSum.of_eq_same, zero_add]

/-- Membership in `LieAlgebra.SpecialLinear.sl (Fin 2) D` is equivalent to `A 0 0 + A 1 1 = 0`. -/
theorem mem_sl2_iff {A : Matrix (Fin 2) (Fin 2) D} :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) D ↔ A 0 0 + A 1 1 = 0 := by
  change Matrix.trace A = 0 ↔ A 0 0 + A 1 1 = 0
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- The Lie subalgebra `LieAlgebra.SpecialLinear.sl (Fin 2) D` is homogeneous with respect to the
natural $\mathbb{Z}_2$-grading `natZ2Grading D`: both diagonal and off-diagonal parts of a
traceless matrix are traceless. -/
theorem isHomogeneous_sl_natZ2Grading :
    DirectSum.SetLike.IsHomogeneous (natZ2Grading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  intro g A hA
  rw [mem_sl2_iff] at hA
  rcases eq_zero_or_eq_z2Odd g with rfl | rfl
  · rw [decompose_natZ2Grading_zero, mem_sl2_iff]; simpa using hA
  · rw [decompose_natZ2Grading_odd, mem_sl2_iff]; simp

end NatZ2GradingImplicit

/-! ### 2. Graded variables, pair endomorphisms, weak graded identities, and basis -/

section WeakZ2GradedExplicit

variable (D : Type*) [CommRing D]

/-- The `i`-th even (degree `0`) variable $y_i$ in `FreeAlgebra D (ℕ × Multiplicative (ZMod 2))`.
-/
def evenVar (i : ℕ) : FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
  FreeAlgebra.ι D (i, (1 : Multiplicative (ZMod 2)))

/-- Definitional characterization of `evenVar`. -/
theorem evenVar_def (i : ℕ) :
    evenVar D i = FreeAlgebra.ι D (i, (1 : Multiplicative (ZMod 2))) := rfl

/-- The `i`-th odd (degree `1`) variable $z_i$ in `FreeAlgebra D (ℕ × Multiplicative (ZMod 2))`.
-/
def oddVar (i : ℕ) : FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
  FreeAlgebra.ι D (i, Multiplicative.ofAdd (1 : ZMod 2))

/-- Definitional characterization of `oddVar`. -/
theorem oddVar_def (i : ℕ) :
    oddVar D i = FreeAlgebra.ι D (i, Multiplicative.ofAdd (1 : ZMod 2)) := rfl

/-- Every even variable `evenVar D i` lies in degree `0` of `FreeAlgebra.gradedGrading`. -/
@[simp]
theorem evenVar_mem_gradedGrading (i : ℕ) :
    evenVar D i ∈ FreeAlgebra.gradedGrading D ℕ (Multiplicative (ZMod 2)) 0 := by
  simpa [evenVar, ofMul_one] using
    FreeAlgebra.ι_mem_gradedGrading (R := D) (X := ℕ) (G := Multiplicative (ZMod 2)) i 1

/-- Every odd variable `oddVar D i` lies in degree `1` of `FreeAlgebra.gradedGrading`. -/
@[simp]
theorem oddVar_mem_gradedGrading (i : ℕ) :
    oddVar D i ∈ FreeAlgebra.gradedGrading D ℕ (Multiplicative (ZMod 2)) z2Odd :=
  FreeAlgebra.ι_mem_gradedGrading (R := D) (X := ℕ) (G := Multiplicative (ZMod 2)) i
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- The three-element basis of weak $\mathbb{Z}_2$-graded identities for
$(M_2(D), \mathfrak{sl}_2(D))$: $[y_0, y_1]$, $z_0 z_1 z_2 - z_2 z_1 z_0$, and
$y_0 z_0 + z_0 y_0$. -/
def sl2Z2GradedBasis : Set (FreeAlgebra D (ℕ × Multiplicative (ZMod 2))) :=
  {evenVar D 0 * evenVar D 1 - evenVar D 1 * evenVar D 0,
   oddVar D 0 * oddVar D 1 * oddVar D 2 - oddVar D 2 * oddVar D 1 * oddVar D 0,
   evenVar D 0 * oddVar D 0 + oddVar D 0 * evenVar D 0}

/-- Definitional characterization of `sl2Z2GradedBasis`. -/
theorem sl2Z2GradedBasis_def :
    sl2Z2GradedBasis D =
      {evenVar D 0 * evenVar D 1 - evenVar D 1 * evenVar D 0,
       oddVar D 0 * oddVar D 1 * oddVar D 2 - oddVar D 2 * oddVar D 1 * oddVar D 0,
       evenVar D 0 * oddVar D 0 + oddVar D 0 * evenVar D 0} := rfl

end WeakZ2GradedExplicit

/-! ### 3. Step 1 — Soundness of the three basis identities -/

section WeakZ2GradedSoundness

variable {D : Type*} [CommRing D]

private theorem satisfies_even_comm :
    GradedAlgebra.SatisfiesWeakGradedPoly D (natZ2Grading D)
      (LieAlgebra.SpecialLinear.sl (Fin 2) D)
      (evenVar D 0 * evenVar D 1 - evenVar D 1 * evenVar D 0) := by
  intro v hv _
  have h0 : v (0, 1) 0 1 = 0 ∧ v (0, 1) 1 0 = 0 := by simpa [ofMul_one] using hv 0 1
  have h1 : v (1, 1) 0 1 = 0 ∧ v (1, 1) 1 0 = 0 := by simpa [ofMul_one] using hv 1 1
  simp only [evenVar, map_sub, map_mul, FreeAlgebra.lift_ι_apply, sub_eq_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2, mul_comm]

private theorem satisfies_odd_triple :
    GradedAlgebra.SatisfiesWeakGradedPoly D (natZ2Grading D)
      (LieAlgebra.SpecialLinear.sl (Fin 2) D)
      (oddVar D 0 * oddVar D 1 * oddVar D 2 - oddVar D 2 * oddVar D 1 * oddVar D 0) := by
  intro v hv _
  have h0 : v (0, Multiplicative.ofAdd (1 : ZMod 2)) 0 0 = 0 ∧
      v (0, Multiplicative.ofAdd (1 : ZMod 2)) 1 1 = 0 := by
    simpa [z2Odd] using hv 0 (Multiplicative.ofAdd (1 : ZMod 2))
  have h1 : v (1, Multiplicative.ofAdd (1 : ZMod 2)) 0 0 = 0 ∧
      v (1, Multiplicative.ofAdd (1 : ZMod 2)) 1 1 = 0 := by
    simpa [z2Odd] using hv 1 (Multiplicative.ofAdd (1 : ZMod 2))
  have h2 : v (2, Multiplicative.ofAdd (1 : ZMod 2)) 0 0 = 0 ∧
      v (2, Multiplicative.ofAdd (1 : ZMod 2)) 1 1 = 0 := by
    simpa [z2Odd] using hv 2 (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [oddVar, map_sub, map_mul, FreeAlgebra.lift_ι_apply, sub_eq_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2] <;> ring

private theorem satisfies_even_odd_anticomm :
    GradedAlgebra.SatisfiesWeakGradedPoly D (natZ2Grading D)
      (LieAlgebra.SpecialLinear.sl (Fin 2) D)
      (evenVar D 0 * oddVar D 0 + oddVar D 0 * evenVar D 0) := by
  intro v hv hsl
  have h0 : v (0, 1) 0 1 = 0 ∧ v (0, 1) 1 0 = 0 := by simpa [ofMul_one] using hv 0 1
  have h1 : v (0, Multiplicative.ofAdd (1 : ZMod 2)) 0 0 = 0 ∧
      v (0, Multiplicative.ofAdd (1 : ZMod 2)) 1 1 = 0 := by
    simpa [z2Odd] using hv 0 (Multiplicative.ofAdd (1 : ZMod 2))
  have h11 : v (0, 1) 1 1 = -v (0, 1) 0 0 :=
    eq_neg_of_add_eq_zero_right (mem_sl2_iff.mp (hsl (0, 1)))
  simp only [evenVar, oddVar, map_add, map_mul, FreeAlgebra.lift_ι_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2, h11] <;> ring

/-- Soundness: every generator in `sl2Z2GradedBasis D` is a weak $\mathbb{Z}_2$-graded identity
of $(M_2(D), \mathfrak{sl}_2(D))$. -/
theorem sl2Z2GradedBasis_subset_weakGradedTIdeal :
    sl2Z2GradedBasis D ⊆
      (GradedAlgebra.weakGradedTIdeal D ℕ (natZ2Grading D)
        (LieAlgebra.SpecialLinear.sl (Fin 2) D) :
        Set (FreeAlgebra D (ℕ × Multiplicative (ZMod 2)))) := by
  intro f hf
  rw [SetLike.mem_coe, GradedAlgebra.mem_weakGradedTIdeal_iff]
  rcases hf with rfl | rfl | rfl
  · exact satisfies_even_comm
  · exact satisfies_odd_triple
  · exact satisfies_even_odd_anticomm

end WeakZ2GradedSoundness

/-! ### 4. Step 2 — Normal-form reduction modulo the three basis identities -/

section NormalWordData

/-- A canonical normal-form monomial index for $(M_2(D), \mathfrak{sl}_2(D))$:
`evens` is the sorted list of even variable indices, `oddPos` is the sorted list of odd-position
`z`-variable indices, and `evenPos` is the sorted list of even-position `z`-variable indices,
satisfying `evenPos.length ≤ oddPos.length ≤ evenPos.length + 1`. -/
structure Z2NormalWord where
  /-- Sorted list of even variable indices $a_1 \le \cdots \le a_p$. -/
  evens : List ℕ
  /-- Sorted list of odd-position odd variable indices $i_1 \le \cdots \le i_r$. -/
  oddPos : List ℕ
  /-- Sorted list of even-position odd variable indices $j_1 \le \cdots \le j_s$. -/
  evenPos : List ℕ
  /-- Sortedness of `evens`. -/
  evens_sorted : evens.Pairwise (· ≤ ·)
  /-- Sortedness of `oddPos`. -/
  oddPos_sorted : oddPos.Pairwise (· ≤ ·)
  /-- Sortedness of `evenPos`. -/
  evenPos_sorted : evenPos.Pairwise (· ≤ ·)
  /-- Length lower bound `evenPos.length ≤ oddPos.length`. -/
  len_le : evenPos.length ≤ oddPos.length
  /-- Length upper bound `oddPos.length ≤ evenPos.length + 1`. -/
  len_le_succ : oddPos.length ≤ evenPos.length + 1
  deriving DecidableEq

/-- Extensionality for `Z2NormalWord`. -/
@[ext]
theorem Z2NormalWord.ext {w₁ w₂ : Z2NormalWord}
    (he : w₁.evens = w₂.evens) (ho : w₁.oddPos = w₂.oddPos) (hp : w₁.evenPos = w₂.evenPos) :
    w₁ = w₂ := by
  cases w₁; cases w₂; simp only [Z2NormalWord.mk.injEq]; exact ⟨he, ho, hp⟩

/-- The multidegree `Finsupp (Fin 3 × ℕ) ℕ` encoding the multiplicities of indices in a list `l`
under variable slot `slot : Fin 3`. -/
noncomputable def listMultideg (slot : Fin 3) : List ℕ → (Fin 3 × ℕ →₀ ℕ)
  | [] => 0
  | k :: ks => Finsupp.single (slot, k) 1 + listMultideg slot ks

@[simp, grind =] theorem listMultideg_nil (slot : Fin 3) : listMultideg slot [] = 0 := rfl
@[simp, grind =] theorem listMultideg_cons (slot : Fin 3) (k : ℕ) (ks : List ℕ) :
    listMultideg slot (k :: ks) = Finsupp.single (slot, k) 1 + listMultideg slot ks := rfl

/-- Definitional expansion of `listMultideg`. -/
theorem listMultideg_def (slot : Fin 3) (l : List ℕ) :
    listMultideg slot l = match l with
      | [] => 0
      | k :: ks => Finsupp.single (slot, k) 1 + listMultideg slot ks := by
  cases l <;> rfl

private theorem listMultideg_apply_same (slot : Fin 3) (l : List ℕ) (k : ℕ) :
    listMultideg slot l (slot, k) = l.count k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [listMultideg_cons, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, true_and,
      ih, List.count_cons]
    by_cases h : a = k
    · subst h; simp [add_comm]
    · simp [h]

private theorem listMultideg_apply_ne {slot slot' : Fin 3} (h : slot ≠ slot') (l : List ℕ)
    (k : ℕ) : listMultideg slot l (slot', k) = 0 := by
  induction l with
  | nil => simp
  | cons a as ih => simp [listMultideg_cons, h, ih]

/-- Total multidegree of a normal word `w : Z2NormalWord` in the three variable slots
`a_k` (slot `0`), `b_k` (slot `1`), and `c_k` (slot `2`). -/
noncomputable def Z2NormalWord.multideg (w : Z2NormalWord) : Fin 3 × ℕ →₀ ℕ :=
  listMultideg 0 w.evens + listMultideg 1 w.oddPos + listMultideg 2 w.evenPos

/-- Definitional characterization of `Z2NormalWord.multideg`. -/
theorem Z2NormalWord.multideg_def (w : Z2NormalWord) :
    w.multideg = listMultideg 0 w.evens + listMultideg 1 w.oddPos + listMultideg 2 w.evenPos := rfl

private theorem Z2NormalWord.multideg_injective : Function.Injective Z2NormalWord.multideg := by
  intro w₁ w₂ h
  have hcount : ∀ (slot : Fin 3) (l₁ l₂ : List ℕ),
      (∀ k, listMultideg slot l₁ (slot, k) = listMultideg slot l₂ (slot, k)) →
      l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂ := by
    intro slot l₁ l₂ hc hs₁ hs₂
    have hperm : l₁.Perm l₂ := List.perm_iff_count.mpr fun k ↦ by
      simpa [listMultideg_apply_same] using hc k
    exact hperm.eq_of_pairwise' hs₁ hs₂
  have he := hcount 0 w₁.evens w₂.evens (fun k ↦ by
    have hk := DFunLike.congr_fun h ((0 : Fin 3), k)
    simpa [Z2NormalWord.multideg, listMultideg_apply_ne] using hk) w₁.evens_sorted w₂.evens_sorted
  have ho := hcount 1 w₁.oddPos w₂.oddPos (fun k ↦ by
    have hk := DFunLike.congr_fun h ((1 : Fin 3), k)
    simpa [Z2NormalWord.multideg, listMultideg_apply_ne] using hk) w₁.oddPos_sorted w₂.oddPos_sorted
  have hp := hcount 2 w₁.evenPos w₂.evenPos (fun k ↦ by
    have hk := DFunLike.congr_fun h ((2 : Fin 3), k)
    simpa [Z2NormalWord.multideg, listMultideg_apply_ne] using hk)
    w₁.evenPos_sorted w₂.evenPos_sorted
  exact Z2NormalWord.ext he ho hp

end NormalWordData

section NormalWordPolyDefs

variable (D : Type*) [CommRing D]

/-- The product of even variables `evenVar D a₁ * ⋯ * evenVar D aₚ`. -/
def evenWord (l : List ℕ) : FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
  (l.map (evenVar D)).prod

/-- Definitional characterization of `evenWord`. -/
theorem evenWord_def (l : List ℕ) :
    evenWord D l = (l.map (evenVar D)).prod := rfl

/-- The interleaved product of odd variables $z_{i_1} z_{j_1} z_{i_2} z_{j_2} \cdots$ built from
the odd-position list `b` and even-position list `c`. -/
def oddWord : List ℕ → List ℕ → FreeAlgebra D (ℕ × Multiplicative (ZMod 2))
  | [], _ => 1
  | i :: _, [] => oddVar D i
  | i :: bs, j :: cs => oddVar D i * oddVar D j * oddWord bs cs

/-- Definitional expansion of `oddWord` via pattern matching. -/
theorem oddWord_def (b c : List ℕ) :
    oddWord D b c = match b, c with
      | [], _ => 1
      | i :: _, [] => oddVar D i
      | i :: bs, j :: cs => oddVar D i * oddVar D j * oddWord D bs cs := by
  cases b <;> cases c <;> rfl

/-- The normal-form monomial in `FreeAlgebra D (ℕ × Multiplicative (ZMod 2))` associated with
`w : Z2NormalWord`. -/
def Z2NormalWord.toPoly (w : Z2NormalWord) :
    FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
  evenWord D w.evens * oddWord D w.oddPos w.evenPos

/-- Definitional characterization of `Z2NormalWord.toPoly`. -/
theorem Z2NormalWord.toPoly_def (w : Z2NormalWord) :
    w.toPoly D = evenWord D w.evens * oddWord D w.oddPos w.evenPos := rfl

private abbrev basisIdeal : TwoSidedIdeal (FreeAlgebra D (ℕ × Multiplicative (ZMod 2))) :=
  FreeAlgebra.weakGradedTIdealSpan D (sl2Z2GradedBasis D)

end NormalWordPolyDefs

section NormalFormSpan

variable {D : Type*} [CommRing D]

@[simp, grind =] theorem evenWord_nil : evenWord D [] = 1 := rfl
@[simp, grind =] theorem evenWord_cons (a : ℕ) (l : List ℕ) :
    evenWord D (a :: l) = evenVar D a * evenWord D l := rfl

@[simp, grind =] theorem oddWord_nil (c : List ℕ) : oddWord D [] c = 1 := rfl
@[simp, grind =] theorem oddWord_cons_nil (i : ℕ) (bs : List ℕ) :
    oddWord D (i :: bs) [] = oddVar D i := rfl
@[simp, grind =] theorem oddWord_cons_cons (i j : ℕ) (bs cs : List ℕ) :
    oddWord D (i :: bs) (j :: cs) = oddVar D i * oddVar D j * oddWord D bs cs := rfl

private theorem isGradedValuation_varRename (fe fo : ℕ → ℕ) :
    GradedAlgebra.IsGradedValuation (FreeAlgebra.gradedGrading D ℕ (Multiplicative (ZMod 2)))
      (fun p ↦ if p.2 = 1 then evenVar D (fe p.1) else oddVar D (fo p.1)) := by
  intro x g
  by_cases hg : g = 1
  · subst hg; simp [ofMul_one]
  · have hg1 : g = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases eq_zero_or_eq_z2Odd (Additive.ofMul g) with h | h
      · exact absurd (by simpa [ofMul_one] using h) hg
      · exact Additive.ofMul.injective h
    subst hg1; simp [hg]

private def varRenameEnd (fe fo : ℕ → ℕ) :
    FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) →ₐ[D]
      FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
  FreeAlgebra.lift D fun p ↦ if p.2 = 1 then evenVar D (fe p.1) else oddVar D (fo p.1)

private theorem isWeakGradedPairEnd_varRenameEnd (fe fo : ℕ → ℕ) :
    FreeAlgebra.IsWeakGradedPairEnd (varRenameEnd (D := D) fe fo) := by
  refine FreeAlgebra.isWeakGradedPairEnd_lift (isGradedValuation_varRename fe fo) fun p ↦ ?_
  by_cases hp : p.2 = 1
  · simp only [hp, ↓reduceIte, evenVar]
    exact FreeAlgebra.ι_mem_freeLieGSubalgebra (fe p.1, 1)
  · simp only [hp, ↓reduceIte, oddVar]
    exact FreeAlgebra.ι_mem_freeLieGSubalgebra (fo p.1, Multiplicative.ofAdd (1 : ZMod 2))

private theorem even_comm_mem_basisIdeal (i j : ℕ) :
    evenVar D i * evenVar D j - evenVar D j * evenVar D i ∈ basisIdeal D := by
  let θ := varRenameEnd (D := D) (fun n ↦ if n = 0 then i else j) id
  have hθ : θ (evenVar D 0 * evenVar D 1 - evenVar D 1 * evenVar D 0) =
      evenVar D i * evenVar D j - evenVar D j * evenVar D i := by simp [θ, varRenameEnd, evenVar]
  exact hθ ▸ FreeAlgebra.apply_mem_weakGradedTIdealSpan (Set.mem_insert _ _)
    (isWeakGradedPairEnd_varRenameEnd _ _)

private theorem odd_triple_mem_basisIdeal (i j k : ℕ) :
    oddVar D i * oddVar D j * oddVar D k - oddVar D k * oddVar D j * oddVar D i ∈
      basisIdeal D := by
  let θ := varRenameEnd (D := D) id (fun n ↦ if n = 0 then i else if n = 1 then j else k)
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) :=
    fun h ↦ z2Odd_ne_zero (by simpa [z2Odd, ofMul_one] using congrArg Additive.ofMul h)
  have hθ : θ (oddVar D 0 * oddVar D 1 * oddVar D 2 - oddVar D 2 * oddVar D 1 * oddVar D 0) =
      oddVar D i * oddVar D j * oddVar D k - oddVar D k * oddVar D j * oddVar D i := by
    simp [θ, varRenameEnd, oddVar, hne]
  exact hθ ▸ FreeAlgebra.apply_mem_weakGradedTIdealSpan
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (isWeakGradedPairEnd_varRenameEnd _ _)

private theorem even_odd_anticomm_mem_basisIdeal (i j : ℕ) :
    evenVar D i * oddVar D j + oddVar D j * evenVar D i ∈ basisIdeal D := by
  let θ := varRenameEnd (D := D) (fun _ ↦ i) (fun _ ↦ j)
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) :=
    fun h ↦ z2Odd_ne_zero (by simpa [z2Odd, ofMul_one] using congrArg Additive.ofMul h)
  have hθ : θ (evenVar D 0 * oddVar D 0 + oddVar D 0 * evenVar D 0) =
      evenVar D i * oddVar D j + oddVar D j * evenVar D i := by
    simp [θ, varRenameEnd, evenVar, oddVar, hne]
  exact hθ ▸ FreeAlgebra.apply_mem_weakGradedTIdealSpan
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (isWeakGradedPairEnd_varRenameEnd _ _)

private theorem sub_mem_trans {I : TwoSidedIdeal (FreeAlgebra D (ℕ × Multiplicative (ZMod 2)))}
    {a b c : FreeAlgebra D (ℕ × Multiplicative (ZMod 2))}
    (hab : a - b ∈ I) (hbc : b - c ∈ I) : a - c ∈ I := by
  have h : a - c = (a - b) + (b - c) := by abel
  rw [h]; exact I.add_mem hab hbc

private theorem mul_sub_mul_left_mem
    {I : TwoSidedIdeal (FreeAlgebra D (ℕ × Multiplicative (ZMod 2)))}
    (x : FreeAlgebra D (ℕ × Multiplicative (ZMod 2)))
    {a b : FreeAlgebra D (ℕ × Multiplicative (ZMod 2))} (hab : a - b ∈ I) :
    x * a - x * b ∈ I := by rw [← mul_sub]; exact I.mul_mem_left x _ hab

private theorem mul_sub_mul_right_mem
    {I : TwoSidedIdeal (FreeAlgebra D (ℕ × Multiplicative (ZMod 2)))}
    {a b : FreeAlgebra D (ℕ × Multiplicative (ZMod 2))} (hab : a - b ∈ I)
    (y : FreeAlgebra D (ℕ × Multiplicative (ZMod 2))) :
    a * y - b * y ∈ I := by rw [← sub_mul]; exact I.mul_mem_right _ y hab

private theorem evenWord_orderedInsert_sub_mem (a : ℕ) (l : List ℕ) :
    evenVar D a * evenWord D l - evenWord D (l.orderedInsert (· ≤ ·) a) ∈ basisIdeal D := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [List.orderedInsert_cons, h]
    · simp only [List.orderedInsert_cons, h, ↓reduceIte, evenWord_cons]
      have heq : evenVar D a * (evenVar D b * evenWord D bs) -
          evenVar D b * (evenVar D a * evenWord D bs) =
          (evenVar D a * evenVar D b - evenVar D b * evenVar D a) * evenWord D bs := by noncomm_ring
      exact sub_mem_trans
        (heq ▸ (basisIdeal D).mul_mem_right _ _ (even_comm_mem_basisIdeal a b))
        (mul_sub_mul_left_mem (evenVar D b) ih)

private theorem evenWord_sub_insertionSort_mem (l : List ℕ) :
    evenWord D l - evenWord D (l.insertionSort (· ≤ ·)) ∈ basisIdeal D := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.insertionSort_cons, evenWord_cons]
    exact sub_mem_trans (mul_sub_mul_left_mem (evenVar D a) ih)
      (evenWord_orderedInsert_sub_mem a (as.insertionSort (· ≤ ·)))

private theorem oddWord_orderedInsert_oddPos_sub_mem (a : ℕ) :
    ∀ (b c : List ℕ), c.length ≤ b.length + 1 → b.length ≤ c.length →
      oddWord D (a :: b) c - oddWord D (b.orderedInsert (· ≤ ·) a) c ∈ basisIdeal D
  | [], _, _, _ => by simp
  | _ :: _, [], _, h2 => by simp at h2
  | x :: bs, j :: cs, h1, h2 => by
    by_cases h : a ≤ x
    · simp [List.orderedInsert_cons, h]
    · simp only [List.orderedInsert_cons, h, ↓reduceIte]
      cases cs with
      | nil =>
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h2)
        subst hbs; simp only [List.orderedInsert_nil]
        simpa [oddWord] using odd_triple_mem_basisIdeal (D := D) a j x
      | cons k cs' =>
        cases bs with
        | nil =>
          have hcs' : cs' = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
          subst hcs'; simp only [List.orderedInsert_nil]
          have htri : oddWord D [a, x] [j, k] - oddWord D [x, a] [j, k] =
              (oddVar D a * oddVar D j * oddVar D x - oddVar D x * oddVar D j * oddVar D a) *
                oddVar D k := by simp only [oddWord]; noncomm_ring
          exact htri ▸ (basisIdeal D).mul_mem_right _ _ (odd_triple_mem_basisIdeal a j x)
        | cons y bs' =>
          have heq : oddWord D (a :: x :: y :: bs') (j :: k :: cs') -
              oddVar D x * oddVar D j * oddWord D (a :: y :: bs') (k :: cs') =
              (oddVar D a * oddVar D j * oddVar D x - oddVar D x * oddVar D j * oddVar D a) *
                (oddVar D k * oddWord D (y :: bs') cs') := by
            simp only [oddWord_cons_cons]; noncomm_ring
          have htail := oddWord_orderedInsert_oddPos_sub_mem a (y :: bs') (k :: cs')
            (by simp only [List.length_cons] at h1 ⊢; omega)
            (by simp only [List.length_cons] at h2 ⊢; omega)
          exact sub_mem_trans
            (heq ▸ (basisIdeal D).mul_mem_right _ _ (odd_triple_mem_basisIdeal a j x))
            (mul_sub_mul_left_mem (oddVar D x * oddVar D j) htail)

private theorem oddWord_orderedInsert_evenPos_sub_mem (a : ℕ) :
    ∀ (b c : List ℕ), c.length + 1 ≤ b.length → b.length ≤ c.length + 2 →
      oddWord D b (a :: c) - oddWord D b (c.orderedInsert (· ≤ ·) a) ∈ basisIdeal D
  | [], _, h1, _ => by simp at h1
  | _ :: _, [], _, _ => by simp
  | [_], _ :: _, h1, _ => by simp at h1
  | i :: k :: bs, j :: cs, h1, h2 => by
    by_cases h : a ≤ j
    · simp [List.orderedInsert_cons, h]
    · simp only [List.orderedInsert_cons, h, ↓reduceIte]
      cases cs with
      | nil =>
        simp only [List.orderedInsert_nil]
        have hlen : bs.length ≤ 1 := by simp only [List.length_cons, List.length_nil] at h2; omega
        cases bs with
        | nil =>
          have heq : oddWord D [i, k] [a, j] - oddWord D [i, k] [j, a] =
              oddVar D i *
                (oddVar D a * oddVar D k * oddVar D j - oddVar D j * oddVar D k * oddVar D a) := by
            simp only [oddWord]; noncomm_ring
          exact heq ▸ (basisIdeal D).mul_mem_left _ _ (odd_triple_mem_basisIdeal a k j)
        | cons l bs' =>
          have hbs' : bs' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          subst hbs'
          have heq : oddWord D [i, k, l] [a, j] - oddWord D [i, k, l] [j, a] =
              oddVar D i *
                (oddVar D a * oddVar D k * oddVar D j - oddVar D j * oddVar D k * oddVar D a) *
                oddVar D l := by simp only [oddWord]; noncomm_ring
          exact heq ▸ (basisIdeal D).mul_mem_right _ _
            ((basisIdeal D).mul_mem_left _ _ (odd_triple_mem_basisIdeal a k j))
      | cons m cs' =>
        cases bs with
        | nil => simp only [List.length_cons, List.length_nil] at h1; omega
        | cons l bs' =>
          have heq : oddWord D (i :: k :: l :: bs') (a :: j :: m :: cs') -
              oddVar D i * oddVar D j * oddWord D (k :: l :: bs') (a :: m :: cs') =
              oddVar D i *
                (oddVar D a * oddVar D k * oddVar D j - oddVar D j * oddVar D k * oddVar D a) *
                oddWord D (l :: bs') (m :: cs') := by
            simp only [oddWord_cons_cons]; noncomm_ring
          have htail := oddWord_orderedInsert_evenPos_sub_mem a (k :: l :: bs') (m :: cs')
            (by simp only [List.length_cons] at h1 ⊢; omega)
            (by simp only [List.length_cons] at h2 ⊢; omega)
          exact sub_mem_trans
            (heq ▸ (basisIdeal D).mul_mem_right _ _
              ((basisIdeal D).mul_mem_left _ _ (odd_triple_mem_basisIdeal a k j)))
            (mul_sub_mul_left_mem (oddVar D i * oddVar D j) htail)

private theorem oddWord_sort_oddPos_sub_mem :
    ∀ (b c : List ℕ), c.length ≤ b.length → b.length ≤ c.length + 1 →
      oddWord D b c - oddWord D (b.insertionSort (· ≤ ·)) c ∈ basisIdeal D
  | [], _, _, _ => by simp
  | [_], [], _, _ => by simp
  | _ :: _ :: _, [], _, h2 => by simp at h2
  | i :: bs, j :: cs, h1, h2 => by
    simp only [List.insertionSort_cons]
    have hrec := oddWord_sort_oddPos_sub_mem bs cs (by simpa using h1) (by simpa using h2)
    exact sub_mem_trans (mul_sub_mul_left_mem (oddVar D i * oddVar D j) hrec)
      (oddWord_orderedInsert_oddPos_sub_mem i (bs.insertionSort (· ≤ ·)) (j :: cs)
        (by simp only [List.length_cons, List.length_insertionSort] at h1 ⊢; omega)
        (by simp only [List.length_cons, List.length_insertionSort] at h2 ⊢; omega))

private theorem oddWord_sort_evenPos_sub_mem :
    ∀ (b c : List ℕ), c.length ≤ b.length → b.length ≤ c.length + 1 →
      oddWord D b c - oddWord D b (c.insertionSort (· ≤ ·)) ∈ basisIdeal D
  | [], _, _, _ => by simp
  | [_], [], _, _ => by simp
  | _ :: _ :: _, [], _, h2 => by simp at h2
  | i :: bs, j :: cs, h1, h2 => by
    simp only [List.insertionSort_cons]
    have hrec := oddWord_sort_evenPos_sub_mem bs cs (by simpa using h1) (by simpa using h2)
    exact sub_mem_trans (mul_sub_mul_left_mem (oddVar D i * oddVar D j) hrec)
      (oddWord_orderedInsert_evenPos_sub_mem j (i :: bs) (cs.insertionSort (· ≤ ·))
        (by simp only [List.length_cons, List.length_insertionSort] at h1 ⊢; omega)
        (by simp only [List.length_cons, List.length_insertionSort] at h2 ⊢; omega))

private theorem oddWord_append_oddVar :
    ∀ (b c : List ℕ) (k : ℕ), c.length ≤ b.length → b.length ≤ c.length + 1 →
      if b.length = c.length then
        oddWord D b c * oddVar D k = oddWord D (b ++ [k]) c
      else
        oddWord D b c * oddVar D k = oddWord D b (c ++ [k])
  | [], [], k, _, _ => by simp [oddWord]
  | [], _ :: _, _, h1, _ => by simp at h1
  | [i], [], k, _, _ => by simp [oddWord]
  | _ :: _ :: _, [], _, _, h2 => by simp at h2
  | i :: bs, j :: cs, k, h1, h2 => by
    have ih := oddWord_append_oddVar bs cs k (by simpa using h1) (by simpa using h2)
    by_cases hlen : bs.length = cs.length
    · simp only [List.length_cons, hlen, ↓reduceIte] at ih ⊢; simp [oddWord, mul_assoc, ih]
    · simp only [List.length_cons, Nat.add_right_cancel_iff, hlen, ↓reduceIte] at ih ⊢
      simp [oddWord, mul_assoc, ih]

private theorem oddWord_mul_evenVar_mem (b c : List ℕ) (a : ℕ) :
    ∃ s : ℤ, oddWord D b c * evenVar D a - (s : D) • (evenVar D a * oddWord D b c) ∈
      basisIdeal D := by
  induction b generalizing c with
  | nil => exact ⟨1, by simp⟩
  | cons i bs ih =>
    cases c with
    | nil =>
      exact ⟨-1, by
        simpa [oddWord, sub_eq_add_neg, add_comm] using
          even_odd_anticomm_mem_basisIdeal (D := D) a i⟩
    | cons j cs =>
      obtain ⟨s, hs⟩ := ih cs
      refine ⟨s, ?_⟩
      have hpair : oddVar D i * oddVar D j * evenVar D a -
          evenVar D a * (oddVar D i * oddVar D j) ∈ basisIdeal D := by
        have heq : oddVar D i * oddVar D j * evenVar D a -
            evenVar D a * (oddVar D i * oddVar D j) =
            oddVar D i * (evenVar D a * oddVar D j + oddVar D j * evenVar D a) -
              (evenVar D a * oddVar D i + oddVar D i * evenVar D a) * oddVar D j := by
          noncomm_ring
        exact heq ▸ (basisIdeal D).sub_mem
          ((basisIdeal D).mul_mem_left _ _ (even_odd_anticomm_mem_basisIdeal a j))
          ((basisIdeal D).mul_mem_right _ _ (even_odd_anticomm_mem_basisIdeal a i))
      have heq1 : oddWord D (i :: bs) (j :: cs) * evenVar D a -
          (s : D) • (oddVar D i * oddVar D j * evenVar D a * oddWord D bs cs) =
          oddVar D i * oddVar D j *
            (oddWord D bs cs * evenVar D a - (s : D) • (evenVar D a * oddWord D bs cs)) := by
        simp only [oddWord, mul_sub, mul_smul_comm, mul_assoc]
      have heq2 : (s : D) • (oddVar D i * oddVar D j * evenVar D a * oddWord D bs cs) -
          (s : D) • (evenVar D a * oddWord D (i :: bs) (j :: cs)) =
          algebraMap D _ (s : D) *
            ((oddVar D i * oddVar D j * evenVar D a -
              evenVar D a * (oddVar D i * oddVar D j)) * oddWord D bs cs) := by
        rw [← Algebra.smul_def, sub_mul, smul_sub]; simp only [oddWord, mul_assoc]
      exact sub_mem_trans (heq1 ▸ (basisIdeal D).mul_mem_left _ _ hs)
        (heq2 ▸ (basisIdeal D).mul_mem_left _ _ ((basisIdeal D).mul_mem_right _ _ hpair))

private theorem list_prod_map_ι_congr_normalWord (l : List (ℕ × Multiplicative (ZMod 2))) :
    ∃ (s : ℤ) (w : Z2NormalWord),
      (l.map (FreeAlgebra.ι D)).prod - (s : D) • w.toPoly D ∈ basisIdeal D := by
  suffices hraw : ∃ (s : ℤ) (a b c : List ℕ),
      c.length ≤ b.length ∧ b.length ≤ c.length + 1 ∧
      (l.map (FreeAlgebra.ι D)).prod - (s : D) • (evenWord D a * oddWord D b c) ∈ basisIdeal D by
    obtain ⟨s, a, b, c, h1, h2, hmem⟩ := hraw
    let w : Z2NormalWord :=
      { evens := a.insertionSort (· ≤ ·)
        oddPos := b.insertionSort (· ≤ ·)
        evenPos := c.insertionSort (· ≤ ·)
        evens_sorted := List.pairwise_insertionSort (· ≤ ·) a
        oddPos_sorted := List.pairwise_insertionSort (· ≤ ·) b
        evenPos_sorted := List.pairwise_insertionSort (· ≤ ·) c
        len_le := by simpa [List.length_insertionSort] using h1
        len_le_succ := by simpa [List.length_insertionSort] using h2 }
    refine ⟨s, w, ?_⟩
    have hprod : evenWord D a * oddWord D b c - w.toPoly D ∈ basisIdeal D :=
      sub_mem_trans (mul_sub_mul_right_mem (evenWord_sub_insertionSort_mem a) (oddWord D b c))
        (mul_sub_mul_left_mem (evenWord D w.evens)
          (sub_mem_trans (oddWord_sort_oddPos_sub_mem b c h1 h2)
            (oddWord_sort_evenPos_sub_mem w.oddPos c
              (by simpa [w, List.length_insertionSort] using h1)
              (by simpa [w, List.length_insertionSort] using h2))))
    have hsmul :
        (s : D) • (evenWord D a * oddWord D b c) - (s : D) • w.toPoly D ∈ basisIdeal D := by
      rw [← smul_sub, Algebra.smul_def]; exact (basisIdeal D).mul_mem_left _ _ hprod
    exact sub_mem_trans hmem hsmul
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, [], [], [], le_rfl, Nat.zero_le 1, by simp⟩
  | append_singleton xs p ih =>
    obtain ⟨s, a, b, c, h1, h2, hmem⟩ := ih
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    rcases eq_zero_or_eq_z2Odd (Additive.ofMul p.2) with hp | hp
    · have hp1 : p.2 = 1 := by simpa [ofMul_one] using congrArg Additive.toMul hp
      have hι : FreeAlgebra.ι D p = evenVar D p.1 := by
        rcases p with ⟨n, g⟩; simp only at hp1; subst hp1; rfl
      rw [hι]
      obtain ⟨t, ht⟩ := oddWord_mul_evenVar_mem (D := D) b c p.1
      refine ⟨s * t, a ++ [p.1], b, c, h1, h2, ?_⟩
      have hstep1 : (xs.map (FreeAlgebra.ι D)).prod * evenVar D p.1 -
          (s : D) • (evenWord D a * (oddWord D b c * evenVar D p.1)) ∈ basisIdeal D := by
        have heq : (xs.map (FreeAlgebra.ι D)).prod * evenVar D p.1 -
            (s : D) • (evenWord D a * (oddWord D b c * evenVar D p.1)) =
            ((xs.map (FreeAlgebra.ι D)).prod - (s : D) • (evenWord D a * oddWord D b c)) *
              evenVar D p.1 := by simp only [sub_mul, smul_mul_assoc, mul_assoc]
        exact heq ▸ (basisIdeal D).mul_mem_right _ _ hmem
      have hstep2 : (s : D) • (evenWord D a * (oddWord D b c * evenVar D p.1)) -
          ((s * t : ℤ) : D) • (evenWord D (a ++ [p.1]) * oddWord D b c) ∈ basisIdeal D := by
        have happ : evenWord D (a ++ [p.1]) = evenWord D a * evenVar D p.1 := by simp [evenWord]
        rw [happ]
        have heq : (s : D) • (evenWord D a * (oddWord D b c * evenVar D p.1)) -
            ((s * t : ℤ) : D) • (evenWord D a * evenVar D p.1 * oddWord D b c) =
            algebraMap D _ (s : D) *
              (evenWord D a *
                (oddWord D b c * evenVar D p.1 - (t : D) • (evenVar D p.1 * oddWord D b c))) := by
          rw [← Algebra.smul_def, mul_sub, mul_smul_comm, smul_sub, smul_smul, Int.cast_mul,
            mul_assoc]
        exact heq ▸ (basisIdeal D).mul_mem_left _ _ ((basisIdeal D).mul_mem_left _ _ ht)
      exact sub_mem_trans hstep1 hstep2
    · have hp1 : p.2 = Multiplicative.ofAdd (1 : ZMod 2) := Additive.ofMul.injective hp
      have hι : FreeAlgebra.ι D p = oddVar D p.1 := by
        rcases p with ⟨n, g⟩; simp only at hp1; subst hp1; rfl
      rw [hι]
      have hstep := mul_sub_mul_right_mem hmem (oddVar D p.1)
      have happ := oddWord_append_oddVar (D := D) b c p.1 h1 h2
      by_cases hlen : b.length = c.length
      · simp only [hlen, ↓reduceIte] at happ
        exact ⟨s, a, b ++ [p.1], c, by simp [hlen], by simp [hlen],
          by simpa [smul_mul_assoc, mul_assoc, happ] using hstep⟩
      · simp only [hlen, ↓reduceIte] at happ
        have hlen' : b.length = c.length + 1 := by omega
        exact ⟨s, a, b, c ++ [p.1], by simp [hlen'], by simp [hlen'],
          by simpa [smul_mul_assoc, mul_assoc, happ] using hstep⟩

/-- Every polynomial `f : FreeAlgebra D (ℕ × Multiplicative (ZMod 2))` is congruent modulo
`FreeAlgebra.weakGradedTIdealSpan D (sl2Z2GradedBasis D)` to a finite `D`-linear combination of
normal-form monomials `Z2NormalWord.toPoly D`. -/
theorem exists_sub_finsupp_normalWord_mem_basisIdeal
    (f : FreeAlgebra D (ℕ × Multiplicative (ZMod 2))) :
    ∃ c : Z2NormalWord →₀ D,
      f - c.sum (fun w r ↦ r • w.toPoly D) ∈
        FreeAlgebra.weakGradedTIdealSpan D (sl2Z2GradedBasis D) := by
  classical
  have hword : ∀ u : FreeMonoid (ℕ × Multiplicative (ZMod 2)),
      ∃ c : Z2NormalWord →₀ D,
        (u.toList.map (FreeAlgebra.ι D)).prod - c.sum (fun w r ↦ r • w.toPoly D) ∈
          basisIdeal D := fun u ↦ by
    obtain ⟨s, w, hw⟩ := list_prod_map_ι_congr_normalWord (D := D) u.toList
    exact ⟨Finsupp.single w (s : D), by simpa [Finsupp.sum_single_index] using hw⟩
  choose cw hcw using hword
  let S := (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  refine ⟨∑ u ∈ S, FreeAlgebra.wordCoeff f u • cw u, ?_⟩
  let evalLin : (Z2NormalWord →₀ D) →ₗ[D] FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
    Finsupp.linearCombination D (fun w : Z2NormalWord ↦ w.toPoly D)
  have hsum :
      (∑ u ∈ S, FreeAlgebra.wordCoeff f u • cw u).sum (fun w r ↦ r • w.toPoly D) =
        ∑ u ∈ S, FreeAlgebra.wordCoeff f u • (cw u).sum (fun w r ↦ r • w.toPoly D) := by
    change evalLin (∑ u ∈ S, FreeAlgebra.wordCoeff f u • cw u) =
      ∑ u ∈ S, FreeAlgebra.wordCoeff f u • evalLin (cw u)
    rw [map_sum]; exact Finset.sum_congr rfl fun u _ ↦ map_smul evalLin _ _
  rw [hsum]
  have hf_eq : f - ∑ u ∈ S, FreeAlgebra.wordCoeff f u • (cw u).sum (fun w r ↦ r • w.toPoly D) =
      ∑ u ∈ S, FreeAlgebra.wordCoeff f u •
        ((u.toList.map (FreeAlgebra.ι D)).prod - (cw u).sum (fun w r ↦ r • w.toPoly D)) := by
    calc
      f - ∑ u ∈ S, FreeAlgebra.wordCoeff f u • (cw u).sum (fun w r ↦ r • w.toPoly D)
        = (∑ u ∈ S, FreeAlgebra.wordCoeff f u • (u.toList.map (FreeAlgebra.ι D)).prod) -
            ∑ u ∈ S, FreeAlgebra.wordCoeff f u • (cw u).sum (fun w r ↦ r • w.toPoly D) :=
          congrArg (fun x ↦ x - _) (FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f)
      _ = ∑ u ∈ S, (FreeAlgebra.wordCoeff f u • (u.toList.map (FreeAlgebra.ι D)).prod -
            FreeAlgebra.wordCoeff f u • (cw u).sum (fun w r ↦ r • w.toPoly D)) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ u ∈ S, FreeAlgebra.wordCoeff f u •
            ((u.toList.map (FreeAlgebra.ι D)).prod - (cw u).sum (fun w r ↦ r • w.toPoly D)) :=
          Finset.sum_congr rfl fun u _ ↦ (smul_sub _ _ _).symm
  rw [hf_eq]
  refine (basisIdeal D).asIdeal.sum_mem fun u _ ↦ ?_
  rw [Algebra.smul_def]
  exact TwoSidedIdeal.mem_asIdeal.mpr ((basisIdeal D).mul_mem_left _ _ (hcw u))

end NormalFormSpan

/-! ### 5. Step 3 — Linear independence via generic traceless matrices -/

section GenericMatricesExplicit

variable (D : Type*) [CommRing D]

/-- The generic diagonal traceless matrix
$\begin{pmatrix} a_k & 0 \\ 0 & -a_k \end{pmatrix}$ over `MvPolynomial (Fin 3 × ℕ) D`. -/
noncomputable def genericY (k : ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) D) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then MvPolynomial.X ((0 : Fin 3), k)
    else if i = 1 ∧ j = 1 then -MvPolynomial.X ((0 : Fin 3), k)
    else 0

/-- Definitional characterization of `genericY`. -/
theorem genericY_def (k : ℕ) :
    genericY D k = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then MvPolynomial.X ((0 : Fin 3), k)
      else if i = 1 ∧ j = 1 then -MvPolynomial.X ((0 : Fin 3), k)
      else 0 := rfl

/-- The generic off-diagonal traceless matrix
$\begin{pmatrix} 0 & b_k \\ c_k & 0 \end{pmatrix}$ over `MvPolynomial (Fin 3 × ℕ) D`. -/
noncomputable def genericZ (k : ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) D) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then MvPolynomial.X ((1 : Fin 3), k)
    else if i = 1 ∧ j = 0 then MvPolynomial.X ((2 : Fin 3), k)
    else 0

/-- Definitional characterization of `genericZ`. -/
theorem genericZ_def (k : ℕ) :
    genericZ D k = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then MvPolynomial.X ((1 : Fin 3), k)
      else if i = 1 ∧ j = 0 then MvPolynomial.X ((2 : Fin 3), k)
      else 0 := rfl

/-- The generic graded $\mathfrak{sl}_2$-valuation into
`Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) D)`. -/
noncomputable def genericVal (p : ℕ × Multiplicative (ZMod 2)) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) D) :=
  if p.2 = 1 then genericY D p.1 else genericZ D p.1

/-- Definitional characterization of `genericVal`. -/
theorem genericVal_def (p : ℕ × Multiplicative (ZMod 2)) :
    genericVal D p = if p.2 = 1 then genericY D p.1 else genericZ D p.1 := rfl

end GenericMatricesExplicit

section GenericMatricesImplicit

variable {D : Type*} [CommRing D]

private theorem genericVal_even (k : ℕ) :
    genericVal D (k, (1 : Multiplicative (ZMod 2))) = genericY D k := by simp [genericVal]

private theorem genericVal_odd (k : ℕ) :
    genericVal D (k, Multiplicative.ofAdd (1 : ZMod 2)) = genericZ D k := by
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) :=
    fun h ↦ z2Odd_ne_zero (by simpa [z2Odd, ofMul_one] using congrArg Additive.ofMul h)
  simp [genericVal, hne]

private theorem genericY_00 (k : ℕ) :
    genericY D k 0 0 = MvPolynomial.X ((0 : Fin 3), k) := by simp [genericY]
private theorem genericY_01 (k : ℕ) : genericY D k 0 1 = 0 := by simp [genericY]
private theorem genericY_10 (k : ℕ) : genericY D k 1 0 = 0 := by simp [genericY]

private theorem lift_genericVal_evenWord (l : List ℕ) :
    (FreeAlgebra.lift D (genericVal D) (evenWord D l)) 0 0 =
      MvPolynomial.monomial (listMultideg 0 l) (1 : D) ∧
    (FreeAlgebra.lift D (genericVal D) (evenWord D l)) 0 1 = 0 ∧
    (FreeAlgebra.lift D (genericVal D) (evenWord D l)) 1 0 = 0 := by
  induction l with
  | nil => simp [evenWord, MvPolynomial.monomial_zero']
  | cons a as ih =>
    rcases ih with ⟨h00, h01, h10⟩
    simp only [evenWord_cons, map_mul, evenVar, FreeAlgebra.lift_ι_apply, genericVal_even]
    exact ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, genericY_00, genericY_01, zero_mul,
      add_zero, h00, listMultideg_cons, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      mul_one],
      by simp only [Matrix.mul_apply, Fin.sum_univ_two, genericY_01, h01, mul_zero, zero_mul,
        add_zero],
      by simp only [Matrix.mul_apply, Fin.sum_univ_two, genericY_10, h10, mul_zero, zero_mul,
        add_zero]⟩

private theorem lift_genericVal_oddWord :
    ∀ (b c : List ℕ), c.length ≤ b.length → b.length ≤ c.length + 1 →
      (b.length = c.length →
        (FreeAlgebra.lift D (genericVal D) (oddWord D b c)) 0 0 =
          MvPolynomial.monomial (listMultideg 1 b + listMultideg 2 c) (1 : D) ∧
        (FreeAlgebra.lift D (genericVal D) (oddWord D b c)) 0 1 = 0 ∧
        (FreeAlgebra.lift D (genericVal D) (oddWord D b c)) 1 0 = 0) ∧
      (b.length = c.length + 1 →
        (FreeAlgebra.lift D (genericVal D) (oddWord D b c)) 0 0 = 0 ∧
        (FreeAlgebra.lift D (genericVal D) (oddWord D b c)) 0 1 =
          MvPolynomial.monomial (listMultideg 1 b + listMultideg 2 c) (1 : D) ∧
        (FreeAlgebra.lift D (genericVal D) (oddWord D b c)) 1 1 = 0)
  | [], [], _, _ =>
    ⟨fun _ ↦ by simp [oddWord, MvPolynomial.monomial_zero'], fun h ↦ by simp at h⟩
  | [], _ :: _, h1, _ => by simp at h1
  | [i], [], _, _ =>
    ⟨fun h ↦ by simp at h, fun _ ↦ by simp [oddWord, oddVar, genericVal_odd, genericZ,
      MvPolynomial.X]⟩
  | _ :: _ :: _, [], _, h2 => by simp at h2
  | i :: bs, j :: cs, h1, h2 => by
    obtain ⟨ihE, ihO⟩ := lift_genericVal_oddWord bs cs (by simpa using h1) (by simpa using h2)
    have hmul00 : (genericZ D i * genericZ D j) 0 0 =
        MvPolynomial.X ((1 : Fin 3), i) * MvPolynomial.X ((2 : Fin 3), j) := by
      simp [Matrix.mul_apply, genericZ]
    have hmul01 : (genericZ D i * genericZ D j) 0 1 = 0 := by simp [Matrix.mul_apply, genericZ]
    have hmul10 : (genericZ D i * genericZ D j) 1 0 = 0 := by simp [Matrix.mul_apply, genericZ]
    have hdeg_add :
        (Finsupp.single ((1 : Fin 3), i) 1 + Finsupp.single ((2 : Fin 3), j) 1) +
          (listMultideg 1 bs + listMultideg 2 cs) =
        listMultideg 1 (i :: bs) + listMultideg 2 (j :: cs) := by
      simp only [listMultideg_cons]; abel
    refine ⟨fun hlen ↦ ?_, fun hlen ↦ ?_⟩
    · obtain ⟨h00, h01, h10⟩ := ihE (by simpa using hlen)
      simp only [oddWord_cons_cons, map_mul, oddVar, FreeAlgebra.lift_ι_apply, genericVal_odd]
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_two, hmul00, hmul01, h00, zero_mul, add_zero]
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hdeg_add]
      · rw [Matrix.mul_apply, Fin.sum_univ_two, hmul01, h01, mul_zero, zero_mul, add_zero]
      · rw [Matrix.mul_apply, Fin.sum_univ_two, hmul10, h10, mul_zero, zero_mul, add_zero]
    · obtain ⟨h00, h01, h11⟩ := ihO (by simpa using hlen)
      simp only [oddWord_cons_cons, map_mul, oddVar, FreeAlgebra.lift_ι_apply, genericVal_odd]
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_two, hmul01, h00, mul_zero, zero_mul, add_zero]
      · rw [Matrix.mul_apply, Fin.sum_univ_two, hmul00, hmul01, h01, zero_mul, add_zero]
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hdeg_add]
      · rw [Matrix.mul_apply, Fin.sum_univ_two, hmul10, h11, mul_zero, zero_mul, add_zero]

private theorem lift_genericVal_toPoly_even {w : Z2NormalWord}
    (hlen : w.oddPos.length = w.evenPos.length) :
    (FreeAlgebra.lift D (genericVal D) (w.toPoly D)) 0 0 =
      MvPolynomial.monomial w.multideg (1 : D) ∧
    (FreeAlgebra.lift D (genericVal D) (w.toPoly D)) 0 1 = 0 := by
  obtain ⟨he00, he01, _⟩ := lift_genericVal_evenWord (D := D) w.evens
  obtain ⟨ho00, ho01, _⟩ :=
    (lift_genericVal_oddWord (D := D) w.oddPos w.evenPos w.len_le w.len_le_succ).1 hlen
  simp only [Z2NormalWord.toPoly, map_mul]
  exact ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, he00, he01, ho00, zero_mul, add_zero,
      MvPolynomial.monomial_mul_monomial, mul_one, Z2NormalWord.multideg, add_assoc],
    by simp only [Matrix.mul_apply, Fin.sum_univ_two, he01, ho01, mul_zero, zero_mul, add_zero]⟩

private theorem lift_genericVal_toPoly_odd {w : Z2NormalWord}
    (hlen : w.oddPos.length = w.evenPos.length + 1) :
    (FreeAlgebra.lift D (genericVal D) (w.toPoly D)) 0 0 = 0 ∧
    (FreeAlgebra.lift D (genericVal D) (w.toPoly D)) 0 1 =
      MvPolynomial.monomial w.multideg (1 : D) := by
  obtain ⟨he00, he01, _⟩ := lift_genericVal_evenWord (D := D) w.evens
  obtain ⟨ho00, ho01, _⟩ :=
    (lift_genericVal_oddWord (D := D) w.oddPos w.evenPos w.len_le w.len_le_succ).2 hlen
  simp only [Z2NormalWord.toPoly, map_mul]
  exact ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, he01, ho00, mul_zero, zero_mul,
      add_zero],
    by simp only [Matrix.mul_apply, Fin.sum_univ_two, he00, he01, ho01, zero_mul, add_zero,
      MvPolynomial.monomial_mul_monomial, mul_one, Z2NormalWord.multideg, add_assoc]⟩

private theorem extract_coeff_eq_zero {c : Z2NormalWord →₀ D}
    (hgen : FreeAlgebra.lift D (genericVal D) (c.sum fun w r ↦ r • w.toPoly D) = 0)
    (j : Fin 2) (w₀ : Z2NormalWord)
    (hterm : ∀ w ∈ c.support,
      (c w • (FreeAlgebra.lift D (genericVal D) (w.toPoly D)) 0 j).coeff w₀.multideg =
        if w = w₀ then c w else 0) :
    c w₀ = 0 := by
  classical
  have hcoeff :
      (∑ w ∈ c.support, c w • (FreeAlgebra.lift D (genericVal D) (w.toPoly D)) 0 j).coeff
        w₀.multideg = 0 := by
    have hsum_eq :
        (FreeAlgebra.lift D (genericVal D) (c.sum fun w r ↦ r • w.toPoly D)) 0 j =
          ∑ w ∈ c.support, c w • (FreeAlgebra.lift D (genericVal D) (w.toPoly D)) 0 j := by
      simp only [Finsupp.sum, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
    rw [← hsum_eq, hgen]; simp
  rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  by_cases hmem : w₀ ∈ c.support
  · simpa [hmem] using hcoeff
  · exact Finsupp.notMem_support_iff.mp hmem

end GenericMatricesImplicit

section LinearIndependenceAndBasis

variable {D : Type*} [CommRing D] [IsDomain D] [Infinite D]

private theorem lift_genericVal_eq_zero_of_satisfies
    {f : FreeAlgebra D (ℕ × Multiplicative (ZMod 2))}
    (hf : GradedAlgebra.SatisfiesWeakGradedPoly D (natZ2Grading D)
      (LieAlgebra.SpecialLinear.sl (Fin 2) D) f) :
    FreeAlgebra.lift D (genericVal D) f = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  apply MvPolynomial.funext; intro x
  let ev : MvPolynomial (Fin 3 × ℕ) D →ₐ[D] D := MvPolynomial.aeval x
  let evMat : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) D) →ₐ[D]
      Matrix (Fin 2) (Fin 2) D := ev.mapMatrix
  have hcomp : evMat.comp (FreeAlgebra.lift D (genericVal D)) =
      FreeAlgebra.lift D (evMat ∘ genericVal D) := by ext p; simp
  have hv : GradedAlgebra.IsGradedValuation (natZ2Grading D) (evMat ∘ genericVal D) := by
    intro k g
    rcases eq_zero_or_eq_z2Odd (Additive.ofMul g) with hg | hg
    · have hg1 : g = 1 := by simpa [ofMul_one] using congrArg Additive.toMul hg
      subst hg1; rw [ofMul_one, mem_natZ2Grading_zero_iff]
      simp [evMat, ev, genericVal, genericY]
    · have hg1 : g = Multiplicative.ofAdd (1 : ZMod 2) := Additive.ofMul.injective hg
      subst hg1
      change (evMat (genericVal D (k, Multiplicative.ofAdd (1 : ZMod 2)))) ∈ natZ2Grading D z2Odd
      rw [mem_natZ2Grading_odd_iff, genericVal_odd]; simp [evMat, ev, genericZ]
  have hsl : ∀ p, (evMat ∘ genericVal D) p ∈ LieAlgebra.SpecialLinear.sl (Fin 2) D := by
    intro p; rw [mem_sl2_iff]
    by_cases hp : p.2 = 1 <;> simp [evMat, ev, genericVal, hp, genericY, genericZ]
  have h0 : evMat (FreeAlgebra.lift D (genericVal D) f) = 0 := by
    change (evMat.comp (FreeAlgebra.lift D (genericVal D))) f = 0
    rw [hcomp]; exact hf _ hv hsl
  simpa [evMat, ev] using congrArg (fun M : Matrix (Fin 2) (Fin 2) D ↦ M i j) h0

/-- Linear independence: if a finite `D`-linear combination of normal-form monomials is a weak
$\mathbb{Z}_2$-graded identity of $(M_2(D), \mathfrak{sl}_2(D))$ over an infinite integral domain
`D`, then every coefficient is `0`. -/
theorem finsupp_normalWord_eq_zero_of_satisfies {c : Z2NormalWord →₀ D}
    (hc : (c.sum fun w r ↦ r • w.toPoly D) ∈
      GradedAlgebra.weakGradedTIdeal D ℕ (natZ2Grading D)
        (LieAlgebra.SpecialLinear.sl (Fin 2) D)) :
    c = 0 := by
  classical
  have hgen := lift_genericVal_eq_zero_of_satisfies (GradedAlgebra.mem_weakGradedTIdeal_iff.mp hc)
  ext w₀; rw [Finsupp.coe_zero, Pi.zero_apply]
  have hlen : w₀.oddPos.length = w₀.evenPos.length ∨
      w₀.oddPos.length = w₀.evenPos.length + 1 := by
    have h1 := w₀.len_le; have h2 := w₀.len_le_succ; omega
  rcases hlen with hE | hO
  · refine extract_coeff_eq_zero hgen 0 w₀ fun w _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    have hwlen : w.oddPos.length = w.evenPos.length ∨
        w.oddPos.length = w.evenPos.length + 1 := by
      have h1 := w.len_le; have h2 := w.len_le_succ; omega
    rcases hwlen with hwE | hwO
    · rw [(lift_genericVal_toPoly_even hwE).1, MvPolynomial.coeff_monomial]
      by_cases hww : w = w₀
      · subst hww; simp
      · simp [hww, Z2NormalWord.multideg_injective.ne hww]
    · rw [(lift_genericVal_toPoly_odd hwO).1]; simp only [AddMonoidAlgebra.coeff_zero]
      have hne : w ≠ w₀ := fun heq ↦ by subst heq; omega
      simp [hne]
  · refine extract_coeff_eq_zero hgen 1 w₀ fun w _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    have hwlen : w.oddPos.length = w.evenPos.length ∨
        w.oddPos.length = w.evenPos.length + 1 := by
      have h1 := w.len_le; have h2 := w.len_le_succ; omega
    rcases hwlen with hwE | hwO
    · rw [(lift_genericVal_toPoly_even hwE).2]; simp only [AddMonoidAlgebra.coeff_zero]
      have hne : w ≠ w₀ := fun heq ↦ by subst heq; omega
      simp [hne]
    · rw [(lift_genericVal_toPoly_odd hwO).2, MvPolynomial.coeff_monomial]
      by_cases hww : w = w₀
      · subst hww; simp
      · simp [hww, Z2NormalWord.multideg_injective.ne hww]

end LinearIndependenceAndBasis

/-! ### 6. Main theorem — Basis of weak $\mathbb{Z}_2$-graded identities -/

/-- For any infinite integral domain `D`, the three identities $[y_0, y_1]$,
$z_0 z_1 z_2 - z_2 z_1 z_0$, and $y_0 z_0 + z_0 y_0$ form a basis of the weak
$\mathbb{Z}_2$-graded polynomial identities of $(M_2(D), \mathfrak{sl}_2(D))$ with respect to the
natural $\mathbb{Z}_2$-grading `natZ2Grading D`. -/
theorem sl2WeakZ2GradedIdeal_eq_span (D : Type*) [CommRing D] [IsDomain D] [Infinite D] :
    GradedAlgebra.weakGradedTIdeal D ℕ (natZ2Grading D)
        (LieAlgebra.SpecialLinear.sl (Fin 2) D) =
      FreeAlgebra.weakGradedTIdealSpan D (sl2Z2GradedBasis D) := by
  classical
  refine GradedAlgebra.weakGradedTIdeal_eq_weakGradedTIdealSpan_of_span_quotient
    (B := Set.range fun w : Z2NormalWord ↦ w.toPoly D)
    sl2Z2GradedBasis_subset_weakGradedTIdeal (fun f ↦ ?_) (fun cB hcB ↦ ?_)
  · obtain ⟨c, hc⟩ := exists_sub_finsupp_normalWord_mem_basisIdeal f
    let cB : (Set.range fun w : Z2NormalWord ↦ w.toPoly D) →₀ D :=
      c.sum fun w r ↦ Finsupp.single ⟨w.toPoly D, w, rfl⟩ r
    have hsum_eq : ∑ b ∈ cB.support, cB b • b.1 = c.sum fun w r ↦ r • w.toPoly D := by
      let evalLin : ((Set.range fun w : Z2NormalWord ↦ w.toPoly D) →₀ D) →ₗ[D]
          FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
        Finsupp.linearCombination D Subtype.val
      change evalLin cB = _
      simp only [cB, Finsupp.sum, map_sum, evalLin, Finsupp.linearCombination_single]
    exact ⟨cB, hsum_eq ▸ hc⟩
  · let pre : (Set.range fun w : Z2NormalWord ↦ w.toPoly D) → Z2NormalWord :=
      fun b ↦ Classical.choose b.2
    have hpre : ∀ b : Set.range fun w : Z2NormalWord ↦ w.toPoly D,
        (pre b).toPoly D = b.1 := fun b ↦ Classical.choose_spec b.2
    let c : Z2NormalWord →₀ D := cB.sum fun b r ↦ Finsupp.single (pre b) r
    have hsum_eq : c.sum (fun w r ↦ r • w.toPoly D) = ∑ b ∈ cB.support, cB b • b.1 := by
      let evalLin : (Z2NormalWord →₀ D) →ₗ[D] FreeAlgebra D (ℕ × Multiplicative (ZMod 2)) :=
        Finsupp.linearCombination D (fun w : Z2NormalWord ↦ w.toPoly D)
      change evalLin c = _
      simp only [c, Finsupp.sum, map_sum, evalLin, Finsupp.linearCombination_single]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hpre b]
    have hc0 := finsupp_normalWord_eq_zero_of_satisfies (hsum_eq ▸ hcB)
    ext ⟨p, hp⟩
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have hinj : Function.Injective pre := fun b₁ b₂ h ↦
      Subtype.ext (by rw [← hpre b₁, ← hpre b₂, h])
    have hcoeff : c (pre ⟨p, hp⟩) = cB ⟨p, hp⟩ := by
      simp only [c, Finsupp.sum]
      rw [Finset.sum_apply']
      simp only [Finsupp.single_apply]
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun b _ hne ↦ by
        split_ifs with heq
        · exact absurd (hinj heq) hne
        · rfl) (fun hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot])]
      simp
    rw [← hcoeff, hc0, Finsupp.coe_zero, Pi.zero_apply]

end Papers.arxiv_2402_13986
