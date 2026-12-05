module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v1,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2410_07957.LieModels

import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases

/-!
# Three-Dimensional Complex Lie Algebras and Burde–Steinhoff Four-Dimensional Index

Complete classification of three-dimensional complex Lie algebras up to Lie algebra isomorphism,
pairwise non-isomorphism and parameter equivalence criteria for the three-dimensional models, and
the unified `BurdeSteinhoff4` index of four-dimensional complex Lie algebra families.

## Main declarations

* `Papers.«arxiv-2410.07957».Lie3Model`: non-redundant index of canonical three-dimensional complex
  Lie algebra models (`abelian`, `heisenberg`, `solvableJordan`, `solvableDiag`, `sl2`).
* `Papers.«arxiv-2410.07957».Lie3Model.toLie`: the canonical `Lie3Model` Lie algebra types.
* `Papers.«arxiv-2410.07957».lie3SolvableDiag_nonempty_lieEquiv_iff`: parameter equivalence
  criterion $\mathfrak{r}_{3,\alpha}(\mathbb{C}) \cong \mathfrak{r}_{3,\beta}(\mathbb{C}) \iff
  (\alpha - \beta)(\alpha \beta - 1) = 0$.
* `Papers.«arxiv-2410.07957».lie3Model_nonempty_lieEquiv_iff`: pairwise non-isomorphism and
  parameter equivalence across all `Lie3Model` families.
* `Papers.«arxiv-2410.07957».BurdeSteinhoff4`: unified index of the twelve four-dimensional
  complex Lie algebra families of Burde and Steinhoff.
* `Papers.«arxiv-2410.07957».BurdeSteinhoff4.toLie`: the canonical `BurdeSteinhoff4` Lie algebra
  types.

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the Lie algebra case $\mathcal{A}_{01}$ via Burde and
  Steinhoff, and the three-dimensional Lie subalgebra cases $\mathcal{A}_{15}$ and
  $\mathcal{A}_{27}$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_07957

/-! ### Part A: Unified Index Types and Non-Redundancy of Three-Dimensional Models -/

/-- Index of the five families of three-dimensional complex Lie algebras. -/
inductive Lie3Model where
  /-- Three-dimensional abelian Lie algebra $\mathbb{C}^3$. -/
  | abelian
  /-- Three-dimensional Heisenberg Lie algebra $\mathfrak{n}_3(\mathbb{C})$. -/
  | heisenberg
  /-- Three-dimensional Jordan-block solvable Lie algebra $\mathfrak{r}_3(\mathbb{C})$. -/
  | solvableJordan
  /-- Three-dimensional diagonal solvable Lie algebra $\mathfrak{r}_{3,\alpha}(\mathbb{C})$. -/
  | solvableDiag (α : ℂ)
  /-- Three-dimensional simple Lie algebra $\mathfrak{sl}_2(\mathbb{C})$. -/
  | sl2

namespace Lie3Model

/-- The canonical three-dimensional complex Lie algebra corresponding to a `Lie3Model` tag. -/
@[reducible]
def toLie : Lie3Model → Type
  | .abelian => Lie3Abelian
  | .heisenberg => Lie3Heisenberg
  | .solvableJordan => Lie3SolvableJordan
  | .solvableDiag α => Lie3SolvableDiag α
  | .sl2 => Lie3Sl2

instance instAddCommGroup : ∀ m : Lie3Model, AddCommGroup m.toLie
  | .abelian => inferInstanceAs (AddCommGroup Lie3Abelian)
  | .heisenberg => inferInstanceAs (AddCommGroup Lie3Heisenberg)
  | .solvableJordan => inferInstanceAs (AddCommGroup Lie3SolvableJordan)
  | .solvableDiag α => inferInstanceAs (AddCommGroup (Lie3SolvableDiag α))
  | .sl2 => inferInstanceAs (AddCommGroup Lie3Sl2)

instance instModule : ∀ m : Lie3Model, Module ℂ m.toLie
  | .abelian => inferInstanceAs (Module ℂ Lie3Abelian)
  | .heisenberg => inferInstanceAs (Module ℂ Lie3Heisenberg)
  | .solvableJordan => inferInstanceAs (Module ℂ Lie3SolvableJordan)
  | .solvableDiag α => inferInstanceAs (Module ℂ (Lie3SolvableDiag α))
  | .sl2 => inferInstanceAs (Module ℂ Lie3Sl2)

instance instLieRing : ∀ m : Lie3Model, LieRing m.toLie
  | .abelian => inferInstanceAs (LieRing Lie3Abelian)
  | .heisenberg => inferInstanceAs (LieRing Lie3Heisenberg)
  | .solvableJordan => inferInstanceAs (LieRing Lie3SolvableJordan)
  | .solvableDiag α => inferInstanceAs (LieRing (Lie3SolvableDiag α))
  | .sl2 => inferInstanceAs (LieRing Lie3Sl2)

instance instLieAlgebra : ∀ m : Lie3Model, LieAlgebra ℂ m.toLie
  | .abelian => inferInstanceAs (LieAlgebra ℂ Lie3Abelian)
  | .heisenberg => inferInstanceAs (LieAlgebra ℂ Lie3Heisenberg)
  | .solvableJordan => inferInstanceAs (LieAlgebra ℂ Lie3SolvableJordan)
  | .solvableDiag α => inferInstanceAs (LieAlgebra ℂ (Lie3SolvableDiag α))
  | .sl2 => inferInstanceAs (LieAlgebra ℂ Lie3Sl2)

instance instFiniteDimensional : ∀ m : Lie3Model, FiniteDimensional ℂ m.toLie
  | .abelian => inferInstanceAs (FiniteDimensional ℂ Lie3Abelian)
  | .heisenberg => inferInstanceAs (FiniteDimensional ℂ Lie3Heisenberg)
  | .solvableJordan => inferInstanceAs (FiniteDimensional ℂ Lie3SolvableJordan)
  | .solvableDiag α => inferInstanceAs (FiniteDimensional ℂ (Lie3SolvableDiag α))
  | .sl2 => inferInstanceAs (FiniteDimensional ℂ Lie3Sl2)

theorem finrank_eq : ∀ m : Lie3Model, Module.finrank ℂ m.toLie = 3
  | .abelian => Lie3Abelian.finrank_eq
  | .heisenberg => Lie3Heisenberg.finrank_eq
  | .solvableJordan => Lie3SolvableJordan.finrank_eq
  | .solvableDiag α => Lie3SolvableDiag.finrank_eq α
  | .sl2 => Lie3Sl2.finrank_eq

end Lie3Model

/-- Index of the twelve four-dimensional complex Lie algebra families of Burde and Steinhoff
(1999, Lemma 3), ordered to match the standard classification list. -/
inductive BurdeSteinhoff4 where
  /-- $\mathbb{C}^4$: four-dimensional abelian complex Lie algebra. -/
  | abelian
  /-- $\mathfrak{g}_1 = \mathfrak{r}_2(\mathbb{C}) \oplus \mathbb{C}^2$: $[e_1, e_2] = e_2$. -/
  | g1
  /-- $\mathfrak{g}_2 = \mathfrak{n}_3(\mathbb{C}) \oplus \mathbb{C}$: $[e_1, e_2] = e_3$. -/
  | g2
  /-- $\mathfrak{g}_3 = \mathfrak{r}_2(\mathbb{C}) \oplus \mathfrak{r}_2(\mathbb{C})$. -/
  | g3
  /-- $\mathfrak{g}_4 = \mathfrak{n}_4(\mathbb{C})$: filiform nilpotent Lie algebra. -/
  | g4
  /-- $\mathfrak{g}_5(\alpha)$: Jordan-plus-eigenvalue solvable family. -/
  | g5 (α : ℂ)
  /-- $\mathfrak{g}_6$: $3 \times 3$ Jordan block solvable Lie algebra. -/
  | g6
  /-- $\mathfrak{g}_7(\alpha, \beta)$: diagonalizable $3$-step abelian-nilradical family. -/
  | g7 (α β : ℂ)
  /-- $\mathbb{C} \ltimes_A \mathbb{C}^3$ with nilpotent $2 \times 2$ block plus $1$. -/
  | abelianNilpExt
  /-- $\mathfrak{n}_3(\mathbb{C}) \rtimes_\alpha \mathbb{C}$: diagonal Heisenberg extension. -/
  | heisDiag (α : ℂ)
  /-- $\mathfrak{n}_3(\mathbb{C}) \rtimes_J \mathbb{C}$: Jordan Heisenberg extension. -/
  | heisJordan
  /-- $\mathfrak{sl}_2(\mathbb{C}) \oplus \mathbb{C}$: reductive four-dimensional Lie algebra. -/
  | sl2PlusC

namespace BurdeSteinhoff4

/-- The canonical four-dimensional complex Lie algebra corresponding to a `BurdeSteinhoff4`
tag. -/
@[reducible]
def toLie : BurdeSteinhoff4 → Type
  | .abelian => Lie4Abelian
  | .g1 => Lie4G1
  | .g2 => Lie4G2
  | .g3 => Lie4G3
  | .g4 => Lie4G4
  | .g5 α => Lie4G5 α
  | .g6 => Lie4G6
  | .g7 α β => Lie4G7 α β
  | .abelianNilpExt => Lie4AbelianNilpExt
  | .heisDiag α => Lie4HeisDiag α
  | .heisJordan => Lie4HeisJordan
  | .sl2PlusC => Lie4Sl2PlusC

instance instAddCommGroup : ∀ m : BurdeSteinhoff4, AddCommGroup m.toLie
  | .abelian => inferInstanceAs (AddCommGroup Lie4Abelian)
  | .g1 => inferInstanceAs (AddCommGroup Lie4G1)
  | .g2 => inferInstanceAs (AddCommGroup Lie4G2)
  | .g3 => inferInstanceAs (AddCommGroup Lie4G3)
  | .g4 => inferInstanceAs (AddCommGroup Lie4G4)
  | .g5 α => inferInstanceAs (AddCommGroup (Lie4G5 α))
  | .g6 => inferInstanceAs (AddCommGroup Lie4G6)
  | .g7 α β => inferInstanceAs (AddCommGroup (Lie4G7 α β))
  | .abelianNilpExt => inferInstanceAs (AddCommGroup Lie4AbelianNilpExt)
  | .heisDiag α => inferInstanceAs (AddCommGroup (Lie4HeisDiag α))
  | .heisJordan => inferInstanceAs (AddCommGroup Lie4HeisJordan)
  | .sl2PlusC => inferInstanceAs (AddCommGroup Lie4Sl2PlusC)

instance instModule : ∀ m : BurdeSteinhoff4, Module ℂ m.toLie
  | .abelian => inferInstanceAs (Module ℂ Lie4Abelian)
  | .g1 => inferInstanceAs (Module ℂ Lie4G1)
  | .g2 => inferInstanceAs (Module ℂ Lie4G2)
  | .g3 => inferInstanceAs (Module ℂ Lie4G3)
  | .g4 => inferInstanceAs (Module ℂ Lie4G4)
  | .g5 α => inferInstanceAs (Module ℂ (Lie4G5 α))
  | .g6 => inferInstanceAs (Module ℂ Lie4G6)
  | .g7 α β => inferInstanceAs (Module ℂ (Lie4G7 α β))
  | .abelianNilpExt => inferInstanceAs (Module ℂ Lie4AbelianNilpExt)
  | .heisDiag α => inferInstanceAs (Module ℂ (Lie4HeisDiag α))
  | .heisJordan => inferInstanceAs (Module ℂ Lie4HeisJordan)
  | .sl2PlusC => inferInstanceAs (Module ℂ Lie4Sl2PlusC)

instance instLieRing : ∀ m : BurdeSteinhoff4, LieRing m.toLie
  | .abelian => inferInstanceAs (LieRing Lie4Abelian)
  | .g1 => inferInstanceAs (LieRing Lie4G1)
  | .g2 => inferInstanceAs (LieRing Lie4G2)
  | .g3 => inferInstanceAs (LieRing Lie4G3)
  | .g4 => inferInstanceAs (LieRing Lie4G4)
  | .g5 α => inferInstanceAs (LieRing (Lie4G5 α))
  | .g6 => inferInstanceAs (LieRing Lie4G6)
  | .g7 α β => inferInstanceAs (LieRing (Lie4G7 α β))
  | .abelianNilpExt => inferInstanceAs (LieRing Lie4AbelianNilpExt)
  | .heisDiag α => inferInstanceAs (LieRing (Lie4HeisDiag α))
  | .heisJordan => inferInstanceAs (LieRing Lie4HeisJordan)
  | .sl2PlusC => inferInstanceAs (LieRing Lie4Sl2PlusC)

instance instLieAlgebra : ∀ m : BurdeSteinhoff4, LieAlgebra ℂ m.toLie
  | .abelian => inferInstanceAs (LieAlgebra ℂ Lie4Abelian)
  | .g1 => inferInstanceAs (LieAlgebra ℂ Lie4G1)
  | .g2 => inferInstanceAs (LieAlgebra ℂ Lie4G2)
  | .g3 => inferInstanceAs (LieAlgebra ℂ Lie4G3)
  | .g4 => inferInstanceAs (LieAlgebra ℂ Lie4G4)
  | .g5 α => inferInstanceAs (LieAlgebra ℂ (Lie4G5 α))
  | .g6 => inferInstanceAs (LieAlgebra ℂ Lie4G6)
  | .g7 α β => inferInstanceAs (LieAlgebra ℂ (Lie4G7 α β))
  | .abelianNilpExt => inferInstanceAs (LieAlgebra ℂ Lie4AbelianNilpExt)
  | .heisDiag α => inferInstanceAs (LieAlgebra ℂ (Lie4HeisDiag α))
  | .heisJordan => inferInstanceAs (LieAlgebra ℂ Lie4HeisJordan)
  | .sl2PlusC => inferInstanceAs (LieAlgebra ℂ Lie4Sl2PlusC)

instance instFiniteDimensional : ∀ m : BurdeSteinhoff4, FiniteDimensional ℂ m.toLie
  | .abelian => inferInstanceAs (FiniteDimensional ℂ Lie4Abelian)
  | .g1 => inferInstanceAs (FiniteDimensional ℂ Lie4G1)
  | .g2 => inferInstanceAs (FiniteDimensional ℂ Lie4G2)
  | .g3 => inferInstanceAs (FiniteDimensional ℂ Lie4G3)
  | .g4 => inferInstanceAs (FiniteDimensional ℂ Lie4G4)
  | .g5 α => inferInstanceAs (FiniteDimensional ℂ (Lie4G5 α))
  | .g6 => inferInstanceAs (FiniteDimensional ℂ Lie4G6)
  | .g7 α β => inferInstanceAs (FiniteDimensional ℂ (Lie4G7 α β))
  | .abelianNilpExt => inferInstanceAs (FiniteDimensional ℂ Lie4AbelianNilpExt)
  | .heisDiag α => inferInstanceAs (FiniteDimensional ℂ (Lie4HeisDiag α))
  | .heisJordan => inferInstanceAs (FiniteDimensional ℂ Lie4HeisJordan)
  | .sl2PlusC => inferInstanceAs (FiniteDimensional ℂ Lie4Sl2PlusC)

theorem finrank_eq : ∀ m : BurdeSteinhoff4, Module.finrank ℂ m.toLie = 4
  | .abelian => Lie4Abelian.finrank_eq
  | .g1 => Lie4G1.finrank_eq
  | .g2 => Lie4G2.finrank_eq
  | .g3 => Lie4G3.finrank_eq
  | .g4 => Lie4G4.finrank_eq
  | .g5 α => Lie4G5.finrank_eq α
  | .g6 => Lie4G6.finrank_eq
  | .g7 α β => Lie4G7.finrank_eq α β
  | .abelianNilpExt => Lie4AbelianNilpExt.finrank_eq
  | .heisDiag α => Lie4HeisDiag.finrank_eq α
  | .heisJordan => Lie4HeisJordan.finrank_eq
  | .sl2PlusC => Lie4Sl2PlusC.finrank_eq

end BurdeSteinhoff4

/-! ### Part B: Basis Equivalence Helpers & Three-Dimensional Invariants -/

section Helpers

/-- Construct a `LieEquiv` over `ℂ` from two finite-dimensional bases of `L₁` and `L₂` whose
brackets match on all pairs of basis elements. -/
noncomputable def lieEquivOfBasis {ι : Type*} [Fintype ι]
    {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂] [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂]
    (b₁ : Module.Basis ι ℂ L₁) (b₂ : Module.Basis ι ℂ L₂)
    (h_bracket : ∀ i j : ι,
      (b₁.equiv b₂ (Equiv.refl ι)) ⁅b₁ i, b₁ j⁆ = ⁅b₂ i, b₂ j⁆) :
    L₁ ≃ₗ⁅ℂ⁆ L₂ :=
  let e := b₁.equiv b₂ (Equiv.refl ι)
  { e with
    map_lie' := @fun x y ↦ by
      change e ⁅x, y⁆ = ⁅e x, e y⁆
      have hx : x = ∑ i, (b₁.repr x i) • b₁ i := (b₁.sum_repr x).symm
      have hy : y = ∑ j, (b₁.repr y j) • b₁ j := (b₁.sum_repr y).symm
      have hex : e x = ∑ i, (b₁.repr x i) • b₂ i := by
        conv_lhs => rw [hx]
        simp only [map_sum, map_smul, Module.Basis.equiv_apply, Equiv.refl_apply, e]
      have hey : e y = ∑ j, (b₁.repr y j) • b₂ j := by
        conv_lhs => rw [hy]
        simp only [map_sum, map_smul, Module.Basis.equiv_apply, Equiv.refl_apply, e]
      conv_lhs => rw [hx]
      simp only [sum_lie, smul_lie, map_sum, map_smul]
      conv_rhs => rw [hex, hey]
      simp only [sum_lie, smul_lie]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      conv_lhs => rw [hy]
      simp only [lie_sum, lie_smul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h_bracket i j] }

/-- Construct a `LieEquiv` between `CoordLie3` and a complex Lie algebra `L` given a `Fin 3`
basis `(v₁, v₂, v₃)` of `L` with matching brackets. -/
noncomputable def lieEquivCoordLie3OfBasis {c₁₂ c₁₃ c₂₃ : ℂ × ℂ × ℂ}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h_jacobi : ∀ x y z : CoordLie3 c₁₂ c₁₃ c₂₃,
      ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆)
    (b : Module.Basis (Fin 3) ℂ L)
    (h₁₂ : ⁅b 0, b 1⁆ =
      c₁₂.1 • b 0 + c₁₂.2.1 • b 1 + c₁₂.2.2 • b 2)
    (h₁₃ : ⁅b 0, b 2⁆ =
      c₁₃.1 • b 0 + c₁₃.2.1 • b 1 + c₁₃.2.2 • b 2)
    (h₂₃ : ⁅b 1, b 2⁆ =
      c₂₃.1 • b 0 + c₂₃.2.1 • b 1 + c₂₃.2.2 • b 2) :
    let _instLR : LieRing (CoordLie3 c₁₂ c₁₃ c₂₃) :=
      { add_lie := CoordLie3.add_lie
        lie_add := CoordLie3.lie_add
        lie_self := CoordLie3.lie_self
        leibniz_lie := h_jacobi }
    let _instLA : LieAlgebra ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) :=
      { lie_smul := CoordLie3.lie_smul }
    CoordLie3 c₁₂ c₁₃ c₂₃ ≃ₗ⁅ℂ⁆ L :=
  let instLR : LieRing (CoordLie3 c₁₂ c₁₃ c₂₃) :=
    { add_lie := CoordLie3.add_lie
      lie_add := CoordLie3.lie_add
      lie_self := CoordLie3.lie_self
      leibniz_lie := h_jacobi }
  let instLA : LieAlgebra ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) :=
    { lie_smul := CoordLie3.lie_smul }
  let b0 : Module.Basis (Fin 3) ℂ (CoordLie3 c₁₂ c₁₃ c₂₃) := CoordLie3.basis
  @lieEquivOfBasis (Fin 3) _ (CoordLie3 c₁₂ c₁₃ c₂₃) L instLR _ instLA _ b0 b fun i j ↦ by
    let e := b0.equiv b (Equiv.refl (Fin 3))
    let v₁ : CoordLie3 c₁₂ c₁₃ c₂₃ := CoordLie3.e₁
    let v₂ : CoordLie3 c₁₂ c₁₃ c₂₃ := CoordLie3.e₂
    let v₃ : CoordLie3 c₁₂ c₁₃ c₂₃ := CoordLie3.e₃
    have hb0 : e v₁ = b 0 := by
      rw [show v₁ = b0 0 from CoordLie3.basis_zero.symm]; simp [e]
    have hb1 : e v₂ = b 1 := by
      rw [show v₂ = b0 1 from CoordLie3.basis_one.symm]; simp [e]
    have hb2 : e v₃ = b 2 := by
      rw [show v₃ = b0 2 from CoordLie3.basis_two.symm]; simp [e]
    have h01 : e ⁅v₁, v₂⁆ = ⁅b 0, b 1⁆ := by
      have hbr : ⁅v₁, v₂⁆ = c₁₂.1 • v₁ + c₁₂.2.1 • v₂ + c₁₂.2.2 • v₃ := by
        ext <;> simp [v₁, v₂, v₃]
      rw [hbr, map_add, map_add, map_smul, map_smul, map_smul, hb0, hb1, hb2, h₁₂]
    have h02 : e ⁅v₁, v₃⁆ = ⁅b 0, b 2⁆ := by
      have hbr : ⁅v₁, v₃⁆ = c₁₃.1 • v₁ + c₁₃.2.1 • v₂ + c₁₃.2.2 • v₃ := by
        ext <;> simp [v₁, v₂, v₃]
      rw [hbr, map_add, map_add, map_smul, map_smul, map_smul, hb0, hb1, hb2, h₁₃]
    have h12 : e ⁅v₂, v₃⁆ = ⁅b 1, b 2⁆ := by
      have hbr : ⁅v₂, v₃⁆ = c₂₃.1 • v₁ + c₂₃.2.1 • v₂ + c₂₃.2.2 • v₃ := by
        ext <;> simp [v₁, v₂, v₃]
      rw [hbr, map_add, map_add, map_smul, map_smul, map_smul, hb0, hb1, hb2, h₂₃]
    fin_cases i
    · fin_cases j
      · change e ⁅b0 0, b0 0⁆ = ⁅b 0, b 0⁆; rw [lie_self, map_zero, lie_self]
      · change e ⁅b0 0, b0 1⁆ = ⁅b 0, b 1⁆
        rw [show b0 0 = v₁ from CoordLie3.basis_zero,
          show b0 1 = v₂ from CoordLie3.basis_one, h01]
      · change e ⁅b0 0, b0 2⁆ = ⁅b 0, b 2⁆
        rw [show b0 0 = v₁ from CoordLie3.basis_zero,
          show b0 2 = v₃ from CoordLie3.basis_two, h02]
    · fin_cases j
      · change e ⁅b0 1, b0 0⁆ = ⁅b 1, b 0⁆
        rw [show b0 1 = v₂ from CoordLie3.basis_one, show b0 0 = v₁ from CoordLie3.basis_zero]
        calc e ⁅v₂, v₁⁆ = e (-⁅v₁, v₂⁆) := by rw [← lie_skew v₂ v₁]
          _ = -e ⁅v₁, v₂⁆ := map_neg e _
          _ = -⁅b 0, b 1⁆ := by rw [h01]
          _ = ⁅b 1, b 0⁆ := by rw [← lie_skew (b 1) (b 0)]
      · change e ⁅b0 1, b0 1⁆ = ⁅b 1, b 1⁆; rw [lie_self, map_zero, lie_self]
      · change e ⁅b0 1, b0 2⁆ = ⁅b 1, b 2⁆
        rw [show b0 1 = v₂ from CoordLie3.basis_one,
          show b0 2 = v₃ from CoordLie3.basis_two, h12]
    · fin_cases j
      · change e ⁅b0 2, b0 0⁆ = ⁅b 2, b 0⁆
        rw [show b0 2 = v₃ from CoordLie3.basis_two, show b0 0 = v₁ from CoordLie3.basis_zero]
        calc e ⁅v₃, v₁⁆ = e (-⁅v₁, v₃⁆) := by rw [← lie_skew v₃ v₁]
          _ = -e ⁅v₁, v₃⁆ := map_neg e _
          _ = -⁅b 0, b 2⁆ := by rw [h02]
          _ = ⁅b 2, b 0⁆ := by rw [← lie_skew (b 2) (b 0)]
      · change e ⁅b0 2, b0 1⁆ = ⁅b 2, b 1⁆
        rw [show b0 2 = v₃ from CoordLie3.basis_two, show b0 1 = v₂ from CoordLie3.basis_one]
        calc e ⁅v₃, v₂⁆ = e (-⁅v₂, v₃⁆) := by rw [← lie_skew v₃ v₂]
          _ = -e ⁅v₂, v₃⁆ := map_neg e _
          _ = -⁅b 1, b 2⁆ := by rw [h12]
          _ = ⁅b 2, b 1⁆ := by rw [← lie_skew (b 2) (b 1)]
      · change e ⁅b0 2, b0 2⁆ = ⁅b 2, b 2⁆; rw [lie_self, map_zero, lie_self]

/-- Any `LieEquiv` preserves the complex dimension of the derived ideal `[L, L]`. -/
theorem finrank_derivedOne_eq_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L₁ 1) =
      Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L₂ 1) := by
  have he : (LieAlgebra.derivedSeries ℂ L₁ 1 : Submodule ℂ L₁).map (e : L₁ →ₗ[ℂ] L₂) =
      (LieAlgebra.derivedSeries ℂ L₂ 1 : Submodule ℂ L₂) := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨e a, e b, (e.map_lie a b).symm⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨⁅e.symm a, e.symm b⁆, ⟨e.symm a, e.symm b, rfl⟩, ?_⟩
      change e ⁅e.symm a, e.symm b⁆ = ⁅a, b⁆
      rw [e.map_lie, e.apply_symm_apply, e.apply_symm_apply]
  let eqv := (Submodule.equivMapOfInjective (e : L₁ →ₗ[ℂ] L₂) e.injective
    (LieAlgebra.derivedSeries ℂ L₁ 1 : Submodule ℂ L₁)).trans
    (LinearEquiv.ofEq _ _ he)
  exact eqv.finrank_eq

/-- Any `LieEquiv` preserves the complex dimension of the center `Z(L)`. -/
theorem finrank_center_eq_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    Module.finrank ℂ (LieAlgebra.center ℂ L₁) =
      Module.finrank ℂ (LieAlgebra.center ℂ L₂) := by
  have he : (LieAlgebra.center ℂ L₁ : Submodule ℂ L₁).map (e : L₁ →ₗ[ℂ] L₂) =
      (LieAlgebra.center ℂ L₂ : Submodule ℂ L₂) := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ LieAlgebra.center ℂ L₁ := hx
      rw [LieModule.mem_maxTrivSubmodule] at hx'
      change e x ∈ LieAlgebra.center ℂ L₂
      rw [LieModule.mem_maxTrivSubmodule]
      intro z
      obtain ⟨w, rfl⟩ := e.surjective z
      change ⁅e w, e x⁆ = 0
      rw [← e.map_lie, hx' w, map_zero]
    · intro hy
      have hy' : y ∈ LieAlgebra.center ℂ L₂ := hy
      rw [LieModule.mem_maxTrivSubmodule] at hy'
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change e.symm y ∈ LieAlgebra.center ℂ L₁
      rw [LieModule.mem_maxTrivSubmodule]
      intro w
      apply e.injective
      change e ⁅w, e.symm y⁆ = e 0
      rw [e.map_lie, e.apply_symm_apply, map_zero, hy' (e w)]
  let eqv := (Submodule.equivMapOfInjective (e : L₁ →ₗ[ℂ] L₂) e.injective
    (LieAlgebra.center ℂ L₁ : Submodule ℂ L₁)).trans
    (LinearEquiv.ofEq _ _ he)
  exact eqv.finrank_eq

private lemma isSolvable_iff_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    LieAlgebra.IsSolvable L₁ ↔ LieAlgebra.IsSolvable L₂ :=
  LieAlgebra.solvable_iff_equiv_solvable e

private lemma isNilpotent_iff_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    LieRing.IsNilpotent L₁ ↔ LieRing.IsNilpotent L₂ :=
  e.nilpotent_iff_equiv_nilpotent

end Helpers

/-! ### Part C: Derived Series, Center, Nilpotency, and Solvability of the Three-Dimensional
Models -/

section Invariants3

private lemma isLieAbelian_lie3Abelian : IsLieAbelian Lie3Abelian where
  trivial x y := Lie3Abelian.lie_eq_zero x y

private lemma derivedOne_lie3Abelian :
    LieAlgebra.derivedSeries ℂ Lie3Abelian 1 = ⊥ :=
  (LieAlgebra.abelian_iff_derived_one_eq_bot (I := (⊤ : LieIdeal ℂ Lie3Abelian))).mp
    ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ Subtype.ext (Lie3Abelian.lie_eq_zero x y)⟩

private lemma derivedOne_lie3Heisenberg :
    (LieAlgebra.derivedSeries ℂ Lie3Heisenberg 1 : Submodule ℂ Lie3Heisenberg) =
      ℂ ∙ Lie3Heisenberg.e₁ := by
  apply le_antisymm
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨a.x₂ * b.x₃ - a.x₃ * b.x₂, ?_⟩
    change (a.x₂ * b.x₃ - a.x₃ * b.x₂) • (CoordLie3.e₁ : Lie3Heisenberg) = ⁅a, b⁆
    ext <;> simp
  · rw [Submodule.span_singleton_le_iff_mem, LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨Lie3Heisenberg.e₂, Lie3Heisenberg.e₃, Lie3Heisenberg.lie_e₂_e₃⟩

private lemma finrank_derivedOne_lie3Heisenberg :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie3Heisenberg 1) = 1 := by
  change Module.finrank ℂ
    (LieAlgebra.derivedSeries ℂ Lie3Heisenberg 1 : Submodule ℂ Lie3Heisenberg) = 1
  rw [derivedOne_lie3Heisenberg]
  exact finrank_span_singleton (by intro h; exact one_ne_zero (congr_arg CoordLie3.x₁ h))

private lemma isNilpotent_lie3Heisenberg : LieRing.IsNilpotent Lie3Heisenberg := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
  intro x
  refine ⟨2, ?_⟩
  ext y
  · change ⁅x, ⁅x, y⁆⁆.x₁ = 0; simp
  · change ⁅x, ⁅x, y⁆⁆.x₂ = 0; simp
  · change ⁅x, ⁅x, y⁆⁆.x₃ = 0; simp

private lemma isSolvable_lie3Heisenberg : LieAlgebra.IsSolvable Lie3Heisenberg := by
  have := isNilpotent_lie3Heisenberg
  exact LieAlgebra.isSolvable_of_isNilpotent Lie3Heisenberg

private lemma center_lie3Heisenberg :
    (LieAlgebra.center ℂ Lie3Heisenberg : Submodule ℂ Lie3Heisenberg) =
      ℂ ∙ Lie3Heisenberg.e₁ := by
  apply le_antisymm
  · intro x hx
    change x ∈ LieAlgebra.center ℂ Lie3Heisenberg at hx
    rw [LieModule.mem_maxTrivSubmodule] at hx
    have h2 := congr_arg CoordLie3.x₁ (hx Lie3Heisenberg.e₂)
    have h3 := congr_arg CoordLie3.x₁ (hx Lie3Heisenberg.e₃)
    simp only [CoordLie3.lie_x₁, CoordLie3.e₂_x₁, CoordLie3.e₂_x₂, CoordLie3.e₂_x₃,
      CoordLie3.e₃_x₁, CoordLie3.e₃_x₂, CoordLie3.e₃_x₃, CoordLie3.zero_x₁,
      mul_zero, mul_one, add_zero, zero_add] at h2 h3
    have hx3 : x.x₃ = 0 := by linear_combination h2
    have hx2 : x.x₂ = 0 := by linear_combination -h3
    refine Submodule.mem_span_singleton.mpr ⟨x.x₁, ?_⟩
    change x.x₁ • (CoordLie3.e₁ : Lie3Heisenberg) = x
    ext <;> simp [hx2, hx3]
  · rw [Submodule.span_singleton_le_iff_mem]
    change Lie3Heisenberg.e₁ ∈ LieAlgebra.center ℂ Lie3Heisenberg
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    change ⁅y, (CoordLie3.e₁ : Lie3Heisenberg)⁆ = 0
    ext <;> simp

private lemma derivedOne_lie3SolvableJordan :
    (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1 : Submodule ℂ Lie3SolvableJordan) =
      Submodule.span ℂ {Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₂} := by
  apply le_antisymm
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    change ⁅a, b⁆ ∈ Submodule.span ℂ {Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₂}
    rw [Submodule.mem_span_pair]
    refine ⟨(a.x₁ * b.x₃ - a.x₃ * b.x₁) + (a.x₂ * b.x₃ - a.x₃ * b.x₂),
      a.x₂ * b.x₃ - a.x₃ * b.x₂, ?_⟩
    change _ • (CoordLie3.e₁ : Lie3SolvableJordan) + _ • (CoordLie3.e₂ : Lie3SolvableJordan) =
      ⁅a, b⁆
    ext <;> simp
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₃,
        Lie3SolvableJordan.lie_e₁_e₃⟩
    · rw [SetLike.mem_coe, LieAlgebra.coe_derivedSeries_one_eq]
      have hsub : ⁅Lie3SolvableJordan.e₂, Lie3SolvableJordan.e₃⁆ -
          ⁅Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₃⁆ = Lie3SolvableJordan.e₂ := by
        rw [Lie3SolvableJordan.lie_e₂_e₃, Lie3SolvableJordan.lie_e₁_e₃]
        ext <;> simp
      rw [← hsub]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨Lie3SolvableJordan.e₂, Lie3SolvableJordan.e₃, rfl⟩)
        (Submodule.subset_span ⟨Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₃, rfl⟩)

private lemma finrank_derivedOne_lie3SolvableJordan :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1) = 2 := by
  change Module.finrank ℂ
    (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1 : Submodule ℂ Lie3SolvableJordan) = 2
  rw [derivedOne_lie3SolvableJordan]
  have hli : LinearIndependent ℂ ![Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx1 := congr_arg CoordLie3.x₁ hc
    have hx2 := congr_arg CoordLie3.x₂ hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, CoordLie3.add_x₁,
      CoordLie3.add_x₂, CoordLie3.smul_x₁, CoordLie3.smul_x₂, CoordLie3.e₁_x₁, CoordLie3.e₁_x₂,
      CoordLie3.e₂_x₁, CoordLie3.e₂_x₂, CoordLie3.zero_x₁, CoordLie3.zero_x₂, mul_one, mul_zero,
      add_zero, zero_add] at hx1 hx2
    fin_cases i <;> assumption
  have hsp : Submodule.span ℂ {Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₂} =
      Submodule.span ℂ (Set.range ![Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₂]) := by
    congr 1; ext x; simp; tauto
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

private lemma isSolvable_lie3SolvableJordan : LieAlgebra.IsSolvable Lie3SolvableJordan := by
  rw [LieAlgebra.isSolvable_iff (R := ℂ)]
  refine ⟨2, ?_⟩
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.eq_bot_iff]
  intro x hx
  have hx' : x ∈ (⁅LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1,
      LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1⁆ :
        LieIdeal ℂ Lie3SolvableJordan) := hx
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
  refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [ha, smul_zero]) hx'
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have ha' : (a : Lie3SolvableJordan) ∈
      Submodule.span ℂ {Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₂} := by
    rw [← derivedOne_lie3SolvableJordan]; exact ha
  have hb' : b ∈ Submodule.span ℂ {Lie3SolvableJordan.e₁, Lie3SolvableJordan.e₂} := by
    rw [← derivedOne_lie3SolvableJordan]; exact hb
  rw [Submodule.mem_span_pair] at ha' hb'
  obtain ⟨u₁, u₂, hu⟩ := ha'
  obtain ⟨v₁, v₂, hv⟩ := hb'
  change ⁅(a : Lie3SolvableJordan), b⁆ = 0
  rw [← hu, ← hv]
  change ⁅u₁ • (CoordLie3.e₁ : Lie3SolvableJordan) + u₂ • CoordLie3.e₂,
    v₁ • (CoordLie3.e₁ : Lie3SolvableJordan) + v₂ • CoordLie3.e₂⁆ = 0
  ext <;> simp

private lemma not_isNilpotent_lie3SolvableJordan : ¬ LieRing.IsNilpotent Lie3SolvableJordan := by
  intro h
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)] at h
  obtain ⟨n, hn⟩ := h Lie3SolvableJordan.e₃
  have hpow : ∀ k : ℕ, ((LieAlgebra.ad ℂ Lie3SolvableJordan Lie3SolvableJordan.e₃) ^ k)
      Lie3SolvableJordan.e₁ = (-1 : ℂ) ^ k • Lie3SolvableJordan.e₁ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      change (-1 : ℂ) ^ k • ⁅Lie3SolvableJordan.e₃, Lie3SolvableJordan.e₁⁆ =
        (-1 : ℂ) ^ (k + 1) • Lie3SolvableJordan.e₁
      rw [← lie_skew, Lie3SolvableJordan.lie_e₁_e₃, smul_neg, pow_succ]
      ext <;> simp
  have h0 := congr_arg (fun f : Module.End ℂ Lie3SolvableJordan ↦ f Lie3SolvableJordan.e₁) hn
  rw [LinearMap.zero_apply, hpow n] at h0
  have h1 := congr_arg CoordLie3.x₁ h0
  change ((-1 : ℂ) ^ n • (CoordLie3.e₁ : Lie3SolvableJordan)).x₁ = (0 : Lie3SolvableJordan).x₁
    at h1
  simp at h1

private lemma derivedOne_lie3SolvableDiag_zero :
    (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag 0) 1 :
      Submodule ℂ (Lie3SolvableDiag 0)) = ℂ ∙ Lie3SolvableDiag.e₁ 0 := by
  apply le_antisymm
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨a.x₁ * b.x₃ - a.x₃ * b.x₁, ?_⟩
    change (a.x₁ * b.x₃ - a.x₃ * b.x₁) • (CoordLie3.e₁ : Lie3SolvableDiag 0) = ⁅a, b⁆
    ext <;> simp
  · rw [Submodule.span_singleton_le_iff_mem, LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨Lie3SolvableDiag.e₁ 0, Lie3SolvableDiag.e₃ 0,
      Lie3SolvableDiag.lie_e₁_e₃⟩

private lemma finrank_derivedOne_lie3SolvableDiag_zero :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag 0) 1) = 1 := by
  change Module.finrank ℂ
    (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag 0) 1 :
      Submodule ℂ (Lie3SolvableDiag 0)) = 1
  rw [derivedOne_lie3SolvableDiag_zero]
  exact finrank_span_singleton (by intro h; exact one_ne_zero (congr_arg CoordLie3.x₁ h))

private lemma derivedOne_lie3SolvableDiag_ne_zero {α : ℂ} (hα : α ≠ 0) :
    (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1 :
      Submodule ℂ (Lie3SolvableDiag α)) =
      Submodule.span ℂ {Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α} := by
  apply le_antisymm
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    change ⁅a, b⁆ ∈ Submodule.span ℂ {Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α}
    rw [Submodule.mem_span_pair]
    refine ⟨a.x₁ * b.x₃ - a.x₃ * b.x₁, (a.x₂ * b.x₃ - a.x₃ * b.x₂) * α, ?_⟩
    change _ • (CoordLie3.e₁ : Lie3SolvableDiag α) + _ • (CoordLie3.e₂ : Lie3SolvableDiag α) =
      ⁅a, b⁆
    ext <;> simp
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₃ α,
        Lie3SolvableDiag.lie_e₁_e₃⟩
    · rw [SetLike.mem_coe, LieAlgebra.coe_derivedSeries_one_eq]
      have hsub : α⁻¹ • ⁅Lie3SolvableDiag.e₂ α, Lie3SolvableDiag.e₃ α⁆ =
          Lie3SolvableDiag.e₂ α := by
        rw [Lie3SolvableDiag.lie_e₂_e₃, smul_smul, inv_mul_cancel₀ hα, one_smul]
      rw [← hsub]
      exact Submodule.smul_mem _ α⁻¹
        (Submodule.subset_span ⟨Lie3SolvableDiag.e₂ α, Lie3SolvableDiag.e₃ α, rfl⟩)

private lemma finrank_derivedOne_lie3SolvableDiag_ne_zero {α : ℂ} (hα : α ≠ 0) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1) = 2 := by
  change Module.finrank ℂ
    (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1 :
      Submodule ℂ (Lie3SolvableDiag α)) = 2
  rw [derivedOne_lie3SolvableDiag_ne_zero hα]
  have hli : LinearIndependent ℂ ![Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx1 := congr_arg CoordLie3.x₁ hc
    have hx2 := congr_arg CoordLie3.x₂ hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, CoordLie3.add_x₁,
      CoordLie3.add_x₂, CoordLie3.smul_x₁, CoordLie3.smul_x₂, CoordLie3.e₁_x₁, CoordLie3.e₁_x₂,
      CoordLie3.e₂_x₁, CoordLie3.e₂_x₂, CoordLie3.zero_x₁, CoordLie3.zero_x₂, mul_one, mul_zero,
      add_zero, zero_add] at hx1 hx2
    fin_cases i <;> assumption
  have hsp : Submodule.span ℂ {Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α} =
      Submodule.span ℂ (Set.range ![Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α]) := by
    congr 1; ext x; simp; tauto
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

private lemma isSolvable_lie3SolvableDiag (α : ℂ) :
    LieAlgebra.IsSolvable (Lie3SolvableDiag α) := by
  rw [LieAlgebra.isSolvable_iff (R := ℂ)]
  refine ⟨2, ?_⟩
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.eq_bot_iff]
  intro x hx
  have hx' : x ∈ (⁅LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1,
      LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1⁆ :
        LieIdeal ℂ (Lie3SolvableDiag α)) := hx
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
  refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [ha, smul_zero]) hx'
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hle : (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1 :
      Submodule ℂ (Lie3SolvableDiag α)) ≤
      Submodule.span ℂ {Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α} := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    change ⁅u, v⁆ ∈ Submodule.span ℂ {Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α}
    rw [Submodule.mem_span_pair]
    refine ⟨u.x₁ * v.x₃ - u.x₃ * v.x₁, (u.x₂ * v.x₃ - u.x₃ * v.x₂) * α, ?_⟩
    change _ • (CoordLie3.e₁ : Lie3SolvableDiag α) + _ • (CoordLie3.e₂ : Lie3SolvableDiag α) =
      ⁅u, v⁆
    ext <;> simp
  have ha' := hle ha
  have hb' := hle hb
  rw [Submodule.mem_span_pair] at ha' hb'
  obtain ⟨u₁, u₂, hu⟩ := ha'
  obtain ⟨v₁, v₂, hv⟩ := hb'
  change ⁅(a : Lie3SolvableDiag α), b⁆ = 0
  rw [← hu, ← hv]
  change ⁅u₁ • (CoordLie3.e₁ : Lie3SolvableDiag α) + u₂ • CoordLie3.e₂,
    v₁ • CoordLie3.e₁ + v₂ • CoordLie3.e₂⁆ = 0
  ext <;> simp

private lemma not_isNilpotent_lie3SolvableDiag (α : ℂ) :
    ¬ LieRing.IsNilpotent (Lie3SolvableDiag α) := by
  intro h
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)] at h
  obtain ⟨n, hn⟩ := h (Lie3SolvableDiag.e₃ α)
  have hpow : ∀ k : ℕ, ((LieAlgebra.ad ℂ (Lie3SolvableDiag α) (Lie3SolvableDiag.e₃ α)) ^ k)
      (Lie3SolvableDiag.e₁ α) = (-1 : ℂ) ^ k • Lie3SolvableDiag.e₁ α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      change (-1 : ℂ) ^ k • ⁅Lie3SolvableDiag.e₃ α, Lie3SolvableDiag.e₁ α⁆ =
        (-1 : ℂ) ^ (k + 1) • Lie3SolvableDiag.e₁ α
      rw [← lie_skew, Lie3SolvableDiag.lie_e₁_e₃, smul_neg, pow_succ]
      ext <;> simp
  have h0 := congr_arg
    (fun f : Module.End ℂ (Lie3SolvableDiag α) ↦ f (Lie3SolvableDiag.e₁ α)) hn
  rw [LinearMap.zero_apply, hpow n] at h0
  have h1 := congr_arg CoordLie3.x₁ h0
  change ((-1 : ℂ) ^ n • (CoordLie3.e₁ : Lie3SolvableDiag α)).x₁ =
    (0 : Lie3SolvableDiag α).x₁ at h1
  simp at h1

private lemma derivedOne_lie3Sl2 :
    LieAlgebra.derivedSeries ℂ Lie3Sl2 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  change x ∈ (LieAlgebra.derivedSeries ℂ Lie3Sl2 1 : Submodule ℂ Lie3Sl2)
  rw [LieAlgebra.coe_derivedSeries_one_eq, CoordLie3.eq_sum_basis x]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Lie3Sl2.e₂, Lie3Sl2.e₃, Lie3Sl2.lie_e₂_e₃⟩
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Lie3Sl2.e₁, Lie3Sl2.e₂, Lie3Sl2.lie_e₁_e₂⟩
  · have hneg : (-⁅Lie3Sl2.e₁, Lie3Sl2.e₃⁆ : Lie3Sl2) = CoordLie3.e₃ := by
      rw [Lie3Sl2.lie_e₁_e₃, neg_neg]
    have hmem : (-⁅Lie3Sl2.e₁, Lie3Sl2.e₃⁆ : Lie3Sl2) ∈
        Submodule.span ℂ {z : Lie3Sl2 | ∃ x y : Lie3Sl2, ⁅x, y⁆ = z} :=
      Submodule.neg_mem _ (Submodule.subset_span ⟨Lie3Sl2.e₁, Lie3Sl2.e₃, rfl⟩)
    rw [hneg] at hmem
    exact Submodule.smul_mem _ _ hmem

private lemma finrank_derivedOne_lie3Sl2 :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie3Sl2 1) = 3 := by
  change Module.finrank ℂ
    (LieAlgebra.derivedSeries ℂ Lie3Sl2 1 : Submodule ℂ Lie3Sl2) = 3
  rw [derivedOne_lie3Sl2, LieIdeal.toLieSubalgebra_toSubmodule, LieSubmodule.top_toSubmodule,
    finrank_top]
  exact Lie3Sl2.finrank_eq

private lemma not_isSolvable_lie3Sl2 : ¬ LieAlgebra.IsSolvable Lie3Sl2 := by
  have : Nontrivial Lie3Sl2 := ⟨⟨Lie3Sl2.e₁, 0, by
    intro h; exact one_ne_zero (congr_arg CoordLie3.x₁ h)⟩⟩
  intro h
  have hlt := LieAlgebra.derivedSeries_lt_top_of_solvable ℂ Lie3Sl2
  exact hlt.ne derivedOne_lie3Sl2

private lemma derivedOne_lie3SolvableDiag_eq_zero_iff (α : ℂ) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1) =
      if α = 0 then 1 else 2 := by
  split_ifs with hα
  · subst hα; exact finrank_derivedOne_lie3SolvableDiag_zero
  · exact finrank_derivedOne_lie3SolvableDiag_ne_zero hα

private lemma lie3SolvableDiag_equiv_inv {α : ℂ} (hα : α ≠ 0) :
    Nonempty (Lie3SolvableDiag α ≃ₗ⁅ℂ⁆ Lie3SolvableDiag α⁻¹) := by
  let v₀ : Lie3SolvableDiag α⁻¹ := Lie3SolvableDiag.e₂ α⁻¹
  let v₁ : Lie3SolvableDiag α⁻¹ := Lie3SolvableDiag.e₁ α⁻¹
  let v₂ : Lie3SolvableDiag α⁻¹ := α • Lie3SolvableDiag.e₃ α⁻¹
  have hli : LinearIndependent ℂ ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx1 := congr_arg CoordLie3.x₁ hc
    have hx2 := congr_arg CoordLie3.x₂ hc
    have hx3 := congr_arg CoordLie3.x₃ hc
    simp only [v₀, v₁, v₂, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, CoordLie3.add_x₁, CoordLie3.add_x₂, CoordLie3.add_x₃,
      CoordLie3.smul_x₁, CoordLie3.smul_x₂, CoordLie3.smul_x₃, CoordLie3.e₁_x₁, CoordLie3.e₁_x₂,
      CoordLie3.e₁_x₃, CoordLie3.e₂_x₁, CoordLie3.e₂_x₂, CoordLie3.e₂_x₃,
      CoordLie3.zero_x₁, CoordLie3.zero_x₂, CoordLie3.zero_x₃,
      mul_one, mul_zero, add_zero, zero_add] at hx1 hx2 hx3
    have hc2 : c 2 = 0 := by
      have h3' : c 2 * α = 0 := by simpa using hx3
      exact (mul_eq_zero.mp h3').resolve_right hα
    have hc0 : c 0 = 0 := by simpa [hc2] using hx2
    have hc1 : c 1 = 0 := by simpa [hc2] using hx1
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  let b := Module.Basis.mk hli (by
    exact (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, Lie3SolvableDiag.finrank_eq α⁻¹])).ge)
  have hb0 : b 0 = v₀ := by simp [b, Module.Basis.mk_apply]
  have hb1 : b 1 = v₁ := by simp [b, Module.Basis.mk_apply]
  have hb2 : b 2 = v₂ := by simp [b, Module.Basis.mk_apply]
  refine ⟨lieEquivCoordLie3OfBasis
    (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_⟩
  · rw [hb0, hb1]
    ext <;> simp [v₀, v₁]
  · rw [hb0, hb2]
    ext
    · simp [v₀, v₂]
    · simp only [v₀, v₂, CoordLie3.lie_x₂, CoordLie3.e₂_x₂, CoordLie3.e₂_x₃, CoordLie3.smul_x₂,
        CoordLie3.smul_x₃, CoordLie3.e₃_x₂, CoordLie3.e₃_x₃,
        mul_zero, mul_one, zero_mul, sub_zero, one_smul, zero_smul, add_zero, zero_add]
      rw [one_mul, mul_inv_cancel₀ hα]
    · simp [v₀, v₂]
  · rw [hb1, hb2]
    ext
    · simp only [v₁, v₂, CoordLie3.lie_x₁, CoordLie3.e₁_x₁, CoordLie3.e₁_x₃, CoordLie3.smul_x₁,
        CoordLie3.smul_x₃, CoordLie3.e₃_x₁, CoordLie3.e₃_x₃,
        mul_zero, mul_one, zero_mul, sub_zero, zero_smul, add_zero, zero_add]
      ring
    · simp [v₁, v₂]
    · simp [v₁, v₂]

private lemma ad_lie3SolvableDiag_charpoly_roots (α : ℂ) (x : Lie3SolvableDiag α) :
    (LinearMap.charpoly (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x)) =
      Polynomial.X * (Polynomial.X + Polynomial.C x.x₃) *
        (Polynomial.X + Polynomial.C (α * x.x₃)) := by
  let b : Module.Basis (Fin 3) ℂ (Lie3SolvableDiag α) := CoordLie3.basis
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hA : LinearMap.toMatrix b b (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) =
      !![-x.x₃, 0, x.x₁; 0, -(α * x.x₃), α * x.x₂; 0, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j
    · have hcol : (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (b 0) = (-x.x₃) • b 0 := by
        rw [show b 0 = (CoordLie3.e₁ : Lie3SolvableDiag α) from CoordLie3.basis_zero]
        change ⁅x, (CoordLie3.e₁ : Lie3SolvableDiag α)⁆ = (-x.x₃) • CoordLie3.e₁
        ext <;> simp
      change (b.repr ((LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (b 0))) i = _
      rw [hcol, map_smul, b.repr_self]
      fin_cases i <;> simp
    · have hcol : (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (b 1) = (-(α * x.x₃)) • b 1 := by
        rw [show b 1 = (CoordLie3.e₂ : Lie3SolvableDiag α) from CoordLie3.basis_one]
        change ⁅x, (CoordLie3.e₂ : Lie3SolvableDiag α)⁆ = (-(α * x.x₃)) • CoordLie3.e₂
        ext <;> simp [mul_comm]
      change (b.repr ((LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (b 1))) i = _
      rw [hcol, map_smul, b.repr_self]
      fin_cases i <;> simp
    · have hcol : (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (b 2) =
          x.x₁ • b 0 + (α * x.x₂) • b 1 := by
        rw [show b 0 = (CoordLie3.e₁ : Lie3SolvableDiag α) from CoordLie3.basis_zero,
          show b 1 = (CoordLie3.e₂ : Lie3SolvableDiag α) from CoordLie3.basis_one,
          show b 2 = (CoordLie3.e₃ : Lie3SolvableDiag α) from CoordLie3.basis_two]
        change ⁅x, (CoordLie3.e₃ : Lie3SolvableDiag α)⁆ =
          x.x₁ • CoordLie3.e₁ + (α * x.x₂) • CoordLie3.e₂
        ext <;> simp [mul_comm]
      change (b.repr ((LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (b 2))) i = _
      rw [hcol, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
      fin_cases i <;> simp
  rw [hA, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ne_eq, zero_ne_one,
    not_false_eq_true, Fin.reduceEq, Polynomial.C_neg, map_zero]
  ring

private lemma lie3SolvableDiag_eigenvalue_ratio {α β : ℂ}
    (e : Lie3SolvableDiag α ≃ₗ⁅ℂ⁆ Lie3SolvableDiag β) :
    (α - β) * (α * β - 1) = 0 := by
  let x := e (Lie3SolvableDiag.e₃ α)
  have hconj : ∀ y : Lie3SolvableDiag β,
      (LieAlgebra.ad ℂ (Lie3SolvableDiag β) x) y =
        e ((LieAlgebra.ad ℂ (Lie3SolvableDiag α) (Lie3SolvableDiag.e₃ α)) (e.symm y)) := by
    intro y
    change ⁅e (Lie3SolvableDiag.e₃ α), y⁆ = e ⁅Lie3SolvableDiag.e₃ α, e.symm y⁆
    rw [e.map_lie, e.apply_symm_apply]
  have hchar : LinearMap.charpoly (LieAlgebra.ad ℂ (Lie3SolvableDiag β) x) =
      LinearMap.charpoly (LieAlgebra.ad ℂ (Lie3SolvableDiag α) (Lie3SolvableDiag.e₃ α)) := by
    have hconj' : LieAlgebra.ad ℂ (Lie3SolvableDiag β) x =
        e.toLinearEquiv.conj (LieAlgebra.ad ℂ (Lie3SolvableDiag α) (Lie3SolvableDiag.e₃ α)) := by
      ext1 y
      exact hconj y
    rw [hconj', LinearEquiv.charpoly_conj]
  rw [ad_lie3SolvableDiag_charpoly_roots β x,
    ad_lie3SolvableDiag_charpoly_roots α (Lie3SolvableDiag.e₃ α)] at hchar
  simp only [CoordLie3.e₃_x₃, mul_one] at hchar
  have he1 := congr_arg (Polynomial.eval (1 : ℂ)) hchar
  have he_neg1 := congr_arg (Polynomial.eval (-1 : ℂ)) hchar
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    at he1 he_neg1
  have hquad : (x.x₃ - 1) * (β * x.x₃ - 1) = 0 := by linear_combination -he_neg1
  rcases mul_eq_zero.mp hquad with hx1 | hxβ
  · have hx : x.x₃ = 1 := sub_eq_zero.mp hx1
    rw [hx, mul_one] at he1
    have hαβ2 : 2 * α = 2 * β := by linear_combination -he1
    have hαβ : α = β := mul_left_cancel₀ (by norm_num) hαβ2
    rw [hαβ, sub_self, zero_mul]
  · have hxβ' : β * x.x₃ = 1 := sub_eq_zero.mp hxβ
    rw [hxβ'] at he1
    have hx2 : 2 * x.x₃ = 2 * α := by linear_combination he1
    have hx : x.x₃ = α := mul_left_cancel₀ (by norm_num) hx2
    rw [hx] at hxβ'
    have hαβ : α * β = 1 := by linear_combination hxβ'
    rw [hαβ, sub_self, mul_zero]

/-- Parameter equivalence criterion for the family $\mathfrak{r}_{3,\alpha}(\mathbb{C})$:
$\mathfrak{r}_{3,\alpha}(\mathbb{C}) \cong \mathfrak{r}_{3,\beta}(\mathbb{C})$ if and only if
$(\alpha - \beta)(\alpha \beta - 1) = 0$. -/
theorem lie3SolvableDiag_nonempty_lieEquiv_iff (α β : ℂ) :
    Nonempty (Lie3SolvableDiag α ≃ₗ⁅ℂ⁆ Lie3SolvableDiag β) ↔
      (α - β) * (α * β - 1) = 0 := by
  constructor
  · rintro ⟨e⟩
    exact lie3SolvableDiag_eigenvalue_ratio e
  · intro h
    rcases mul_eq_zero.mp h with hab | hab
    · have : α = β := sub_eq_zero.mp hab
      subst this
      exact ⟨LieEquiv.refl⟩
    · have hα : α ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_sub] at hab; exact neg_ne_zero.mpr one_ne_zero hab
      have hβ : β = α⁻¹ := by
        calc β = α⁻¹ * (α * β) := by rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
          _ = α⁻¹ * 1 := by rw [sub_eq_zero.mp hab]
          _ = α⁻¹ := mul_one _
      subst hβ
      exact lie3SolvableDiag_equiv_inv hα

end Invariants3

/-! ### Part D: Pairwise Non-Isomorphism Between Distinct `Lie3Model` Families -/

section NonRedundancy3

private lemma finrank_derivedOne_lie3Abelian :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ Lie3Abelian 1) = 0 := by
  change Module.finrank ℂ
    (LieAlgebra.derivedSeries ℂ Lie3Abelian 1 : Submodule ℂ Lie3Abelian) = 0
  rw [derivedOne_lie3Abelian, LieIdeal.toLieSubalgebra_toSubmodule, LieSubmodule.bot_toSubmodule]
  simp

private lemma lie3Abelian_not_equiv_heisenberg :
    IsEmpty (Lie3Abelian ≃ₗ⁅ℂ⁆ Lie3Heisenberg) := by
  refine ⟨fun e ↦ ?_⟩
  have h := finrank_derivedOne_eq_of_lieEquiv e
  rw [finrank_derivedOne_lie3Abelian, finrank_derivedOne_lie3Heisenberg] at h
  exact Nat.zero_ne_one h

private lemma lie3Abelian_not_equiv_solvableJordan :
    IsEmpty (Lie3Abelian ≃ₗ⁅ℂ⁆ Lie3SolvableJordan) := by
  refine ⟨fun e ↦ ?_⟩
  have h := finrank_derivedOne_eq_of_lieEquiv e
  rw [finrank_derivedOne_lie3Abelian, finrank_derivedOne_lie3SolvableJordan] at h
  exact absurd h (by decide)

private lemma lie3Abelian_not_equiv_solvableDiag (α : ℂ) :
    IsEmpty (Lie3Abelian ≃ₗ⁅ℂ⁆ Lie3SolvableDiag α) := by
  refine ⟨fun e ↦ ?_⟩
  have h := finrank_derivedOne_eq_of_lieEquiv e
  rw [finrank_derivedOne_lie3Abelian, derivedOne_lie3SolvableDiag_eq_zero_iff] at h
  by_cases hα : α = 0
  · simp [hα] at h
  · simp [hα] at h

private lemma lie3Abelian_not_equiv_sl2 :
    IsEmpty (Lie3Abelian ≃ₗ⁅ℂ⁆ Lie3Sl2) := by
  refine ⟨fun e ↦ ?_⟩
  have h := finrank_derivedOne_eq_of_lieEquiv e
  rw [finrank_derivedOne_lie3Abelian, finrank_derivedOne_lie3Sl2] at h
  exact absurd h (by decide)

private lemma lie3Heisenberg_not_equiv_solvableJordan :
    IsEmpty (Lie3Heisenberg ≃ₗ⁅ℂ⁆ Lie3SolvableJordan) := by
  refine ⟨fun e ↦ ?_⟩
  exact not_isNilpotent_lie3SolvableJordan
    ((isNilpotent_iff_of_lieEquiv e).mp isNilpotent_lie3Heisenberg)

private lemma lie3Heisenberg_not_equiv_solvableDiag (α : ℂ) :
    IsEmpty (Lie3Heisenberg ≃ₗ⁅ℂ⁆ Lie3SolvableDiag α) := by
  refine ⟨fun e ↦ ?_⟩
  exact not_isNilpotent_lie3SolvableDiag α
    ((isNilpotent_iff_of_lieEquiv e).mp isNilpotent_lie3Heisenberg)

private lemma lie3Heisenberg_not_equiv_sl2 :
    IsEmpty (Lie3Heisenberg ≃ₗ⁅ℂ⁆ Lie3Sl2) := by
  refine ⟨fun e ↦ ?_⟩
  exact not_isSolvable_lie3Sl2
    ((isSolvable_iff_of_lieEquiv e).mp isSolvable_lie3Heisenberg)

private lemma lie3SolvableJordan_not_equiv_sl2 :
    IsEmpty (Lie3SolvableJordan ≃ₗ⁅ℂ⁆ Lie3Sl2) := by
  refine ⟨fun e ↦ ?_⟩
  exact not_isSolvable_lie3Sl2
    ((isSolvable_iff_of_lieEquiv e).mp isSolvable_lie3SolvableJordan)

private lemma lie3SolvableDiag_not_equiv_sl2 (α : ℂ) :
    IsEmpty (Lie3SolvableDiag α ≃ₗ⁅ℂ⁆ Lie3Sl2) := by
  refine ⟨fun e ↦ ?_⟩
  exact not_isSolvable_lie3Sl2
    ((isSolvable_iff_of_lieEquiv e).mp (isSolvable_lie3SolvableDiag α))

private lemma lie3SolvableJordan_not_equiv_solvableDiag (α : ℂ) :
    IsEmpty (Lie3SolvableJordan ≃ₗ⁅ℂ⁆ Lie3SolvableDiag α) := by
  refine ⟨fun e ↦ ?_⟩
  by_cases hα : α = 0
  · subst hα
    have h := finrank_derivedOne_eq_of_lieEquiv e
    rw [finrank_derivedOne_lie3SolvableJordan, finrank_derivedOne_lie3SolvableDiag_zero] at h
    exact absurd h (by decide)
  · let x := e Lie3SolvableJordan.e₃
    have hmap : (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1 :
        Submodule ℂ Lie3SolvableJordan).map (e : Lie3SolvableJordan →ₗ[ℂ] Lie3SolvableDiag α) =
        (LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1 :
          Submodule ℂ (Lie3SolvableDiag α)) := by
      rw [LieAlgebra.coe_derivedSeries_one_eq, LieAlgebra.coe_derivedSeries_one_eq,
        Submodule.map_span]
      congr 1; ext y
      constructor
      · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩; exact ⟨e a, e b, (e.map_lie a b).symm⟩
      · rintro ⟨a, b, rfl⟩
        refine ⟨⁅e.symm a, e.symm b⁆, ⟨e.symm a, e.symm b, rfl⟩, ?_⟩
        change e ⁅e.symm a, e.symm b⁆ = ⁅a, b⁆
        rw [e.map_lie, e.apply_symm_apply, e.apply_symm_apply]
    have hdiag : ∀ u ∈ LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1,
        (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x)
            ((LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) u + (α * x.x₃) • u) +
          x.x₃ • ((LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) u + (α * x.x₃) • u) = 0 := by
      intro u hu
      have hu' : u ∈ Submodule.span ℂ {Lie3SolvableDiag.e₁ α, Lie3SolvableDiag.e₂ α} := by
        rw [← derivedOne_lie3SolvableDiag_ne_zero hα]; exact hu
      rw [Submodule.mem_span_pair] at hu'
      obtain ⟨c₁, c₂, rfl⟩ := hu'
      ext <;> simp <;> ring
    have he2 : e Lie3SolvableJordan.e₂ ∈ LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1 := by
      have hm : Lie3SolvableJordan.e₂ ∈
          (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1 : Submodule ℂ Lie3SolvableJordan) := by
        rw [derivedOne_lie3SolvableJordan]
        exact Submodule.subset_span (by simp)
      have hmem : (e : Lie3SolvableJordan →ₗ[ℂ] Lie3SolvableDiag α) Lie3SolvableJordan.e₂ ∈
          (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1 :
            Submodule ℂ Lie3SolvableJordan).map
            (e : Lie3SolvableJordan →ₗ[ℂ] Lie3SolvableDiag α) :=
        Submodule.mem_map_of_mem hm
      rw [hmap] at hmem
      exact hmem
    have he1 : e Lie3SolvableJordan.e₁ ∈ LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag α) 1 := by
      have hm : Lie3SolvableJordan.e₁ ∈
          (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1 : Submodule ℂ Lie3SolvableJordan) := by
        rw [derivedOne_lie3SolvableJordan]
        exact Submodule.subset_span (by simp)
      have hmem : (e : Lie3SolvableJordan →ₗ[ℂ] Lie3SolvableDiag α) Lie3SolvableJordan.e₁ ∈
          (LieAlgebra.derivedSeries ℂ Lie3SolvableJordan 1 :
            Submodule ℂ Lie3SolvableJordan).map
            (e : Lie3SolvableJordan →ₗ[ℂ] Lie3SolvableDiag α) :=
        Submodule.mem_map_of_mem hm
      rw [hmap] at hmem
      exact hmem
    have hact1 : (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (e Lie3SolvableJordan.e₁) =
        (-1 : ℂ) • e Lie3SolvableJordan.e₁ := by
      change ⁅e Lie3SolvableJordan.e₃, e Lie3SolvableJordan.e₁⁆ =
        (-1 : ℂ) • e Lie3SolvableJordan.e₁
      rw [← e.map_lie, ← lie_skew, Lie3SolvableJordan.lie_e₁_e₃, map_neg, neg_one_smul]
    have hact2 : (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x) (e Lie3SolvableJordan.e₂) =
        (-1 : ℂ) • e Lie3SolvableJordan.e₁ + (-1 : ℂ) • e Lie3SolvableJordan.e₂ := by
      change ⁅e Lie3SolvableJordan.e₃, e Lie3SolvableJordan.e₂⁆ =
        (-1 : ℂ) • e Lie3SolvableJordan.e₁ + (-1 : ℂ) • e Lie3SolvableJordan.e₂
      rw [← e.map_lie, ← lie_skew, Lie3SolvableJordan.lie_e₂_e₃, map_neg, map_add,
        neg_add, neg_one_smul, neg_one_smul]
    have hpoly1 := hdiag _ he1
    rw [hact1] at hpoly1
    have hsmul1 : ((-1 + x.x₃) * (-1 + α * x.x₃)) • e Lie3SolvableJordan.e₁ = 0 := by
      calc ((-1 + x.x₃) * (-1 + α * x.x₃)) • e Lie3SolvableJordan.e₁
          = (-1 + α * x.x₃) • ((-1 + x.x₃) • e Lie3SolvableJordan.e₁) := by
            rw [mul_comm, smul_smul]
        _ = (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x)
              ((-1 : ℂ) • e Lie3SolvableJordan.e₁ + (α * x.x₃) • e Lie3SolvableJordan.e₁) +
            x.x₃ • ((-1 : ℂ) • e Lie3SolvableJordan.e₁ +
              (α * x.x₃) • e Lie3SolvableJordan.e₁) := by
            simp only [map_add, map_smul, hact1]; module
        _ = 0 := hpoly1
    have hcoef1 : (-1 + x.x₃) * (-1 + α * x.x₃) = 0 := by
      rcases smul_eq_zero.mp hsmul1 with hc | he0
      · exact hc
      · exfalso
        have hzero : Lie3SolvableJordan.e₁ = 0 :=
          e.injective (by change e _ = e 0; rw [he0, map_zero])
        exact one_ne_zero (congr_arg CoordLie3.x₁ hzero)
    have hpoly2 := hdiag _ he2
    rw [hact2] at hpoly2
    have hsmul2 : ((-1 + x.x₃) * (-1 + α * x.x₃)) • e Lie3SolvableJordan.e₂ -
        ((-1 + x.x₃) + (-1 + α * x.x₃)) • e Lie3SolvableJordan.e₁ = 0 := by
      calc ((-1 + x.x₃) * (-1 + α * x.x₃)) • e Lie3SolvableJordan.e₂ -
            ((-1 + x.x₃) + (-1 + α * x.x₃)) • e Lie3SolvableJordan.e₁
          = (LieAlgebra.ad ℂ (Lie3SolvableDiag α) x)
              ((-1 : ℂ) • e Lie3SolvableJordan.e₁ + (-1 : ℂ) • e Lie3SolvableJordan.e₂ +
                (α * x.x₃) • e Lie3SolvableJordan.e₂) +
            x.x₃ • ((-1 : ℂ) • e Lie3SolvableJordan.e₁ + (-1 : ℂ) • e Lie3SolvableJordan.e₂ +
              (α * x.x₃) • e Lie3SolvableJordan.e₂) := by
            simp only [map_add, map_smul, hact1, hact2]; module
        _ = 0 := hpoly2
    rw [hcoef1, zero_smul, zero_sub, neg_eq_zero] at hsmul2
    rcases smul_eq_zero.mp hsmul2 with hsum | he0
    · have hx_eq : -1 + x.x₃ = 0 := by
        rcases mul_eq_zero.mp hcoef1 with ha | hb
        · exact ha
        · linear_combination hsum - hb
      have hax_eq : -1 + α * x.x₃ = 0 := by linear_combination hsum - hx_eq
      have hx3 : x.x₃ = 1 := by linear_combination hx_eq
      have hα1 : α = 1 := by
        rw [hx3] at hax_eq
        linear_combination hax_eq
      subst hα1
      have hact_scalar : ∀ u ∈ LieAlgebra.derivedSeries ℂ (Lie3SolvableDiag 1) 1,
          (LieAlgebra.ad ℂ (Lie3SolvableDiag 1) x) u = (-1 : ℂ) • u := by
        intro u hu
        have hu' : u ∈ Submodule.span ℂ {Lie3SolvableDiag.e₁ 1, Lie3SolvableDiag.e₂ 1} := by
          rw [← derivedOne_lie3SolvableDiag_ne_zero one_ne_zero]; exact hu
        rw [Submodule.mem_span_pair] at hu'
        obtain ⟨c₁, c₂, rfl⟩ := hu'
        ext <;> simp [hx3]
      have hcontra := hact_scalar _ he2
      rw [hact2] at hcontra
      have he1_zero : e Lie3SolvableJordan.e₁ = 0 := by
        have hsub : (-1 : ℂ) • e Lie3SolvableJordan.e₁ = 0 := by
          have := congr_arg (· - (-1 : ℂ) • e Lie3SolvableJordan.e₂) hcontra
          simpa using this
        exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
      have hzero : Lie3SolvableJordan.e₁ = 0 :=
        e.injective (by change e _ = e 0; rw [he1_zero, map_zero])
      exact one_ne_zero (congr_arg CoordLie3.x₁ hzero)
    · have hzero : Lie3SolvableJordan.e₁ = 0 :=
        e.injective (by change e _ = e 0; rw [he0, map_zero])
      exact one_ne_zero (congr_arg CoordLie3.x₁ hzero)

/-- Pairwise non-isomorphism between distinct `Lie3Model` classes: two models are
isomorphic if and only if they belong to the same family and, in the `solvableDiag` family,
their parameters satisfy $(\alpha - \beta)(\alpha \beta - 1) = 0$. -/
theorem lie3Model_nonempty_lieEquiv_iff :
    ∀ m₁ m₂ : Lie3Model,
      Nonempty (m₁.toLie ≃ₗ⁅ℂ⁆ m₂.toLie) ↔
        match m₁, m₂ with
        | .abelian, .abelian => True
        | .heisenberg, .heisenberg => True
        | .solvableJordan, .solvableJordan => True
        | .solvableDiag α, .solvableDiag β => (α - β) * (α * β - 1) = 0
        | .sl2, .sl2 => True
        | _, _ => False
  | .abelian, .abelian => ⟨fun _ ↦ trivial, fun _ ↦ ⟨LieEquiv.refl⟩⟩
  | .abelian, .heisenberg =>
      ⟨fun ⟨e⟩ ↦ lie3Abelian_not_equiv_heisenberg.false e, False.elim⟩
  | .abelian, .solvableJordan =>
      ⟨fun ⟨e⟩ ↦ lie3Abelian_not_equiv_solvableJordan.false e, False.elim⟩
  | .abelian, .solvableDiag α =>
      ⟨fun ⟨e⟩ ↦ (lie3Abelian_not_equiv_solvableDiag α).false e, False.elim⟩
  | .abelian, .sl2 =>
      ⟨fun ⟨e⟩ ↦ lie3Abelian_not_equiv_sl2.false e, False.elim⟩
  | .heisenberg, .abelian =>
      ⟨fun ⟨e⟩ ↦ lie3Abelian_not_equiv_heisenberg.false e.symm, False.elim⟩
  | .heisenberg, .heisenberg => ⟨fun _ ↦ trivial, fun _ ↦ ⟨LieEquiv.refl⟩⟩
  | .heisenberg, .solvableJordan =>
      ⟨fun ⟨e⟩ ↦ lie3Heisenberg_not_equiv_solvableJordan.false e, False.elim⟩
  | .heisenberg, .solvableDiag α =>
      ⟨fun ⟨e⟩ ↦ (lie3Heisenberg_not_equiv_solvableDiag α).false e, False.elim⟩
  | .heisenberg, .sl2 =>
      ⟨fun ⟨e⟩ ↦ lie3Heisenberg_not_equiv_sl2.false e, False.elim⟩
  | .solvableJordan, .abelian =>
      ⟨fun ⟨e⟩ ↦ lie3Abelian_not_equiv_solvableJordan.false e.symm, False.elim⟩
  | .solvableJordan, .heisenberg =>
      ⟨fun ⟨e⟩ ↦ lie3Heisenberg_not_equiv_solvableJordan.false e.symm, False.elim⟩
  | .solvableJordan, .solvableJordan => ⟨fun _ ↦ trivial, fun _ ↦ ⟨LieEquiv.refl⟩⟩
  | .solvableJordan, .solvableDiag α =>
      ⟨fun ⟨e⟩ ↦ (lie3SolvableJordan_not_equiv_solvableDiag α).false e, False.elim⟩
  | .solvableJordan, .sl2 =>
      ⟨fun ⟨e⟩ ↦ lie3SolvableJordan_not_equiv_sl2.false e, False.elim⟩
  | .solvableDiag α, .abelian =>
      ⟨fun ⟨e⟩ ↦ (lie3Abelian_not_equiv_solvableDiag α).false e.symm, False.elim⟩
  | .solvableDiag α, .heisenberg =>
      ⟨fun ⟨e⟩ ↦ (lie3Heisenberg_not_equiv_solvableDiag α).false e.symm, False.elim⟩
  | .solvableDiag α, .solvableJordan =>
      ⟨fun ⟨e⟩ ↦ (lie3SolvableJordan_not_equiv_solvableDiag α).false e.symm, False.elim⟩
  | .solvableDiag α, .solvableDiag β => lie3SolvableDiag_nonempty_lieEquiv_iff α β
  | .solvableDiag α, .sl2 =>
      ⟨fun ⟨e⟩ ↦ (lie3SolvableDiag_not_equiv_sl2 α).false e, False.elim⟩
  | .sl2, .abelian =>
      ⟨fun ⟨e⟩ ↦ lie3Abelian_not_equiv_sl2.false e.symm, False.elim⟩
  | .sl2, .heisenberg =>
      ⟨fun ⟨e⟩ ↦ lie3Heisenberg_not_equiv_sl2.false e.symm, False.elim⟩
  | .sl2, .solvableJordan =>
      ⟨fun ⟨e⟩ ↦ lie3SolvableJordan_not_equiv_sl2.false e.symm, False.elim⟩
  | .sl2, .solvableDiag α =>
      ⟨fun ⟨e⟩ ↦ (lie3SolvableDiag_not_equiv_sl2 α).false e.symm, False.elim⟩
  | .sl2, .sl2 => ⟨fun _ ↦ trivial, fun _ ↦ ⟨LieEquiv.refl⟩⟩

end NonRedundancy3

end Papers.arxiv_2410_07957
