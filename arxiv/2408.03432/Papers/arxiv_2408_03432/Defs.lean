module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
   "Algebras and varieties where Sasaki operations form an adjoint pair",
   arXiv:2408.03432 (v1), https://arxiv.org/abs/2408.03432. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Order.Heyting.Basic

/-!
# Core Definitions and Algebraic Carriers for Sasaki Adjointness

This module formalizes the foundational definitions, algebraic varieties, order-theoretic
structures, and Sasaki binary operations studied by Chajda and Länger in
*Algebras and varieties where Sasaki operations form an adjoint pair* (`arXiv:2408.03432v1`).

## Main declarations

- `Papers.arxiv_2408_03432.IsProjection`, `Papers.arxiv_2408_03432.dualMap`,
  `Papers.arxiv_2408_03432.IsProjection.dualMap`,
  `Papers.arxiv_2408_03432.Monotone.dualMap`: projections and dual maps on posets with unary
  complement.
- `Papers.arxiv_2408_03432.CondA1`, `Papers.arxiv_2408_03432.CondA2`,
  `Papers.arxiv_2408_03432.IsAdjointPair`,
  `Papers.arxiv_2408_03432.IsAdjointPair.isLeast_mul`,
  `Papers.arxiv_2408_03432.IsAdjointPair.isGreatest_imp`,
  `Papers.arxiv_2408_03432.IsAdjointPair.left_unique`,
  `Papers.arxiv_2408_03432.IsAdjointPair.right_unique`,
  `Papers.arxiv_2408_03432.lemma1_monotone`: adjoint pairs, extremality/uniqueness, Galois
  connections, monotonicity, and classical Heyting/Boolean examples.
- `Papers.arxiv_2408_03432.sasakiProj`, `Papers.arxiv_2408_03432.sasakiMul`,
  `Papers.arxiv_2408_03432.sasakiImp`, `Papers.arxiv_2408_03432.OrthomodularIdentity`,
  `Papers.arxiv_2408_03432.IdentityB1`, `Papers.arxiv_2408_03432.IdentityB2`,
  `Papers.arxiv_2408_03432.IsWeaklyOrthomodular`,
  `Papers.arxiv_2408_03432.IsDuallyWeaklyOrthomodular`,
  `Papers.arxiv_2408_03432.IsPseudocomplemented`,
  `Papers.arxiv_2408_03432.IsDuallyPseudocomplemented`: lattice Sasaki operations `(S1)` and
  structural conditions from Sections 1 and 2.
- `Papers.arxiv_2408_03432.upperCone`, `Papers.arxiv_2408_03432.lowerCone`,
  `Papers.arxiv_2408_03432.LambdaLattice`,
  `Papers.arxiv_2408_03432.LambdaLattice.mkOfSupInf`,
  `Papers.arxiv_2408_03432.LambdaLattice.ofPoset`,
  `Papers.arxiv_2408_03432.LambdaLattice.sasakiMul`,
  `Papers.arxiv_2408_03432.LambdaLattice.sasakiImp`,
  `Papers.arxiv_2408_03432.LambdaLattice.IdentityC1`–`CondF2`: cones, `λ`-lattices, Sasaki
  operations `(S2)`, and conditions `(C1)`–`(F2)`.
- `Papers.arxiv_2408_03432.OrderedUnarySemiring`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.ofBooleanRing`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.sasakiMul`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.sasakiImp`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.Cond3`–`Cond6`: ordered unary semirings, Sasaki
  operations `(S3)`, and conditions `(3)`–`(6)`.
- `Papers.arxiv_2408_03432.OrthomodularPseudoring`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.toPartialOrder`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.sasakiMul`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.sasakiImp`: orthomodular pseudorings and
  Sasaki operations `(S4)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.03432v1`):

- Section 1 (`(OM)`, projections, dual maps, `p_a`, `(A1)`, `(A2)`, `(S1)`, classical examples):
  `OrthomodularIdentity`, `IsProjection`, `dualMap`, `IsProjection.dualMap`, `Monotone.dualMap`,
  `sasakiProj`, `CondA1`, `CondA2`, `IsAdjointPair`, `IsAdjointPair.isLeast_mul`,
  `IsAdjointPair.isGreatest_imp`, `IsAdjointPair.left_unique`, `IsAdjointPair.right_unique`,
  `HeytingAlgebra.isAdjointPair_inf_himp`, `BooleanAlgebra.isAdjointPair_inf_sasakiImp`,
  `sasakiMul`, `sasakiImp`.
- Lemma 1.1: `IsAdjointPair.mono_left`, `IsAdjointPair.mono_right`, `lemma1_monotone`.
- Section 2 (`(B1)`, `(B2)`, pseudocomplementation, weak orthomodularity): `IdentityB1`,
  `IdentityB2`, `IsPseudocomplemented`, `IsDuallyPseudocomplemented`, `IsWeaklyOrthomodular`,
  `IsDuallyWeaklyOrthomodular`.
- Section 3 (`U(a, b)`, `L(a, b)`, `λ`-lattices, `(C1)`–`(F2)`, `(S2)`): `upperCone`, `lowerCone`,
  `LambdaLattice`, `LambdaLattice.mkOfSupInf`, `LambdaLattice.ofPoset`,
  `LambdaLattice.sasakiMul`, `LambdaLattice.sasakiImp`, `LambdaLattice.IdentityC1`,
  `LambdaLattice.IdentityC2`, `LambdaLattice.CondD1`–`CondF2`.
- Section 4 (ordered unary semirings, `(S3)`, `(3)`–`(6)`, orthomodular pseudorings, `(S4)`):
  `OrderedUnarySemiring`, `OrderedUnarySemiring.ofBooleanRing`,
  `OrderedUnarySemiring.sasakiMul`, `OrderedUnarySemiring.sasakiImp`,
  `OrderedUnarySemiring.Cond3`–`Cond6`, `OrthomodularPseudoring`,
  `OrthomodularPseudoring.sasakiMul`, `OrthomodularPseudoring.sasakiImp`.
-/

@[expose] public section

namespace Papers.arxiv_2408_03432

/-! ### Section 1 Preliminaries: Projections, Dual Maps, and Adjoint Pairs -/

section ProjectionsAndDuals

/-- A self-map `f : M → M` is a projection if `f (f x) = f x` for every `x : M`. -/
def IsProjection {M : Type*} (f : M → M) : Prop := ∀ x : M, f (f x) = f x
lemma isProjection_def {M : Type*} (f : M → M) : IsProjection f = (∀ x : M, f (f x) = f x) := rfl
@[simp, grind =] lemma isProjection_iff {M : Type*} {f : M → M} :
    IsProjection f ↔ ∀ x : M, f (f x) = f x := Iff.rfl

/-- A self-map `f : M → M` is a projection if and only if `f ∘ f = f`. -/
theorem isProjection_iff_comp_self {M : Type*} {f : M → M} : IsProjection f ↔ f ∘ f = f :=
  ⟨fun h ↦ funext h, fun h x ↦ congrFun h x⟩

/-- Given a unary operation `ᶜ` on `P`, the dual map of `f : P → P` sends `x` to `(f xᶜ)ᶜ`. -/
def dualMap {P : Type*} [Compl P] (f : P → P) (x : P) : P := (f xᶜ)ᶜ
lemma dualMap_def {P : Type*} [Compl P] (f : P → P) (x : P) : dualMap f x = (f xᶜ)ᶜ := rfl
@[simp, grind =] lemma dualMap_apply {P : Type*} [Compl P] (f : P → P) (x : P) :
    dualMap f x = (f xᶜ)ᶜ := rfl

/-- If `ᶜ` is an involution and `f` is a projection, then `dualMap f` is also a projection. -/
theorem IsProjection.dualMap {P : Type*} [Compl P] {f : P → P}
    (hinv : Function.Involutive (Compl.compl : P → P)) (hf : IsProjection f) :
    IsProjection (Papers.arxiv_2408_03432.dualMap f) := by
  intro x
  simp only [dualMap_apply, hinv _, hf _]

/-- If `ᶜ` is an antitone involution and `f` is monotone, then `dualMap f` is monotone. -/
theorem Monotone.dualMap {P : Type*} [Preorder P] [Compl P] {f : P → P}
    (hanti : Antitone (Compl.compl : P → P)) (hf : Monotone f) :
    Monotone (Papers.arxiv_2408_03432.dualMap f) := by
  intro x y hxy
  exact hanti (hf (hanti hxy))

end ProjectionsAndDuals

section AdjointPairs
variable {P : Type*} [Preorder P]

/-- Condition `(A1)` for binary operations `f, g : P → P → P`: `f x y ≤ z → x ≤ g y z`. -/
def CondA1 (f g : P → P → P) : Prop := ∀ x y z : P, f x y ≤ z → x ≤ g y z
lemma condA1_def (f g : P → P → P) : CondA1 f g = (∀ x y z : P, f x y ≤ z → x ≤ g y z) := rfl
@[simp, grind =] lemma condA1_iff {f g : P → P → P} :
    CondA1 f g ↔ ∀ x y z : P, f x y ≤ z → x ≤ g y z := Iff.rfl

/-- Condition `(A2)` for binary operations `f, g : P → P → P`: `x ≤ g y z → f x y ≤ z`. -/
def CondA2 (f g : P → P → P) : Prop := ∀ x y z : P, x ≤ g y z → f x y ≤ z
lemma condA2_def (f g : P → P → P) : CondA2 f g = (∀ x y z : P, x ≤ g y z → f x y ≤ z) := rfl
@[simp, grind =] lemma condA2_iff {f g : P → P → P} :
    CondA2 f g ↔ ∀ x y z : P, x ≤ g y z → f x y ≤ z := Iff.rfl

/-- Binary operations `f, g : P → P → P` form an adjoint pair when `CondA1 f g ∧ CondA2 f g`. -/
def IsAdjointPair (f g : P → P → P) : Prop := CondA1 f g ∧ CondA2 f g
lemma isAdjointPair_def (f g : P → P → P) : IsAdjointPair f g = (CondA1 f g ∧ CondA2 f g) := rfl
@[simp, grind =] lemma isAdjointPair_iff {f g : P → P → P} :
    IsAdjointPair f g ↔ CondA1 f g ∧ CondA2 f g := Iff.rfl

/-- Two binary operations `f` and `g` form an adjoint pair iff `f x y ≤ z ↔ x ≤ g y z`. -/
theorem isAdjointPair_iff_le_iff {f g : P → P → P} :
    IsAdjointPair f g ↔ ∀ x y z : P, f x y ≤ z ↔ x ≤ g y z :=
  ⟨fun ⟨h1, h2⟩ x y z ↦ ⟨h1 x y z, h2 x y z⟩,
   fun h ↦ ⟨fun x y z ↦ (h x y z).mp, fun x y z ↦ (h x y z).mpr⟩⟩

/-- Two binary operations `f` and `g` form an adjoint pair iff for every `y : P`, the sections
`x ↦ f x y` and `z ↦ g y z` form a Galois connection. -/
theorem isAdjointPair_iff_galoisConnection {f g : P → P → P} :
    IsAdjointPair f g ↔ ∀ y : P, GaloisConnection (fun x ↦ f x y) (fun z ↦ g y z) := by
  rw [isAdjointPair_iff_le_iff]; exact ⟨fun h y x z ↦ h x y z, fun h x y z ↦ h y x z⟩

/-- If `f` and `g` form an adjoint pair, then `f x y` is the least element `z` satisfying
`x ≤ g y z`. -/
theorem IsAdjointPair.isLeast_mul {f g : P → P → P} (hadj : IsAdjointPair f g) (x y : P) :
    IsLeast {z : P | x ≤ g y z} (f x y) :=
  ⟨hadj.1 x y (f x y) le_rfl, fun _ hz ↦ hadj.2 x y _ hz⟩

/-- If `f` and `g` form an adjoint pair, then `g y z` is the greatest element `x` satisfying
`f x y ≤ z`. -/
theorem IsAdjointPair.isGreatest_imp {f g : P → P → P} (hadj : IsAdjointPair f g) (y z : P) :
    IsGreatest {x : P | f x y ≤ z} (g y z) :=
  ⟨hadj.2 (g y z) y z le_rfl, fun _ hx ↦ hadj.1 _ y z hx⟩

/-- If `f` and `g` form an adjoint pair, then `f` is monotone in its first argument. -/
theorem IsAdjointPair.mono_left {f g : P → P → P} (hadj : IsAdjointPair f g) {a b c : P}
    (hab : a ≤ b) : f a c ≤ f b c :=
  hadj.2 a c (f b c) (hab.trans (hadj.1 b c (f b c) le_rfl))

/-- If `f` and `g` form an adjoint pair, then `g` is monotone in its second argument. -/
theorem IsAdjointPair.mono_right {f g : P → P → P} (hadj : IsAdjointPair f g) {a b c : P}
    (hab : a ≤ b) : g c a ≤ g c b :=
  hadj.1 (g c a) c b ((hadj.2 (g c a) c a le_rfl).trans hab)

/-- Monotonicity of an adjoint pair `(f, g)` in the first argument of `f` and the second argument
of `g` when `a ≤ b`. -/
theorem lemma1_monotone {a b : P} (c : P) {f g : P → P → P} (hab : a ≤ b)
    (hadj : IsAdjointPair f g) : f a c ≤ f b c ∧ g c a ≤ g c b :=
  ⟨hadj.mono_left hab, hadj.mono_right hab⟩

end AdjointPairs

section AdjointPairUniqueness
variable {P : Type*} [PartialOrder P]

/-- In a poset, the right adjoint `g` uniquely determines the left adjoint `f`. -/
theorem IsAdjointPair.left_unique {f₁ f₂ g : P → P → P}
    (h₁ : IsAdjointPair f₁ g) (h₂ : IsAdjointPair f₂ g) : f₁ = f₂ := by
  funext x y
  exact le_antisymm ((h₁.isLeast_mul x y).2 (h₂.isLeast_mul x y).1)
    ((h₂.isLeast_mul x y).2 (h₁.isLeast_mul x y).1)

/-- In a poset, the left adjoint `f` uniquely determines the right adjoint `g`. -/
theorem IsAdjointPair.right_unique {f g₁ g₂ : P → P → P}
    (h₁ : IsAdjointPair f g₁) (h₂ : IsAdjointPair f g₂) : g₁ = g₂ := by
  funext y z
  exact le_antisymm ((h₂.isGreatest_imp y z).2 (h₁.isGreatest_imp y z).1)
    ((h₁.isGreatest_imp y z).2 (h₂.isGreatest_imp y z).1)

end AdjointPairUniqueness

/-! ### Sections 1 & 2: Lattice Sasaki Operations `(S1)` and Equational Conditions -/

section LatticeSasaki
variable {L : Type*} [Lattice L] [Compl L]
/-- The Sasaki projection map `p_a(x) = (x ⊔ aᶜ) ⊓ a` on a lattice equipped with `ᶜ`. -/
def sasakiProj (a x : L) : L := (x ⊔ aᶜ) ⊓ a
lemma sasakiProj_def (a x : L) : sasakiProj a x = (x ⊔ aᶜ) ⊓ a := rfl
lemma sasakiProj_apply (a x : L) : sasakiProj a x = (x ⊔ aᶜ) ⊓ a := rfl
/-- For every `a, x : L`, the Sasaki projection `sasakiProj a x` lies below `a`. -/
theorem sasakiProj_le (a x : L) : sasakiProj a x ≤ a := inf_le_right
/-- The Sasaki product `x ⊙ y = (x ⊔ yᶜ) ⊓ y` from `(S1)` on a lattice equipped with `ᶜ`. -/
def sasakiMul (x y : L) : L := (x ⊔ yᶜ) ⊓ y
lemma sasakiMul_def (x y : L) : sasakiMul x y = (x ⊔ yᶜ) ⊓ y := rfl
lemma sasakiMul_apply (x y : L) : sasakiMul x y = (x ⊔ yᶜ) ⊓ y := rfl
/-- The Sasaki product `sasakiMul x y` coincides with `sasakiProj y x`. -/
theorem sasakiMul_eq_sasakiProj (x y : L) : sasakiMul x y = sasakiProj y x := rfl
/-- For every `x, y : L`, the Sasaki product `sasakiMul x y` lies below `y`. -/
theorem sasakiMul_le_right (x y : L) : sasakiMul x y ≤ y := inf_le_right
/-- The Sasaki implication `x → y = xᶜ ⊔ (x ⊓ y)` from `(S1)` on a lattice equipped with `ᶜ`. -/
def sasakiImp (x y : L) : L := xᶜ ⊔ (x ⊓ y)
lemma sasakiImp_def (x y : L) : sasakiImp x y = xᶜ ⊔ (x ⊓ y) := rfl
lemma sasakiImp_apply (x y : L) : sasakiImp x y = xᶜ ⊔ (x ⊓ y) := rfl
/-- For every `x, y : L`, `xᶜ` lies below `sasakiImp x y`. -/
theorem le_sasakiImp_left (x y : L) : xᶜ ≤ sasakiImp x y := le_sup_left
/-- For every `x, y : L`, `x ⊓ y` lies below `sasakiImp x y`. -/
theorem inf_le_sasakiImp (x y : L) : x ⊓ y ≤ sasakiImp x y := le_sup_right
end LatticeSasaki

section ClassicalAdjointExamples

/-- Classical example (Section 1): on any Heyting algebra (a relatively pseudocomplemented
lattice), meet `⊓` and Heyting implication `⇨` form an adjoint pair. -/
theorem HeytingAlgebra.isAdjointPair_inf_himp (H : Type*) [HeytingAlgebra H] :
    IsAdjointPair (P := H) (· ⊓ ·) (· ⇨ ·) :=
  isAdjointPair_iff_le_iff.mpr fun _ _ _ ↦ le_himp_iff.symm

/-- Classical example (Section 1): on any Boolean algebra, meet `⊓` and Boolean material
implication `x ↦ y = xᶜ ⊔ y` form an adjoint pair. -/
theorem BooleanAlgebra.isAdjointPair_inf_compl_sup (B : Type*) [BooleanAlgebra B] :
    IsAdjointPair (P := B) (· ⊓ ·) (fun x y ↦ xᶜ ⊔ y) := by
  rw [isAdjointPair_iff_le_iff]
  intro x y z
  rw [sup_comm, ← himp_eq]
  exact le_himp_iff.symm

end ClassicalAdjointExamples

section LatticeSasakiOrderTop
variable {L : Type*} [Lattice L] [Compl L] [OrderTop L]
@[simp, grind =] theorem sasakiProj_top_right (a : L) : sasakiProj a ⊤ = a := by
  rw [sasakiProj_def, top_sup_eq, top_inf_eq]
@[simp, grind =] theorem sasakiMul_top_left (y : L) : sasakiMul ⊤ y = y := by
  rw [sasakiMul_def, top_sup_eq, top_inf_eq]
@[simp, grind =] theorem sasakiMul_top_right (x : L) : sasakiMul x ⊤ = x ⊔ (⊤ : L)ᶜ := by
  rw [sasakiMul_def, inf_top_eq]
@[simp, grind =] theorem sasakiImp_top_right (x : L) : sasakiImp x ⊤ = xᶜ ⊔ x := by
  rw [sasakiImp_def, inf_top_eq]
@[simp, grind =] theorem sasakiImp_top_left (y : L) : sasakiImp ⊤ y = (⊤ : L)ᶜ ⊔ y := by
  rw [sasakiImp_def, top_inf_eq]
end LatticeSasakiOrderTop

section LatticeSasakiOrderBot
variable {L : Type*} [Lattice L] [Compl L] [OrderBot L]
@[simp, grind =] theorem sasakiProj_bot_left (x : L) : sasakiProj ⊥ x = ⊥ := by
  rw [sasakiProj_def, inf_bot_eq]
@[simp, grind =] theorem sasakiProj_bot_right (a : L) : sasakiProj a ⊥ = aᶜ ⊓ a := by
  rw [sasakiProj_def, bot_sup_eq]
@[simp, grind =] theorem sasakiMul_bot_left (y : L) : sasakiMul ⊥ y = yᶜ ⊓ y := by
  rw [sasakiMul_def, bot_sup_eq]
@[simp, grind =] theorem sasakiMul_bot_right (x : L) : sasakiMul x ⊥ = ⊥ := by
  rw [sasakiMul_def, inf_bot_eq]
@[simp, grind =] theorem sasakiImp_bot_right (x : L) : sasakiImp x ⊥ = xᶜ := by
  rw [sasakiImp_def, inf_bot_eq, sup_bot_eq]
@[simp, grind =] theorem sasakiImp_bot_left (y : L) : sasakiImp ⊥ y = (⊥ : L)ᶜ := by
  rw [sasakiImp_def, bot_inf_eq, sup_bot_eq]
end LatticeSasakiOrderBot

section LatticeIdentities
/-- The orthomodular identity `(OM)` (`x ⊔ ((x ⊔ y) ⊓ xᶜ) = x ⊔ y`) on a lattice with `ᶜ`. -/
def OrthomodularIdentity (L : Type*) [Lattice L] [Compl L] : Prop :=
  ∀ x y : L, x ⊔ ((x ⊔ y) ⊓ xᶜ) = x ⊔ y
lemma orthomodularIdentity_def (L : Type*) [Lattice L] [Compl L] :
    OrthomodularIdentity L = (∀ x y : L, x ⊔ ((x ⊔ y) ⊓ xᶜ) = x ⊔ y) := rfl
@[simp, grind =] lemma orthomodularIdentity_iff {L : Type*} [Lattice L] [Compl L] :
    OrthomodularIdentity L ↔ ∀ x y : L, x ⊔ ((x ⊔ y) ⊓ xᶜ) = x ⊔ y := Iff.rfl
/-- Identity `(B1)` (`yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ`) on a lattice with `ᶜ`. -/
def IdentityB1 (L : Type*) [Lattice L] [Compl L] : Prop := ∀ x y : L, yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ
lemma identityB1_def (L : Type*) [Lattice L] [Compl L] :
    IdentityB1 L = (∀ x y : L, yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ) := rfl
@[simp, grind =] lemma identityB1_iff {L : Type*} [Lattice L] [Compl L] :
    IdentityB1 L ↔ ∀ x y : L, yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ := Iff.rfl
/-- Identity `(B2)` (`(xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y`) on a lattice with `ᶜ`. -/
def IdentityB2 (L : Type*) [Lattice L] [Compl L] : Prop := ∀ x y : L, (xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y
lemma identityB2_def (L : Type*) [Lattice L] [Compl L] :
    IdentityB2 L = (∀ x y : L, (xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y) := rfl
@[simp, grind =] lemma identityB2_iff {L : Type*} [Lattice L] [Compl L] :
    IdentityB2 L ↔ ∀ x y : L, (xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y := Iff.rfl
/-- A lattice `L` with `ᶜ` is weakly orthomodular if `x = (x ⊓ y) ⊔ (x ⊓ (x ⊓ y)ᶜ)` holds. -/
def IsWeaklyOrthomodular (L : Type*) [Lattice L] [Compl L] : Prop :=
  ∀ x y : L, x = (x ⊓ y) ⊔ (x ⊓ (x ⊓ y)ᶜ)
lemma isWeaklyOrthomodular_def (L : Type*) [Lattice L] [Compl L] :
    IsWeaklyOrthomodular L = (∀ x y : L, x = (x ⊓ y) ⊔ (x ⊓ (x ⊓ y)ᶜ)) := rfl
@[simp, grind =] lemma isWeaklyOrthomodular_iff {L : Type*} [Lattice L] [Compl L] :
    IsWeaklyOrthomodular L ↔ ∀ x y : L, x = (x ⊓ y) ⊔ (x ⊓ (x ⊓ y)ᶜ) := Iff.rfl
/-- A lattice `L` with `ᶜ` is dually weakly orthomodular if `x = (x ⊔ y) ⊓ (x ⊔ (x ⊔ y)ᶜ)`. -/
def IsDuallyWeaklyOrthomodular (L : Type*) [Lattice L] [Compl L] : Prop :=
  ∀ x y : L, x = (x ⊔ y) ⊓ (x ⊔ (x ⊔ y)ᶜ)
lemma isDuallyWeaklyOrthomodular_def (L : Type*) [Lattice L] [Compl L] :
    IsDuallyWeaklyOrthomodular L = (∀ x y : L, x = (x ⊔ y) ⊓ (x ⊔ (x ⊔ y)ᶜ)) := rfl
@[simp, grind =] lemma isDuallyWeaklyOrthomodular_iff {L : Type*} [Lattice L] [Compl L] :
    IsDuallyWeaklyOrthomodular L ↔ ∀ x y : L, x = (x ⊔ y) ⊓ (x ⊔ (x ⊔ y)ᶜ) := Iff.rfl
/-- A meet-semilattice `S` with `⊥` is pseudocomplemented if every `x : S` has a greatest element
`s : S` satisfying `x ⊓ s = ⊥`. -/
def IsPseudocomplemented (S : Type*) [SemilatticeInf S] [OrderBot S] : Prop :=
  ∀ x : S, ∃ s : S, IsGreatest {y : S | x ⊓ y = ⊥} s
lemma isPseudocomplemented_def (S : Type*) [SemilatticeInf S] [OrderBot S] :
    IsPseudocomplemented S = (∀ x : S, ∃ s : S, IsGreatest {y : S | x ⊓ y = ⊥} s) := rfl
@[simp, grind =] lemma isPseudocomplemented_iff {S : Type*} [SemilatticeInf S] [OrderBot S] :
    IsPseudocomplemented S ↔ ∀ x : S, ∃ s : S, IsGreatest {y : S | x ⊓ y = ⊥} s := Iff.rfl
/-- A join-semilattice `S` with `⊤` is dually pseudocomplemented if every `x : S` has a least
element `s : S` satisfying `x ⊔ s = ⊤`. -/
def IsDuallyPseudocomplemented (S : Type*) [SemilatticeSup S] [OrderTop S] : Prop :=
  ∀ x : S, ∃ s : S, IsLeast {y : S | x ⊔ y = ⊤} s
lemma isDuallyPseudocomplemented_def (S : Type*) [SemilatticeSup S] [OrderTop S] :
    IsDuallyPseudocomplemented S = (∀ x : S, ∃ s : S, IsLeast {y : S | x ⊔ y = ⊤} s) := rfl
@[simp, grind =] lemma isDuallyPseudocomplemented_iff {S : Type*} [SemilatticeSup S] [OrderTop S] :
    IsDuallyPseudocomplemented S ↔ ∀ x : S, ∃ s : S, IsLeast {y : S | x ⊔ y = ⊤} s := Iff.rfl
end LatticeIdentities

/-! ### Section 3: Cones, `λ`-Lattices, Sasaki Operations `(S2)`, and Conditions `(C1)`–`(F2)` -/

section Cones
variable {P : Type*} [LE P]

/-- The upper cone `U(a, b) = {x : P | a ≤ x ∧ b ≤ x}` of common upper bounds of `a` and `b`. -/
def upperCone (a b : P) : Set P := {x : P | a ≤ x ∧ b ≤ x}
lemma upperCone_def (a b : P) : upperCone a b = {x : P | a ≤ x ∧ b ≤ x} := rfl
@[simp, grind =] lemma mem_upperCone_iff {a b x : P} : x ∈ upperCone a b ↔ a ≤ x ∧ b ≤ x := Iff.rfl

/-- The lower cone `L(a, b) = {x : P | x ≤ a ∧ x ≤ b}` of common lower bounds of `a` and `b`. -/
def lowerCone (a b : P) : Set P := {x : P | x ≤ a ∧ x ≤ b}
lemma lowerCone_def (a b : P) : lowerCone a b = {x : P | x ≤ a ∧ x ≤ b} := rfl
@[simp, grind =] lemma mem_lowerCone_iff {a b x : P} : x ∈ lowerCone a b ↔ x ≤ a ∧ x ≤ b := Iff.rfl
end Cones

/-- A Snášel `λ`-lattice is a partially ordered `(2, 2)`-algebra `(A, ⊔, ⊓)` whose binary
operations are commutative, satisfy `x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z`,
`x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z`, `x ⊔ (x ⊓ y) = x`, and `x ⊓ (x ⊔ y) = x`, and induce the
partial order via `x ≤ y ↔ x ⊔ y = y`. -/
class LambdaLattice (A : Type*) extends PartialOrder A, Max A, Min A where
  /-- Commutativity of `⊔` in a `λ`-lattice. -/ sup_comm : ∀ x y : A, x ⊔ y = y ⊔ x
  /-- Commutativity of `⊓` in a `λ`-lattice. -/ inf_comm : ∀ x y : A, x ⊓ y = y ⊓ x
  /-- Weak associativity of `⊔`. -/ sup_left_assoc : ∀ x y z : A, x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z
  /-- Weak associativity of `⊓`. -/ inf_left_assoc : ∀ x y z : A, x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z
  /-- Absorption of `⊓` by `⊔`. -/ sup_inf_self : ∀ x y : A, x ⊔ (x ⊓ y) = x
  /-- Absorption of `⊔` by `⊓`. -/ inf_sup_self : ∀ x y : A, x ⊓ (x ⊔ y) = x
  /-- Compatibility of `≤` with `⊔`. -/ le_iff_sup_eq : ∀ x y : A, x ≤ y ↔ x ⊔ y = y

namespace LambdaLattice

/-- Every `Lattice` is canonically a `LambdaLattice` with the same order, join, and meet. -/
instance (priority := 100) instOfLattice {L : Type*} [Lattice L] : LambdaLattice L where
  sup_comm := _root_.sup_comm
  inf_comm := _root_.inf_comm
  sup_left_assoc _ _ _ := _root_.sup_eq_right.mpr (_root_.le_sup_left.trans _root_.le_sup_left)
  inf_left_assoc _ _ _ := _root_.inf_eq_right.mpr (_root_.inf_le_left.trans _root_.inf_le_left)
  sup_inf_self _ _ := _root_.sup_inf_self
  inf_sup_self _ _ := _root_.inf_sup_self
  le_iff_sup_eq _ _ := _root_.sup_eq_right.symm

section Basic
variable {A : Type*} [LambdaLattice A]
attribute [simp, grind =] sup_inf_self inf_sup_self

/-- Idempotence of `⊔` in a `λ`-lattice. -/
@[simp, grind =] theorem sup_idem (x : A) : x ⊔ x = x := by
  have h1 : x ⊓ (x ⊔ x) = x := inf_sup_self x x
  have h2 : x ⊔ (x ⊓ (x ⊔ x)) = x := sup_inf_self x (x ⊔ x)
  rwa [h1] at h2

/-- Idempotence of `⊓` in a `λ`-lattice. -/
@[simp, grind =] theorem inf_idem (x : A) : x ⊓ x = x := by
  have h1 : x ⊔ (x ⊓ x) = x := sup_inf_self x x
  have h2 : x ⊓ (x ⊔ (x ⊓ x)) = x := inf_sup_self x (x ⊓ x)
  rwa [h1] at h2

/-- Characterization of the induced order on a `λ`-lattice via `⊓`: `x ≤ y ↔ x ⊓ y = x`. -/
theorem le_iff_inf_eq (x y : A) : x ≤ y ↔ x ⊓ y = x := by
  rw [le_iff_sup_eq]
  exact ⟨fun h ↦ by rw [← h, inf_sup_self], fun h ↦ by rw [sup_comm, ← h, inf_comm, sup_inf_self]⟩

theorem sup_eq_right {x y : A} : x ⊔ y = y ↔ x ≤ y := (le_iff_sup_eq x y).symm
theorem sup_eq_left {x y : A} : x ⊔ y = x ↔ y ≤ x := by rw [sup_comm, sup_eq_right]
theorem inf_eq_left {x y : A} : x ⊓ y = x ↔ x ≤ y := (le_iff_inf_eq x y).symm
theorem inf_eq_right {x y : A} : x ⊓ y = y ↔ y ≤ x := by rw [inf_comm, inf_eq_left]

/-- Every element lies below its `λ`-lattice join on the left. -/
theorem le_sup_left (x y : A) : x ≤ x ⊔ y := (le_iff_inf_eq x (x ⊔ y)).mpr (inf_sup_self x y)
/-- Every element lies below its `λ`-lattice join on the right. -/
theorem le_sup_right (x y : A) : y ≤ x ⊔ y := sup_comm x y ▸ le_sup_left y x
/-- Every `λ`-lattice meet lies below its left operand. -/
theorem inf_le_left (x y : A) : x ⊓ y ≤ x := by rw [le_iff_sup_eq, sup_comm, sup_inf_self]
/-- Every `λ`-lattice meet lies below its right operand. -/
theorem inf_le_right (x y : A) : x ⊓ y ≤ y := inf_comm x y ▸ inf_le_left y x
/-- In a `λ`-lattice, `x ⊔ y` belongs to the upper cone `upperCone x y`. -/
theorem sup_mem_upperCone (x y : A) : x ⊔ y ∈ upperCone x y := ⟨le_sup_left x y, le_sup_right x y⟩
/-- In a `λ`-lattice, `x ⊓ y` belongs to the lower cone `lowerCone x y`. -/
theorem inf_mem_lowerCone (x y : A) : x ⊓ y ∈ lowerCone x y := ⟨inf_le_left x y, inf_le_right x y⟩
end Basic

section OrderTop
variable {A : Type*} [LambdaLattice A] [OrderTop A]
@[simp, grind =] theorem sup_top_eq (x : A) : x ⊔ ⊤ = ⊤ := (le_iff_sup_eq x ⊤).mp le_top
@[simp, grind =] theorem top_sup_eq (x : A) : ⊤ ⊔ x = ⊤ := by rw [sup_comm, sup_top_eq]
@[simp, grind =] theorem inf_top_eq (x : A) : x ⊓ ⊤ = x := (le_iff_inf_eq x ⊤).mp le_top
@[simp, grind =] theorem top_inf_eq (x : A) : ⊤ ⊓ x = x := by rw [inf_comm, inf_top_eq]
end OrderTop

section OrderBot
variable {A : Type*} [LambdaLattice A] [OrderBot A]
@[simp, grind =] theorem bot_sup_eq (x : A) : ⊥ ⊔ x = x := (le_iff_sup_eq ⊥ x).mp bot_le
@[simp, grind =] theorem sup_bot_eq (x : A) : x ⊔ ⊥ = x := by rw [sup_comm, bot_sup_eq]
@[simp, grind =] theorem bot_inf_eq (x : A) : ⊥ ⊓ x = ⊥ := (le_iff_inf_eq ⊥ x).mp bot_le
@[simp, grind =] theorem inf_bot_eq (x : A) : x ⊓ ⊥ = ⊥ := by rw [inf_comm, bot_inf_eq]
end OrderBot

section Constructors

/-- Construct a `LambdaLattice` together with its induced partial order `x ≤ y ↔ x ⊔ y = y` purely
from the six equational axioms of Snášel on a `(2, 2)`-algebra `(A, ⊔, ⊓)`. -/
@[instance_reducible]
def mkOfSupInf {A : Type*} [Max A] [Min A]
    (hsup_comm : ∀ x y : A, x ⊔ y = y ⊔ x) (hinf_comm : ∀ x y : A, x ⊓ y = y ⊓ x)
    (hsup_left_assoc : ∀ x y z : A, x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z)
    (hinf_left_assoc : ∀ x y z : A, x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z)
    (hsup_inf_self : ∀ x y : A, x ⊔ (x ⊓ y) = x)
    (hinf_sup_self : ∀ x y : A, x ⊓ (x ⊔ y) = x) : LambdaLattice A where
  le x y := x ⊔ y = y
  le_refl x := by
    have h1 : x ⊓ (x ⊔ x) = x := hinf_sup_self x x
    have h2 : x ⊔ (x ⊓ (x ⊔ x)) = x := hsup_inf_self x (x ⊔ x)
    rwa [h1] at h2
  le_trans x y z hxy hyz := by have ha := hsup_left_assoc x y z; rwa [hxy, hyz] at ha
  le_antisymm x y hxy hyx := by rw [← hyx, hsup_comm, hxy]
  sup_comm := hsup_comm
  inf_comm := hinf_comm
  sup_left_assoc := hsup_left_assoc
  inf_left_assoc := hinf_left_assoc
  sup_inf_self := hsup_inf_self
  inf_sup_self := hinf_sup_self
  le_iff_sup_eq _ _ := Iff.rfl

/-- The induced order of `LambdaLattice.mkOfSupInf` is characterized by `x ⊔ y = y`. -/
lemma mkOfSupInf_le_iff {A : Type*} [Max A] [Min A]
    (hsup_comm : ∀ x y : A, x ⊔ y = y ⊔ x) (hinf_comm : ∀ x y : A, x ⊓ y = y ⊓ x)
    (hsup_left_assoc : ∀ x y z : A, x ⊔ ((x ⊔ y) ⊔ z) = (x ⊔ y) ⊔ z)
    (hinf_left_assoc : ∀ x y z : A, x ⊓ ((x ⊓ y) ⊓ z) = (x ⊓ y) ⊓ z)
    (hsup_inf_self : ∀ x y : A, x ⊔ (x ⊓ y) = x)
    (hinf_sup_self : ∀ x y : A, x ⊓ (x ⊔ y) = x) {x y : A} :
    @LE.le A (mkOfSupInf hsup_comm hinf_comm hsup_left_assoc hinf_left_assoc
      hsup_inf_self hinf_sup_self).toLE x y ↔ x ⊔ y = y := Iff.rfl

private lemma ofPoset_le_sup {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)]
    {u : A → A → A} (hu_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → u a b ∈ upperCone a b) (a b : A) :
    a ≤ (if a ≤ b then b else if b ≤ a then a else u a b) := by
  by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte]
  · by_cases hba : b ≤ a
    · simp only [hab, hba, ↓reduceIte, le_rfl]
    · simp only [hab, hba, ↓reduceIte]; exact (hu_mem a b ⟨hab, hba⟩).1

private lemma ofPoset_inf_le {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)]
    {l : A → A → A} (hl_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → l a b ∈ lowerCone a b) (a b : A) :
    (if a ≤ b then a else if b ≤ a then b else l a b) ≤ a := by
  by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte, le_rfl]
  · by_cases hba : b ≤ a
    · simp only [hab, hba, ↓reduceIte]
    · simp only [hab, hba, ↓reduceIte]; exact (hl_mem a b ⟨hab, hba⟩).1

private lemma ofPoset_sup_of_le {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)]
    (u : A → A → A) {x w : A} (hx : x ≤ w) :
    (if x ≤ w then w else if w ≤ x then x else u x w) = w := by simp only [hx, ↓reduceIte]

private lemma ofPoset_inf_of_le {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)]
    (l : A → A → A) {x w : A} (hx : x ≤ w) :
    (if x ≤ w then x else if w ≤ x then w else l x w) = x := by simp only [hx, ↓reduceIte]

private lemma ofPoset_sup_of_ge {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)]
    (u : A → A → A) {x w : A} (hw : w ≤ x) :
    (if x ≤ w then w else if w ≤ x then x else u x w) = x := by
  by_cases hxw : x ≤ w
  · simp only [hxw, ↓reduceIte]; exact (le_antisymm hxw hw).symm
  · simp only [hxw, hw, ↓reduceIte]

private lemma ofPoset_inf_of_ge {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)]
    (l : A → A → A) {x w : A} (hw : w ≤ x) :
    (if x ≤ w then x else if w ≤ x then w else l x w) = w := by
  by_cases hxw : x ≤ w
  · simp only [hxw, ↓reduceIte]; exact le_antisymm hxw hw
  · simp only [hxw, hw, ↓reduceIte]

/-- Convert a poset `(A, ≤)` with decidable order into a `LambdaLattice` preserving the exact
`PartialOrder A` by choosing symmetric upper-cone witnesses `u a b ∈ upperCone a b` and symmetric
lower-cone witnesses `l a b ∈ lowerCone a b` for incomparable pairs `¬ a ≤ b ∧ ¬ b ≤ a`. -/
@[instance_reducible]
def ofPoset {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)] (u l : A → A → A)
    (hu_comm : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → u a b = u b a)
    (hu_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → u a b ∈ upperCone a b)
    (hl_comm : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → l a b = l b a)
    (hl_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → l a b ∈ lowerCone a b) : LambdaLattice A where
  toPartialOrder := ‹PartialOrder A›
  max a b := if a ≤ b then b else if b ≤ a then a else u a b
  min a b := if a ≤ b then a else if b ≤ a then b else l a b
  sup_comm a b := by
    by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
    · simp only [hab, hba, ↓reduceIte]; exact (le_antisymm hab hba).symm
    · simp only [hab, hba, ↓reduceIte]
    · simp only [hab, hba, ↓reduceIte]
    · simp only [hab, hba, ↓reduceIte]; exact hu_comm a b ⟨hab, hba⟩
  inf_comm a b := by
    by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
    · simp only [hab, hba, ↓reduceIte]; exact le_antisymm hab hba
    · simp only [hab, hba, ↓reduceIte]
    · simp only [hab, hba, ↓reduceIte]
    · simp only [hab, hba, ↓reduceIte]; exact hl_comm a b ⟨hab, hba⟩
  sup_left_assoc x y z := by
    exact ofPoset_sup_of_le u ((ofPoset_le_sup hu_mem x y).trans (ofPoset_le_sup hu_mem _ z))
  inf_left_assoc x y z := by
    exact ofPoset_inf_of_ge l ((ofPoset_inf_le hl_mem _ z).trans (ofPoset_inf_le hl_mem x y))
  sup_inf_self x y := by exact ofPoset_sup_of_ge u (ofPoset_inf_le hl_mem x y)
  inf_sup_self x y := by exact ofPoset_inf_of_le l (ofPoset_le_sup hu_mem x y)
  le_iff_sup_eq x y := by exact ⟨ofPoset_sup_of_le u, fun h ↦ h ▸ ofPoset_le_sup hu_mem x y⟩

/-- Explicit formula for `⊔` in `LambdaLattice.ofPoset`. -/
lemma ofPoset_sup {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)] (u l : A → A → A)
    (hu_comm : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → u a b = u b a)
    (hu_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → u a b ∈ upperCone a b)
    (hl_comm : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → l a b = l b a)
    (hl_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → l a b ∈ lowerCone a b) (a b : A) :
    @Max.max A (ofPoset u l hu_comm hu_mem hl_comm hl_mem).toMax a b =
      if a ≤ b then b else if b ≤ a then a else u a b := rfl

/-- Explicit formula for `⊓` in `LambdaLattice.ofPoset`. -/
lemma ofPoset_inf {A : Type*} [PartialOrder A] [DecidableRel (α := A) (· ≤ ·)] (u l : A → A → A)
    (hu_comm : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → u a b = u b a)
    (hu_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → u a b ∈ upperCone a b)
    (hl_comm : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → l a b = l b a)
    (hl_mem : ∀ a b : A, ¬ a ≤ b ∧ ¬ b ≤ a → l a b ∈ lowerCone a b) (a b : A) :
    @Min.min A (ofPoset u l hu_comm hu_mem hl_comm hl_mem).toMin a b =
      if a ≤ b then a else if b ≤ a then b else l a b := rfl

end Constructors

section Instances

/-- Direct product of two `λ`-lattices under componentwise operations. -/
instance instProd {A B : Type*} [LambdaLattice A] [LambdaLattice B] : LambdaLattice (A × B) where
  sup_comm x y := Prod.ext (sup_comm x.1 y.1) (sup_comm x.2 y.2)
  inf_comm x y := Prod.ext (inf_comm x.1 y.1) (inf_comm x.2 y.2)
  sup_left_assoc x y z := Prod.ext (sup_left_assoc x.1 y.1 z.1) (sup_left_assoc x.2 y.2 z.2)
  inf_left_assoc x y z := Prod.ext (inf_left_assoc x.1 y.1 z.1) (inf_left_assoc x.2 y.2 z.2)
  sup_inf_self x y := Prod.ext (sup_inf_self x.1 y.1) (sup_inf_self x.2 y.2)
  inf_sup_self x y := Prod.ext (inf_sup_self x.1 y.1) (inf_sup_self x.2 y.2)
  le_iff_sup_eq x y := by rw [Prod.le_def, Prod.ext_iff, le_iff_sup_eq, le_iff_sup_eq]; rfl

/-- Arbitrary indexed direct product of `λ`-lattices under pointwise operations. -/
instance instPi {ι : Type*} {A : ι → Type*} [∀ i, LambdaLattice (A i)] :
    LambdaLattice (∀ i, A i) where
  sup_comm x y := funext fun i ↦ sup_comm (x i) (y i)
  inf_comm x y := funext fun i ↦ inf_comm (x i) (y i)
  sup_left_assoc x y z := funext fun i ↦ sup_left_assoc (x i) (y i) (z i)
  inf_left_assoc x y z := funext fun i ↦ inf_left_assoc (x i) (y i) (z i)
  sup_inf_self x y := funext fun i ↦ sup_inf_self (x i) (y i)
  inf_sup_self x y := funext fun i ↦ inf_sup_self (x i) (y i)
  le_iff_sup_eq x y := by
    rw [Pi.le_def, funext_iff]; exact forall_congr' fun i ↦ le_iff_sup_eq (x i) (y i)

end Instances

/-! #### Sasaki Operations `(S2)` and Conditions `(C1)`–`(F2)` on `λ`-Lattices -/

section SasakiS2
variable {A : Type*} [LambdaLattice A] [Compl A]

/-- The Sasaki product `x ⊙ y = (x ⊔ yᶜ) ⊓ y` from `(S2)` on a `λ`-lattice equipped with `ᶜ`. -/
def sasakiMul (x y : A) : A := (x ⊔ yᶜ) ⊓ y
lemma sasakiMul_def (x y : A) : sasakiMul x y = (x ⊔ yᶜ) ⊓ y := rfl
lemma sasakiMul_apply (x y : A) : sasakiMul x y = (x ⊔ yᶜ) ⊓ y := rfl

/-- In a `λ`-lattice with unary operation `ᶜ`, `sasakiMul x y` always lies below `y`. -/
theorem sasakiMul_le_right (x y : A) : sasakiMul x y ≤ y := inf_le_right (x ⊔ yᶜ) y

/-- The Sasaki implication `x → y = xᶜ ⊔ (x ⊓ y)` from `(S2)` on a `λ`-lattice equipped with `ᶜ`. -/
def sasakiImp (x y : A) : A := xᶜ ⊔ (x ⊓ y)
lemma sasakiImp_def (x y : A) : sasakiImp x y = xᶜ ⊔ (x ⊓ y) := rfl
lemma sasakiImp_apply (x y : A) : sasakiImp x y = xᶜ ⊔ (x ⊓ y) := rfl

/-- In a `λ`-lattice with unary operation `ᶜ`, `xᶜ` lies below `sasakiImp x y`. -/
theorem le_sasakiImp_left (x y : A) : xᶜ ≤ sasakiImp x y := le_sup_left xᶜ (x ⊓ y)

/-- In a `λ`-lattice with unary operation `ᶜ`, `x ⊓ y` lies below `sasakiImp x y`. -/
theorem inf_le_sasakiImp (x y : A) : x ⊓ y ≤ sasakiImp x y := le_sup_right xᶜ (x ⊓ y)
end SasakiS2

section SasakiS2OrderTop
variable {A : Type*} [LambdaLattice A] [Compl A] [OrderTop A]
@[simp, grind =] theorem sasakiMul_top_left (y : A) : sasakiMul ⊤ y = y := by
  rw [sasakiMul_def, top_sup_eq, top_inf_eq]
@[simp, grind =] theorem sasakiMul_top_right (x : A) : sasakiMul x ⊤ = x ⊔ (⊤ : A)ᶜ := by
  rw [sasakiMul_def, inf_top_eq]
@[simp, grind =] theorem sasakiImp_top_right (x : A) : sasakiImp x ⊤ = xᶜ ⊔ x := by
  rw [sasakiImp_def, inf_top_eq]
@[simp, grind =] theorem sasakiImp_top_left (y : A) : sasakiImp ⊤ y = (⊤ : A)ᶜ ⊔ y := by
  rw [sasakiImp_def, top_inf_eq]
end SasakiS2OrderTop

section SasakiS2OrderBot
variable {A : Type*} [LambdaLattice A] [Compl A] [OrderBot A]
@[simp, grind =] theorem sasakiMul_bot_left (y : A) : sasakiMul ⊥ y = yᶜ ⊓ y := by
  rw [sasakiMul_def, bot_sup_eq]
@[simp, grind =] theorem sasakiMul_bot_right (x : A) : sasakiMul x ⊥ = ⊥ := by
  rw [sasakiMul_def, inf_bot_eq]
@[simp, grind =] theorem sasakiImp_bot_right (x : A) : sasakiImp x ⊥ = xᶜ := by
  rw [sasakiImp_def, inf_bot_eq, sup_bot_eq]
@[simp, grind =] theorem sasakiImp_bot_left (y : A) : sasakiImp ⊥ y = (⊥ : A)ᶜ := by
  rw [sasakiImp_def, bot_inf_eq, sup_bot_eq]
end SasakiS2OrderBot

/-- On any lattice `L`, `LambdaLattice.sasakiMul` agrees with
`Papers.arxiv_2408_03432.sasakiMul`. -/
theorem sasakiMul_eq_lattice_sasakiMul {L : Type*} [Lattice L] [Compl L] (x y : L) :
    sasakiMul x y = Papers.arxiv_2408_03432.sasakiMul x y := rfl

/-- On any lattice `L`, `LambdaLattice.sasakiImp` agrees with
`Papers.arxiv_2408_03432.sasakiImp`. -/
theorem sasakiImp_eq_lattice_sasakiImp {L : Type*} [Lattice L] [Compl L] (x y : L) :
    sasakiImp x y = Papers.arxiv_2408_03432.sasakiImp x y := rfl

section Conditions
/-- Identity `(C1)` (`yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ` for all `x, y : A`) on a `λ`-lattice. -/
def IdentityC1 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y : A, yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ
lemma identityC1_def (A : Type*) [LambdaLattice A] [Compl A] :
    IdentityC1 A = (∀ x y : A, yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ) := rfl
@[simp, grind =] lemma identityC1_iff {A : Type*} [LambdaLattice A] [Compl A] :
    IdentityC1 A ↔ ∀ x y : A, yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) = x ⊔ yᶜ := Iff.rfl
/-- Identity `(C2)` (`(xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y` for all `x, y : A`) on a `λ`-lattice. -/
def IdentityC2 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y : A, (xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y
lemma identityC2_def (A : Type*) [LambdaLattice A] [Compl A] :
    IdentityC2 A = (∀ x y : A, (xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y) := rfl
@[simp, grind =] lemma identityC2_iff {A : Type*} [LambdaLattice A] [Compl A] :
    IdentityC2 A ↔ ∀ x y : A, (xᶜ ⊔ (x ⊓ y)) ⊓ x = x ⊓ y := Iff.rfl
/-- Inequality condition `(D1)` (`x ⊔ yᶜ ≤ yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y)`) on a `λ`-lattice. -/
def CondD1 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y : A, x ⊔ yᶜ ≤ yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y)
lemma condD1_def (A : Type*) [LambdaLattice A] [Compl A] :
    CondD1 A = (∀ x y : A, x ⊔ yᶜ ≤ yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y)) := rfl
@[simp, grind =] lemma condD1_iff {A : Type*} [LambdaLattice A] [Compl A] :
    CondD1 A ↔ ∀ x y : A, x ⊔ yᶜ ≤ yᶜ ⊔ ((x ⊔ yᶜ) ⊓ y) := Iff.rfl
/-- Inequality condition `(D2)` (`(xᶜ ⊔ (x ⊓ y)) ⊓ x ≤ x ⊓ y`) on a `λ`-lattice. -/
def CondD2 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y : A, (xᶜ ⊔ (x ⊓ y)) ⊓ x ≤ x ⊓ y
lemma condD2_def (A : Type*) [LambdaLattice A] [Compl A] :
    CondD2 A = (∀ x y : A, (xᶜ ⊔ (x ⊓ y)) ⊓ x ≤ x ⊓ y) := rfl
@[simp, grind =] lemma condD2_iff {A : Type*} [LambdaLattice A] [Compl A] :
    CondD2 A ↔ ∀ x y : A, (xᶜ ⊔ (x ⊓ y)) ⊓ x ≤ x ⊓ y := Iff.rfl
/-- Compatibility condition `(E1)` (`x ≤ y → zᶜ ⊔ (z ⊓ x) ≤ zᶜ ⊔ (z ⊓ y)`) on a `λ`-lattice. -/
def CondE1 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y z : A, x ≤ y → zᶜ ⊔ (z ⊓ x) ≤ zᶜ ⊔ (z ⊓ y)
lemma condE1_def (A : Type*) [LambdaLattice A] [Compl A] :
    CondE1 A = (∀ x y z : A, x ≤ y → zᶜ ⊔ (z ⊓ x) ≤ zᶜ ⊔ (z ⊓ y)) := rfl
@[simp, grind =] lemma condE1_iff {A : Type*} [LambdaLattice A] [Compl A] :
    CondE1 A ↔ ∀ x y z : A, x ≤ y → zᶜ ⊔ (z ⊓ x) ≤ zᶜ ⊔ (z ⊓ y) := Iff.rfl
/-- Compatibility condition `(E2)` (`x ≤ y → (x ⊔ zᶜ) ⊓ z ≤ (y ⊔ zᶜ) ⊓ z`) on a `λ`-lattice. -/
def CondE2 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y z : A, x ≤ y → (x ⊔ zᶜ) ⊓ z ≤ (y ⊔ zᶜ) ⊓ z
lemma condE2_def (A : Type*) [LambdaLattice A] [Compl A] :
    CondE2 A = (∀ x y z : A, x ≤ y → (x ⊔ zᶜ) ⊓ z ≤ (y ⊔ zᶜ) ⊓ z) := rfl
@[simp, grind =] lemma condE2_iff {A : Type*} [LambdaLattice A] [Compl A] :
    CondE2 A ↔ ∀ x y z : A, x ≤ y → (x ⊔ zᶜ) ⊓ z ≤ (y ⊔ zᶜ) ⊓ z := Iff.rfl
/-- Weak compatibility condition `(F1)` (`sasakiMul x y ≤ z → yᶜ ⊔ (y ⊓ sasakiMul x y) ≤
yᶜ ⊔ (y ⊓ z)`) on a `λ`-lattice. -/
def CondF1 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y z : A, sasakiMul x y ≤ z → yᶜ ⊔ (y ⊓ sasakiMul x y) ≤ yᶜ ⊔ (y ⊓ z)
lemma condF1_def (A : Type*) [LambdaLattice A] [Compl A] :
    CondF1 A = (∀ x y z : A, sasakiMul x y ≤ z → yᶜ ⊔ (y ⊓ sasakiMul x y) ≤ yᶜ ⊔ (y ⊓ z)) := rfl
@[simp, grind =] lemma condF1_iff {A : Type*} [LambdaLattice A] [Compl A] :
    CondF1 A ↔ ∀ x y z : A, sasakiMul x y ≤ z → yᶜ ⊔ (y ⊓ sasakiMul x y) ≤ yᶜ ⊔ (y ⊓ z) :=
  Iff.rfl
/-- Weak compatibility condition `(F2)` (`x ≤ sasakiImp y z → (x ⊔ yᶜ) ⊓ y ≤
(sasakiImp y z ⊔ yᶜ) ⊓ y`) on a `λ`-lattice. -/
def CondF2 (A : Type*) [LambdaLattice A] [Compl A] : Prop :=
  ∀ x y z : A, x ≤ sasakiImp y z → (x ⊔ yᶜ) ⊓ y ≤ (sasakiImp y z ⊔ yᶜ) ⊓ y
lemma condF2_def (A : Type*) [LambdaLattice A] [Compl A] :
    CondF2 A = (∀ x y z : A, x ≤ sasakiImp y z → (x ⊔ yᶜ) ⊓ y ≤ (sasakiImp y z ⊔ yᶜ) ⊓ y) := rfl
@[simp, grind =] lemma condF2_iff {A : Type*} [LambdaLattice A] [Compl A] :
    CondF2 A ↔ ∀ x y z : A, x ≤ sasakiImp y z → (x ⊔ yᶜ) ⊓ y ≤ (sasakiImp y z ⊔ yᶜ) ⊓ y :=
  Iff.rfl
end Conditions

end LambdaLattice

/-! ### Section 4: Ordered Semirings with a Unary Operation and Orthomodular Pseudorings -/

/-- An ordered commutative semiring with a unary operation `ᶜ` is a non-unital commutative
semiring `(S, +, *, 0)` equipped with `Compl S` and `PartialOrder S` satisfying `x * xᶜ = 0` for
every `x : S`. -/
class OrderedUnarySemiring (S : Type*)
    extends NonUnitalCommSemiring S, Compl S, PartialOrder S where
  /-- Orthogonality identity `x * xᶜ = 0` in an ordered semiring with a unary operation. -/
  mul_compl_self : ∀ x : S, x * xᶜ = 0

namespace OrderedUnarySemiring

attribute [simp, grind =] mul_compl_self

/-- Left orthogonality identity `xᶜ * x = 0` in an `OrderedUnarySemiring`. -/
@[simp, grind =] theorem compl_mul_self {S : Type*} [OrderedUnarySemiring S] (x : S) : xᶜ * x = 0 :=
  by rw [mul_comm, mul_compl_self]

/-- Every Boolean ring `R` becomes an `OrderedUnarySemiring` under `xᶜ := x + 1` and the
idempotent-meet partial order `x ≤ y ↔ x * y = x`. -/
@[instance_reducible]
def ofBooleanRing (R : Type*) [BooleanRing R] : OrderedUnarySemiring R where
  compl x := x + 1
  le x y := x * y = x
  le_refl := BooleanRing.mul_self
  le_trans x y z hxy hyz := by rw [← hxy, mul_assoc, hyz, hxy]
  le_antisymm x y hxy hyx := by rw [← hxy, mul_comm, hyx]
  mul_compl_self x := by rw [add_comm, BooleanRing.mul_one_add_self]

/-- Evaluation of `ᶜ` in `OrderedUnarySemiring.ofBooleanRing`. -/
lemma ofBooleanRing_compl {R : Type*} [BooleanRing R] (x : R) :
    @Compl.compl R (ofBooleanRing R).toCompl x = x + 1 := rfl

/-- Characterization of `≤` in `OrderedUnarySemiring.ofBooleanRing`. -/
lemma ofBooleanRing_le_iff {R : Type*} [BooleanRing R] {x y : R} :
    @LE.le R (ofBooleanRing R).toLE x y ↔ x * y = x := Iff.rfl

/-- Canonical `OrderedUnarySemiring` instance on `AsBoolRing α` for any Boolean algebra `α`. -/
instance instAsBoolRing {α : Type*} [BooleanAlgebra α] : OrderedUnarySemiring (AsBoolRing α) :=
  ofBooleanRing (AsBoolRing α)

@[simp, grind =] lemma compl_asBoolRing {α : Type*} [BooleanAlgebra α] (x : AsBoolRing α) :
    xᶜ = x + 1 := rfl
@[simp, grind =] lemma le_asBoolRing_iff {α : Type*} [BooleanAlgebra α] {x y : AsBoolRing α} :
    x ≤ y ↔ x * y = x := Iff.rfl

section SasakiS3
variable {S : Type*} [OrderedUnarySemiring S]

/-- The Sasaki product `x ⊙ y = (x + yᶜ) * y` from `(S3)` on an `OrderedUnarySemiring`. -/
def sasakiMul (x y : S) : S := (x + yᶜ) * y
lemma sasakiMul_def (x y : S) : sasakiMul x y = (x + yᶜ) * y := rfl

/-- In any `OrderedUnarySemiring`, the Sasaki product `(x + yᶜ) * y` simplifies to `x * y`. -/
@[simp, grind =] theorem sasakiMul_eq_mul (x y : S) : sasakiMul x y = x * y := by
  rw [sasakiMul_def, add_mul, compl_mul_self, add_zero]

/-- The Sasaki implication `x → y = xᶜ + x * y` from `(S3)` on an `OrderedUnarySemiring`. -/
def sasakiImp (x y : S) : S := xᶜ + x * y
lemma sasakiImp_def (x y : S) : sasakiImp x y = xᶜ + x * y := rfl
lemma sasakiImp_apply (x y : S) : sasakiImp x y = xᶜ + x * y := rfl

@[simp, grind =] theorem sasakiImp_zero_right (x : S) : sasakiImp x 0 = xᶜ := by
  rw [sasakiImp_def, mul_zero, add_zero]
end SasakiS3

section Conditions
/-- Condition `(3)` (`x ≤ yᶜ + x * y * y` for all `x, y : S`) on an `OrderedUnarySemiring`. -/
def Cond3 (S : Type*) [OrderedUnarySemiring S] : Prop := ∀ x y : S, x ≤ yᶜ + x * y * y
lemma cond3_def (S : Type*) [OrderedUnarySemiring S] :
    Cond3 S = (∀ x y : S, x ≤ yᶜ + x * y * y) := rfl
@[simp, grind =] lemma cond3_iff {S : Type*} [OrderedUnarySemiring S] :
    Cond3 S ↔ ∀ x y : S, x ≤ yᶜ + x * y * y := Iff.rfl
/-- Condition `(4)` (`x ≤ y → zᶜ + z * x ≤ zᶜ + z * y`) on an `OrderedUnarySemiring`. -/
def Cond4 (S : Type*) [OrderedUnarySemiring S] : Prop :=
  ∀ x y z : S, x ≤ y → zᶜ + z * x ≤ zᶜ + z * y
lemma cond4_def (S : Type*) [OrderedUnarySemiring S] :
    Cond4 S = (∀ x y z : S, x ≤ y → zᶜ + z * x ≤ zᶜ + z * y) := rfl
@[simp, grind =] lemma cond4_iff {S : Type*} [OrderedUnarySemiring S] :
    Cond4 S ↔ ∀ x y z : S, x ≤ y → zᶜ + z * x ≤ zᶜ + z * y := Iff.rfl
/-- Condition `(5)` (`x ≤ y → x * z ≤ y * z`) on an `OrderedUnarySemiring`. -/
def Cond5 (S : Type*) [OrderedUnarySemiring S] : Prop := ∀ x y z : S, x ≤ y → x * z ≤ y * z
lemma cond5_def (S : Type*) [OrderedUnarySemiring S] :
    Cond5 S = (∀ x y z : S, x ≤ y → x * z ≤ y * z) := rfl
@[simp, grind =] lemma cond5_iff {S : Type*} [OrderedUnarySemiring S] :
    Cond5 S ↔ ∀ x y z : S, x ≤ y → x * z ≤ y * z := Iff.rfl
/-- Condition `(6)` (`x * y ≤ x` for all `x, y : S`) on an `OrderedUnarySemiring`. -/
def Cond6 (S : Type*) [OrderedUnarySemiring S] : Prop := ∀ x y : S, x * y ≤ x
lemma cond6_def (S : Type*) [OrderedUnarySemiring S] : Cond6 S = (∀ x y : S, x * y ≤ x) := rfl
@[simp, grind =] lemma cond6_iff {S : Type*} [OrderedUnarySemiring S] :
    Cond6 S ↔ ∀ x y : S, x * y ≤ x := Iff.rfl
end Conditions

end OrderedUnarySemiring

/-- An orthomodular pseudoring (Chajda) is an algebra `(R, +, *, 0, 1)` of type `(2, 2, 0, 0)` in
which `(R, +, 0)` is a commutative groupoid with neutral element `0` (not assumed associative),
`(R, *, 1)` is a bounded-above meet-semilattice with neutral element `1`, and the seven
orthomodular pseudoring identities hold. -/
class OrthomodularPseudoring (R : Type*) extends Add R, Mul R, Zero R, One R where
  /-- Commutativity of `+`. -/ add_comm : ∀ x y : R, x + y = y + x
  /-- Right neutrality of `0` for `+`. -/ add_zero : ∀ x : R, x + 0 = x
  /-- Commutativity of `*`. -/ mul_comm : ∀ x y : R, x * y = y * x
  /-- Associativity of `*`. -/ mul_assoc : ∀ x y z : R, x * y * z = x * (y * z)
  /-- Idempotence of `*`. -/ mul_idem : ∀ x : R, x * x = x
  /-- Right neutrality of `1` for `*`. -/ mul_one : ∀ x : R, x * 1 = x
  /-- Nilpotence of `+`: `x + x = 0`. -/ add_self : ∀ x : R, x + x = 0
  /-- Right annihilation by `0`: `x * 0 = 0`. -/ mul_zero : ∀ x : R, x * 0 = 0
  /-- Associativity across `1`: `(x + 1) + y = x + (1 + y)`. -/
  add_one_add : ∀ x y : R, (x + 1) + y = x + (1 + y)
  /-- Absorption-like identity `(1 + x * y) * x = x + x * y * x`. -/
  one_add_mul_mul : ∀ x y : R, (1 + x * y) * x = x + x * y * x
  /-- Order-reversal absorption `(1 + x) * (1 + x * y) = 1 + x`. -/
  one_add_mul_one_add_mul : ∀ x y : R, (1 + x) * (1 + x * y) = 1 + x
  /-- Symmetric-difference identity `(1 + x * (1 + y)) * (1 + y * (1 + x)) = 1 + (x + y)`. -/
  deMorgan_add : ∀ x y : R, (1 + x * (1 + y)) * (1 + y * (1 + x)) = 1 + (x + y)
  /-- Orthomodular cancellation `(x + x * y) + x * y = x`. -/
  orthomodular_add : ∀ x y : R, (x + x * y) + x * y = x

namespace OrthomodularPseudoring

/-- Two `OrthomodularPseudoring` structures on `R` with the same `+`, `*`, `0`, and `1` coincide. -/
@[ext]
theorem ext {R : Type*} {inst1 inst2 : OrthomodularPseudoring R}
    (hadd : ∀ x y : R, @Add.add R inst1.toAdd x y = @Add.add R inst2.toAdd x y)
    (hmul : ∀ x y : R, @Mul.mul R inst1.toMul x y = @Mul.mul R inst2.toMul x y)
    (hzero : @Zero.zero R inst1.toZero = @Zero.zero R inst2.toZero)
    (hone : @One.one R inst1.toOne = @One.one R inst2.toOne) :
    inst1 = inst2 := by
  cases inst1 with | @mk a1 m1 z1 o1 => cases inst2 with | @mk a2 m2 z2 o2 =>
    cases a1; cases a2; cases m1; cases m2; cases z1; cases z2; cases o1; cases o2
    have ha := funext fun x ↦ funext (hadd x)
    have hm := funext fun x ↦ funext (hmul x)
    subst ha hm hzero hone; rfl

section Basic
variable {R : Type*} [OrthomodularPseudoring R]
attribute [simp, grind =] add_zero mul_one mul_zero mul_idem add_self
@[simp, grind =] theorem zero_add (x : R) : 0 + x = x := by rw [add_comm, add_zero]
@[simp, grind =] theorem one_mul (x : R) : 1 * x = x := by rw [mul_comm, mul_one]
@[simp, grind =] theorem zero_mul (x : R) : 0 * x = 0 := by rw [mul_comm, mul_zero]
/-- In an orthomodular pseudoring, `1 + 1 = 0`. -/
@[grind =] theorem one_add_one : (1 : R) + 1 = 0 := add_self 1
@[simp, grind =] theorem add_one_add_one (x : R) : (x + 1) + 1 = x := by
  rw [add_one_add, one_add_one, add_zero]
@[simp, grind =] theorem one_add_one_add (x : R) : 1 + (1 + x) = x := by
  rw [add_comm (1 : R) x, add_comm (1 : R) (x + 1), add_one_add_one]
@[simp, grind =] theorem one_add_mul_self (x : R) : (1 + x) * x = 0 := by
  have h := one_add_mul_mul x 1; rwa [mul_one, mul_idem, add_self] at h
@[simp, grind =] theorem mul_one_add_self (x : R) : x * (1 + x) = 0 := by
  rw [mul_comm, one_add_mul_self]
end Basic

/-- The semilattice partial order `x ≤ y ↔ x * y = x` on an `OrthomodularPseudoring`. -/
@[instance_reducible]
def toPartialOrder (R : Type*) [OrthomodularPseudoring R] : PartialOrder R where
  le x y := x * y = x
  le_refl := mul_idem
  le_trans x y z hxy hyz := by rw [← hxy, mul_assoc, hyz, hxy]
  le_antisymm x y hxy hyx := by rw [← hxy, mul_comm, hyx]

scoped[OrthomodularPseudoringOrder] attribute [instance]
  Papers.arxiv_2408_03432.OrthomodularPseudoring.toPartialOrder

/-- Characterization of the semilattice partial order `toPartialOrder R` via `x * y = x`. -/
lemma le_iff_mul_eq {R : Type*} [OrthomodularPseudoring R] {x y : R} :
    @LE.le R (toPartialOrder R).toLE x y ↔ x * y = x := Iff.rfl

section SasakiS4
variable {R : Type*} [OrthomodularPseudoring R]

/-- The Sasaki product `x ⊙ y = (1 + (1 + x) * y) * y` from `(S4)` on an
`OrthomodularPseudoring`. -/
def sasakiMul (x y : R) : R := (1 + (1 + x) * y) * y
lemma sasakiMul_def (x y : R) : sasakiMul x y = (1 + (1 + x) * y) * y := rfl
lemma sasakiMul_apply (x y : R) : sasakiMul x y = (1 + (1 + x) * y) * y := rfl
@[simp, grind =] theorem sasakiMul_zero_right (x : R) : sasakiMul x 0 = 0 := by
  rw [sasakiMul_def, mul_zero]
@[simp, grind =] theorem sasakiMul_zero_left (y : R) : sasakiMul 0 y = 0 := by
  rw [sasakiMul_def, add_zero, one_mul, one_add_mul_self]
@[simp, grind =] theorem sasakiMul_one_right (x : R) : sasakiMul x 1 = x := by
  rw [sasakiMul_def, mul_one, mul_one, one_add_one_add]
@[simp, grind =] theorem sasakiMul_one_left (y : R) : sasakiMul 1 y = y := by
  rw [sasakiMul_def, one_add_one, zero_mul, add_zero, one_mul]

/-- The Sasaki implication `x → y = 1 + x * (1 + x * y)` from `(S4)` on an
`OrthomodularPseudoring`. -/
def sasakiImp (x y : R) : R := 1 + x * (1 + x * y)
lemma sasakiImp_def (x y : R) : sasakiImp x y = 1 + x * (1 + x * y) := rfl
lemma sasakiImp_apply (x y : R) : sasakiImp x y = 1 + x * (1 + x * y) := rfl
@[simp, grind =] theorem sasakiImp_zero_left (y : R) : sasakiImp 0 y = 1 := by
  rw [sasakiImp_def, zero_mul, add_zero]
@[simp, grind =] theorem sasakiImp_one_left (y : R) : sasakiImp 1 y = y := by
  rw [sasakiImp_def, one_mul, one_mul, one_add_one_add]
@[simp, grind =] theorem sasakiImp_one_right (x : R) : sasakiImp x 1 = 1 := by
  rw [sasakiImp_def, mul_one, mul_one_add_self, add_zero]
@[simp, grind =] theorem sasakiImp_zero_right (x : R) : sasakiImp x 0 = 1 + x := by
  rw [sasakiImp_def, mul_zero, add_zero, mul_one]
end SasakiS4

end OrthomodularPseudoring

end Papers.arxiv_2408_03432
