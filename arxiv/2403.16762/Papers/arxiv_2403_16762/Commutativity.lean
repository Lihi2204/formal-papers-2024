module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Foulis-Holland
   theorem for implicative-orthomodular lattices", arXiv:2403.16762v1,
   https://arxiv.org/abs/2403.16762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.16762/README.md.
-/

public import Papers.arxiv_2403_16762.IOMLTheory

/-!
# Divisibility and Commutativity in Implicative-Orthomodular Lattices

This module formalizes the divisibility condition `(Idiv)` and the commutativity relation
$\mathcal{C}$ from the first half of Section 4 of `main.tex`
(`arXiv:2403.16762v1`) under standard Lean axioms.

## Main declarations

- `IdivPair`, `SatisfiesIdiv`: pairwise and global divisibility condition `(Idiv)`
  $x \to (x \to y)^* = x \to y^*$.
- `Ortholattice.toImplicativeInvolutiveBEAlgebra_idivPair_iff`,
  `ImplicativeInvolutiveBEAlgebra.toOrtholattice_idivPair_iff`: correspondence between
  `IdivPair x y` and Sasaki projection identity `sasakiProj x y = x ⊓ y`.
- `ImplicativeInvolutiveBEAlgebra.leL_of_idivPair_of_le`: Lemma 4.2 (`\label{dioml-05-10}`).
- `Commutes`: commutativity relation $x\,\mathcal{C}\,y \iff x = (x \to y^*) \to (x \to y)^*$,
  and its equivalences `Ortholattice.toImplicativeInvolutiveBEAlgebra_commutes_iff` and
  `ImplicativeInvolutiveBEAlgebra.toOrtholattice_commutes_iff` with `Ortholattice.Commutes`.
- `ImplicativeInvolutiveBEAlgebra.commutes_self`, `commutes_zero_right`, `commutes_zero_left`,
  `commutes_one_right`, `commutes_one_left`, `commutes_bCompl_right`, `commutes_bCompl_left`,
  `commutes_of_leL`, `commutes_of_leL_bCompl`, `commutes_of_leQ`, `commutes_of_leQ_bCompl`,
  `commutes_imp_right`: Lemma 4.4 (`\label{dioml-20}`).
- `ImplicativeInvolutiveBEAlgebra.ioml_iff_commutes_symm`, `ioml_of_forall_commutes`,
  `ImplicativeOrthomodularLattice.ofCommutesSymm`,
  `ImplicativeOrthomodularLattice.ofForallCommutes`: Theorem 4.7 (`\label{dioml-10-10}`) and
  Corollary 4.6 (`\label{dioml-10-05-10}`).
- `ImplicativeOrthomodularLattice.cap_eq_odot_of_commutes`, `Commutes.symm`, `commutes_comm`,
  `Commutes.bCompl_right`, `Commutes.bCompl_left`, `Commutes.bCompl_bCompl`,
  `commutes_bCompl_right_iff`, `commutes_bCompl_left_iff`, `commutes_iff_idivPair`,
  `commutes_iff_cap_swap_eq_odot`, `commutes_iff_cap_comm`: repaired Proposition 4.5
  (`\label{dioml-10-05}`), Lemma 4.8 (`\label{dioml-30}`), Propositions 4.9–4.10
  (`\label{dioml-60}`, `\label{dioml-70}`), and Corollary 4.11 (`\label{dioml-70-10}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16762v1`), Section 4
(`Foulis-Holland theorem for implicative-orthomodular lattices`, L419–570):

- `\label{dioml-05}` (Definition 4.1): `IdivPair`, `SatisfiesIdiv`.
- `\label{dioml-05-10}` (Lemma 4.2): `ImplicativeInvolutiveBEAlgebra.leL_of_idivPair_of_le`.
- `\label{dioml-10}` (Definition 4.3): `Commutes`.
- `\label{dioml-20}` (Lemma 4.4): `ImplicativeInvolutiveBEAlgebra.commutes_*`.
- `\label{dioml-10-05}` (Proposition 4.5, repaired for IOMLs):
  `ImplicativeOrthomodularLattice.cap_eq_odot_of_commutes`.
- `\label{dioml-10-05-10}` (Corollary 4.6):
  `ImplicativeInvolutiveBEAlgebra.ioml_of_forall_commutes`.
- `\label{dioml-10-10}` (Theorem 4.7): `ImplicativeInvolutiveBEAlgebra.ioml_iff_commutes_symm`.
- `\label{dioml-30}` (Lemma 4.8): `ImplicativeOrthomodularLattice.Commutes.*`.
- `\label{dioml-60}` (Proposition 4.9): `ImplicativeOrthomodularLattice.commutes_iff_idivPair`.
- `\label{dioml-70}` (Proposition 4.10):
  `ImplicativeOrthomodularLattice.commutes_iff_cap_swap_eq_odot`.
- `\label{dioml-70-10}` (Corollary 4.11): `ImplicativeOrthomodularLattice.commutes_iff_cap_comm`.
-/

public section

namespace Papers.arxiv_2403_16762

open _root_.BEAlgebra _root_.BoundedBEAlgebra _root_.InvolutiveBEAlgebra

/-! ### Divisibility Condition `(Idiv)` and Commutativity Relation `C` -/

section DivisibilityAndCommutativityDefs

/-- Pairwise divisibility condition `(x, y) Idiv` in an involutive BE algebra:
$x \to (x \to y)^* = x \to y^*$. -/
def IdivPair {X : Type*} [InvolutiveBEAlgebra X] (x y : X) : Prop :=
  imp x (bCompl (imp x y)) = imp x (bCompl y)

/-- Definitional unfolding of `IdivPair`. -/
lemma idivPair_def {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    IdivPair x y = (imp x (bCompl (imp x y)) = imp x (bCompl y)) := by
  rfl

/-- Characterization of `IdivPair`. -/
@[simp, grind =]
lemma idivPair_iff {X : Type*} [InvolutiveBEAlgebra X] {x y : X} :
    IdivPair x y ↔ imp x (bCompl (imp x y)) = imp x (bCompl y) := by
  rw [idivPair_def]

/-- Global divisibility condition `(Idiv)` in an involutive BE algebra:
$x \to (x \to y)^* = x \to y^*$ for all $x, y$. -/
def SatisfiesIdiv (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, IdivPair x y

/-- Definitional unfolding of `SatisfiesIdiv`. -/
lemma satisfiesIdiv_def (X : Type*) [InvolutiveBEAlgebra X] :
    SatisfiesIdiv X = ∀ x y : X, IdivPair x y := by
  rfl

/-- Characterization of `SatisfiesIdiv`. -/
@[simp, grind =]
lemma satisfiesIdiv_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesIdiv X ↔ ∀ x y : X, IdivPair x y := by
  rw [satisfiesIdiv_def]

/-- Commutativity relation $x\,\mathcal{C}\,y$ in an involutive BE algebra:
$x = (x \to y^*) \to (x \to y)^*$. -/
def Commutes {X : Type*} [InvolutiveBEAlgebra X] (x y : X) : Prop :=
  x = imp (imp x (bCompl y)) (bCompl (imp x y))

/-- Definitional unfolding of `Commutes`. -/
lemma commutes_def {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    Commutes x y = (x = imp (imp x (bCompl y)) (bCompl (imp x y))) := by
  rfl

/-- Characterization of `Commutes`. -/
@[grind =]
lemma commutes_iff {X : Type*} [InvolutiveBEAlgebra X] {x y : X} :
    Commutes x y ↔ x = imp (imp x (bCompl y)) (bCompl (imp x y)) := by
  rw [commutes_def]

end DivisibilityAndCommutativityDefs

section OrtholatticeBridges

namespace Ortholattice

/-- Under the translation from an `Ortholattice`, `IdivPair x y` is equivalent to the Sasaki
projection identity `sasakiProj x y = x ⊓ y`. -/
theorem toImplicativeInvolutiveBEAlgebra_idivPair_iff (L : Type*) [Ortholattice L]
    (x y : L) :
    @IdivPair L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra x y ↔
      _root_.Ortholattice.sasakiProj x y = x ⊓ y := by
  rw [@idivPair_iff L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra]
  simp only [toImplicativeInvolutiveBEAlgebra_bCompl, toImplicativeInvolutiveBEAlgebra_imp]
  rw [← Ortholattice.compl_inj, Ortholattice.compl_sup xᶜ (xᶜ ⊔ y)ᶜ,
    Ortholattice.compl_sup xᶜ yᶜ]
  simp only [Ortholattice.compl_compl, _root_.Ortholattice.sasakiProj_def]

/-- Under the translation from an `Ortholattice`, BE commutativity `Commutes x y` coincides with
`Ortholattice.Commutes x y`. -/
theorem toImplicativeInvolutiveBEAlgebra_commutes_iff (L : Type*) [Ortholattice L]
    (x y : L) :
    @Commutes L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra x y ↔
      _root_.Ortholattice.Commutes x y := by
  rw [@commutes_iff L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra,
    _root_.Ortholattice.commutes_iff, toImplicativeInvolutiveBEAlgebra_bCompl,
    toImplicativeInvolutiveBEAlgebra_imp, toImplicativeInvolutiveBEAlgebra_imp,
    toImplicativeInvolutiveBEAlgebra_bCompl, toImplicativeInvolutiveBEAlgebra_imp,
    Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_sup,
    Ortholattice.compl_compl, Ortholattice.compl_compl]

end Ortholattice

namespace ImplicativeInvolutiveBEAlgebra

/-- Under `toOrtholattice X`, `Ortholattice.sasakiProj x y = x ⊓ y` coincides with
`IdivPair x y`. -/
theorem toOrtholattice_idivPair_iff (X : Type*) [ImplicativeInvolutiveBEAlgebra X]
    (x y : X) :
    @Ortholattice.sasakiProj X (toOrtholattice X) x y =
        @Min.min X (toOrtholattice X).toMin x y ↔
      IdivPair x y := by
  rw [@Ortholattice.sasakiProj_def X (toOrtholattice X), toOrtholattice_inf,
    toOrtholattice_inf, toOrtholattice_sup, toOrtholattice_compl,
    oplus_def, bCompl_bCompl, odot_def, odot_def, bCompl_inj, idivPair_iff, eq_comm]

/-- Under `toOrtholattice X`, `Ortholattice.Commutes x y` coincides with `Commutes x y`. -/
theorem toOrtholattice_commutes_iff (X : Type*) [ImplicativeInvolutiveBEAlgebra X]
    (x y : X) :
    @Ortholattice.Commutes X (toOrtholattice X) x y ↔ Commutes x y := by
  rw [@Ortholattice.commutes_iff X (toOrtholattice X), toOrtholattice_sup, toOrtholattice_inf,
    toOrtholattice_inf, toOrtholattice_compl, oplus_def, odot_def, odot_def, bCompl_bCompl,
    bCompl_bCompl, commutes_iff]

end ImplicativeInvolutiveBEAlgebra

end OrtholatticeBridges

/-! ### Basic Properties in Implicative Involutive BE Algebras (Lemmas 4.2, 4.4, Theorem 4.7) -/

section ImplicativeInvolutiveProps

namespace ImplicativeInvolutiveBEAlgebra

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- If `(x, y) Idiv` holds in an implicative involutive BE algebra, then $x \le y$ implies
$x \le_L y$. -/
theorem leL_of_idivPair_of_le {x y : X} (hidiv : IdivPair x y) (hle : x ≤ y) : leL x y := by
  have hi : imp x (bCompl (imp x y)) = imp x (bCompl y) := idivPair_iff.mp hidiv
  rw [(le_iff_imp_eq_one x y).1 hle, bCompl_one, ← bCompl_def] at hi
  rw [leL_iff_imp_bCompl_eq, ← hi]

/-- Reflexivity of commutativity in an implicative involutive BE algebra: $x\,\mathcal{C}\,x$. -/
@[simp]
theorem commutes_self (x : X) : Commutes x x := by
  rw [commutes_iff, imp_bCompl_self, BEAlgebra.imp_self, bCompl_one, ← bCompl_def, bCompl_bCompl]

/-- Reflexivity instance for `Commutes` on implicative involutive BE algebras. -/
instance instReflCommutes : Std.Refl (Commutes (X := X)) := ⟨commutes_self⟩

/-- Every element commutes on the right with $0$: $x\,\mathcal{C}\,0$. -/
@[simp]
theorem commutes_zero_right (x : X) : Commutes x 0 := by
  rw [commutes_iff, bCompl_zero, imp_one, one_imp, ← bCompl_def, bCompl_bCompl]

/-- Every element commutes on the left with $0$: $0\,\mathcal{C}\,x$. -/
@[simp]
theorem commutes_zero_left (x : X) : Commutes 0 x := by
  rw [commutes_iff, zero_imp, zero_imp, one_imp, bCompl_one]

/-- Every element commutes on the right with $1$: $x\,\mathcal{C}\,1$. -/
@[simp]
theorem commutes_one_right (x : X) : Commutes x 1 := by
  rw [commutes_iff, bCompl_one, ← bCompl_def, imp_one, bCompl_one, ← bCompl_def, bCompl_bCompl]

/-- Every element commutes on the left with $1$: $1\,\mathcal{C}\,x$. -/
@[simp]
theorem commutes_one_left (x : X) : Commutes 1 x := by
  rw [commutes_iff, one_imp, one_imp, BEAlgebra.imp_self]

/-- Every element commutes on the right with its complement: $x\,\mathcal{C}\,x^*$. -/
@[simp]
theorem commutes_bCompl_right (x : X) : Commutes x (bCompl x) := by
  rw [commutes_iff, bCompl_bCompl, BEAlgebra.imp_self, one_imp, imp_bCompl_self, bCompl_bCompl]

/-- Every element commutes on the left with its complement: $x^*\,\mathcal{C}\,x$. -/
@[simp]
theorem commutes_bCompl_left (x : X) : Commutes (bCompl x) x := by
  rw [commutes_iff, BEAlgebra.imp_self, one_imp, bCompl_imp_self]

/-- In an implicative involutive BE algebra, $x \le_L y$ implies $x\,\mathcal{C}\,y$. -/
theorem commutes_of_leL {x y : X} (h : leL x y) : Commutes x y := by
  have hx : imp x (bCompl y) = bCompl x := (leL_iff_imp_bCompl_eq x y).1 h
  rw [commutes_iff, hx, imp_bCompl_comm (bCompl x) (imp x y), bCompl_bCompl,
    ImplicativeBEAlgebra.imp_imp_left]

/-- In an implicative involutive BE algebra, $x \le_L y^*$ implies $x\,\mathcal{C}\,y$. -/
theorem commutes_of_leL_bCompl {x y : X} (h : leL x (bCompl y)) : Commutes x y := by
  have hx : imp x y = bCompl x := by
    simpa only [bCompl_bCompl] using (leL_iff_imp_bCompl_eq x (bCompl y)).1 h
  rw [commutes_iff, hx, bCompl_bCompl, ImplicativeBEAlgebra.imp_imp_left]

/-- In an implicative involutive BE algebra, $x \le_Q y$ implies $x\,\mathcal{C}\,y$. -/
theorem commutes_of_leQ {x y : X} (h : leQ x y) : Commutes x y :=
  commutes_of_leL (leL_of_leQ h)

/-- In an implicative involutive BE algebra, $x \le_Q y^*$ implies $x\,\mathcal{C}\,y$. -/
theorem commutes_of_leQ_bCompl {x y : X} (h : leQ x (bCompl y)) : Commutes x y :=
  commutes_of_leL_bCompl (leL_of_leQ h)

/-- Every element $x$ commutes with $y \to x$: $x\,\mathcal{C}\,(y \to x)$. -/
theorem commutes_imp_right (x y : X) : Commutes x (imp y x) :=
  commutes_of_leL (leL_imp x y)

end ImplicativeInvolutiveBEAlgebra

end ImplicativeInvolutiveProps

/-! ### Symmetry of Commutativity and IOML Equivalence (Prop. 4.5, Cor. 4.6, Thm. 4.7) -/

section IOMLSymmetryEquivalence

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- In an implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ implies
$x \Cap y = (x \to y^*)^*$. -/
theorem cap_eq_odot_of_commutes {x y : X} (h : Commutes x y) :
    cap x y = bCompl (imp x (bCompl y)) := by
  apply bCompl_injective
  rw [bCompl_bCompl, cap_eq_bCompl_imp_imp, bCompl_bCompl]
  calc
    imp (imp y x) (bCompl y)
      = imp (imp y (imp (imp x (bCompl y)) (bCompl (imp x y)))) (bCompl y) := by
          conv_lhs => arg 1; arg 2; rw [commutes_iff.mp h]
    _ = imp (imp (imp x (bCompl y)) (imp y (bCompl (imp x y)))) (bCompl y) := by
          rw [imp_left_comm y (imp x (bCompl y))]
    _ = imp (imp (imp x (bCompl y)) (imp (imp x y) (bCompl y))) (bCompl y) := by
          rw [imp_bCompl_comm y (imp x y)]
    _ = imp (imp (imp x (bCompl y)) (imp (imp (bCompl y) (bCompl x)) (bCompl y))) (bCompl y) := by
          rw [← bCompl_imp_bCompl y x]
    _ = imp (imp (imp x (bCompl y)) (bCompl y)) (bCompl y) := by
          rw [ImplicativeBEAlgebra.imp_imp_left (bCompl y) (bCompl x)]
    _ = imp (cup x (bCompl y)) (bCompl y) := by rw [← cup_def x (bCompl y)]
    _ = imp y (bCompl (cup x (bCompl y))) := imp_bCompl_comm _ _
    _ = imp y (cap (bCompl x) y) := by rw [bCompl_cup, bCompl_bCompl]
    _ = imp y (bCompl x) := imp_cap_right y (bCompl x)
    _ = imp x (bCompl y) := imp_bCompl_comm y x

end ImplicativeOrthomodularLattice

namespace ImplicativeInvolutiveBEAlgebra

/-- An implicative involutive BE algebra is an implicative-orthomodular lattice if and only if
its commutativity relation $\mathcal{C}$ is symmetric. -/
theorem ioml_iff_commutes_symm (X : Type*) [ImplicativeInvolutiveBEAlgebra X] :
    SatisfiesIOM X ↔ ∀ x y : X, Commutes x y → Commutes y x := by
  constructor
  · intro hiom x y hxy
    let inst : ImplicativeOrthomodularLattice X :=
      { cap_imp_self := satisfiesIOM_iff.mp hiom }
    have hx : x = imp (imp x (bCompl y)) (bCompl (imp x y)) := commutes_iff.mp hxy
    rw [commutes_iff]
    symm
    calc
      imp (imp y (bCompl x)) (bCompl (imp y x))
        = imp (imp y (bCompl x))
            (bCompl (imp y (imp (imp x (bCompl y)) (bCompl (imp x y))))) := by
            conv_lhs => arg 2; arg 1; arg 2; rw [hx]
      _ = imp (imp y (bCompl x))
            (bCompl (imp (imp x (bCompl y)) (imp y (bCompl (imp x y))))) := by
            rw [imp_left_comm y (imp x (bCompl y))]
      _ = imp (imp y (bCompl x)) (bCompl (imp (imp x (bCompl y)) (imp (imp x y) (bCompl y)))) := by
            rw [imp_bCompl_comm y (imp x y)]
      _ = imp (imp y (bCompl x))
            (bCompl (imp (imp x (bCompl y)) (imp (imp (bCompl y) (bCompl x)) (bCompl y)))) := by
            rw [← bCompl_imp_bCompl y x]
      _ = imp (imp y (bCompl x)) (bCompl (imp (imp x (bCompl y)) (bCompl y))) := by
            rw [ImplicativeBEAlgebra.imp_imp_left (bCompl y) (bCompl x)]
      _ = imp (imp y (bCompl x)) (bCompl (cup x (bCompl y))) := by rw [← cup_def x (bCompl y)]
      _ = imp (imp y (bCompl x)) (cap (bCompl x) y) := by rw [bCompl_cup, bCompl_bCompl]
      _ = y := @ImplicativeOrthomodularLattice.imp_imp_cap X inst y (bCompl x)
  · intro hsym
    refine (ioml_tfae_leL X).out 2 1 |>.mp fun x y hxy ↦ ?_
    have hle : leL (bCompl y) (bCompl x) := (leL_iff_bCompl_leL_bCompl x y).1 hxy
    have hcyx : Commutes (bCompl y) (bCompl x) := commutes_of_leL hle
    have hcxy : Commutes (bCompl x) (bCompl y) := hsym (bCompl y) (bCompl x) hcyx
    have hxy_imp : imp (bCompl x) y = y := by
      simpa only [bCompl_bCompl, bCompl_imp_comm y x] using
        (leL_iff_imp_bCompl_eq (bCompl y) (bCompl x)).1 hle
    have hcx := commutes_iff.mp hcxy
    rw [bCompl_bCompl, hxy_imp, imp_bCompl_comm y (imp (bCompl x) (bCompl y)),
      ← cup_def (bCompl x) (bCompl y)] at hcx
    rw [leQ_iff]
    apply bCompl_injective
    rw [bCompl_cap]
    exact hcx

/-- If every pair of elements in an implicative involutive BE algebra commutes, then it is an
implicative-orthomodular lattice. -/
theorem ioml_of_forall_commutes {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : ∀ x y : X, Commutes x y) : SatisfiesIOM X :=
  (ioml_iff_commutes_symm X).mpr fun _ y _ ↦ h y _

end ImplicativeInvolutiveBEAlgebra

namespace ImplicativeOrthomodularLattice

/-- Construct an `ImplicativeOrthomodularLattice` from symmetry of `Commutes`. -/
@[instance_reducible]
def ofCommutesSymm {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : ∀ x y : X, Commutes x y → Commutes y x) : ImplicativeOrthomodularLattice X where
  cap_imp_self :=
    satisfiesIOM_iff.mp ((ImplicativeInvolutiveBEAlgebra.ioml_iff_commutes_symm X).mpr h)

/-- Construct an `ImplicativeOrthomodularLattice` when all pairs commute. -/
@[instance_reducible]
def ofForallCommutes {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : ∀ x y : X, Commutes x y) : ImplicativeOrthomodularLattice X :=
  ofCommutesSymm fun _ y _ ↦ h y _

end ImplicativeOrthomodularLattice

end IOMLSymmetryEquivalence

/-! ### Commutativity Equivalences in IOMLs (Lemma 4.8, Props. 4.9–4.10, Cor. 4.11) -/

section IOMLCommutativity

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- Symmetry of commutativity in an implicative-orthomodular lattice. -/
theorem Commutes.symm {x y : X} (h : Commutes x y) : Commutes y x :=
  (ImplicativeInvolutiveBEAlgebra.ioml_iff_commutes_symm X).mp
    (satisfiesIOM_iff.mpr cap_imp_self) x y h

/-- Symmetry instance for `Commutes` on implicative-orthomodular lattices. -/
instance instSymmCommutes : Std.Symm (Commutes (X := X)) := ⟨fun _ _ h ↦ Commutes.symm h⟩

/-- Symmetry equivalence for commutativity in an IOML. -/
theorem commutes_comm {x y : X} : Commutes x y ↔ Commutes y x :=
  ⟨Commutes.symm, Commutes.symm⟩

/-- In an implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ implies $x\,\mathcal{C}\,y^*$. -/
theorem Commutes.bCompl_right {x y : X} (h : Commutes x y) : Commutes x (bCompl y) := by
  have hx := commutes_iff.mp h
  rw [commutes_iff, bCompl_bCompl, imp_bCompl_comm (imp x y) (imp x (bCompl y))]
  exact hx

/-- Equivalence $x\,\mathcal{C}\,y^* \iff x\,\mathcal{C}\,y$ in an IOML. -/
@[simp]
theorem commutes_bCompl_right_iff {x y : X} : Commutes x (bCompl y) ↔ Commutes x y :=
  ⟨fun h ↦ by simpa only [bCompl_bCompl] using Commutes.bCompl_right h, Commutes.bCompl_right⟩

/-- In an implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ implies $x^*\,\mathcal{C}\,y$. -/
theorem Commutes.bCompl_left {x y : X} (h : Commutes x y) : Commutes (bCompl x) y :=
  Commutes.symm (Commutes.bCompl_right (Commutes.symm h))

/-- Equivalence $x^*\,\mathcal{C}\,y \iff x\,\mathcal{C}\,y$ in an IOML. -/
@[simp]
theorem commutes_bCompl_left_iff {x y : X} : Commutes (bCompl x) y ↔ Commutes x y :=
  ⟨fun h ↦ by simpa only [bCompl_bCompl] using Commutes.bCompl_left h, Commutes.bCompl_left⟩

/-- In an implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ implies
$x^*\,\mathcal{C}\,y^*$. -/
theorem Commutes.bCompl_bCompl {x y : X} (h : Commutes x y) : Commutes (bCompl x) (bCompl y) :=
  Commutes.bCompl_right (Commutes.bCompl_left h)

/-- In an implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ if and only if `(x, y) Idiv`. -/
theorem commutes_iff_idivPair {x y : X} : Commutes x y ↔ IdivPair x y := by
  constructor
  · intro h
    have hle : leQ (imp x (bCompl (imp x y))) (imp x (bCompl y)) :=
      imp_leQ_imp_of_leQ_right (bCompl_leQ_bCompl (leQ_imp y x)) x
    have hcup := cup_eq_left_of_leQ hle
    rw [cup_def, ← bCompl_imp_bCompl (imp x (bCompl (imp x y))) _, imp_left_comm,
      ← commutes_iff.mp h, BEAlgebra.imp_self, bCompl_one, ← bCompl_def, bCompl_bCompl] at hcup
    exact idivPair_iff.mpr hcup.symm
  · intro h
    have hcup := cup_bCompl_imp x y
    rw [cup_def, idivPair_iff.mp h] at hcup
    exact commutes_iff.mpr hcup.symm

/-- In an implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ if and only if
$y \Cap x = (x \to y^*)^*$. -/
theorem commutes_iff_cap_swap_eq_odot {x y : X} :
    Commutes x y ↔ cap y x = bCompl (imp x (bCompl y)) := by
  constructor
  · intro h
    have hi := idivPair_iff.mp (commutes_iff_idivPair.mp h)
    apply bCompl_injective
    rw [bCompl_bCompl, ← hi, imp_bCompl_comm x (imp x y), ← bCompl_imp_bCompl y x,
      ← bCompl_bCompl (imp (imp (bCompl y) (bCompl x)) (bCompl x)), ← cap_def]
  · intro h
    have h1 := imp_imp_cap x y
    rw [h] at h1
    rw [commutes_iff, imp_bCompl_comm (imp x (bCompl y)) (imp x y)]
    exact h1.symm

private lemma odot_leL_cap {X : Type*} [ImplicativeInvolutiveBEAlgebra X] (x y : X) :
    leL (odot x y) (cap x y) := by
  rw [cap_def, ← oplus_def, ← odot_def]
  exact leL_odot_of_leL'
    (leL_trans (ImplicativeInvolutiveBEAlgebra.odot_leL_left x y)
      (ImplicativeInvolutiveBEAlgebra.leL_oplus_left x (bCompl y)))
    (ImplicativeInvolutiveBEAlgebra.odot_leL_right x y)

/-- In an implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ if and only if
$x \Cap y = y \Cap x$. -/
theorem commutes_iff_cap_comm {x y : X} : Commutes x y ↔ cap x y = cap y x := by
  constructor
  · intro h
    exact (cap_eq_odot_of_commutes h).trans (commutes_iff_cap_swap_eq_odot.mp h).symm
  · intro h
    have hx : leL (cap x y) x := ImplicativeInvolutiveBEAlgebra.leL_of_leQ (h ▸ cap_leQ_right y x)
    have hy : leL (cap x y) y := ImplicativeInvolutiveBEAlgebra.leL_of_leQ (cap_leQ_right x y)
    have h1 : leL (cap x y) (odot x y) := leL_odot_of_leL' hx hy
    have h2 : leL (odot x y) (cap x y) := odot_leL_cap x y
    have heq : cap y x = bCompl (imp x (bCompl y)) := by
      rw [← h, leL_antisymm h1 h2, odot_def]
    exact commutes_iff_cap_swap_eq_odot.mpr heq

end ImplicativeOrthomodularLattice

end IOMLCommutativity

end Papers.arxiv_2403_16762
