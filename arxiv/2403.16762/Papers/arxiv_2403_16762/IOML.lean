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

public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg
public import Papers.arxiv_2403_16762.Preliminaries

/-!
# Implicative BE Algebras, Implicative-Orthomodular Lattices, and Ortholattice Equivalence

This module formalizes the definitions, foundational identities, and ortholattice equivalences in
Section 3 of `main.tex` (`arXiv:2403.16762v1`) under standard Lean
axioms.

## Main declarations

- `IsImplicativeOrthomodularAlgebra`: involutive BE algebras satisfying `(QW2)`.
- `ImplicativeBEAlgebra`, `ImplicativeInvolutiveBEAlgebra`: BE and involutive BE algebras
  satisfying `(Impl)` $(x \to y) \to x = x$.
- `SatisfiesIOM`, `SatisfiesIOM'`, `SatisfiesIOM''`, `InvolutiveBEAlgebra.satisfiesIOM_tfae`:
  equivalence of `(IOM)`, `(IOM')`, and `(IOM'')`.
- `ImplicativeOrthomodularLattice`, `ImplicativeOrthomodularLattice.ofIOM'`,
  `ImplicativeOrthomodularLattice.ofIOM''`: implicative-orthomodular lattices.
- `ImplicativeInvolutiveBEAlgebra.bCompl_imp_self`, `imp_bCompl_self`, `imp_imp_imp_left`,
  `imp_imp_self_left`, `leL_refl`, `leLPartialOrder`, `leL_iff_bCompl_leL_bCompl`, `leL_of_leQ`,
  `InvolutiveBEAlgebra.implicative_tfae`: Section 3 basic properties (Lemmas 3.2–3.4).
- `Ortholattice.toImplicativeInvolutiveBEAlgebra`, `ImplicativeInvolutiveBEAlgebra.toOrtholattice`,
  `ImplicativeInvolutiveBEAlgebra.equivOrtholattice`,
  `ComplOrthomodularLattice.toImplicativeOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.toComplOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.equivComplOrthomodularLattice`: definitional equivalences with
  `Ortholattice` and `ComplOrthomodularLattice`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16762v1`), Sections 2–3:

- Section 2 (`main.tex:230`): `IsImplicativeOrthomodularAlgebra`.
- `\label{iol-20}` (Definition 3.1): `ImplicativeBEAlgebra`, `ImplicativeInvolutiveBEAlgebra`.
- `\label{iol-30}` (Lemma 3.2): `ImplicativeInvolutiveBEAlgebra.bCompl_imp_self`,
  `ImplicativeInvolutiveBEAlgebra.imp_bCompl_self`,
  `ImplicativeInvolutiveBEAlgebra.imp_imp_imp_left`,
  `ImplicativeInvolutiveBEAlgebra.imp_imp_self_left`.
- `\label{iol-30-10}` (Lemma 3.3): `InvolutiveBEAlgebra.implicative_tfae`.
- `\label{iol-30-20}` (Lemma 3.4): `ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl`,
  `ImplicativeInvolutiveBEAlgebra.leL_of_leQ`.
- `\label{ioml-30}` (Lemma 3.5): `InvolutiveBEAlgebra.satisfiesIOM_tfae`.
- `\label{ioml-30-10}` (Definition 3.6) & `main.tex:292-296`:
  `ImplicativeOrthomodularLattice`, `ImplicativeInvolutiveBEAlgebra.equivOrtholattice`,
  `ImplicativeOrthomodularLattice.equivComplOrthomodularLattice`.
-/

public section

namespace Papers.arxiv_2403_16762

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-! ### Implicative BE Algebras and Implicative-Orthomodular Axioms -/

section ClassDefs

/-- An involutive BE algebra is an *implicative-orthomodular algebra* if it satisfies condition
`(QW2)`: $x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
def IsImplicativeOrthomodularAlgebra (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  SatisfiesQW2 X

/-- Definitional unfolding of `IsImplicativeOrthomodularAlgebra`. -/
lemma isImplicativeOrthomodularAlgebra_def (X : Type*) [InvolutiveBEAlgebra X] :
    IsImplicativeOrthomodularAlgebra X = SatisfiesQW2 X := by
  rfl

/-- Characterization of `IsImplicativeOrthomodularAlgebra`. -/
@[simp, grind =]
lemma isImplicativeOrthomodularAlgebra_iff {X : Type*} [InvolutiveBEAlgebra X] :
    IsImplicativeOrthomodularAlgebra X ↔
      ∀ x y z : X, imp x (cap y (cap z x)) = cap (imp x y) (imp x z) := by
  rw [isImplicativeOrthomodularAlgebra_def, satisfiesQW2_iff]

/-- An *implicative BE algebra* is a BE algebra satisfying `(Impl)`: $(x \to y) \to x = x$ for all
$x, y$. -/
class ImplicativeBEAlgebra (X : Type*) extends BEAlgebra X where
  /-- Implicative contraction axiom `(Impl)`: $(x \to y) \to x = x$. -/
  imp_imp_left (x y : X) : imp (imp x y) x = x

attribute [local simp, local grind =] ImplicativeBEAlgebra.imp_imp_left

namespace ImplicativeBEAlgebra

/-- Extensionality for `ImplicativeBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact BEAlgebra.ext h1 himp

end ImplicativeBEAlgebra

/-- An *implicative involutive BE algebra* is an involutive BE algebra that is also an
implicative BE algebra. -/
class ImplicativeInvolutiveBEAlgebra (X : Type*) extends
    InvolutiveBEAlgebra X, ImplicativeBEAlgebra X

namespace ImplicativeInvolutiveBEAlgebra

/-- Extensionality for `ImplicativeInvolutiveBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeInvolutiveBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveBEAlgebra.ext h1 h0 himp

end ImplicativeInvolutiveBEAlgebra

section IOMPredicates

/-- Axiom `(IOM)` in an involutive BE algebra: $x \Cap (y \to x) = x$ for all $x, y$. -/
def SatisfiesIOM (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cap x (imp y x) = x

/-- Definitional unfolding of `SatisfiesIOM`. -/
lemma satisfiesIOM_def (X : Type*) [InvolutiveBEAlgebra X] :
    SatisfiesIOM X = ∀ x y : X, cap x (imp y x) = x := by
  rfl

/-- Characterization of `SatisfiesIOM`. -/
@[simp, grind =]
lemma satisfiesIOM_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesIOM X ↔ ∀ x y : X, cap x (imp y x) = x := by
  rw [satisfiesIOM_def]

/-- Axiom `(IOM')` in an involutive BE algebra: $x \Cap (x^* \to y) = x$ for all $x, y$. -/
def SatisfiesIOM' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cap x (imp (bCompl x) y) = x

/-- Definitional unfolding of `SatisfiesIOM'`. -/
lemma satisfiesIOM'_def (X : Type*) [InvolutiveBEAlgebra X] :
    SatisfiesIOM' X = ∀ x y : X, cap x (imp (bCompl x) y) = x := by
  rfl

/-- Characterization of `SatisfiesIOM'`. -/
@[simp, grind =]
lemma satisfiesIOM'_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesIOM' X ↔ ∀ x y : X, cap x (imp (bCompl x) y) = x := by
  rw [satisfiesIOM'_def]

/-- Axiom `(IOM'')` in an involutive BE algebra: $x \Cup (x \to y)^* = x$ for all $x, y$. -/
def SatisfiesIOM'' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cup x (bCompl (imp x y)) = x

/-- Definitional unfolding of `SatisfiesIOM''`. -/
lemma satisfiesIOM''_def (X : Type*) [InvolutiveBEAlgebra X] :
    SatisfiesIOM'' X = ∀ x y : X, cup x (bCompl (imp x y)) = x := by
  rfl

/-- Characterization of `SatisfiesIOM''`. -/
@[simp, grind =]
lemma satisfiesIOM''_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesIOM'' X ↔ ∀ x y : X, cup x (bCompl (imp x y)) = x := by
  rw [satisfiesIOM''_def]

/-- Equivalence of `(IOM)`, `(IOM')`, and `(IOM'')` in any involutive BE algebra. -/
theorem satisfiesIOM_tfae (X : Type*) [InvolutiveBEAlgebra X] :
    List.TFAE [SatisfiesIOM X, SatisfiesIOM' X, SatisfiesIOM'' X] := by
  tfae_have 1 → 2 := fun h ↦ by
    rw [satisfiesIOM_iff] at h
    rw [satisfiesIOM'_iff]
    intro x y
    simpa only [bCompl_imp_comm] using h x (bCompl y)
  tfae_have 2 → 3 := fun h ↦ by
    rw [satisfiesIOM'_iff] at h
    rw [satisfiesIOM''_iff]
    intro x y
    apply bCompl_injective
    rw [bCompl_cup]
    simpa only [bCompl_bCompl] using h (bCompl x) y
  tfae_have 3 → 1 := fun h ↦ by
    rw [satisfiesIOM''_iff] at h
    rw [satisfiesIOM_iff]
    intro x y
    apply bCompl_injective
    rw [bCompl_cap, ← bCompl_imp_bCompl x y]
    exact h (bCompl x) (bCompl y)
  tfae_finish

end IOMPredicates

/-- An *implicative-orthomodular lattice* (`IOML`) is an implicative involutive BE algebra
satisfying `(IOM)`: $x \Cap (y \to x) = x$ for all $x, y$. -/
class ImplicativeOrthomodularLattice (X : Type*) extends ImplicativeInvolutiveBEAlgebra X where
  /-- Orthomodularity axiom `(IOM)`: $x \Cap (y \to x) = x$. -/
  cap_imp_self (x y : X) : cap x (imp y x) = x

namespace ImplicativeOrthomodularLattice

/-- Extensionality for `ImplicativeOrthomodularLattice` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeOrthomodularLattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact ImplicativeInvolutiveBEAlgebra.ext h1 h0 himp

/-- Construct an `ImplicativeOrthomodularLattice` from `SatisfiesIOM'`. -/
@[instance_reducible]
def ofIOM' {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : SatisfiesIOM' X) : ImplicativeOrthomodularLattice X where
  cap_imp_self := satisfiesIOM_iff.mp ((satisfiesIOM_tfae X).out 2 1 |>.mp h)

/-- Construct an `ImplicativeOrthomodularLattice` from `SatisfiesIOM''`. -/
@[instance_reducible]
def ofIOM'' {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : SatisfiesIOM'' X) : ImplicativeOrthomodularLattice X where
  cap_imp_self := satisfiesIOM_iff.mp ((satisfiesIOM_tfae X).out 3 1 |>.mp h)

end ImplicativeOrthomodularLattice

end ClassDefs

/-! ### Properties of Implicative Involutive BE Algebras (Lemmas 3.2–3.4) -/

section ImplicativeInvolutiveProps

namespace ImplicativeInvolutiveBEAlgebra

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Axiom `(iG)`: $x^* \to x = x$ in any implicative involutive BE algebra. -/
@[simp, grind =]
theorem bCompl_imp_self (x : X) : imp (bCompl x) x = x := by
  simpa only [bCompl_def] using ImplicativeBEAlgebra.imp_imp_left x 0

/-- Equivalent form of `(iG)`: $x \to x^* = x^*$ in any implicative involutive BE algebra. -/
@[simp, grind =]
theorem imp_bCompl_self (x : X) : imp x (bCompl x) = bCompl x := by
  simpa only [bCompl_bCompl] using bCompl_imp_self (bCompl x)

/-- Axiom `(Iabs-i)`: $(x \to (x \to y)) \to x = x$. -/
@[grind =]
theorem imp_imp_imp_left (x y : X) : imp (imp x (imp x y)) x = x :=
  ImplicativeBEAlgebra.imp_imp_left x (imp x y)

/-- Axiom `(Pimpl)`: $x \to (x \to y) = x \to y$. -/
@[simp, grind =]
theorem imp_imp_self_left (x y : X) : imp x (imp x y) = imp x y := by
  rw [imp_imp_eq_bCompl_imp_bCompl_imp, imp_bCompl_self, bCompl_bCompl]

/-- Reflexivity of $\le_L$ in every implicative involutive BE algebra. -/
@[simp]
theorem leL_refl (x : X) : leL x x :=
  leL_refl_iff_iG.2 bCompl_imp_self x

/-- Canonical `PartialOrder` induced by $\le_L$ on an implicative involutive BE algebra. -/
@[instance_reducible]
def leLPartialOrder : PartialOrder X :=
  leLPartialOrder_of_iG bCompl_imp_self

/-- Antitonicity equivalence for $\le_L$ under complementation: $x \le_L y \iff y^* \le_L x^*$. -/
theorem leL_iff_bCompl_leL_bCompl (x y : X) : leL x y ↔ leL (bCompl y) (bCompl x) := by
  constructor
  · intro h
    have hx : bCompl x = imp y (bCompl x) := (leL_iff_bCompl_eq_imp_bCompl x y).1 h
    rw [leL_iff, bCompl_bCompl]
    have h1 : imp (bCompl y) x = y := by
      rw [bCompl_imp_comm, hx]
      exact ImplicativeBEAlgebra.imp_imp_left y (bCompl x)
    rw [h1]
  · intro h
    have hy : y = imp (bCompl x) y := by
      simpa only [bCompl_bCompl] using (leL_iff_bCompl_eq_imp_bCompl (bCompl y) (bCompl x)).1 h
    rw [leL_iff_imp_bCompl_eq, imp_bCompl_comm, hy]
    exact ImplicativeBEAlgebra.imp_imp_left (bCompl x) y

/-- In an implicative involutive BE algebra, $x \le_Q y$ implies $x \le_L y$. -/
theorem leL_of_leQ {x y : X} (h : leQ x y) : leL x y := by
  rw [leL_iff_imp_bCompl_eq, imp_bCompl_comm]
  conv_lhs => arg 2; rw [(leQ_iff x y).1 h]
  rw [bCompl_cap, cup_def, imp_left_comm, imp_bCompl_self, bCompl_imp_bCompl,
    ← bCompl_bCompl (imp (imp y x) (bCompl y)), ← cap_eq_bCompl_imp_imp, ← (leQ_iff x y).1 h]

/-- Order bound $x \le_L y \to x$ in every implicative involutive BE algebra. -/
theorem leL_imp (x y : X) : leL x (imp y x) := by
  rw [leL_iff_imp_bCompl_eq, imp_bCompl_comm, ← bCompl_imp_bCompl x y,
    ImplicativeBEAlgebra.imp_imp_left]

/-- Lattice-absorption bound: $x \odot y \le_L x$. -/
theorem odot_leL_left (x y : X) : leL (odot x y) x := by
  rw [leL_iff_imp_bCompl_eq, odot_def, bCompl_bCompl, bCompl_imp_imp, bCompl_bCompl,
    imp_left_comm, imp_bCompl_self, imp_bCompl_comm]

/-- Lattice-absorption bound: $x \odot y \le_L y$. -/
theorem odot_leL_right (x y : X) : leL (odot x y) y := by
  rw [odot_comm]
  exact odot_leL_left y x

/-- Lattice-absorption bound: $x \le_L x \oplus y$. -/
theorem leL_oplus_left (x y : X) : leL x (oplus x y) := by
  rw [leL_iff_bCompl_leL_bCompl, oplus_eq_bCompl_odot, bCompl_bCompl]
  exact odot_leL_left (bCompl x) (bCompl y)

/-- Lattice-absorption bound: $y \le_L x \oplus y$. -/
theorem leL_oplus_right (x y : X) : leL y (oplus x y) := by
  rw [oplus_comm]
  exact leL_oplus_left y x

/-- Join universal property for $\oplus$ under $\le_L$: $x \le_L z$ and $y \le_L z$ imply
$x \oplus y \le_L z$. -/
theorem oplus_leL_of_leL {x y z : X} (hx : leL x z) (hy : leL y z) : leL (oplus x y) z := by
  rw [leL_iff_bCompl_leL_bCompl, oplus_eq_bCompl_odot, bCompl_bCompl]
  exact leL_odot_of_leL'
    ((leL_iff_bCompl_leL_bCompl x z).1 hx) ((leL_iff_bCompl_leL_bCompl y z).1 hy)

end ImplicativeInvolutiveBEAlgebra

namespace InvolutiveBEAlgebra

/-- Equivalence of `(Impl)`, `(iG) ∧ (Iabs-i)`, and `(Pimpl) ∧ (Iabs-i)` in an involutive BE
algebra. -/
theorem implicative_tfae (X : Type*) [InvolutiveBEAlgebra X] :
    List.TFAE
      [∀ x y : X, imp (imp x y) x = x,
       (∀ x : X, imp (bCompl x) x = x) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x),
       (∀ x y : X, imp x (imp x y) = imp x y) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x)] := by
  tfae_have 1 → 2 := fun h ↦ by
    let inst : ImplicativeInvolutiveBEAlgebra X :=
      { imp_imp_left := h }
    exact ⟨@ImplicativeInvolutiveBEAlgebra.bCompl_imp_self X inst,
      @ImplicativeInvolutiveBEAlgebra.imp_imp_imp_left X inst⟩
  tfae_have 2 → 3 := fun ⟨hiG, hiabs⟩ ↦ by
    refine ⟨fun x y ↦ ?_, hiabs⟩
    have hxb : imp x (bCompl x) = bCompl x := by
      simpa only [bCompl_bCompl] using hiG (bCompl x)
    rw [imp_imp_eq_bCompl_imp_bCompl_imp, hxb, bCompl_bCompl]
  tfae_have 3 → 1 := fun ⟨hpimpl, hiabs⟩ x y ↦ by
    rw [← hpimpl x y]
    exact hiabs x y
  tfae_finish

end InvolutiveBEAlgebra

end ImplicativeInvolutiveProps

/-! ### Equivalences with `Ortholattice` and `ComplOrthomodularLattice` -/

section OrtholatticeEquivalence

namespace Ortholattice

@[instance_reducible]
private def ortholatticeBoundedBE (L : Type*) [Ortholattice L] : BoundedBEAlgebra L where
  one := ⊤
  zero := ⊥
  le x y := xᶜ ⊔ y = ⊤
  imp x y := xᶜ ⊔ y
  imp_self x := Ortholattice.compl_sup_eq_top x
  imp_one x := sup_top_eq _
  one_imp x := by
    change ⊤ᶜ ⊔ x = x
    rw [Ortholattice.compl_top, bot_sup_eq]
  imp_left_comm x y z := by rw [sup_left_comm]
  le_iff_imp_eq_one _ _ := Iff.rfl
  zero_le x := by
    change ⊥ᶜ ⊔ x = ⊤
    rw [Ortholattice.compl_bot, top_sup_eq]

/-- Every `Ortholattice` induces an `ImplicativeInvolutiveBEAlgebra` via material implication
$x \to y := x^{\mathrm{c}} \sqcup y$, $0 := \bot$, $1 := \top$, and $x \le_{\mathrm{BE}} y \iff
x^{\mathrm{c}} \sqcup y = \top$. -/
@[instance_reducible]
def toImplicativeInvolutiveBEAlgebra (L : Type*) [Ortholattice L] :
    ImplicativeInvolutiveBEAlgebra L where
  __ := ortholatticeBoundedBE L
  bCompl_bCompl x := by
    rw [@bCompl_def L (ortholatticeBoundedBE L), @bCompl_def L (ortholatticeBoundedBE L)]
    change (xᶜ ⊔ ⊥)ᶜ ⊔ ⊥ = x
    rw [sup_bot_eq, sup_bot_eq, Ortholattice.compl_compl]
  imp_imp_left x y := by
    change (xᶜ ⊔ y)ᶜ ⊔ x = x
    rw [Ortholattice.compl_sup, Ortholattice.compl_compl, sup_comm, sup_inf_self]

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_one (L : Type*) [Ortholattice L] :
    @One.one L (toImplicativeInvolutiveBEAlgebra L).toOne = ⊤ := by
  rfl

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_ofNat_one (L : Type*) [Ortholattice L] :
    @OfNat.ofNat L 1 (@One.toOfNat1 L (toImplicativeInvolutiveBEAlgebra L).toOne) = ⊤ := by
  rfl

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_zero (L : Type*) [Ortholattice L] :
    @Zero.zero L (toImplicativeInvolutiveBEAlgebra L).toZero = ⊥ := by
  rfl

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_ofNat_zero (L : Type*) [Ortholattice L] :
    @OfNat.ofNat L 0 (@Zero.toOfNat0 L (toImplicativeInvolutiveBEAlgebra L).toZero) = ⊥ := by
  rfl

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_imp (L : Type*) [Ortholattice L] (x y : L) :
    @imp L (toImplicativeInvolutiveBEAlgebra L).toBEAlgebra x y = xᶜ ⊔ y := by
  rfl

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_bCompl (L : Type*) [Ortholattice L] (x : L) :
    @bCompl L (toImplicativeInvolutiveBEAlgebra L).toBoundedBEAlgebra x = xᶜ := by
  rw [@bCompl_def L (toImplicativeInvolutiveBEAlgebra L).toBoundedBEAlgebra,
    toImplicativeInvolutiveBEAlgebra_imp, toImplicativeInvolutiveBEAlgebra_ofNat_zero, sup_bot_eq]

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_odot (L : Type*) [Ortholattice L] (x y : L) :
    @odot L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra x y = x ⊓ y := by
  rw [@odot_def L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra,
    toImplicativeInvolutiveBEAlgebra_bCompl, toImplicativeInvolutiveBEAlgebra_imp,
    toImplicativeInvolutiveBEAlgebra_bCompl, Ortholattice.compl_sup,
    Ortholattice.compl_compl, Ortholattice.compl_compl]

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_oplus (L : Type*) [Ortholattice L] (x y : L) :
    @oplus L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra x y = x ⊔ y := by
  rw [@oplus_def L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra,
    toImplicativeInvolutiveBEAlgebra_bCompl, toImplicativeInvolutiveBEAlgebra_imp,
    Ortholattice.compl_compl]

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_cap (L : Type*) [Ortholattice L] (x y : L) :
    @cap L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra x y = (x ⊔ yᶜ) ⊓ y := by
  rw [@cap_def L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra]
  simp only [toImplicativeInvolutiveBEAlgebra_bCompl, toImplicativeInvolutiveBEAlgebra_imp]
  rw [Ortholattice.compl_compl, Ortholattice.compl_sup,
    Ortholattice.compl_compl, Ortholattice.compl_compl]

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_cup (L : Type*) [Ortholattice L] (x y : L) :
    @cup L (toImplicativeInvolutiveBEAlgebra L).toBEAlgebra x y = (x ⊓ yᶜ) ⊔ y := by
  rw [@cup_def L (toImplicativeInvolutiveBEAlgebra L).toBEAlgebra,
    toImplicativeInvolutiveBEAlgebra_imp, toImplicativeInvolutiveBEAlgebra_imp,
    Ortholattice.compl_sup, Ortholattice.compl_compl]

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_leL_iff (L : Type*) [Ortholattice L] (x y : L) :
    @leL L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra x y ↔ x ≤ y := by
  rw [@leL_iff_odot_eq L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra,
    toImplicativeInvolutiveBEAlgebra_odot, inf_eq_left]

@[simp]
lemma toImplicativeInvolutiveBEAlgebra_leQ_iff (L : Type*) [Ortholattice L] (x y : L) :
    @leQ L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra x y ↔
      x = (x ⊔ yᶜ) ⊓ y := by
  rw [@leQ_iff L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra,
    toImplicativeInvolutiveBEAlgebra_cap]

/-- In an ortholattice, condition `(IOM)` on `toImplicativeInvolutiveBEAlgebra L` holds if and
only if `L` satisfies Husimi's orthomodular law. -/
theorem satisfiesIOM_toImplicativeInvolutiveBEAlgebra_iff (L : Type*) [Ortholattice L] :
    @SatisfiesIOM L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra ↔
      ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ) := by
  have hiom : @SatisfiesIOM L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra ↔
      @SatisfiesIOM'' L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra :=
    (@satisfiesIOM_tfae L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra).out 1 3
  rw [hiom, @satisfiesIOM''_iff L (toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra]
  constructor
  · intro h x y hxy
    have h0 := h y xᶜ
    simp only [toImplicativeInvolutiveBEAlgebra_cup, toImplicativeInvolutiveBEAlgebra_bCompl,
      toImplicativeInvolutiveBEAlgebra_imp, Ortholattice.compl_sup,
      Ortholattice.compl_compl] at h0
    rw [inf_eq_right.mpr hxy, sup_comm] at h0
    exact h0.symm
  · intro hom x y
    rw [toImplicativeInvolutiveBEAlgebra_cup, toImplicativeInvolutiveBEAlgebra_bCompl,
      toImplicativeInvolutiveBEAlgebra_imp, Ortholattice.compl_compl,
      Ortholattice.compl_sup, Ortholattice.compl_compl]
    have hx := hom (inf_le_left : x ⊓ yᶜ ≤ x)
    rw [Ortholattice.compl_inf, Ortholattice.compl_compl, sup_comm] at hx
    exact hx.symm

end Ortholattice

namespace ImplicativeInvolutiveBEAlgebra

/-- Every implicative involutive BE algebra induces an `Ortholattice` with order $\le_L$, meet
$x \wedge y := (x \to y^*)^* = x \odot y$, join $x \vee y := x^* \to y = x \oplus y$, and
complementation $x^*$. -/
@[instance_reducible]
def toOrtholattice (X : Type*) [ImplicativeInvolutiveBEAlgebra X] : Ortholattice X where
  le := leL
  lt x y := leL x y ∧ ¬ leL y x
  le_refl := leL_refl
  le_trans _ _ _ := leL_trans
  le_antisymm _ _ := leL_antisymm
  lt_iff_le_not_ge _ _ := Iff.rfl
  inf := odot
  inf_le_left := odot_leL_left
  inf_le_right := odot_leL_right
  le_inf _ _ _ := leL_odot_of_leL'
  sup := oplus
  le_sup_left := leL_oplus_left
  le_sup_right := leL_oplus_right
  sup_le _ _ _ := oplus_leL_of_leL
  bot := 0
  bot_le := zero_leL
  top := 1
  le_top := leL_one
  compl := bCompl
  compl_compl := bCompl_bCompl
  compl_anti {x y} h := (leL_iff_bCompl_leL_bCompl x y).1 h
  inf_compl_eq_bot := odot_bCompl_self
  sup_compl_eq_top := oplus_bCompl_self

@[simp]
lemma toOrtholattice_le_iff (X : Type*) [ImplicativeInvolutiveBEAlgebra X] (x y : X) :
    @LE.le X (toOrtholattice X).toLE x y ↔ leL x y := by
  rfl

@[simp]
lemma toOrtholattice_inf (X : Type*) [ImplicativeInvolutiveBEAlgebra X] (x y : X) :
    @Min.min X (toOrtholattice X).toMin x y = odot x y := by
  rfl

@[simp]
lemma toOrtholattice_sup (X : Type*) [ImplicativeInvolutiveBEAlgebra X] (x y : X) :
    @Max.max X (toOrtholattice X).toMax x y = oplus x y := by
  rfl

@[simp]
lemma toOrtholattice_compl (X : Type*) [ImplicativeInvolutiveBEAlgebra X] (x : X) :
    @Compl.compl X (toOrtholattice X).toCompl x = bCompl x := by
  rfl

@[simp]
lemma toOrtholattice_bot (X : Type*) [ImplicativeInvolutiveBEAlgebra X] :
    @Bot.bot X (toOrtholattice X).toBot = 0 := by
  rfl

@[simp]
lemma toOrtholattice_top (X : Type*) [ImplicativeInvolutiveBEAlgebra X] :
    @Top.top X (toOrtholattice X).toTop = 1 := by
  rfl

private lemma boundedOrder_ext {X : Type*} {leInst : LE X} {b₁ b₂ : @BoundedOrder X leInst}
    (ht : @Top.top X b₁.toTop = @Top.top X b₂.toTop)
    (hb : @Bot.bot X b₁.toBot = @Bot.bot X b₂.toBot) : b₁ = b₂ := by
  cases b₁ with | @mk ot1 ob1 =>
  cases b₂ with | @mk ot2 ob2 =>
  have hot : ot1 = ot2 := by
    cases ot1 with | @mk t1 _ =>
    cases ot2 with | @mk t2 _ =>
    cases t1; cases t2
    subst ht
    rfl
  have hob : ob1 = ob2 := by
    cases ob1 with | @mk bot1 _ =>
    cases ob2 with | @mk bot2 _ =>
    cases bot1; cases bot2
    subst hb
    rfl
  subst hot hob
  rfl

/-- Extensionality for `Ortholattice` structures on the same carrier `X`. -/
private lemma ortholattice_ext {X : Type*} {L₁ L₂ : Ortholattice X}
    (hle : ∀ x y : X, @LE.le X L₁.toLE x y ↔ @LE.le X L₂.toLE x y)
    (hc : ∀ x : X, @Compl.compl X L₁.toCompl x = @Compl.compl X L₂.toCompl x) : L₁ = L₂ := by
  have hlat : L₁.toLattice = L₂.toLattice := Lattice.ext fun x y ↦ hle x y
  have htop : @Top.top X L₁.toTop = @Top.top X L₂.toTop := by
    let : PartialOrder X := L₁.toPartialOrder
    exact le_antisymm ((hle _ _).2 (@le_top X L₂.toLE L₂.toOrderTop _))
      (@le_top X L₁.toLE L₁.toOrderTop _)
  have hbot : @Bot.bot X L₁.toBot = @Bot.bot X L₂.toBot := by
    let : PartialOrder X := L₁.toPartialOrder
    exact le_antisymm (@bot_le X L₁.toLE L₁.toOrderBot _)
      ((hle _ _).2 (@bot_le X L₂.toLE L₂.toOrderBot _))
  cases L₁ with | @mk lat1 bo1 c1 cc1 ca1 ic1 sc1 =>
  cases L₂ with | @mk lat2 bo2 c2 cc2 ca2 ic2 sc2 =>
  dsimp only at hlat htop hbot hc
  subst hlat
  have hbo : bo1 = bo2 := boundedOrder_ext htop hbot
  have hcomp : c1 = c2 := by cases c1; cases c2; exact congrArg Compl.mk (funext hc)
  subst hbo hcomp
  rfl

/-- Definitional equivalence between implicative involutive BE algebra structures and ortholattice
structures on `X`. -/
def equivOrtholattice (X : Type*) : ImplicativeInvolutiveBEAlgebra X ≃ Ortholattice X where
  toFun A := @toOrtholattice X A
  invFun L := @Ortholattice.toImplicativeInvolutiveBEAlgebra X L
  left_inv A := by
    refine ImplicativeInvolutiveBEAlgebra.ext ?_ ?_ fun x y ↦ ?_
    · rw [@Ortholattice.toImplicativeInvolutiveBEAlgebra_one X (@toOrtholattice X A),
        @toOrtholattice_top X A]
    · rw [@Ortholattice.toImplicativeInvolutiveBEAlgebra_zero X (@toOrtholattice X A),
        @toOrtholattice_bot X A]
    · rw [@Ortholattice.toImplicativeInvolutiveBEAlgebra_imp X (@toOrtholattice X A),
        @toOrtholattice_sup X A, @toOrtholattice_compl X A,
        @oplus_def X A.toInvolutiveBEAlgebra, @bCompl_bCompl X A.toInvolutiveBEAlgebra]
  right_inv L := by
    refine ortholattice_ext (fun x y ↦ ?_) (fun x ↦ ?_)
    · rw [toOrtholattice_le_iff, Ortholattice.toImplicativeInvolutiveBEAlgebra_leL_iff]
    · rw [toOrtholattice_compl, Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl]

@[simp]
lemma equivOrtholattice_apply {X : Type*} (A : ImplicativeInvolutiveBEAlgebra X) :
    equivOrtholattice X A = @toOrtholattice X A := by
  rfl

@[simp]
lemma equivOrtholattice_symm_apply {X : Type*} (L : Ortholattice X) :
    (equivOrtholattice X).symm L = @Ortholattice.toImplicativeInvolutiveBEAlgebra X L := by
  rfl

end ImplicativeInvolutiveBEAlgebra

namespace ComplOrthomodularLattice

/-- Every `ComplOrthomodularLattice` induces an `ImplicativeOrthomodularLattice` with
implication $x \to y := x^{\mathrm{c}} \sqcup y$, $0 := \bot$, and $1 := \top$. -/
@[instance_reducible]
def toImplicativeOrthomodularLattice (L : Type*) [ComplOrthomodularLattice L] :
    ImplicativeOrthomodularLattice L where
  __ := Ortholattice.toImplicativeInvolutiveBEAlgebra L
  cap_imp_self :=
    (@satisfiesIOM_iff L (Ortholattice.toImplicativeInvolutiveBEAlgebra L).toInvolutiveBEAlgebra).mp
      ((Ortholattice.satisfiesIOM_toImplicativeInvolutiveBEAlgebra_iff L).mpr
        fun _ _ h ↦ ComplOrthomodularLattice.orthomodular h)

@[simp]
lemma toImplicativeOrthomodularLattice_toImplicativeInvolutiveBEAlgebra
    (L : Type*) [ComplOrthomodularLattice L] :
    (toImplicativeOrthomodularLattice L).toImplicativeInvolutiveBEAlgebra =
      Ortholattice.toImplicativeInvolutiveBEAlgebra L := by
  rfl

end ComplOrthomodularLattice

namespace ImplicativeOrthomodularLattice

/-- Every `ImplicativeOrthomodularLattice` induces a `ComplOrthomodularLattice` with order
$\le_L$, meet $\odot$, join $\oplus$, and orthocomplement $^*$. -/
@[instance_reducible]
def toComplOrthomodularLattice (X : Type*) [A : ImplicativeOrthomodularLattice X] :
    ComplOrthomodularLattice X where
  __ := ImplicativeInvolutiveBEAlgebra.toOrtholattice X
  orthomodular {x y} hxy := by
    have hL : Ortholattice.toImplicativeInvolutiveBEAlgebra X =
        A.toImplicativeInvolutiveBEAlgebra :=
      (ImplicativeInvolutiveBEAlgebra.equivOrtholattice X).left_inv
        A.toImplicativeInvolutiveBEAlgebra
    have hiom : @SatisfiesIOM X
        (Ortholattice.toImplicativeInvolutiveBEAlgebra X).toInvolutiveBEAlgebra := by
      rw [hL]
      exact (@satisfiesIOM_iff X A.toInvolutiveBEAlgebra).mpr
        ImplicativeOrthomodularLattice.cap_imp_self
    exact (Ortholattice.satisfiesIOM_toImplicativeInvolutiveBEAlgebra_iff X).mp hiom hxy

@[simp]
lemma toComplOrthomodularLattice_toOrtholattice (X : Type*)
    [ImplicativeOrthomodularLattice X] :
    (toComplOrthomodularLattice X).toOrtholattice =
      ImplicativeInvolutiveBEAlgebra.toOrtholattice X := by
  rfl

private lemma complOrthomodularLattice_eq_of_toOrtholattice_eq
    {X : Type*} {L₁ L₂ : ComplOrthomodularLattice X}
    (h : L₁.toOrtholattice = L₂.toOrtholattice) : L₁ = L₂ := by
  cases L₁; cases L₂; dsimp only at h; subst h; rfl

/-- Bundled definitional equivalence between `ImplicativeOrthomodularLattice` structures and
`ComplOrthomodularLattice` structures on `X`. -/
def equivComplOrthomodularLattice (X : Type*) :
    ImplicativeOrthomodularLattice X ≃ ComplOrthomodularLattice X where
  toFun A := @toComplOrthomodularLattice X A
  invFun L := @ComplOrthomodularLattice.toImplicativeOrthomodularLattice X L
  left_inv A := by
    refine ext ?_ ?_ fun x y ↦ ?_
    · rw [
        @ComplOrthomodularLattice.toImplicativeOrthomodularLattice_toImplicativeInvolutiveBEAlgebra
          X (@toComplOrthomodularLattice X A),
        @Ortholattice.toImplicativeInvolutiveBEAlgebra_one X
          (@toComplOrthomodularLattice X A).toOrtholattice,
        @toComplOrthomodularLattice_toOrtholattice X A]
    · rw [
        @ComplOrthomodularLattice.toImplicativeOrthomodularLattice_toImplicativeInvolutiveBEAlgebra
          X (@toComplOrthomodularLattice X A),
        @Ortholattice.toImplicativeInvolutiveBEAlgebra_zero X
          (@toComplOrthomodularLattice X A).toOrtholattice,
        @toComplOrthomodularLattice_toOrtholattice X A]
    · rw [
        @ComplOrthomodularLattice.toImplicativeOrthomodularLattice_toImplicativeInvolutiveBEAlgebra
          X (@toComplOrthomodularLattice X A),
        @Ortholattice.toImplicativeInvolutiveBEAlgebra_imp X
          (@toComplOrthomodularLattice X A).toOrtholattice,
        @toComplOrthomodularLattice_toOrtholattice X A,
        @ImplicativeInvolutiveBEAlgebra.toOrtholattice_sup X A.toImplicativeInvolutiveBEAlgebra,
        @ImplicativeInvolutiveBEAlgebra.toOrtholattice_compl X A.toImplicativeInvolutiveBEAlgebra,
        @oplus_def X A.toInvolutiveBEAlgebra, @bCompl_bCompl X A.toInvolutiveBEAlgebra]
  right_inv L :=
    complOrthomodularLattice_eq_of_toOrtholattice_eq
      ((ImplicativeInvolutiveBEAlgebra.equivOrtholattice X).right_inv L.toOrtholattice)

@[simp]
lemma equivComplOrthomodularLattice_apply {X : Type*} (A : ImplicativeOrthomodularLattice X) :
    equivComplOrthomodularLattice X A = @toComplOrthomodularLattice X A := by
  rfl

@[simp]
lemma equivComplOrthomodularLattice_symm_apply {X : Type*} (L : ComplOrthomodularLattice X) :
    (equivComplOrthomodularLattice X).symm L =
      @ComplOrthomodularLattice.toImplicativeOrthomodularLattice X L := by
  rfl

end ImplicativeOrthomodularLattice

end OrtholatticeEquivalence

end Papers.arxiv_2403_16762
