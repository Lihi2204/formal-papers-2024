module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu,
   "Implicative-orthomodular lattices", arXiv:2401.12845 (v1),
   https://arxiv.org/abs/2401.12845v1. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.SoftLattice
public import PaperLib.Logic.QuantumAlgebra.WeakWajsberg

/-!
# Implicative BE Algebras, Implicative-Ortholattices, and Soft/Wide Generalizations

This module formalizes Section 3 of Lavinia Corina Ciungu, *"Implicative-orthomodular lattices"*
(`arXiv:2401.12845v1`), developing implicative BE algebras (`ImplicativeBEAlgebra`),
implicative-ortholattices (`ImplicativeOrtholattice`), implicative-orthosoftlattices
(`ImplicativeOrthosoftlattice`), and implicative-orthowidelattices (`ImplicativeOrthowidelattice`),
their characterizations on involutive BE and pre-Wajsberg algebras, bundled definitional
equivalences (`Equiv`) with `Ortholattice`, `Orthosoftlattice`, and `Orthowidelattice`, the class
intersection $\mathbf{IOL} = \mathbf{IOSL} \cap \mathbf{IOWL}$, and concrete domain instances on
`Bool`, `BenzeneO6`, and Hilbert-space closed subspaces `ClosedSubmodule 𝕜 E`.

## Main declarations

- `BEAlgebra.IsImplicative`, `ImplicativeBEAlgebra`, `ImplicativeBEAlgebra.ofIsImplicative`:
  implicative BE algebras satisfying `(Impl)` $(x \to y) \to x = x$.
- `InvolutiveBEAlgebra.IsIG`, `InvolutiveBEAlgebra.IsIAbsI`, `InvolutiveBEAlgebra.IsPImpl`,
  `InvolutiveBEAlgebra.isIG_iff_imp_bCompl_self`,
  `InvolutiveBEAlgebra.isIAbsI_iff_bCompl_imp_bCompl`: named axiom predicates and equivalences.
- `ImplicativeOrtholattice`, `ImplicativeOrthosoftlattice`, `ImplicativeOrthowidelattice`:
  bundled typeclasses for `IOL`, `IOSL`, and `IOWL`.
- `InvolutiveBEAlgebra.isImplicative_tfae`,
  `InvolutiveBEAlgebra.isImplicative_iff_isPImpl_of_satisfiesQW1`,
  `InvolutiveBEAlgebra.isImplicative_of_satisfiesQW1_of_isIG`: characterizations of `(Impl)`.
- `ImplicativeOrtholattice.equivOrtholattice`,
  `ImplicativeOrthosoftlattice.equivOrthosoftlattice`,
  `ImplicativeOrthowidelattice.equivOrthowidelattice`,
  `ImplicativeOrtholattice.equivSoftAndWide`: definitional signature and intersection equivalences.
- `Bool.instImplicativeOrtholattice`, `Ortholattice.Implicative`,
  `BenzeneO6.implicativeOrtholattice`, `ClosedSubmodule.implicativeOrtholattice`: concrete domain
  instances and separation witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12845v1`), Section 3:
- `\label{iol-20}`: `BEAlgebra.IsImplicative`, `ImplicativeBEAlgebra`,
  `ImplicativeBEAlgebra.ofIsImplicative`.
- `\label{iol-30}`: `InvolutiveBEAlgebra.isIG_iff_imp_bCompl_self`,
  `InvolutiveBEAlgebra.isIG_of_isImplicative`, `InvolutiveBEAlgebra.isIAbsI_of_isImplicative`,
  `InvolutiveBEAlgebra.isPImpl_of_isIG`, `InvolutiveBEAlgebra.isPImpl_of_isImplicative`,
  `ImplicativeOrtholattice.toImplicativeOrthosoftlattice`,
  `ImplicativeOrtholattice.toImplicativeOrthowidelattice`,
  `ImplicativeOrtholattice.bCompl_imp_self`, `ImplicativeOrtholattice.imp_bCompl_self`,
  `ImplicativeOrtholattice.imp_imp_imp_self`, `ImplicativeOrtholattice.imp_imp_same`.
- `\label{iol-30-05}`: `ImplicativeOrtholattice.imp_bCompl_imp_self`,
  `ImplicativeOrtholattice.imp_imp_bCompl_self`,
  `ImplicativeOrtholattice.bCompl_imp_bCompl_imp_bCompl`,
  `ImplicativeOrtholattice.bCompl_imp_bCompl_imp_bCompl_right`,
  `ImplicativeOrtholattice.imp_imp_bCompl_eq`.
- `\label{iol-30-10}`: `InvolutiveBEAlgebra.isIAbsI_iff_bCompl_imp_bCompl`,
  `InvolutiveBEAlgebra.isImplicative_iff_isIG_and_isIAbsI`,
  `InvolutiveBEAlgebra.isImplicative_iff_isPImpl_and_isIAbsI`,
  `InvolutiveBEAlgebra.isIG_and_isIAbsI_iff_isPImpl_and_isIAbsI`,
  `InvolutiveBEAlgebra.isImplicative_tfae`.
- `\label{iol-30-20}`: `InvolutiveBEAlgebra.isImplicative_iff_isPImpl_of_satisfiesQW1`,
  `PreWajsbergAlgebra.isImplicative_iff_isPImpl`, `ImplicativeOrtholattice.ofPreWajsbergOfIsPImpl`.
- `\label{gioml-90-10}`: `InvolutiveBEAlgebra.isImplicative_of_satisfiesQW1_of_isIG`,
  `PreWajsbergAlgebra.isImplicative_of_isIG`, `ImplicativeOrtholattice.ofSatisfiesQW1OfIsIG`,
  `ImplicativeOrthosoftlattice.toImplicativeOrtholatticeOfSatisfiesQW1`,
  `PreWajsbergAlgebra.toImplicativeOrtholatticeOfIsIG`.
- `\label{iol-40}`: `ImplicativeOrtholattice`, `ImplicativeOrtholattice.toImplicativeBEAlgebra`.
- `\label{iol-50}`: `Ortholattice.toImplicativeOrtholattice`,
  `ImplicativeOrtholattice.toOrtholattice`, `ImplicativeOrtholattice.equivOrtholattice`.
- `\label{iol-90}`: `ImplicativeOrthosoftlattice`, `ImplicativeOrthowidelattice`.
- `\label{iol-100}`: `InvolutiveBEAlgebra.isIG_iff_odot_self`,
  `InvolutiveBEAlgebra.isIG_iff_mOdot_self`, `InvolutiveBEAlgebra.isIAbsI_iff_odot_oplus_oplus`,
  `InvolutiveBEAlgebra.isIAbsI_iff_mPAbsI`, `ImplicativeOrthosoftlattice.equivOrthosoftlattice`,
  `ImplicativeOrthowidelattice.equivOrthowidelattice`.
- `\label{iol-110}`: `ImplicativeOrtholattice.ofSoftAndWide`,
  `ImplicativeOrtholattice.equivSoftAndWide`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_12845

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- An *implicative BE algebra* is a BE algebra $(X, \to, 1)$ satisfying `(Impl)`:
$(x \to y) \to x = x$ for all $x, y \in X$. -/
class ImplicativeBEAlgebra (X : Type*) extends BEAlgebra X where
  /-- Implicativity axiom `(Impl)`: $(x \to y) \to x = x$. -/
  imp_imp_eq_left (x y : X) : BEAlgebra.imp (BEAlgebra.imp x y) x = x

attribute [simp, grind =] ImplicativeBEAlgebra.imp_imp_eq_left

namespace BEAlgebra

/-- Axiom `(Impl)` on a BE algebra: $(x \to y) \to x = x$ for all $x, y \in X$. -/
def IsImplicative (X : Type*) [BEAlgebra X] : Prop := ∀ x y : X, imp (imp x y) x = x

/-- Definitional unfolding of `BEAlgebra.IsImplicative`. -/
lemma isImplicative_def (X : Type*) [BEAlgebra X] :
    IsImplicative X = (∀ x y : X, imp (imp x y) x = x) := rfl

@[simp, grind =] lemma isImplicative_iff {X : Type*} [BEAlgebra X] :
    IsImplicative X ↔ ∀ x y : X, imp (imp x y) x = x := Iff.rfl

end BEAlgebra

namespace ImplicativeBEAlgebra

/-- Extensionality for `ImplicativeBEAlgebra` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact BEAlgebra.ext h1 himp

/-- Construct an `ImplicativeBEAlgebra` from a `BEAlgebra` satisfying `BEAlgebra.IsImplicative`. -/
@[instance_reducible] def ofIsImplicative {X : Type*} [BEAlgebra X]
    (h : BEAlgebra.IsImplicative X) : ImplicativeBEAlgebra X where
  imp_imp_eq_left := BEAlgebra.isImplicative_iff.1 h

/-- Every `ImplicativeBEAlgebra` satisfies `BEAlgebra.IsImplicative`. -/
lemma isImplicative (X : Type*) [ImplicativeBEAlgebra X] : BEAlgebra.IsImplicative X :=
  BEAlgebra.isImplicative_iff.2 imp_imp_eq_left

end ImplicativeBEAlgebra

namespace InvolutiveBEAlgebra

section Defs

variable (X : Type*) [InvolutiveBEAlgebra X]

/-- Axiom `(iG)` in an involutive BE algebra: $x^* \to x = x$ for all $x \in X$. -/
def IsIG : Prop := ∀ x : X, imp (bCompl x) x = x
/-- Definitional unfolding of `InvolutiveBEAlgebra.IsIG`. -/
lemma isIG_def : IsIG X = (∀ x : X, imp (bCompl x) x = x) := rfl

/-- Axiom `(Iabs-i)` in an involutive BE algebra: $(x \to (x \to y)) \to x = x$. -/
def IsIAbsI : Prop := ∀ x y : X, imp (imp x (imp x y)) x = x
/-- Definitional unfolding of `InvolutiveBEAlgebra.IsIAbsI`. -/
lemma isIAbsI_def : IsIAbsI X = (∀ x y : X, imp (imp x (imp x y)) x = x) := rfl

/-- Axiom `(Pimpl)` in an involutive BE algebra: $x \to (x \to y) = x \to y$. -/
def IsPImpl : Prop := ∀ x y : X, imp x (imp x y) = imp x y
/-- Definitional unfolding of `InvolutiveBEAlgebra.IsPImpl`. -/
lemma isPImpl_def : IsPImpl X = (∀ x y : X, imp x (imp x y) = imp x y) := rfl

variable {X}
@[simp, grind =] lemma isIG_iff : IsIG X ↔ ∀ x : X, imp (bCompl x) x = x := Iff.rfl
@[simp, grind =] lemma isIAbsI_iff : IsIAbsI X ↔ ∀ x y : X, imp (imp x (imp x y)) x = x := Iff.rfl
@[simp, grind =] lemma isPImpl_iff : IsPImpl X ↔ ∀ x y : X, imp x (imp x y) = imp x y := Iff.rfl

/-- In any involutive BE algebra, `(iG)` ($x^* \to x = x$) is equivalent to $x \to x^* = x^*$. -/
theorem isIG_iff_imp_bCompl_self : IsIG X ↔ ∀ x : X, imp x (bCompl x) = bCompl x := by
  rw [isIG_iff]
  exact ⟨fun h x ↦ by simpa only [bCompl_bCompl] using h (bCompl x),
    fun h x ↦ by simpa only [bCompl_bCompl] using h (bCompl x)⟩

/-- Equivalence of `(Iabs-i)` with `(Iabs-i')`: $((x \to x^*)^* \to y) \to x = x$. -/
theorem isIAbsI_iff_bCompl_imp_bCompl :
    IsIAbsI X ↔ ∀ x y : X, imp (imp (bCompl (imp x (bCompl x))) y) x = x := by
  rw [isIAbsI_iff]
  constructor <;> intro h x y <;> simpa only [← imp_imp_eq_bCompl_imp_bCompl_imp] using h x y

/-- Every implicative involutive BE algebra satisfies `(iG)`. -/
theorem isIG_of_isImplicative (h : BEAlgebra.IsImplicative X) : IsIG X := by
  rw [isIG_iff]; intro x; rw [bCompl_def]; exact (BEAlgebra.isImplicative_iff.1 h) x 0

/-- Every involutive BE algebra satisfying `(iG)` also satisfies `(Pimpl)`. -/
theorem isPImpl_of_isIG (h : IsIG X) : IsPImpl X := by
  have hig := isIG_iff_imp_bCompl_self.1 h
  rw [isPImpl_iff]; intro x y
  rw [← bCompl_imp_bCompl y x, imp_left_comm, hig x]

/-- Every implicative involutive BE algebra satisfies `(Pimpl)`. -/
theorem isPImpl_of_isImplicative (h : BEAlgebra.IsImplicative X) : IsPImpl X :=
  isPImpl_of_isIG (isIG_of_isImplicative h)

/-- Every implicative involutive BE algebra satisfies `(Iabs-i)`. -/
theorem isIAbsI_of_isImplicative (h : BEAlgebra.IsImplicative X) : IsIAbsI X := by
  have hig := isIG_iff_imp_bCompl_self.1 (isIG_of_isImplicative h)
  rw [isIAbsI_iff_bCompl_imp_bCompl]; intro x y
  rw [hig x, bCompl_bCompl]; exact (BEAlgebra.isImplicative_iff.1 h) x y

/-- In an involutive BE algebra, `(Impl)` is equivalent to `(iG) ∧ (Iabs-i)`. -/
theorem isImplicative_iff_isIG_and_isIAbsI : BEAlgebra.IsImplicative X ↔ IsIG X ∧ IsIAbsI X := by
  refine ⟨fun h ↦ ⟨isIG_of_isImplicative h, isIAbsI_of_isImplicative h⟩, fun ⟨hig, hiabs⟩ ↦ ?_⟩
  rw [BEAlgebra.isImplicative_iff]; intro x y
  have h := (isIAbsI_iff_bCompl_imp_bCompl.1 hiabs) x y
  rwa [(isIG_iff_imp_bCompl_self.1 hig) x, bCompl_bCompl] at h

/-- In an involutive BE algebra, `(Impl)` is equivalent to `(Pimpl) ∧ (Iabs-i)`. -/
theorem isImplicative_iff_isPImpl_and_isIAbsI :
    BEAlgebra.IsImplicative X ↔ IsPImpl X ∧ IsIAbsI X := by
  refine ⟨fun h ↦ ⟨isPImpl_of_isImplicative h, isIAbsI_of_isImplicative h⟩, fun ⟨hp, hiabs⟩ ↦ ?_⟩
  rw [BEAlgebra.isImplicative_iff]; intro x y
  rw [← (isPImpl_iff.1 hp) x y, (isIAbsI_iff.1 hiabs) x y]

/-- In an involutive BE algebra, `(iG) ∧ (Iabs-i)` is equivalent to `(Pimpl) ∧ (Iabs-i)`. -/
theorem isIG_and_isIAbsI_iff_isPImpl_and_isIAbsI : IsIG X ∧ IsIAbsI X ↔ IsPImpl X ∧ IsIAbsI X :=
  isImplicative_iff_isIG_and_isIAbsI.symm.trans isImplicative_iff_isPImpl_and_isIAbsI

variable (X) in
/-- Three-way equivalence `(Impl) ↔ (iG) ∧ (Iabs-i) ↔ (Pimpl) ∧ (Iabs-i)` in an involutive BE
algebra. -/
theorem isImplicative_tfae :
    List.TFAE [BEAlgebra.IsImplicative X, IsIG X ∧ IsIAbsI X, IsPImpl X ∧ IsIAbsI X] := by
  tfae_have 1 ↔ 2 := isImplicative_iff_isIG_and_isIAbsI
  tfae_have 1 ↔ 3 := isImplicative_iff_isPImpl_and_isIAbsI
  tfae_finish

/-- Under `(QW₁)`, axioms `(Impl)` and `(Pimpl)` are equivalent in an involutive BE algebra. -/
theorem isImplicative_iff_isPImpl_of_satisfiesQW1 (hqw : SatisfiesQW1 X) :
    BEAlgebra.IsImplicative X ↔ IsPImpl X := by
  refine ⟨isPImpl_of_isImplicative, fun hp ↦ ?_⟩
  rw [BEAlgebra.isImplicative_iff]; intro x y
  have hcap : cap (bCompl x) (bCompl (imp x y)) = 0 := by
    rw [cap_eq_bCompl_cup_bCompl, bCompl_bCompl, bCompl_bCompl, cup_def, (isPImpl_iff.1 hp) x y,
      BEAlgebra.imp_self, bCompl_one]
  rw [← bCompl_imp_bCompl x (imp x y), ← (satisfiesQW1_iff.1 hqw) _ _, hcap, ← bCompl_def,
    bCompl_bCompl]

/-- Any involutive BE algebra satisfying `(QW₁)` and `(iG)` is implicative. -/
theorem isImplicative_of_satisfiesQW1_of_isIG (hqw : SatisfiesQW1 X) (hig : IsIG X) :
    BEAlgebra.IsImplicative X :=
  (isImplicative_iff_isPImpl_of_satisfiesQW1 hqw).2 (isPImpl_of_isIG hig)

/-- In any involutive BE algebra, `(iG)` is equivalent to `(G)` ($x \odot x = x$). -/
theorem isIG_iff_odot_self : IsIG X ↔ ∀ x : X, odot x x = x := by
  rw [isIG_iff_imp_bCompl_self]
  refine ⟨fun h x ↦ by rw [odot_def, h x, bCompl_bCompl], fun h x ↦ ?_⟩
  rw [← bCompl_bCompl (imp x (bCompl x)), ← odot_def, h x]

/-- Identity expressing $x \odot ((x \oplus x) \oplus y)$ via implication in an involutive BE
algebra. -/
theorem odot_oplus_oplus_eq (x y : X) :
    odot x (oplus (oplus x x) y) =
      bCompl (imp (imp (bCompl x) (imp (bCompl x) y)) (bCompl x)) := by
  rw [odot_def, oplus_def, oplus_def, bCompl_imp_imp, imp_bCompl_comm]

/-- In any involutive BE algebra, `(Iabs-i)` is equivalent to `(m-Pabs-i)`
($x \odot ((x \oplus x) \oplus y) = x$). -/
theorem isIAbsI_iff_odot_oplus_oplus :
    IsIAbsI X ↔ ∀ x y : X, odot x (oplus (oplus x x) y) = x := by
  rw [isIAbsI_iff]
  refine ⟨fun h x y ↦ by rw [odot_oplus_oplus_eq, h (bCompl x) y, bCompl_bCompl], fun h x y ↦ ?_⟩
  have hx := congrArg bCompl (h (bCompl x) y)
  rwa [odot_oplus_oplus_eq, bCompl_bCompl, bCompl_bCompl] at hx

end Defs

/-- Equivalence of `(iG)` with `(G)` ($x \odot x = x$) across $\Phi$ into
`InvolutiveLeftMBEAlgebra`. -/
theorem isIG_iff_mOdot_self {X : Type*} (A : InvolutiveBEAlgebra X) :
    @IsIG X A ↔
      ∀ x : X, @LeftMBEAlgebra.mOdot X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x x = x := by
  let : InvolutiveBEAlgebra X := A
  simp only [toInvolutiveLeftMBEAlgebra_mOdot]; exact isIG_iff_odot_self

/-- Equivalence of `(Iabs-i)` with `(m-Pabs-i)` ($x \odot ((x \oplus x) \oplus y) = x$) across
$\Phi$ into `InvolutiveLeftMBEAlgebra`. -/
theorem isIAbsI_iff_mPAbsI {X : Type*} (A : InvolutiveBEAlgebra X) :
    @IsIAbsI X A ↔
      ∀ x y : X, @LeftMBEAlgebra.mOdot X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x
        (@LeftMBEAlgebra.mOplus X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra
          (@LeftMBEAlgebra.mOplus X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x x) y) = x := by
  let : InvolutiveBEAlgebra X := A
  simp only [toInvolutiveLeftMBEAlgebra_mOdot, toInvolutiveLeftMBEAlgebra_mOplus]
  exact isIAbsI_iff_odot_oplus_oplus

section OrthoOps

variable {X : Type*} (bot top : X) (inf : X → X → X) (compl : X → X)
  (inf_comm : ∀ x y, inf x y = inf y x) (inf_assoc : ∀ x y z, inf (inf x y) z = inf x (inf y z))
  (top_inf : ∀ x, inf top x = x) (bot_inf : ∀ x, inf bot x = bot)
  (inf_compl : ∀ x, inf x (compl x) = bot) (compl_compl : ∀ x, compl (compl x) = x)
  (compl_bot : compl bot = top)

/-- Construct an `InvolutiveBEAlgebra` from constants `bot`, `top`, commutative associative meet
`inf`, and involutive complement `compl` via $x \to y := (x \sqcap y^c)^c$, $1 := \top$,
$0 := \bot$. -/
@[instance_reducible] def ofOrthoOps : InvolutiveBEAlgebra X :=
  let bnd : BoundedBEAlgebra X :=
    { toOne := ⟨top⟩, toZero := ⟨bot⟩
      le x y := compl (inf x (compl y)) = top, imp x y := compl (inf x (compl y))
      imp_self x := by change compl (inf x (compl x)) = top; rw [inf_compl, compl_bot]
      imp_one x := by
        change compl (inf x (compl top)) = top
        have hct : compl top = bot := by rw [← compl_bot, compl_compl]
        rw [hct, inf_comm, bot_inf, compl_bot]
      one_imp x := by change compl (inf top (compl x)) = x; rw [top_inf, compl_compl]
      imp_left_comm x y z := by rw [compl_compl, compl_compl, ← inf_assoc, inf_comm x y, inf_assoc]
      le_iff_imp_eq_one _ _ := Iff.rfl
      zero_le x := by change compl (inf bot (compl x)) = top; rw [bot_inf, compl_bot] }
  { toBoundedBEAlgebra := bnd
    bCompl_bCompl x := by
      rw [@bCompl_def X bnd, @bCompl_def X bnd]
      change compl (inf (compl (inf x (compl bot))) (compl bot)) = x
      rw [compl_bot, inf_comm x top, top_inf, inf_comm (compl x) top, top_inf, compl_compl] }

private lemma ofOrthoOps_bCompl (x : X) :
    @bCompl X (ofOrthoOps bot top inf compl inf_comm inf_assoc top_inf bot_inf inf_compl
      compl_compl compl_bot).toBoundedBEAlgebra x = compl x := by
  let I := ofOrthoOps bot top inf compl inf_comm inf_assoc top_inf bot_inf inf_compl
    compl_compl compl_bot
  rw [@bCompl_def X I.toBoundedBEAlgebra]; change compl (inf x (compl bot)) = compl x
  rw [compl_bot, inf_comm, top_inf]

private lemma ofOrthoOps_odot (x y : X) :
    @odot X (ofOrthoOps bot top inf compl inf_comm inf_assoc top_inf bot_inf inf_compl
      compl_compl compl_bot) x y = inf x y := by
  let I := ofOrthoOps bot top inf compl inf_comm inf_assoc top_inf bot_inf inf_compl
    compl_compl compl_bot
  rw [@odot_def X I, ofOrthoOps_bCompl, ofOrthoOps_bCompl]
  change compl (compl (inf x (compl (compl y)))) = inf x y; rw [compl_compl, compl_compl]

end OrthoOps

end InvolutiveBEAlgebra

open InvolutiveBEAlgebra

/-- An *implicative-ortholattice* (`IOL`) is an implicative involutive BE algebra $(X, \to, ^*, 1)$,
satisfying `(Impl)`: $(x \to y) \to x = x$. -/
class ImplicativeOrtholattice (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Implicativity axiom `(Impl)`: $(x \to y) \to x = x$. -/
  imp_imp_eq_left (x y : X) : BEAlgebra.imp (BEAlgebra.imp x y) x = x

/-- An *implicative-orthosoftlattice* (`IOSL`) is an involutive BE algebra satisfying `(iG)`:
$x^* \to x = x$. -/
class ImplicativeOrthosoftlattice (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(iG)`: $x^* \to x = x$. -/
  bCompl_imp_self (x : X) : BEAlgebra.imp (BoundedBEAlgebra.bCompl x) x = x

/-- An *implicative-orthowidelattice* (`IOWL`) is an involutive BE algebra satisfying `(Iabs-i)`:
$(x \to (x \to y)) \to x = x$. -/
class ImplicativeOrthowidelattice (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(Iabs-i)`: $(x \to (x \to y)) \to x = x$. -/
  imp_imp_imp_self (x y : X) : BEAlgebra.imp (BEAlgebra.imp x (BEAlgebra.imp x y)) x = x

attribute [simp, grind =]
  ImplicativeOrthosoftlattice.bCompl_imp_self
  ImplicativeOrthowidelattice.imp_imp_imp_self

namespace ImplicativeOrthosoftlattice

section Laws
variable {X : Type*} [ImplicativeOrthosoftlattice X]

/-- Every `ImplicativeOrthosoftlattice` satisfies `IsIG`. -/
lemma isIG : IsIG X := isIG_iff.2 bCompl_imp_self
/-- Equivalent form of `(iG)` in an implicative-orthosoftlattice: $x \to x^* = x^*$. -/
@[simp, grind =] theorem imp_bCompl_self (x : X) : imp x (bCompl x) = bCompl x :=
  (isIG_iff_imp_bCompl_self.1 isIG) x
/-- Every `ImplicativeOrthosoftlattice` satisfies `(Pimpl)`. -/
lemma isPImpl : IsPImpl X := isPImpl_of_isIG isIG
/-- Contraction `(Pimpl)` in an implicative-orthosoftlattice: $x \to (x \to y) = x \to y$. -/
@[simp, grind =] theorem imp_imp_same (x y : X) : imp x (imp x y) = imp x y :=
  (isPImpl_iff.1 isPImpl) x y
/-- Idempotence of $\odot$ in an implicative-orthosoftlattice: $x \odot x = x$. -/
@[simp, grind =] theorem odot_self (x : X) : odot x x = x := by
  rw [odot_def, imp_bCompl_self, bCompl_bCompl]
/-- Idempotence of $\oplus$ in an implicative-orthosoftlattice: $x \oplus x = x$. -/
@[simp, grind =] theorem oplus_self (x : X) : oplus x x = x := by rw [oplus_def, bCompl_imp_self]
end Laws

variable {X : Type*}

/-- Extensionality for `ImplicativeOrthosoftlattice` instances on the same carrier `X`. -/
@[ext] theorem ext {A B : ImplicativeOrthosoftlattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Construct an `ImplicativeOrthosoftlattice` from `[InvolutiveBEAlgebra X]` and `IsIG X`. -/
@[instance_reducible] def ofIsIG [InvolutiveBEAlgebra X] (h : IsIG X) :
    ImplicativeOrthosoftlattice X where bCompl_imp_self := isIG_iff.1 h

/-- Construct an `ImplicativeOrthosoftlattice` from $x \to x^* = x^*$ for all $x \in X$. -/
@[instance_reducible] def ofImpBComplSelf [InvolutiveBEAlgebra X]
    (h : ∀ x : X, imp x (bCompl x) = bCompl x) : ImplicativeOrthosoftlattice X :=
  ofIsIG (isIG_iff_imp_bCompl_self.2 h)

/-- Associates an `Orthosoftlattice` to an `ImplicativeOrthosoftlattice` via
$x \sqcap y := x \odot y$, $x \sqcup y := x \oplus y$, $\top := 1$, $\bot := 0$, $x^c := x^*$. -/
@[instance_reducible] def toOrthosoftlattice (A : ImplicativeOrthosoftlattice X) :
    Orthosoftlattice X :=
  let : ImplicativeOrthosoftlattice X := A
  { min := odot, max := oplus, bot := 0, top := 1, compl := bCompl
    inf_idem := odot_self, sup_idem := oplus_self, inf_comm := odot_comm, sup_comm := oplus_comm
    inf_assoc := odot_assoc, sup_assoc := oplus_assoc, top_inf := one_odot, bot_sup := zero_oplus
    compl_compl := bCompl_bCompl
    compl_sup x y := by rw [oplus_eq_bCompl_odot, bCompl_bCompl]
    compl_inf x y := by rw [oplus_eq_bCompl_odot, bCompl_bCompl, bCompl_bCompl]
    inf_compl_eq_bot := odot_bCompl_self, sup_compl_eq_top := oplus_bCompl_self }

@[simp] lemma toOrthosoftlattice_top (A : ImplicativeOrthosoftlattice X) :
    @Top.top X A.toOrthosoftlattice.toTop = @One.one X A.toOne := rfl
@[simp] lemma toOrthosoftlattice_bot (A : ImplicativeOrthosoftlattice X) :
    @Bot.bot X A.toOrthosoftlattice.toBot = @Zero.zero X A.toZero := rfl
@[simp] lemma toOrthosoftlattice_inf (A : ImplicativeOrthosoftlattice X) (x y : X) :
    @Min.min X A.toOrthosoftlattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthosoftlattice_sup (A : ImplicativeOrthosoftlattice X) (x y : X) :
    @Max.max X A.toOrthosoftlattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthosoftlattice_compl (A : ImplicativeOrthosoftlattice X) (x : X) :
    @Compl.compl X A.toOrthosoftlattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := rfl

end ImplicativeOrthosoftlattice

namespace ImplicativeOrthowidelattice

section Laws
variable {X : Type*} [ImplicativeOrthowidelattice X]

/-- Every `ImplicativeOrthowidelattice` satisfies `IsIAbsI`. -/
lemma isIAbsI : IsIAbsI X := isIAbsI_iff.2 imp_imp_imp_self
/-- Equivalent `(Iabs-i')` identity: $((x \to x^*)^* \to y) \to x = x$. -/
theorem imp_bCompl_imp_bCompl_self (x y : X) :
    imp (imp (bCompl (imp x (bCompl x))) y) x = x :=
  (isIAbsI_iff_bCompl_imp_bCompl.1 isIAbsI) x y
/-- Independent meet absorption $x \odot ((x \oplus x) \oplus y) = x$. -/
@[simp, grind =] theorem odot_oplus_oplus_self (x y : X) : odot x (oplus (oplus x x) y) = x :=
  (isIAbsI_iff_odot_oplus_oplus.1 isIAbsI) x y
/-- Independent join absorption $x \oplus ((x \odot x) \odot y) = x$. -/
@[simp, grind =] theorem oplus_odot_odot_self (x y : X) : oplus x (odot (odot x x) y) = x := by
  apply bCompl_injective
  simpa only [oplus_eq_bCompl_odot, bCompl_bCompl] using odot_oplus_oplus_self (bCompl x) (bCompl y)
end Laws

variable {X : Type*}

/-- Extensionality for `ImplicativeOrthowidelattice` instances on the same carrier `X`. -/
@[ext] theorem ext {A B : ImplicativeOrthowidelattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Construct an `ImplicativeOrthowidelattice` from `[InvolutiveBEAlgebra X]` and `IsIAbsI X`. -/
@[instance_reducible] def ofIsIAbsI [InvolutiveBEAlgebra X] (h : IsIAbsI X) :
    ImplicativeOrthowidelattice X where imp_imp_imp_self := isIAbsI_iff.1 h

/-- Associates an `Orthowidelattice` to an `ImplicativeOrthowidelattice` via
$x \sqcap y := x \odot y$, $x \sqcup y := x \oplus y$, $\top := 1$, $\bot := 0$, $x^c := x^*$. -/
@[instance_reducible] def toOrthowidelattice (A : ImplicativeOrthowidelattice X) :
    Orthowidelattice X :=
  let : ImplicativeOrthowidelattice X := A
  { min := odot, max := oplus, bot := 0, top := 1, compl := bCompl
    inf_comm := odot_comm, sup_comm := oplus_comm, inf_assoc := odot_assoc, sup_assoc := oplus_assoc
    inf_sup_sup_self := odot_oplus_oplus_self, sup_inf_inf_self := oplus_odot_odot_self
    top_inf := one_odot, bot_sup := zero_oplus, compl_compl := bCompl_bCompl
    compl_sup x y := by rw [oplus_eq_bCompl_odot, bCompl_bCompl]
    compl_inf x y := by rw [oplus_eq_bCompl_odot, bCompl_bCompl, bCompl_bCompl]
    inf_compl_eq_bot := odot_bCompl_self, sup_compl_eq_top := oplus_bCompl_self }

@[simp] lemma toOrthowidelattice_top (A : ImplicativeOrthowidelattice X) :
    @Top.top X A.toOrthowidelattice.toTop = @One.one X A.toOne := rfl
@[simp] lemma toOrthowidelattice_bot (A : ImplicativeOrthowidelattice X) :
    @Bot.bot X A.toOrthowidelattice.toBot = @Zero.zero X A.toZero := rfl
@[simp] lemma toOrthowidelattice_inf (A : ImplicativeOrthowidelattice X) (x y : X) :
    @Min.min X A.toOrthowidelattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthowidelattice_sup (A : ImplicativeOrthowidelattice X) (x y : X) :
    @Max.max X A.toOrthowidelattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthowidelattice_compl (A : ImplicativeOrthowidelattice X) (x : X) :
    @Compl.compl X A.toOrthowidelattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := rfl

end ImplicativeOrthowidelattice

namespace ImplicativeOrtholattice

/-- Extensionality for `ImplicativeOrtholattice` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeOrtholattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Every `ImplicativeOrtholattice` is an `ImplicativeBEAlgebra` with the same `BEAlgebra`. -/
instance (priority := 100) toImplicativeBEAlgebra {X : Type*} [ImplicativeOrtholattice X] :
    ImplicativeBEAlgebra X where imp_imp_eq_left := ImplicativeOrtholattice.imp_imp_eq_left

/-- Construct an `ImplicativeOrtholattice` from `[InvolutiveBEAlgebra X]` and `IsImplicative X`. -/
@[instance_reducible] def ofIsImplicative {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsImplicative X) : ImplicativeOrtholattice X where
  imp_imp_eq_left := BEAlgebra.isImplicative_iff.1 h

/-- Every `ImplicativeOrtholattice` satisfies `BEAlgebra.IsImplicative`. -/
lemma isImplicative (X : Type*) [ImplicativeOrtholattice X] : BEAlgebra.IsImplicative X :=
  ImplicativeBEAlgebra.isImplicative X

/-- Every `ImplicativeOrtholattice` is an `ImplicativeOrthosoftlattice`. -/
instance (priority := 100) toImplicativeOrthosoftlattice {X : Type*} [ImplicativeOrtholattice X] :
    ImplicativeOrthosoftlattice X where
  bCompl_imp_self := isIG_iff.1 (isIG_of_isImplicative (isImplicative X))

/-- Every `ImplicativeOrtholattice` is an `ImplicativeOrthowidelattice`. -/
instance (priority := 100) toImplicativeOrthowidelattice {X : Type*} [ImplicativeOrtholattice X] :
    ImplicativeOrthowidelattice X where
  imp_imp_imp_self := isIAbsI_iff.1 (isIAbsI_of_isImplicative (isImplicative X))

section Laws
variable {X : Type*} [ImplicativeOrtholattice X]

/-- Axiom `(iG)` in an implicative-ortholattice: $x^* \to x = x$. -/
theorem bCompl_imp_self (x : X) : imp (bCompl x) x = x :=
  ImplicativeOrthosoftlattice.bCompl_imp_self x
/-- Dual form of `(iG)` in an implicative-ortholattice: $x \to x^* = x^*$. -/
theorem imp_bCompl_self (x : X) : imp x (bCompl x) = bCompl x :=
  ImplicativeOrthosoftlattice.imp_bCompl_self x
/-- Axiom `(Iabs-i)` in an implicative-ortholattice: $(x \to (x \to y)) \to x = x$. -/
theorem imp_imp_imp_self (x y : X) : imp (imp x (imp x y)) x = x :=
  ImplicativeOrthowidelattice.imp_imp_imp_self x y
/-- Axiom `(Pimpl)` in an implicative-ortholattice: $x \to (x \to y) = x \to y$. -/
theorem imp_imp_same (x y : X) : imp x (imp x y) = imp x y :=
  ImplicativeOrthosoftlattice.imp_imp_same x y

/-- In an implicative-ortholattice, $x \to (y \to x)^* = x^*$. -/
@[simp, grind =] theorem imp_bCompl_imp_self (x y : X) : imp x (bCompl (imp y x)) = bCompl x := by
  calc imp x (bCompl (imp y x))
      = imp (bCompl (bCompl x)) (bCompl (imp y x)) := by rw [bCompl_bCompl]
    _ = imp (imp (bCompl x) (bCompl y)) (bCompl x) := by rw [bCompl_imp_bCompl, bCompl_imp_bCompl]
    _ = bCompl x := ImplicativeBEAlgebra.imp_imp_eq_left _ _
/-- In an implicative-ortholattice, $(y \to x^*) \to x = x$. -/
@[simp, grind =] theorem imp_imp_bCompl_self (x y : X) : imp (imp y (bCompl x)) x = x := by
  rw [← bCompl_imp_bCompl x (imp y (bCompl x)), imp_bCompl_imp_self, bCompl_bCompl]
/-- In an implicative-ortholattice, $(x \to (x^* \to y)^*)^* = x$. -/
@[simp, grind =] theorem bCompl_imp_bCompl_imp_bCompl (x y : X) :
    bCompl (imp x (bCompl (imp (bCompl x) y))) = x := by
  rw [imp_bCompl_comm, ImplicativeBEAlgebra.imp_imp_eq_left, bCompl_bCompl]
/-- In an implicative-ortholattice, $x^* \to (x \to y^*)^* = x$. -/
@[simp, grind =] theorem bCompl_imp_bCompl_imp_bCompl_right (x y : X) :
    imp (bCompl x) (bCompl (imp x (bCompl y))) = x := by
  rw [bCompl_imp_bCompl, ImplicativeBEAlgebra.imp_imp_eq_left]
/-- In an implicative-ortholattice, $x \to (y \to x^*) = y \to x^*$. -/
@[simp, grind =] theorem imp_imp_bCompl_eq (x y : X) :
    imp x (imp y (bCompl x)) = imp y (bCompl x) := by rw [imp_left_comm, imp_bCompl_self]
/-- Meet absorption $x \odot (x \oplus y) = x$ in an implicative-ortholattice. -/
@[simp, grind =] theorem odot_oplus_self (x y : X) : odot x (oplus x y) = x := by
  rw [odot_def, oplus_def, bCompl_imp_bCompl_imp_bCompl]
/-- Join absorption $x \oplus (x \odot y) = x$ in an implicative-ortholattice. -/
@[simp, grind =] theorem oplus_odot_self (x y : X) : oplus x (odot x y) = x := by
  rw [oplus_def, odot_def, bCompl_imp_bCompl_imp_bCompl_right]
end Laws

/-- Construct an `ImplicativeOrtholattice` from a `PreWajsbergAlgebra` satisfying `IsPImpl`. -/
@[instance_reducible] def ofPreWajsbergOfIsPImpl {X : Type*} [PreWajsbergAlgebra X]
    (hp : IsPImpl X) : ImplicativeOrtholattice X :=
  ofIsImplicative ((isImplicative_iff_isPImpl_of_satisfiesQW1 PreWajsbergAlgebra.satisfiesQW1).2 hp)

/-- Construct an `ImplicativeOrtholattice` from `[InvolutiveBEAlgebra X]` satisfying `(QW₁)` and
`(iG)`. -/
@[instance_reducible] def ofSatisfiesQW1OfIsIG {X : Type*} [InvolutiveBEAlgebra X]
    (hqw : SatisfiesQW1 X) (hig : IsIG X) : ImplicativeOrtholattice X :=
  ofIsImplicative (isImplicative_of_satisfiesQW1_of_isIG hqw hig)

/-- Construct an `ImplicativeOrtholattice` from compatible `ImplicativeOrthosoftlattice` and
`ImplicativeOrthowidelattice` structures. -/
@[instance_reducible] def ofSoftAndWide {X : Type*} (S : ImplicativeOrthosoftlattice X)
    (W : ImplicativeOrthowidelattice X) (h : S.toInvolutiveBEAlgebra = W.toInvolutiveBEAlgebra) :
    ImplicativeOrtholattice X :=
  let base := S.toInvolutiveBEAlgebra
  have hig : @IsIG X base := @ImplicativeOrthosoftlattice.isIG X S
  have hiabs : @IsIAbsI X base := by
    rw [@isIAbsI_iff X base]; intro x y; have hw := W.imp_imp_imp_self x y; rwa [← h] at hw
  @ofIsImplicative X base ((@isImplicative_iff_isIG_and_isIAbsI X base).2 ⟨hig, hiabs⟩)

/-- Bundled class-intersection equivalence $\mathbf{IOL} = \mathbf{IOSL} \cap \mathbf{IOWL}$. -/
def equivSoftAndWide (X : Type*) :
    ImplicativeOrtholattice X ≃
      { P : ImplicativeOrthosoftlattice X × ImplicativeOrthowidelattice X //
        P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra } where
  toFun A := ⟨(@toImplicativeOrthosoftlattice X A, @toImplicativeOrthowidelattice X A), rfl⟩
  invFun P := ofSoftAndWide P.1.1 P.1.2 P.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv P := by
    rcases P with ⟨⟨S, W⟩, h⟩; apply Subtype.ext; apply Prod.ext
    · exact ImplicativeOrthosoftlattice.ext rfl rfl fun _ _ ↦ rfl
    · exact ImplicativeOrthowidelattice.ext (congrArg (fun I ↦ @One.one X I.toOne) h)
        (congrArg (fun I ↦ @Zero.zero X I.toZero) h)
        (fun x y ↦ congrArg (fun I ↦ @imp X I.toBEAlgebra x y) h)

@[simp] lemma equivSoftAndWide_apply_fst {X : Type*} (A : ImplicativeOrtholattice X) :
    (equivSoftAndWide X A).1.1 = @toImplicativeOrthosoftlattice X A := rfl
@[simp] lemma equivSoftAndWide_apply_snd {X : Type*} (A : ImplicativeOrtholattice X) :
    (equivSoftAndWide X A).1.2 = @toImplicativeOrthowidelattice X A := rfl
@[simp] lemma equivSoftAndWide_symm_apply {X : Type*}
    (P : { P : ImplicativeOrthosoftlattice X × ImplicativeOrthowidelattice X //
      P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra }) :
    (equivSoftAndWide X).symm P = ofSoftAndWide P.1.1 P.1.2 P.2 := rfl

/-- Transformation $\psi$: associates to an implicative-ortholattice $(X, \to, ^*, 1)$ an
ortholattice with $\top := 1$, $\bot := 0 = 1^*$, meet $x \sqcap y := (x \to y^*)^* = x \odot y$,
join $x \sqcup y := x^* \to y = x \oplus y$, and orthocomplement $x^c := x^*$. -/
@[instance_reducible] def toOrtholattice {X : Type*} (A : ImplicativeOrtholattice X) :
    Ortholattice X :=
  let : ImplicativeOrtholattice X := A
  let lat : Lattice X := Lattice.ofAlgebraic odot oplus odot_comm oplus_comm odot_assoc
    oplus_assoc odot_oplus_self oplus_odot_self
  let bnd : @BoundedOrder X lat.toLE := @BoundedOrder.ofAlgebraic X lat 0 1 one_odot zero_oplus
  let comp : Compl X := ⟨bCompl⟩
  have hdm : ∀ x y : X, bCompl (oplus x y) = odot (bCompl x) (bCompl y) := fun x y ↦ by
    rw [oplus_eq_bCompl_odot, bCompl_bCompl]
  @Ortholattice.ofOneDeMorgan X lat bnd comp bCompl_bCompl hdm odot_bCompl_self oplus_bCompl_self

@[simp] lemma toOrtholattice_top {X : Type*} (A : ImplicativeOrtholattice X) :
    @Top.top X A.toOrtholattice.toTop = @One.one X A.toOne := rfl
@[simp] lemma toOrtholattice_bot {X : Type*} (A : ImplicativeOrtholattice X) :
    @Bot.bot X A.toOrtholattice.toBot = @Zero.zero X A.toZero := rfl
@[simp] lemma toOrtholattice_inf {X : Type*} (A : ImplicativeOrtholattice X) (x y : X) :
    @Min.min X A.toOrtholattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrtholattice_sup {X : Type*} (A : ImplicativeOrtholattice X) (x y : X) :
    @Max.max X A.toOrtholattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrtholattice_compl {X : Type*} (A : ImplicativeOrtholattice X) (x : X) :
    @Compl.compl X A.toOrtholattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := rfl
@[simp] lemma toOrtholattice_le_iff {X : Type*} (A : ImplicativeOrtholattice X) (x y : X) :
    @LE.le X A.toOrtholattice.toLE x y ↔ @odot X A.toInvolutiveBEAlgebra x y = x := Iff.rfl

/-- Characterization of the lattice order of `A.toOrtholattice` via implication:
$x \le_{\mathrm{lat}} y \iff x \to y^* = x^*$. -/
lemma toOrtholattice_le_iff_imp_bCompl {X : Type*} (A : ImplicativeOrtholattice X) (x y : X) :
    @LE.le X A.toOrtholattice.toLE x y ↔
      @imp X A.toBEAlgebra x (@bCompl X A.toBoundedBEAlgebra y) =
        @bCompl X A.toBoundedBEAlgebra x := by
  let : ImplicativeOrtholattice X := A
  rw [toOrtholattice_le_iff, odot_def, ← bCompl_inj, bCompl_bCompl]

end ImplicativeOrtholattice

namespace PreWajsbergAlgebra
/-- In a pre-Wajsberg algebra, `(Impl)` is equivalent to `(Pimpl)`. -/
theorem isImplicative_iff_isPImpl (X : Type*) [PreWajsbergAlgebra X] :
    BEAlgebra.IsImplicative X ↔ IsPImpl X :=
  isImplicative_iff_isPImpl_of_satisfiesQW1 _root_.PreWajsbergAlgebra.satisfiesQW1
/-- Any pre-Wajsberg algebra satisfying `(iG)` is implicative. -/
theorem isImplicative_of_isIG {X : Type*} [PreWajsbergAlgebra X] (hig : IsIG X) :
    BEAlgebra.IsImplicative X :=
  isImplicative_of_satisfiesQW1_of_isIG _root_.PreWajsbergAlgebra.satisfiesQW1 hig
/-- Construct an `ImplicativeOrtholattice` from a `PreWajsbergAlgebra` satisfying `IsIG`. -/
@[instance_reducible] def toImplicativeOrtholatticeOfIsIG {X : Type*} [PreWajsbergAlgebra X]
    (hig : IsIG X) : ImplicativeOrtholattice X :=
  ImplicativeOrtholattice.ofIsImplicative (isImplicative_of_isIG hig)
end PreWajsbergAlgebra

/-- Any `ImplicativeOrthosoftlattice` satisfying `(QW₁)` upgrades to an
`ImplicativeOrtholattice`. -/
@[instance_reducible] def ImplicativeOrthosoftlattice.toImplicativeOrtholatticeOfSatisfiesQW1
    {X : Type*} [ImplicativeOrthosoftlattice X] (hqw : SatisfiesQW1 X) :
    ImplicativeOrtholattice X :=
  ImplicativeOrtholattice.ofSatisfiesQW1OfIsIG hqw isIG

namespace Ortholattice

variable {X : Type*}

/-- Transformation $\varphi$: associates to an ortholattice $(X, \sqcap, \sqcup, ^c, \bot, \top)$
an implicative-ortholattice with $1 := \top$, $0 := \bot$, and $x \to y := (x \sqcap y^c)^c$. -/
@[instance_reducible] def toImplicativeOrtholattice (A : Ortholattice X) :
    ImplicativeOrtholattice X where
  toInvolutiveBEAlgebra :=
    InvolutiveBEAlgebra.ofOrthoOps
      (@Bot.bot X A.toBot) (@Top.top X A.toTop) (@Min.min X A.toMin) (@Compl.compl X A.toCompl)
      (@inf_comm X A.toSemilatticeInf) (@inf_assoc X A.toSemilatticeInf)
      (@top_inf_eq X A.toSemilatticeInf A.toOrderTop)
      (@bot_inf_eq X A.toSemilatticeInf A.toOrderBot)
      (@Ortholattice.inf_compl_eq_bot X A) (@Ortholattice.compl_compl X A)
      (@Ortholattice.compl_bot X A)
  imp_imp_eq_left x y := by
    let : Ortholattice X := A; change ((x ⊓ yᶜ)ᶜ ⊓ xᶜ)ᶜ = x
    rw [← Ortholattice.compl_sup, Ortholattice.compl_compl, sup_comm, sup_inf_self]

@[simp] lemma toImplicativeOrtholattice_one (A : Ortholattice X) :
    @One.one X (toImplicativeOrtholattice A).toOne = @Top.top X A.toTop := rfl
@[simp] lemma toImplicativeOrtholattice_zero (A : Ortholattice X) :
    @Zero.zero X (toImplicativeOrtholattice A).toZero = @Bot.bot X A.toBot := rfl
@[simp] lemma toImplicativeOrtholattice_imp (A : Ortholattice X) (x y : X) :
    @imp X (toImplicativeOrtholattice A).toBEAlgebra x y =
      @Compl.compl X A.toCompl (@Min.min X A.toMin x (@Compl.compl X A.toCompl y)) := rfl
@[simp] lemma toImplicativeOrtholattice_bCompl (A : Ortholattice X) (x : X) :
    @bCompl X (toImplicativeOrtholattice A).toBoundedBEAlgebra x = @Compl.compl X A.toCompl x :=
  InvolutiveBEAlgebra.ofOrthoOps_bCompl _ _ _ _ _ _ _ _ _ _ _ x
@[simp] lemma toImplicativeOrtholattice_odot (A : Ortholattice X) (x y : X) :
    @odot X (toImplicativeOrtholattice A).toInvolutiveBEAlgebra x y = @Min.min X A.toMin x y :=
  InvolutiveBEAlgebra.ofOrthoOps_odot _ _ _ _ _ _ _ _ _ _ _ x y

/-- In `A.toImplicativeOrtholattice`, implication equals join-implication $x^c \sqcup y$. -/
lemma toImplicativeOrtholattice_imp_eq_compl_sup (A : Ortholattice X) (x y : X) :
    @imp X (toImplicativeOrtholattice A).toBEAlgebra x y =
      @Max.max X A.toMax (@Compl.compl X A.toCompl x) y := by
  let : Ortholattice X := A
  rw [toImplicativeOrtholattice_imp, Ortholattice.compl_inf, Ortholattice.compl_compl]

@[simp] lemma toImplicativeOrtholattice_oplus (A : Ortholattice X) (x y : X) :
    @oplus X (toImplicativeOrtholattice A).toInvolutiveBEAlgebra x y = @Max.max X A.toMax x y := by
  let : Ortholattice X := A
  rw [@oplus_def X (toImplicativeOrtholattice A).toInvolutiveBEAlgebra,
    toImplicativeOrtholattice_bCompl, toImplicativeOrtholattice_imp_eq_compl_sup,
    Ortholattice.compl_compl]

/-- In `A.toImplicativeOrtholattice`, $x \Cap y$ coincides with `sasakiProj y x = y ⊓ (yᶜ ⊔ x)`. -/
lemma toImplicativeOrtholattice_cap (A : Ortholattice X) (x y : X) :
    @cap X (toImplicativeOrtholattice A).toInvolutiveBEAlgebra x y =
      @Ortholattice.sasakiProj X A y x := by
  let : Ortholattice X := A
  rw [@cap_eq_bCompl_imp_imp X (toImplicativeOrtholattice A).toInvolutiveBEAlgebra,
    toImplicativeOrtholattice_bCompl, toImplicativeOrtholattice_bCompl,
    toImplicativeOrtholattice_imp, toImplicativeOrtholattice_imp_eq_compl_sup,
    Ortholattice.compl_compl, Ortholattice.compl_compl, inf_comm, @Ortholattice.sasakiProj_def X A]

@[simp] lemma toImplicativeOrtholattice_le_iff (A : Ortholattice X) (x y : X) :
    @LE.le X (toImplicativeOrtholattice A).toLE x y ↔
      @Min.min X A.toMin x (@Compl.compl X A.toCompl y) = @Bot.bot X A.toBot := by
  let : Ortholattice X := A; change (x ⊓ yᶜ)ᶜ = ⊤ ↔ x ⊓ yᶜ = ⊥; exact Ortholattice.compl_eq_top

/-- Whenever $x \le y$ in an ortholattice `A`, $x \le y$ holds in `A.toImplicativeOrtholattice`. -/
lemma toImplicativeOrtholattice_le_of_le (A : Ortholattice X) {x y : X}
    (h : @LE.le X A.toLE x y) : @LE.le X (toImplicativeOrtholattice A).toLE x y := by
  let : Ortholattice X := A; rw [toImplicativeOrtholattice_le_iff]
  exact le_bot_iff.mp ((inf_le_inf_right yᶜ h).trans (Ortholattice.inf_compl_eq_bot y).le)

/-- Round-trip $\psi(\varphi(L)) = L$ for ortholattices. -/
lemma toImplicativeOrtholattice_toOrtholattice (L : Ortholattice X) :
    (toImplicativeOrtholattice L).toOrtholattice = L :=
  Ortholattice.ext (toImplicativeOrtholattice_odot L) (toImplicativeOrtholattice_bCompl L)

end Ortholattice

/-- On a Boolean algebra, the BE relation of the induced `ImplicativeOrtholattice` coincides with
the lattice order $x \le y$. -/
theorem BooleanAlgebra.toImplicativeOrtholattice_le_iff {X : Type*} [BooleanAlgebra X]
    (x y : X) :
    @LE.le X (Ortholattice.toImplicativeOrtholattice BooleanAlgebra.toOrtholattice).toLE x y ↔
      x ≤ y := by
  refine ⟨fun h ↦ ?_, Ortholattice.toImplicativeOrtholattice_le_of_le BooleanAlgebra.toOrtholattice⟩
  rw [Ortholattice.toImplicativeOrtholattice_le_iff] at h
  have hx : x = x ⊓ y := by
    calc x = x ⊓ (y ⊔ yᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (x ⊓ y) ⊔ (x ⊓ yᶜ) := inf_sup_left x y yᶜ
      _ = x ⊓ y := by rw [h, sup_bot_eq]
  exact inf_eq_left.mp hx.symm

namespace ImplicativeOrtholattice

/-- Round-trip $\varphi(\psi(A)) = A$ for implicative-ortholattices. -/
lemma toOrtholattice_toImplicativeOrtholattice {X : Type*} (A : ImplicativeOrtholattice X) :
    Ortholattice.toImplicativeOrtholattice A.toOrtholattice = A :=
  ext rfl rfl fun x y ↦ (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm

/-- Definitional equivalence between implicative-ortholattices and ortholattices on `X`. -/
def equivOrtholattice (X : Type*) : ImplicativeOrtholattice X ≃ Ortholattice X where
  toFun := toOrtholattice
  invFun := Ortholattice.toImplicativeOrtholattice
  left_inv := toOrtholattice_toImplicativeOrtholattice
  right_inv := Ortholattice.toImplicativeOrtholattice_toOrtholattice

@[simp] lemma equivOrtholattice_apply {X : Type*} (A : ImplicativeOrtholattice X) :
    equivOrtholattice X A = A.toOrtholattice := rfl
@[simp] lemma equivOrtholattice_symm_apply {X : Type*} (L : Ortholattice X) :
    (equivOrtholattice X).symm L = Ortholattice.toImplicativeOrtholattice L := rfl

end ImplicativeOrtholattice

namespace Orthosoftlattice

variable {X : Type*}

/-- Associates an `ImplicativeOrthosoftlattice` to an `Orthosoftlattice` via
$x \to y := (x \sqcap y^c)^c$, $1 := \top$, and $0 := \bot$. -/
@[instance_reducible] def toImplicativeOrthosoftlattice (L : Orthosoftlattice X) :
    ImplicativeOrthosoftlattice X where
  toInvolutiveBEAlgebra :=
    InvolutiveBEAlgebra.ofOrthoOps
      (@Bot.bot X L.toBot) (@Top.top X L.toTop) (@Min.min X L.toMin) (@Compl.compl X L.toCompl)
      (@Softlattice.inf_comm X L.toSoftlattice) (@Softlattice.inf_assoc X L.toSoftlattice)
      (@BoundedSoftlattice.top_inf X L.toBoundedSoftlattice) (@Orthosoftlattice.bot_inf X L)
      (@Orthosoftlattice.inf_compl_eq_bot X L) (@Orthosoftlattice.compl_compl X L)
      (@Orthosoftlattice.compl_bot X L)
  bCompl_imp_self x := by
    let : Orthosoftlattice X := L; rw [InvolutiveBEAlgebra.ofOrthoOps_bCompl]
    change (xᶜ ⊓ xᶜ)ᶜ = x; rw [Softlattice.inf_idem, Orthosoftlattice.compl_compl]

@[simp] lemma toImplicativeOrthosoftlattice_one (L : Orthosoftlattice X) :
    @One.one X (toImplicativeOrthosoftlattice L).toOne = @Top.top X L.toTop := rfl
@[simp] lemma toImplicativeOrthosoftlattice_zero (L : Orthosoftlattice X) :
    @Zero.zero X (toImplicativeOrthosoftlattice L).toZero = @Bot.bot X L.toBot := rfl
@[simp] lemma toImplicativeOrthosoftlattice_imp (L : Orthosoftlattice X) (x y : X) :
    @imp X (toImplicativeOrthosoftlattice L).toBEAlgebra x y =
      @Compl.compl X L.toCompl (@Min.min X L.toMin x (@Compl.compl X L.toCompl y)) := rfl
@[simp] lemma toImplicativeOrthosoftlattice_bCompl (L : Orthosoftlattice X) (x : X) :
    @bCompl X (toImplicativeOrthosoftlattice L).toBoundedBEAlgebra x = @Compl.compl X L.toCompl x :=
  InvolutiveBEAlgebra.ofOrthoOps_bCompl _ _ _ _ _ _ _ _ _ _ _ x
@[simp] lemma toImplicativeOrthosoftlattice_odot (L : Orthosoftlattice X) (x y : X) :
    @odot X (toImplicativeOrthosoftlattice L).toInvolutiveBEAlgebra x y = @Min.min X L.toMin x y :=
  InvolutiveBEAlgebra.ofOrthoOps_odot _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] lemma toImplicativeOrthosoftlattice_oplus (L : Orthosoftlattice X) (x y : X) :
    @oplus X (toImplicativeOrthosoftlattice L).toInvolutiveBEAlgebra x y =
      @Max.max X L.toMax x y := by
  let : Orthosoftlattice X := L
  rw [@oplus_def X (toImplicativeOrthosoftlattice L).toInvolutiveBEAlgebra,
    toImplicativeOrthosoftlattice_bCompl, toImplicativeOrthosoftlattice_imp,
    ← Orthosoftlattice.compl_sup, Orthosoftlattice.compl_compl]

end Orthosoftlattice

namespace ImplicativeOrthosoftlattice

/-- Definitional equivalence between implicative-orthosoftlattices and orthosoftlattices on `X`. -/
def equivOrthosoftlattice (X : Type*) : ImplicativeOrthosoftlattice X ≃ Orthosoftlattice X where
  toFun := toOrthosoftlattice
  invFun := Orthosoftlattice.toImplicativeOrthosoftlattice
  left_inv A :=
    ext rfl rfl fun x y ↦ (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm
  right_inv L :=
    Orthosoftlattice.ext (funext₂ (Orthosoftlattice.toImplicativeOrthosoftlattice_odot L))
      (funext₂ (Orthosoftlattice.toImplicativeOrthosoftlattice_oplus L))
      rfl rfl (funext (Orthosoftlattice.toImplicativeOrthosoftlattice_bCompl L))

@[simp] lemma equivOrthosoftlattice_apply {X : Type*} (A : ImplicativeOrthosoftlattice X) :
    equivOrthosoftlattice X A = A.toOrthosoftlattice := rfl
@[simp] lemma equivOrthosoftlattice_symm_apply {X : Type*} (L : Orthosoftlattice X) :
    (equivOrthosoftlattice X).symm L = Orthosoftlattice.toImplicativeOrthosoftlattice L := rfl

end ImplicativeOrthosoftlattice

namespace Orthowidelattice

variable {X : Type*}

/-- Associates an `ImplicativeOrthowidelattice` to an `Orthowidelattice` via
$x \to y := (x \sqcap y^c)^c$, $1 := \top$, and $0 := \bot$. -/
@[instance_reducible] def toImplicativeOrthowidelattice (L : Orthowidelattice X) :
    ImplicativeOrthowidelattice X where
  toInvolutiveBEAlgebra :=
    InvolutiveBEAlgebra.ofOrthoOps
      (@Bot.bot X L.toBot) (@Top.top X L.toTop) (@Min.min X L.toMin) (@Compl.compl X L.toCompl)
      (@Widelattice.inf_comm X L.toWidelattice) (@Widelattice.inf_assoc X L.toWidelattice)
      (@BoundedWidelattice.top_inf X L.toBoundedWidelattice) (@Orthowidelattice.bot_inf X L)
      (@Orthowidelattice.inf_compl_eq_bot X L) (@Orthowidelattice.compl_compl X L)
      (@Orthowidelattice.compl_bot X L)
  imp_imp_imp_self x y := by
    let : Orthowidelattice X := L; change ((x ⊓ (x ⊓ yᶜ)ᶜᶜ)ᶜ ⊓ xᶜ)ᶜ = x
    rw [Orthowidelattice.compl_compl, ← Orthowidelattice.compl_sup, Orthowidelattice.compl_compl,
      ← Widelattice.inf_assoc, Widelattice.sup_comm, Widelattice.sup_inf_inf_self]

@[simp] lemma toImplicativeOrthowidelattice_one (L : Orthowidelattice X) :
    @One.one X (toImplicativeOrthowidelattice L).toOne = @Top.top X L.toTop := rfl
@[simp] lemma toImplicativeOrthowidelattice_zero (L : Orthowidelattice X) :
    @Zero.zero X (toImplicativeOrthowidelattice L).toZero = @Bot.bot X L.toBot := rfl
@[simp] lemma toImplicativeOrthowidelattice_imp (L : Orthowidelattice X) (x y : X) :
    @imp X (toImplicativeOrthowidelattice L).toBEAlgebra x y =
      @Compl.compl X L.toCompl (@Min.min X L.toMin x (@Compl.compl X L.toCompl y)) := rfl
@[simp] lemma toImplicativeOrthowidelattice_bCompl (L : Orthowidelattice X) (x : X) :
    @bCompl X (toImplicativeOrthowidelattice L).toBoundedBEAlgebra x = @Compl.compl X L.toCompl x :=
  InvolutiveBEAlgebra.ofOrthoOps_bCompl _ _ _ _ _ _ _ _ _ _ _ x
@[simp] lemma toImplicativeOrthowidelattice_odot (L : Orthowidelattice X) (x y : X) :
    @odot X (toImplicativeOrthowidelattice L).toInvolutiveBEAlgebra x y = @Min.min X L.toMin x y :=
  InvolutiveBEAlgebra.ofOrthoOps_odot _ _ _ _ _ _ _ _ _ _ _ x y
@[simp] lemma toImplicativeOrthowidelattice_oplus (L : Orthowidelattice X) (x y : X) :
    @oplus X (toImplicativeOrthowidelattice L).toInvolutiveBEAlgebra x y =
      @Max.max X L.toMax x y := by
  let : Orthowidelattice X := L
  rw [@oplus_def X (toImplicativeOrthowidelattice L).toInvolutiveBEAlgebra,
    toImplicativeOrthowidelattice_bCompl, toImplicativeOrthowidelattice_imp,
    ← Orthowidelattice.compl_sup, Orthowidelattice.compl_compl]

end Orthowidelattice

namespace ImplicativeOrthowidelattice

/-- Definitional equivalence between implicative-orthowidelattices and orthowidelattices on `X`. -/
def equivOrthowidelattice (X : Type*) : ImplicativeOrthowidelattice X ≃ Orthowidelattice X where
  toFun := toOrthowidelattice
  invFun := Orthowidelattice.toImplicativeOrthowidelattice
  left_inv A :=
    ext rfl rfl fun x y ↦ (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm
  right_inv L :=
    Orthowidelattice.ext (funext₂ (Orthowidelattice.toImplicativeOrthowidelattice_odot L))
      (funext₂ (Orthowidelattice.toImplicativeOrthowidelattice_oplus L))
      rfl rfl (funext (Orthowidelattice.toImplicativeOrthowidelattice_bCompl L))

@[simp] lemma equivOrthowidelattice_apply {X : Type*} (A : ImplicativeOrthowidelattice X) :
    equivOrthowidelattice X A = A.toOrthowidelattice := rfl
@[simp] lemma equivOrthowidelattice_symm_apply {X : Type*} (L : Orthowidelattice X) :
    (equivOrthowidelattice X).symm L = Orthowidelattice.toImplicativeOrthowidelattice L := rfl

end ImplicativeOrthowidelattice

namespace Bool
/-- Canonical two-element Boolean implicative-ortholattice structure on `Bool`. -/
instance instImplicativeOrtholattice : ImplicativeOrtholattice Bool where
  imp_imp_eq_left a b := by cases a <;> cases b <;> rfl
/-- Agreement of `Bool.instImplicativeOrtholattice` with
`Ortholattice.toImplicativeOrtholattice` on `Bool`. -/
theorem instImplicativeOrtholattice_eq :
    Bool.instImplicativeOrtholattice =
      Ortholattice.toImplicativeOrtholattice BooleanAlgebra.toOrtholattice := by
  refine ImplicativeOrtholattice.ext ?_ ?_ fun a b ↦ ?_
  · rw [Ortholattice.toImplicativeOrtholattice_one]
  · rw [Ortholattice.toImplicativeOrtholattice_zero]
  · rw [Ortholattice.toImplicativeOrtholattice_imp, Bool.imp_eq]; cases a <;> cases b <;> rfl
end Bool

/-- Type synonym equipping an ortholattice `L` with its canonical `ImplicativeOrtholattice`
typeclass instance without creating an `LE` diamond against the lattice order on `L`. -/
def Ortholattice.Implicative (L : Type*) : Type _ := L

namespace Ortholattice
/-- Identity equivalence between an ortholattice carrier `L` and `Ortholattice.Implicative L`. -/
def toImplicative (L : Type*) : L ≃ Ortholattice.Implicative L := Equiv.refl L
/-- `Ortholattice.Implicative L` inherits nontriviality from `L`. -/
instance instNontrivialImplicative {L : Type*} [Nontrivial L] :
    Nontrivial (Ortholattice.Implicative L) := ‹Nontrivial L›
/-- Canonical `ImplicativeOrtholattice` instance on `Ortholattice.Implicative L`. -/
instance instImplicativeOrtholatticeImplicative {L : Type*} [A : Ortholattice L] :
    ImplicativeOrtholattice (Ortholattice.Implicative L) := toImplicativeOrtholattice A
@[simp] lemma implicative_imp {L : Type*} [A : Ortholattice L] (x y : L) :
    imp (toImplicative L x) (toImplicative L y) = toImplicative L (x ⊓ yᶜ)ᶜ :=
  toImplicativeOrtholattice_imp A x y
@[simp] lemma implicative_bCompl {L : Type*} [A : Ortholattice L] (x : L) :
    bCompl (toImplicative L x) = toImplicative L xᶜ := toImplicativeOrtholattice_bCompl A x
@[simp] lemma implicative_odot {L : Type*} [A : Ortholattice L] (x y : L) :
    odot (toImplicative L x) (toImplicative L y) = toImplicative L (x ⊓ y) :=
  toImplicativeOrtholattice_odot A x y
@[simp] lemma implicative_oplus {L : Type*} [A : Ortholattice L] (x y : L) :
    oplus (toImplicative L x) (toImplicative L y) = toImplicative L (x ⊔ y) :=
  toImplicativeOrtholattice_oplus A x y
end Ortholattice

namespace BenzeneO6
/-- Six-element non-orthomodular implicative-ortholattice structure on `BenzeneO6`. -/
@[instance_reducible] def implicativeOrtholattice : ImplicativeOrtholattice BenzeneO6 :=
  Ortholattice.toImplicativeOrtholattice inferInstance
/-- Typeclass witness of `ImplicativeOrtholattice` on `Ortholattice.Implicative BenzeneO6`. -/
lemma isImplicative_implicative :
    BEAlgebra.IsImplicative (Ortholattice.Implicative BenzeneO6) :=
  ImplicativeOrtholattice.isImplicative _
/-- On `BenzeneO6`, the BE relation `bCompl ≤ a` holds while lattice `bCompl ≤ a` fails. -/
theorem implicative_le_and_not_lattice_le :
    @LE.le BenzeneO6 implicativeOrtholattice.toLE .bCompl .a ∧ ¬ (BenzeneO6.bCompl ≤ .a) := by
  refine ⟨?_, fun h ↦ nomatch h⟩; rw [Ortholattice.toImplicativeOrtholattice_le_iff]; rfl
/-- The six-element implicative-ortholattice `BenzeneO6` fails `(QW₁)` (`SatisfiesQW1`). -/
theorem not_satisfiesQW1_implicative :
    ¬ SatisfiesQW1 (Ortholattice.Implicative BenzeneO6) := by
  intro h
  have h1 := (satisfiesQW1_iff.1 h)
    (Ortholattice.toImplicative BenzeneO6 .aCompl) (Ortholattice.toImplicative BenzeneO6 .bCompl)
  rw [cap_def] at h1
  simp only [Ortholattice.implicative_bCompl, Ortholattice.implicative_imp] at h1
  exact absurd ((Ortholattice.toImplicative BenzeneO6).injective h1) (by decide)
/-- The six-element implicative-ortholattice `BenzeneO6` fails `(QW₂)` (`SatisfiesQW2`). -/
theorem not_satisfiesQW2_implicative :
    ¬ SatisfiesQW2 (Ortholattice.Implicative BenzeneO6) := by
  intro h
  have hiom : IsIOM'' (Ortholattice.Implicative BenzeneO6) :=
    isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 h)
  have h1 := (isIOM''_iff.1 hiom)
    (Ortholattice.toImplicative BenzeneO6 .bCompl) (Ortholattice.toImplicative BenzeneO6 .aCompl)
  rw [cup_def] at h1
  simp only [Ortholattice.implicative_bCompl, Ortholattice.implicative_imp] at h1
  exact absurd ((Ortholattice.toImplicative BenzeneO6).injective h1) (by decide)
end BenzeneO6

namespace ClosedSubmodule
section HilbertSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
/-- Canonical implicative-ortholattice structure on closed subspaces `ClosedSubmodule 𝕜 E` of a
Hilbert space `E`, with $K \to L = (K \sqcap L^{\perp})^{\perp}$ and $K^* = K^{\perp}$. -/
@[instance_reducible] def implicativeOrtholattice :
    ImplicativeOrtholattice (ClosedSubmodule 𝕜 E) :=
  Ortholattice.toImplicativeOrtholattice inferInstance
/-- Typeclass witness that `Ortholattice.Implicative (ClosedSubmodule 𝕜 E)` is implicative. -/
theorem isImplicative_implicative :
    BEAlgebra.IsImplicative (Ortholattice.Implicative (ClosedSubmodule 𝕜 E)) :=
  ImplicativeOrtholattice.isImplicative _
/-- Evaluation of implication on `Ortholattice.Implicative (ClosedSubmodule 𝕜 E)`:
$K \to L = (K \sqcap L^{\perp})^{\perp}$. -/
theorem implicative_imp_eq_orthogonal (K L : ClosedSubmodule 𝕜 E) :
    imp (Ortholattice.toImplicative _ K) (Ortholattice.toImplicative _ L) =
      Ortholattice.toImplicative _ (K ⊓ Lᗮ)ᗮ :=
  Ortholattice.implicative_imp K L
end HilbertSpace
end ClosedSubmodule

namespace IOMNotPreW
/-- Witness that `IOMNotPreW` fails `(iG)`, showing `(QW₂)` does not imply `IsIG`. -/
theorem not_isIG : ¬ IsIG IOMNotPreW := by
  intro h; have h1 := (isIG_iff.1 h) .a
  simp only [_root_.IOMNotPreW.bCompl_eq, _root_.IOMNotPreW.imp_eq] at h1
  exact absurd h1 (by decide)
/-- Witness that `IOMNotPreW` is not implicative. -/
theorem not_isImplicative : ¬ BEAlgebra.IsImplicative IOMNotPreW :=
  fun h ↦ not_isIG (isIG_of_isImplicative h)
end IOMNotPreW

end Papers.arxiv_2401_12845

end
