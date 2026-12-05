module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Generalizations of
   quantum-Wajsberg algebras", arXiv:2401.04140, https://arxiv.org/abs/2401.04140. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_04140/README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.BEAlgebra
public import PaperLib.Logic.QuantumAlgebra.MBEAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg

/-!
# Definitions and Term-Equivalences for Generalizations of Quantum-Wajsberg Algebras

This module formalizes the core algebraic classes and axiom predicates from Sections 2–3 and
Section 7 of Lavinia Corina Ciungu, *Generalizations of quantum-Wajsberg algebras*
(`arXiv:2401.04140`): pre-Wajsberg algebras, implicative-orthomodular (IOM) algebras,
meta-Wajsberg algebras, pre-MV algebras, meta-MV algebras, implicative BE algebras, and
implicative-orthomodular lattices, together with their inclusions from quantum-Wajsberg algebras
and their term-equivalences with multiplicative involutive left-m-BE varieties.

## Main declarations

- `SatisfiesQW3`, `SatisfiesQW3'`, `SatisfiesQW2'`, `SatisfiesIOM`, `SatisfiesIOM'`,
  `SatisfiesIOM''`, `SatisfiesPimpl`: equational axiom predicates on BE and involutive BE algebras.
- `PreWajsbergAlgebra`, `ImplicativeOrthomodularAlgebra`, `IOMAlgebra`, `MetaWajsbergAlgebra`:
  the three generalizations of quantum-Wajsberg algebras (`Definition \ref{gqw-10}`).
- `PreMVAlgebra`, `MetaMVAlgebra`: Iorgulescu's pre-MV and meta-MV algebras on involutive
  left-m-BE algebras (`Definition \ref{qbe-30-1}`).
- `ImplicativeBEAlgebra`, `ImplicativeOrthomodularLattice`, `OrthomodularSoftlattice`,
  `OrthomodularWidelattice`: implicative BE algebras (`Definition \ref{gqw-100}`),
  implicative-orthomodular lattices (`Remark \ref{gqw-160-10}`), and Iorgulescu's softlattice and
  widelattice variants (Section 7).
- `toPreWajsbergAlgebra`, `toImplicativeOrthomodularAlgebra`, `preWajsbergToMetaWajsberg`,
  `qwToMetaWajsberg`: inclusions among quantum-Wajsberg, pre-Wajsberg, IOM, and meta-Wajsberg
  algebras (`Remarks \ref{gqw-10-10}`, `Proposition \ref{gqw-20}`, `Corollary \ref{gqw-20-10}`).
- `equivPreMVAlgebra`, `equivLeftOrthomodularAlgebra`, `equivMetaMVAlgebra`,
  `equivIorgulescuOrthomodularLattice`: term-equivalences between implicative and multiplicative
  algebras (`Proposition \ref{gqw-70}`, `Remark \ref{gqw-160-10}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.04140`):
- `\label{qbe-30-1}`: `PreMVAlgebra`, `MetaMVAlgebra` (and `LeftOrthomodularAlgebra` upstream).
- `\label{gqw-10}`: `PreWajsbergAlgebra`, `ImplicativeOrthomodularAlgebra`, `IOMAlgebra`,
  `MetaWajsbergAlgebra`.
- `\label{gqw-10-10}`: `qw3_iff_qw3'`, `toPreWajsbergAlgebra`, `toImplicativeOrthomodularAlgebra`.
- `\label{gqw-20}`, `\label{gqw-20-10}`: `preWajsbergToMetaWajsberg`, `qwToMetaWajsberg`.
- `\label{gqw-30}`: `SatisfiesIOM`, `SatisfiesIOM'`, `SatisfiesIOM''`.
- `\label{gqw-70}`: `equivPreMVAlgebra`, `equivLeftOrthomodularAlgebra`, `equivMetaMVAlgebra`.
- `\label{gqw-80}`: `SatisfiesQW2'`.
- `\label{gqw-100}`: `SatisfiesPimpl`, `ImplicativeBEAlgebra`.
- `\label{gqw-160-10}`: `ImplicativeOrthomodularLattice`, `equivIorgulescuOrthomodularLattice`.
- Section 7: `OrthomodularSoftlattice`, `OrthomodularWidelattice`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_04140

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra
open LeftMBEAlgebra InvolutiveLeftMBEAlgebra LeftOrthomodularAlgebra

section AxiomPredicates

/-- Axiom `(QW3)` in an involutive BE algebra: $(x \Cap y) \to (y \Cap x) = 1$. -/
def SatisfiesQW3 (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, imp (cap x y) (cap y x) = 1

/-- Definitional characterization of `SatisfiesQW3`. -/
@[simp]
lemma satisfiesQW3_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesQW3 X ↔ ∀ x y : X, imp (cap x y) (cap y x) = 1 :=
  Iff.rfl

/-- Dual axiom `(QW3')` in an involutive BE algebra: $(x \Cup y) \to (y \Cup x) = 1$. -/
def SatisfiesQW3' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, imp (cup x y) (cup y x) = 1

/-- Definitional characterization of `SatisfiesQW3'`. -/
@[simp]
lemma satisfiesQW3'_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesQW3' X ↔ ∀ x y : X, imp (cup x y) (cup y x) = 1 :=
  Iff.rfl

/-- Alternative axiom `(QW2')` in an involutive BE algebra:
$x \to (y \Cap (x \to z)^*) = (x \to y) \Cap (x \to (x \to z)^*)$. -/
def SatisfiesQW2' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y z : X, imp x (cap y (bCompl (imp x z))) = cap (imp x y) (imp x (bCompl (imp x z)))

/-- Definitional characterization of `SatisfiesQW2'`. -/
@[simp]
lemma satisfiesQW2'_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesQW2' X ↔
      ∀ x y z : X, imp x (cap y (bCompl (imp x z))) = cap (imp x y) (imp x (bCompl (imp x z))) :=
  Iff.rfl

/-- Condition `(IOM)` in an involutive BE algebra: $x \Cap (x^* \to y) = x$. -/
def SatisfiesIOM (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cap x (imp (bCompl x) y) = x

/-- Definitional characterization of `SatisfiesIOM`. -/
@[simp]
lemma satisfiesIOM_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesIOM X ↔ ∀ x y : X, cap x (imp (bCompl x) y) = x :=
  Iff.rfl

/-- Condition `(IOM')` in an involutive BE algebra: $x \Cap (y \to x) = x$. -/
def SatisfiesIOM' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cap x (imp y x) = x

/-- Definitional characterization of `SatisfiesIOM'`. -/
@[simp]
lemma satisfiesIOM'_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesIOM' X ↔ ∀ x y : X, cap x (imp y x) = x :=
  Iff.rfl

/-- Condition `(IOM'')` in an involutive BE algebra: $x \Cup (x \to y)^* = x$. -/
def SatisfiesIOM'' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cup x (bCompl (imp x y)) = x

/-- Definitional characterization of `SatisfiesIOM''`. -/
@[simp]
lemma satisfiesIOM''_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesIOM'' X ↔ ∀ x y : X, cup x (bCompl (imp x y)) = x :=
  Iff.rfl

/-- Implicative axiom `(Pimpl)` in a BE algebra: $(x \to y) \to x = x$. -/
def SatisfiesPimpl (X : Type*) [BEAlgebra X] : Prop :=
  ∀ x y : X, imp (imp x y) x = x

/-- Definitional characterization of `SatisfiesPimpl`. -/
@[simp]
lemma satisfiesPimpl_iff {X : Type*} [BEAlgebra X] :
    SatisfiesPimpl X ↔ ∀ x y : X, imp (imp x y) x = x :=
  Iff.rfl

end AxiomPredicates

section AlgebraClasses

/-- A *pre-Wajsberg algebra* (pre-W algebra) is an involutive BE algebra satisfying
`(QW1)`: $x \to (x \Cap y) = x \to y$. -/
class PreWajsbergAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(QW1)`: $x \to (x \Cap y) = x \to y$. -/
  imp_cap_left (x y : X) : imp x (cap x y) = imp x y

/-- Extensionality for `PreWajsbergAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem PreWajsbergAlgebra.ext {X : Type*} {A B : PreWajsbergAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- An *implicative-orthomodular algebra* (IOM algebra) is an involutive BE algebra satisfying
`(QW2)`: $x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
class ImplicativeOrthomodularAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(QW2)`: $x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
  imp_cap_cap_right (x y z : X) :
    imp x (cap y (cap z x)) = cap (imp x y) (imp x z)

/-- Abbreviation `IOMAlgebra` for `ImplicativeOrthomodularAlgebra`. -/
abbrev IOMAlgebra (X : Type*) := ImplicativeOrthomodularAlgebra X

/-- Extensionality for `ImplicativeOrthomodularAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ImplicativeOrthomodularAlgebra.ext {X : Type*} {A B : ImplicativeOrthomodularAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- A *meta-Wajsberg algebra* (meta-W algebra) is an involutive BE algebra satisfying
`(QW3)`: $(x \Cap y) \to (y \Cap x) = 1$. -/
class MetaWajsbergAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(QW3)`: $(x \Cap y) \to (y \Cap x) = 1$. -/
  cap_imp_cap_comm (x y : X) : imp (cap x y) (cap y x) = 1

/-- Extensionality for `MetaWajsbergAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem MetaWajsbergAlgebra.ext {X : Type*} {A B : MetaWajsbergAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- A *pre-MV algebra* (Iorgulescu) is an involutive left-m-BE algebra satisfying
`(Pmv)`: $x \odot (x^* \sqcup_m y) = x \odot y$. -/
class PreMVAlgebra (X : Type*) extends InvolutiveLeftMBEAlgebra X where
  /-- Axiom `(Pmv)`: $x \odot (x^* \sqcup_m y) = x \odot y$. -/
  mOdot_mCompl_mCup (x y : X) : mOdot x (mCup (mCompl x) y) = mOdot x y

/-- Extensionality for `PreMVAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem PreMVAlgebra.ext {X : Type*} {A B : PreMVAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x y = @mOdot X B.toLeftMBEAlgebra x y)
    (hc : ∀ x : X, @mCompl X A.toLeftMBEAlgebra x = @mCompl X B.toLeftMBEAlgebra x) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveLeftMBEAlgebra.ext h1 h0 hm hc

/-- A *meta-MV algebra* (Iorgulescu) is an involutive left-m-BE algebra satisfying
`(\Delta_m)`: $(x \sqcap_m y) \odot (y \sqcap_m x)^* = 0$. -/
class MetaMVAlgebra (X : Type*) extends InvolutiveLeftMBEAlgebra X where
  /-- Axiom `(\Delta_m)`: $(x \sqcap_m y) \odot (y \sqcap_m x)^* = 0$. -/
  mCap_mOdot_mCompl_mCap (x y : X) : mOdot (mCap x y) (mCompl (mCap y x)) = 0

/-- Extensionality for `MetaMVAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem MetaMVAlgebra.ext {X : Type*} {A B : MetaMVAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x y = @mOdot X B.toLeftMBEAlgebra x y)
    (hc : ∀ x : X, @mCompl X A.toLeftMBEAlgebra x = @mCompl X B.toLeftMBEAlgebra x) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveLeftMBEAlgebra.ext h1 h0 hm hc

/-- An *implicative BE algebra* is a BE algebra satisfying `(Pimpl)`: $(x \to y) \to x = x$. -/
class ImplicativeBEAlgebra (X : Type*) extends BEAlgebra X where
  /-- Implicative law `(Pimpl)`: $(x \to y) \to x = x$. -/
  imp_imp_eq_self (x y : X) : imp (imp x y) x = x

/-- Extensionality for `ImplicativeBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ImplicativeBEAlgebra.ext {X : Type*} {A B : ImplicativeBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact BEAlgebra.ext h1 himp

/-- An *implicative-orthomodular lattice* (`Remark \ref{gqw-160-10}`) is an
implicative-orthomodular algebra satisfying `(Pimpl)`: $(x \to y) \to x = x$. -/
class ImplicativeOrthomodularLattice (X : Type*) extends ImplicativeOrthomodularAlgebra X where
  /-- Implicative law `(Pimpl)`: $(x \to y) \to x = x$. -/
  imp_imp_eq_self (x y : X) : imp (imp x y) x = x

/-- Extensionality for `ImplicativeOrthomodularLattice` instances on the same carrier `X`. -/
@[ext]
theorem ImplicativeOrthomodularLattice.ext {X : Type*} {A B : ImplicativeOrthomodularLattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact ImplicativeOrthomodularAlgebra.ext h1 h0 himp

/-- An *orthomodular softlattice* (`Iorgulescu, Section 7`) is a left-orthomodular algebra
satisfying idempotence `(G)`: $x \odot x = x$. -/
class OrthomodularSoftlattice (X : Type*) extends LeftOrthomodularAlgebra X where
  /-- Idempotence law `(G)`: $x \odot x = x$. -/
  mOdot_self (x : X) : mOdot x x = x

/-- An *orthomodular widelattice* (`Iorgulescu, Section 7`) is a left-orthomodular algebra
satisfying `(m-Pabs-i)`: $x \odot (x \oplus x \oplus x \oplus y) = x$. -/
class OrthomodularWidelattice (X : Type*) extends LeftOrthomodularAlgebra X where
  /-- Absorption law `(m-Pabs-i)`: $x \odot (((x \oplus x) \oplus x) \oplus y) = x$. -/
  mOdot_mOplus_three (x y : X) :
    mOdot x (mOplus (mOplus (mOplus x x) x) y) = x

end AlgebraClasses

section BasicHierarchies

/-- `Remarks \ref{gqw-10-10}(1)`: in an involutive BE algebra, `(QW3)` holds if and only if
`(QW3')` holds. -/
theorem satisfesQW3_iff_satisfiesQW3' (X : Type*) [InvolutiveBEAlgebra X] :
    SatisfiesQW3 X ↔ SatisfiesQW3' X := by
  constructor
  · intro h x y
    rw [← bCompl_imp_bCompl (cup y x) (cup x y), bCompl_cup, bCompl_cup]
    exact h (bCompl y) (bCompl x)
  · intro h x y
    rw [← bCompl_imp_bCompl (cap y x) (cap x y), bCompl_cap, bCompl_cap]
    exact h (bCompl y) (bCompl x)

/-- Every `MetaWajsbergAlgebra` satisfies `(QW3')`: $(x \Cup y) \to (y \Cup x) = 1$. -/
lemma MetaWajsbergAlgebra.cup_imp_cup_comm {X : Type*} [A : MetaWajsbergAlgebra X] (x y : X) :
    imp (cup x y) (cup y x) = 1 :=
  (satisfesQW3_iff_satisfiesQW3' X).1 A.cap_imp_cap_comm x y

/-- `Remarks \ref{gqw-10-10}(2)(a)`: every quantum-Wajsberg algebra is a pre-Wajsberg algebra. -/
@[instance_reducible]
def QuantumWajsbergAlgebra.toPreWajsbergAlgebra {X : Type*} (A : QuantumWajsbergAlgebra X) :
    PreWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_cap_left := @QuantumWajsbergAlgebra.imp_cap_left X A

/-- `Remarks \ref{gqw-10-10}(2)(b)`: every quantum-Wajsberg algebra is an
implicative-orthomodular algebra. -/
@[instance_reducible]
def QuantumWajsbergAlgebra.toImplicativeOrthomodularAlgebra {X : Type*}
    (A : QuantumWajsbergAlgebra X) : ImplicativeOrthomodularAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_cap_cap_right := @QuantumWajsbergAlgebra.imp_cap_cap_right X A

/-- `Proposition \ref{gqw-20}`: every pre-Wajsberg algebra is a meta-Wajsberg algebra. -/
@[instance_reducible]
def PreWajsbergAlgebra.toMetaWajsbergAlgebra {X : Type*} (A : PreWajsbergAlgebra X) :
    MetaWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  cap_imp_cap_comm := by
    refine (satisfesQW3_iff_satisfiesQW3' X).2 fun x y ↦ ?_
    calc
      imp (cup x y) (cup y x)
        = imp (cup x y) (imp (imp y x) x) := by rw [cup_def y x]
      _ = imp (imp y x) (imp (cup x y) x) := imp_left_comm _ _ _
      _ = imp (imp y x) (imp (bCompl x) (bCompl (cup x y))) := by rw [bCompl_imp_bCompl]
      _ = imp (imp y x) (imp (bCompl x) (cap (bCompl x) (bCompl y))) := by rw [bCompl_cup]
      _ = imp (imp y x) (imp (bCompl x) (bCompl y)) := by rw [A.imp_cap_left]
      _ = imp (imp y x) (imp y x) := by rw [bCompl_imp_bCompl]
      _ = 1 := BEAlgebra.imp_self _

/-- `Corollary \ref{gqw-20-10}`: every quantum-Wajsberg algebra is a meta-Wajsberg algebra. -/
@[instance_reducible]
def QuantumWajsbergAlgebra.toMetaWajsbergAlgebra {X : Type*} (A : QuantumWajsbergAlgebra X) :
    MetaWajsbergAlgebra X :=
  PreWajsbergAlgebra.toMetaWajsbergAlgebra (QuantumWajsbergAlgebra.toPreWajsbergAlgebra A)

end BasicHierarchies

section TermEquivalences

/-- Convert a pre-Wajsberg algebra into a pre-MV algebra via $\Phi$. -/
@[instance_reducible]
def PreWajsbergAlgebra.toPreMVAlgebra {X : Type*} (A : PreWajsbergAlgebra X) :
    PreMVAlgebra X where
  toInvolutiveLeftMBEAlgebra := A.toInvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra
  mOdot_mCompl_mCup x y := by
    rw [toInvolutiveLeftMBEAlgebra_mCompl A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mCup A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra]
    let : InvolutiveBEAlgebra X := A.toInvolutiveBEAlgebra
    rw [odot_def, odot_def]
    have hcap : cap x (bCompl y) = bCompl (cup (bCompl x) y) := by
      rw [cap_eq_bCompl_cup_bCompl, bCompl_bCompl]
    rw [← hcap, A.imp_cap_left]

/-- Convert a pre-MV algebra into a pre-Wajsberg algebra via $\Psi$. -/
@[instance_reducible]
def PreMVAlgebra.toPreWajsbergAlgebra {X : Type*} (A : PreMVAlgebra X) :
    PreWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra
  imp_cap_left x y := by
    rw [toInvolutiveBEAlgebra_imp A.toInvolutiveLeftMBEAlgebra,
      toInvolutiveBEAlgebra_imp A.toInvolutiveLeftMBEAlgebra,
      toInvolutiveBEAlgebra_cap A.toInvolutiveLeftMBEAlgebra]
    let : InvolutiveLeftMBEAlgebra X := A.toInvolutiveLeftMBEAlgebra
    have hcup : mCup (mCompl x) (mCompl y) = mCompl (mCap x y) := by
      rw [mCup_def, mCompl_mCompl, mCompl_mCompl]
    congr 1
    rw [← hcup, A.mOdot_mCompl_mCup]

/-- `Proposition \ref{gqw-70}(1)`: pre-Wajsberg algebras and pre-MV algebras on `X` are
term-equivalent via $\Phi$ and $\Psi$. -/
def PreWajsbergAlgebra.equivPreMVAlgebra (X : Type*) :
    PreWajsbergAlgebra X ≃ PreMVAlgebra X where
  toFun := toPreMVAlgebra
  invFun := PreMVAlgebra.toPreWajsbergAlgebra
  left_inv A := by
    cases A with
    | mk h =>
      dsimp only [toPreMVAlgebra, PreMVAlgebra.toPreWajsbergAlgebra]
      congr 1
      exact InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_toInvolutiveBEAlgebra _
  right_inv A := by
    cases A with
    | mk h =>
      dsimp only [toPreMVAlgebra, PreMVAlgebra.toPreWajsbergAlgebra]
      congr 1
      exact InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra _

@[simp]
lemma PreWajsbergAlgebra.equivPreMVAlgebra_apply {X : Type*} (A : PreWajsbergAlgebra X) :
    equivPreMVAlgebra X A = toPreMVAlgebra A :=
  rfl

@[simp]
lemma PreWajsbergAlgebra.equivPreMVAlgebra_symm_apply {X : Type*} (A : PreMVAlgebra X) :
    (equivPreMVAlgebra X).symm A = PreMVAlgebra.toPreWajsbergAlgebra A :=
  rfl

/-- Convert an implicative-orthomodular algebra into a left-orthomodular algebra via $\Phi$. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.toLeftOrthomodularAlgebra {X : Type*}
    (A : ImplicativeOrthomodularAlgebra X) : LeftOrthomodularAlgebra X where
  toInvolutiveLeftMBEAlgebra := A.toInvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra
  mOdot_mOplus_mCompl_mOdot x y := by
    rw [toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mCompl A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mOplus A.toInvolutiveBEAlgebra]
    let : InvolutiveBEAlgebra X := A.toInvolutiveBEAlgebra
    have hiom' : ∀ u v : X, u = cap u (imp v u) := by
      intro u v
      have hqw2 := A.imp_cap_cap_right (bCompl u) 0 (bCompl v)
      rwa [zero_cap, ← bCompl_def, bCompl_bCompl, bCompl_imp_bCompl] at hqw2
    have hcup : cup x (odot x y) = x := by
      have h1 := congrArg bCompl (hiom' (bCompl x) y)
      rw [bCompl_bCompl, bCompl_cap, bCompl_bCompl, ← odot_def, odot_comm] at h1
      exact h1.symm
    calc
      oplus (odot x y) (odot (bCompl (odot x y)) x)
        = imp (bCompl (odot x y)) (bCompl (imp x (odot x y))) := by
          rw [oplus_def, odot_comm (bCompl (odot x y)) x, odot_def x (bCompl (odot x y)),
            bCompl_bCompl]
      _ = imp (imp x (odot x y)) (odot x y) := by
          rw [bCompl_imp_bCompl]
      _ = cup x (odot x y) := (cup_def _ _).symm
      _ = x := hcup

/-- Convert a left-orthomodular algebra into an implicative-orthomodular algebra via $\Psi$. -/
@[instance_reducible]
def LeftOrthomodularAlgebra.toImplicativeOrthomodularAlgebra {X : Type*}
    (A : LeftOrthomodularAlgebra X) : ImplicativeOrthomodularAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra
  imp_cap_cap_right x y z := by
    let B := InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra A.toInvolutiveLeftMBEAlgebra
    have hpom : ∀ u v : X, @cup X B.toBEAlgebra u (@odot X B u v) = u := by
      intro u v
      rw [toInvolutiveBEAlgebra_cup A.toInvolutiveLeftMBEAlgebra,
        toInvolutiveBEAlgebra_odot A.toInvolutiveLeftMBEAlgebra]
      let : InvolutiveLeftMBEAlgebra X := A.toInvolutiveLeftMBEAlgebra
      rw [mCup_eq_mOplus_mOdot, mOplus_comm,
        mOdot_comm u (mCompl (mOdot u v)), A.mOdot_mOplus_mCompl_mOdot]
    let : InvolutiveBEAlgebra X := B
    have hpom' : ∀ u v : X, cup u (odot u v) = u := hpom
    have hiom : ∀ u v : X, cap u (imp (bCompl u) v) = u := by
      intro u v
      apply bCompl_injective
      rw [bCompl_cap]
      have h := hpom' (bCompl u) (bCompl v)
      rw [odot_def (bCompl u) (bCompl v), bCompl_bCompl] at h
      exact h
    have hiom' : ∀ u v : X, cap u (imp v u) = u := by
      intro u v
      have h := hiom u (bCompl v)
      rwa [bCompl_imp_bCompl] at h
    have hbCompl_anti : ∀ {u v : X}, leQ u v → leQ (bCompl v) (bCompl u) := by
      intro u v huv
      have h1 : bCompl u = cup (bCompl u) (bCompl v) := by
        have h := congrArg bCompl ((leQ_iff u v).1 huv)
        rwa [bCompl_cap] at h
      rw [leQ_iff, h1, cup_def]
      exact (hiom' (bCompl v) (imp (bCompl u) (bCompl v))).symm
    have himp_anti : ∀ {u v : X}, leQ u v → ∀ w : X, leQ (imp v w) (imp u w) := by
      intro u v huv w
      rw [leQ_iff]
      calc
        imp v w = cap (imp v w) (imp (imp v u) (imp v w)) := (hiom' (imp v w) (imp v u)).symm
        _ = cap (imp v w) (imp (cap u v) w) := by rw [cap_imp]
        _ = cap (imp v w) (imp u w) := by rw [← (leQ_iff u v).1 huv]
    have hcap_mono : ∀ {u v : X}, leQ u v → ∀ w : X, leQ (cap u w) (cap v w) := by
      intro u v huv w
      have h1 : leQ (imp (bCompl u) (bCompl w)) (imp (bCompl v) (bCompl w)) :=
        himp_anti (hbCompl_anti huv) (bCompl w)
      have h2 : leQ (cup (bCompl v) (bCompl w)) (cup (bCompl u) (bCompl w)) := by
        rw [cup_def, cup_def]
        exact himp_anti h1 (bCompl w)
      simpa only [← cap_eq_bCompl_cup_bCompl] using hbCompl_anti h2
    have hprop : ∀ a b c : X,
        cup a (cup (bCompl (imp b (bCompl a))) (bCompl (imp c (bCompl a)))) = a := by
      intro a b c
      have hb : leQ (bCompl a) (imp b (bCompl a)) :=
        (leQ_iff _ _).2 (hiom' (bCompl a) b).symm
      have hc : leQ (bCompl a) (imp c (bCompl a)) :=
        (leQ_iff _ _).2 (hiom' (bCompl a) c).symm
      have hle := hcap_mono hb (imp c (bCompl a))
      rw [← (leQ_iff _ _).1 hc, leQ_iff] at hle
      have h3 := congrArg bCompl hle
      rw [bCompl_cap, bCompl_cap, bCompl_bCompl] at h3
      exact h3.symm
    have h7 : ∀ u v : X, imp (cup u v) (bCompl (imp u v)) = bCompl v := by
      intro u v
      have h := hiom' v u
      have h' := congrArg bCompl h
      rw [bCompl_cap, cup_def, bCompl_imp_bCompl v (imp u v), ← cup_def u v] at h'
      exact h'
    have hcz : cap z x = bCompl (imp x (bCompl (imp x z))) := by
      rw [cap_def, bCompl_imp_bCompl, imp_bCompl_comm]
    have h3 : imp x (bCompl (cup (bCompl y) (imp x (bCompl (imp x z))))) =
        imp x (bCompl (imp x (cup (bCompl (imp x y)) (bCompl (imp x z))))) := by
      have h3' := imp_odot_cup x (bCompl y) (bCompl (imp x z))
      rw [bCompl_imp_bCompl y x] at h3'
      rw [← h3']
    have hxy : bCompl (imp x y) = bCompl (imp (bCompl y) (bCompl x)) := by
      rw [bCompl_imp_bCompl]
    have hxz : bCompl (imp x z) = bCompl (imp (bCompl z) (bCompl x)) := by
      rw [bCompl_imp_bCompl]
    calc
      imp x (cap y (cap z x))
        = imp x (bCompl (cup (bCompl y) (bCompl (cap z x)))) := by
          rw [cap_eq_bCompl_cup_bCompl]
      _ = imp x (bCompl (cup (bCompl y) (imp x (bCompl (imp x z))))) := by
          rw [hcz, bCompl_bCompl]
      _ = imp x (bCompl (imp x (cup (bCompl (imp x y)) (bCompl (imp x z))))) := h3
      _ = imp (cup x (cup (bCompl (imp x y)) (bCompl (imp x z))))
            (bCompl (imp x (cup (bCompl (imp x y)) (bCompl (imp x z))))) := by
          have harg : cup x (cup (bCompl (imp x y)) (bCompl (imp x z))) = x := by
            rw [hxy, hxz, hprop x (bCompl y) (bCompl z)]
          rw [harg]
      _ = bCompl (cup (bCompl (imp x y)) (bCompl (imp x z))) :=
          h7 x (cup (bCompl (imp x y)) (bCompl (imp x z)))
      _ = cap (imp x y) (imp x z) := (cap_eq_bCompl_cup_bCompl _ _).symm

/-- `Proposition \ref{gqw-70}(2)`: implicative-orthomodular algebras and left-orthomodular
algebras on `X` are term-equivalent via $\Phi$ and $\Psi$. -/
def ImplicativeOrthomodularAlgebra.equivLeftOrthomodularAlgebra (X : Type*) :
    ImplicativeOrthomodularAlgebra X ≃ LeftOrthomodularAlgebra X where
  toFun := toLeftOrthomodularAlgebra
  invFun := LeftOrthomodularAlgebra.toImplicativeOrthomodularAlgebra
  left_inv A := by
    cases A with
    | mk h =>
      dsimp only [toLeftOrthomodularAlgebra,
        LeftOrthomodularAlgebra.toImplicativeOrthomodularAlgebra]
      congr 1
      exact InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_toInvolutiveBEAlgebra _
  right_inv A := by
    cases A with
    | mk h =>
      dsimp only [toLeftOrthomodularAlgebra,
        LeftOrthomodularAlgebra.toImplicativeOrthomodularAlgebra]
      congr 1
      exact InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra _

@[simp]
lemma ImplicativeOrthomodularAlgebra.equivLeftOrthomodularAlgebra_apply {X : Type*}
    (A : ImplicativeOrthomodularAlgebra X) :
    equivLeftOrthomodularAlgebra X A = toLeftOrthomodularAlgebra A :=
  rfl

@[simp]
lemma ImplicativeOrthomodularAlgebra.equivLeftOrthomodularAlgebra_symm_apply {X : Type*}
    (A : LeftOrthomodularAlgebra X) :
    (equivLeftOrthomodularAlgebra X).symm A =
      LeftOrthomodularAlgebra.toImplicativeOrthomodularAlgebra A :=
  rfl

/-- Convert a meta-Wajsberg algebra into a meta-MV algebra via $\Phi$. -/
@[instance_reducible]
def MetaWajsbergAlgebra.toMetaMVAlgebra {X : Type*} (A : MetaWajsbergAlgebra X) :
    MetaMVAlgebra X where
  toInvolutiveLeftMBEAlgebra := A.toInvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra
  mCap_mOdot_mCompl_mCap x y := by
    rw [toInvolutiveLeftMBEAlgebra_mCap A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mCap A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mCompl A.toInvolutiveBEAlgebra,
      toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra]
    let : InvolutiveBEAlgebra X := A.toInvolutiveBEAlgebra
    rw [odot_def, bCompl_bCompl, A.cap_imp_cap_comm, bCompl_one]
    exact (toInvolutiveLeftMBEAlgebra_zero A.toInvolutiveBEAlgebra).symm

/-- Convert a meta-MV algebra into a meta-Wajsberg algebra via $\Psi$. -/
@[instance_reducible]
def MetaMVAlgebra.toMetaWajsbergAlgebra {X : Type*} (A : MetaMVAlgebra X) :
    MetaWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra
  cap_imp_cap_comm x y := by
    rw [toInvolutiveBEAlgebra_imp A.toInvolutiveLeftMBEAlgebra,
      toInvolutiveBEAlgebra_cap A.toInvolutiveLeftMBEAlgebra,
      toInvolutiveBEAlgebra_cap A.toInvolutiveLeftMBEAlgebra]
    let : InvolutiveLeftMBEAlgebra X := A.toInvolutiveLeftMBEAlgebra
    rw [A.mCap_mOdot_mCompl_mCap, mCompl_zero]
    exact (toInvolutiveBEAlgebra_one A.toInvolutiveLeftMBEAlgebra).symm

/-- `Proposition \ref{gqw-70}(3)`: meta-Wajsberg algebras and meta-MV algebras on `X` are
term-equivalent via $\Phi$ and $\Psi$. -/
def MetaWajsbergAlgebra.equivMetaMVAlgebra (X : Type*) :
    MetaWajsbergAlgebra X ≃ MetaMVAlgebra X where
  toFun := toMetaMVAlgebra
  invFun := MetaMVAlgebra.toMetaWajsbergAlgebra
  left_inv A := by
    cases A with
    | mk h =>
      dsimp only [toMetaMVAlgebra, MetaMVAlgebra.toMetaWajsbergAlgebra]
      congr 1
      exact InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_toInvolutiveBEAlgebra _
  right_inv A := by
    cases A with
    | mk h =>
      dsimp only [toMetaMVAlgebra, MetaMVAlgebra.toMetaWajsbergAlgebra]
      congr 1
      exact InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra _

@[simp]
lemma MetaWajsbergAlgebra.equivMetaMVAlgebra_apply {X : Type*} (A : MetaWajsbergAlgebra X) :
    equivMetaMVAlgebra X A = toMetaMVAlgebra A :=
  rfl

@[simp]
lemma MetaWajsbergAlgebra.equivMetaMVAlgebra_symm_apply {X : Type*} (A : MetaMVAlgebra X) :
    (equivMetaMVAlgebra X).symm A = MetaMVAlgebra.toMetaWajsbergAlgebra A :=
  rfl

/-- `Remark \ref{gqw-160-10}`: in an involutive BE algebra, condition `(m-Pimpl)`
`((x ⊙ y^*)^* ⊙ x^*)^* = x` is equivalent to `(Pimpl)` `(x → y) → x = x`. -/
theorem satisfiesPimpl_iff_mPimpl (X : Type*) [InvolutiveBEAlgebra X] :
    SatisfiesPimpl X ↔
      ∀ x y : X, bCompl (odot (bCompl (odot x (bCompl y))) (bCompl x)) = x := by
  constructor
  · intro h x y
    rw [← imp_eq_bCompl_odot_bCompl, ← imp_eq_bCompl_odot_bCompl]
    exact h x y
  · intro h x y
    rw [imp_eq_bCompl_odot_bCompl, imp_eq_bCompl_odot_bCompl]
    exact h x y

/-- `Remark \ref{gqw-160-10}`: implicative-orthomodular lattices are term-equivalent to
Iorgulescu's orthomodular lattices (left-orthomodular algebras satisfying `(m-Pimpl)`). -/
def ImplicativeOrthomodularLattice.equivIorgulescuOrthomodularLattice (X : Type*) :
    ImplicativeOrthomodularLattice X ≃
      { A : LeftOrthomodularAlgebra X //
        ∀ x y : X,
          @mCompl X A.toLeftMBEAlgebra
            (@mOdot X A.toLeftMBEAlgebra
              (@mCompl X A.toLeftMBEAlgebra
                (@mOdot X A.toLeftMBEAlgebra x (@mCompl X A.toLeftMBEAlgebra y)))
              (@mCompl X A.toLeftMBEAlgebra x)) = x } where
  toFun A :=
    ⟨ImplicativeOrthomodularAlgebra.toLeftOrthomodularAlgebra A.toImplicativeOrthomodularAlgebra,
      fun x y ↦ by
        rw [toInvolutiveLeftMBEAlgebra_mCompl _,
          toInvolutiveLeftMBEAlgebra_mOdot _,
          toInvolutiveLeftMBEAlgebra_mCompl _,
          toInvolutiveLeftMBEAlgebra_mOdot _,
          toInvolutiveLeftMBEAlgebra_mCompl _,
          toInvolutiveLeftMBEAlgebra_mCompl _]
        exact (@satisfiesPimpl_iff_mPimpl X A.toInvolutiveBEAlgebra).1 A.imp_imp_eq_self x y⟩
  invFun P :=
    { toImplicativeOrthomodularAlgebra :=
        LeftOrthomodularAlgebra.toImplicativeOrthomodularAlgebra P.1
      imp_imp_eq_self x y := by
        rw [toInvolutiveBEAlgebra_imp P.1.toInvolutiveLeftMBEAlgebra,
          toInvolutiveBEAlgebra_imp P.1.toInvolutiveLeftMBEAlgebra]
        exact P.2 x y }
  left_inv A := by
    cases A with
    | mk h2 =>
      dsimp only
      congr 1
      exact (ImplicativeOrthomodularAlgebra.equivLeftOrthomodularAlgebra X).left_inv _
  right_inv P := by
    rcases P with ⟨sub, hmp⟩
    dsimp only
    congr 1
    exact (ImplicativeOrthomodularAlgebra.equivLeftOrthomodularAlgebra X).right_inv sub

end TermEquivalences

end Papers.arxiv_2401_04140
