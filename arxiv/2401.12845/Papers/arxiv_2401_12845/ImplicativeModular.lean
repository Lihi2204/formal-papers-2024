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

public import Papers.arxiv_2401_12845.ImplicativeBE
public import Papers.arxiv_2401_12845.ImplicativeOrthomodularLattice

/-!
# Implicative-Modular Algebras, Modular Equivalences, and Quantum-Logic Models

This module formalizes the second half of Section 4 of Lavinia Corina Ciungu,
*"Implicative-orthomodular lattices"* (`arXiv:2401.12845v1`, lines 775–898), developing
implicative-modular (`IMOD`) algebras, their equivalent axiomatizations, their definitional
equivalences with modular algebras (`ModularAlgebra`) and modular ortholattices
(`ModularOrtholattice`), their strict inclusion in implicative-orthomodular lattices
($\mathbf{IMOD} \subsetneq \mathbf{IOML}$) and the quantum/weak-Wajsberg hierarchy, and concrete
finite and Hilbert-space models.

## Main declarations

- `IsModularLattice.orderDual_iff_vmod`, `InvolutiveLeftMBEAlgebra.IsMPImpl`,
  `InvolutiveLeftMBEAlgebra.IsPMod`, `InvolutiveLeftMBEAlgebra.isMPImpl_and_isPMod_iff_isPMod`,
  `ModularAlgebra.equivMBEModularOrtholattice`,
  `ModularOrtholattice.equivMBEModularOrtholattice`: dual-lattice modularity `(Vmod)` on `Lᵒᵈ`
  and equivalence of Iorgulescu's `(m-Pimpl) ∧ (Pmod)` presentation with `ModularAlgebra` and
  `ModularOrtholattice`.
- `InvolutiveBEAlgebra.IsIMod`, `InvolutiveBEAlgebra.IsIMod'`,
  `InvolutiveBEAlgebra.isIMod_iff_isIMod'`, `ImplicativeModularAlgebra`: implicative-modular
  algebras satisfying `(Imod)` and equivalence with `(Imod')`.
- `ImplicativeModularAlgebra.imp_bCompl_imp_bCompl_imp_comm`,
  `ImplicativeModularAlgebra.imp_bCompl_imp_bCompl_imp_bCompl_imp`,
  `ImplicativeModularAlgebra.imp_bCompl_imp_bCompl_imp_eq`,
  `ImplicativeModularAlgebra.toImplicativeOrtholattice`: identities in `IMOD` algebras and
  automatic upgrade to `ImplicativeOrtholattice` (`(Impl)`).
- `ImplicativeModularAlgebra.isIOM''`, `ImplicativeModularAlgebra.isIOM`,
  `ImplicativeModularAlgebra.isIOM'`, `ImplicativeModularAlgebra.satisfiesQW2`,
  `ImplicativeModularAlgebra.satisfiesQW1`,
  `ImplicativeModularAlgebra.toImplicativeOrthomodularAlgebra`,
  `ImplicativeModularAlgebra.toQuantumWajsbergAlgebra`,
  `ImplicativeModularAlgebra.toPreWajsbergAlgebra`,
  `ImplicativeModularAlgebra.toMetaWajsbergAlgebra`: every implicative-modular algebra satisfies
  `(Impl)` and `(QW₂)` and embeds into `IOM`, `QW`, `preW`, and `metaW` algebras without diamonds.
- `TenElementIOML.not_isIMod`, `TenElementIOML.not_exists_implicativeModularAlgebra`: Remark 4.21
  counterexample showing `TenElementIOML` violates `(Imod)` at `(a, c, e)`, proving the strict
  inclusion $\mathbf{IMOD} \subsetneq \mathbf{IOML}$.
- `InvolutiveBEAlgebra.isIMod_iff_pmod`, `ImplicativeModularAlgebra.equivModularAlgebra`,
  `Ortholattice.isIMod_implicative_iff_isModularLattice`,
  `ImplicativeModularAlgebra.equivModularOrtholattice`,
  `Fin.isModularLattice_three_and_not_nonempty_implicativeModularAlgebra`: definitional
  equivalences of `ImplicativeModularAlgebra` with `ModularAlgebra` and `ModularOrtholattice`,
  plus the `Fin 3` counterexample separating bare modular lattices from `IMOD` algebras.
- `Bool.instImplicativeModularAlgebra`, `SixElementIMOD`,
  `ClosedSubmodule.instModularOrtholattice`,
  `ClosedSubmodule.not_odot_oplus_distrib_euclideanFin2`: concrete Boolean, six-element $MO_2$,
  and finite-dimensional Hilbert-subspace implicative-modular algebras.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12845v1`), Section 4
(lines 775–898):
- Preliminaries on `(Wmod)`, `(Vmod)`, `[Def. 3.19]{Ior32}`, and `[Def. 3.20]{Ior32}`
  (lines 775–789): `IsModularLattice.iff_wmod` and `IsModularLattice.iff_vmod` (in
  `SoftLattice.lean`), `IsModularLattice.orderDual_iff_vmod`,
  `InvolutiveLeftMBEAlgebra.IsMPImpl`, `InvolutiveLeftMBEAlgebra.IsPMod`,
  `InvolutiveLeftMBEAlgebra.isMPImpl_of_isPMod`,
  `InvolutiveLeftMBEAlgebra.isMPImpl_and_isPMod_iff_isPMod`,
  `ModularAlgebra.equivMBEModularOrtholattice`, `ModularOrtholattice.equivMBEModularOrtholattice`.
- `\label{ioml-150}` (Definition 4.15): `InvolutiveBEAlgebra.IsIMod`, `ImplicativeModularAlgebra`,
  `ImplicativeModularAlgebra.ofIsIMod`, `ImplicativeModularAlgebra.isIMod`.
- `\label{ioml-150-10}` (Remark 4.16): `InvolutiveBEAlgebra.IsIMod'`,
  `InvolutiveBEAlgebra.isIMod_iff_isIMod'`, `ImplicativeModularAlgebra.ofIsIMod'`,
  `ImplicativeModularAlgebra.imp_imp_imp_eq`.
- `\label{ioml-150-20}` (Remark 4.17): `InvolutiveBEAlgebra.isIMod_iff_pmod`,
  `ImplicativeModularAlgebra.equivModularAlgebra`, `Ortholattice.isIMod_implicative_iff_wmod`,
  `Ortholattice.isIMod_implicative_iff_isModularLattice`,
  `ImplicativeModularAlgebra.equivModularOrtholattice`,
  `Fin.isModularLattice_three_and_not_nonempty_implicativeModularAlgebra`.
- `\label{ioml-160}` (Proposition 4.18):
  `ImplicativeModularAlgebra.imp_bCompl_imp_bCompl_imp_comm`,
  `ImplicativeModularAlgebra.imp_bCompl_imp_bCompl_imp_bCompl_imp`,
  `ImplicativeModularAlgebra.imp_bCompl_imp_bCompl_imp_eq`,
  `ImplicativeModularAlgebra.toImplicativeOrtholattice`, `ImplicativeModularAlgebra.isImplicative`.
- `\label{ioml-170}` (Theorem 4.19) and `\label{ioml-180}` (Corollary 4.20):
  `ImplicativeModularAlgebra.isIOM''`, `ImplicativeModularAlgebra.isIOM`,
  `ImplicativeModularAlgebra.isIOM'`, `ImplicativeModularAlgebra.satisfiesQW2`,
  `ImplicativeModularAlgebra.isImplicative_and_satisfiesQW2`,
  `ImplicativeModularAlgebra.satisfiesQW1`,
  `ImplicativeModularAlgebra.toImplicativeOrthomodularAlgebra`,
  `ImplicativeModularAlgebra.toQuantumWajsbergAlgebra`,
  `ImplicativeModularAlgebra.toPreWajsbergAlgebra`,
  `ImplicativeModularAlgebra.toMetaWajsbergAlgebra`.
- `\label{ioml-200}` (Remark 4.21): `TenElementIOML.not_isIMod`,
  `TenElementIOML.not_exists_implicativeModularAlgebra`.
- `\label{ioml-210}` (Example 4.22): `SixElementIMOD`,
  `SixElementIMOD.instImplicativeModularAlgebra`, `SixElementIMOD.cap_eq_capTable`,
  `SixElementIMOD.cap_not_comm`, `SixElementIMOD.odot_oplus_not_distrib`.

## Formalization Notes

- **Remark 4.17 (`\label{ioml-150-20}`, `main.tex` lines 812–814)**: The first half of Remark 4.17
  asserts that using the mutually inverse transformations $\varphi$ ($x \to y := (x \wedge y')'$)
  and $\psi$ ($x \wedge y := (x \to y^*)^*$, $x' := x^*$) from Proposition 4.8,
  axioms `(Imod)` and `(Wmod)` are equivalent and *"hence the implicative-modular algebras are
  definitionally equivalent to modular lattices"*. Taken literally for bare modular lattices
  $(X, \wedge, \vee)$, this omits the involutive orthocomplementation $'$ required to define
  $\varphi$ and recovered by $\psi$: the 3-element chain `Fin 3` (`0 < 1 < 2`) is a nontrivial
  bounded modular lattice, yet admits no `Ortholattice` structure and hence no
  `ImplicativeModularAlgebra` structure
  (`Fin.isModularLattice_three_and_not_nonempty_implicativeModularAlgebra`). Restoring the ambient
  ortholattice data—as in Proposition 4.8 and Iorgulescu `[Def. 3.19]{Ior32}`
  cited immediately above on lines 780–787—implicative-modular algebras are definitionally
  equivalent via $\varphi$ and $\psi$ to **modular ortholattices**
  (`ImplicativeModularAlgebra.equivModularOrtholattice`), and on any ortholattice `(Imod)` is
  equivalent to `(Wmod)` (`Ortholattice.isIMod_implicative_iff_wmod`). The second half of
  Remark 4.17 (equivalence of `ImplicativeModularAlgebra` with `ModularAlgebra` via $\Phi$ and
  $\Psi$) holds as stated (`ImplicativeModularAlgebra.equivModularAlgebra`).
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra
open LeftMBEAlgebra InvolutiveLeftMBEAlgebra

namespace Papers.arxiv_2401_12845

open Papers.arxiv_2401_12845.InvolutiveBEAlgebra

section ModularPreliminaries

/-- Dual-lattice modularity characterization: the order dual `Lᵒᵈ` of a lattice `L` is modular iff
`L` satisfies `(Vmod)`: $x \sqcup (y \sqcap (x \sqcup z)) = (x \sqcup y) \sqcap (x \sqcup z)$. -/
theorem IsModularLattice.orderDual_iff_vmod {L : Type*} [Lattice L] :
    IsModularLattice Lᵒᵈ ↔ ∀ x y z : L, x ⊔ (y ⊓ (x ⊔ z)) = (x ⊔ y) ⊓ (x ⊔ z) := by
  rw [IsModularLattice.iff_wmod]
  refine ⟨fun h x y z ↦ congrArg OrderDual.ofDual
    (h (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z)),
    fun h x y z ↦ congrArg OrderDual.toDual
    (h (OrderDual.ofDual x) (OrderDual.ofDual y) (OrderDual.ofDual z))⟩

namespace InvolutiveLeftMBEAlgebra

variable (X : Type*) [InvolutiveLeftMBEAlgebra X]

/-- Axiom `(m-Pimpl)` in an involutive left-m-BE algebra:
$((x \odot y^*)^* \odot x^*)^* = x$ for all $x, y \in X$. -/
def IsMPImpl : Prop :=
  ∀ x y : X, mCompl (mOdot (mCompl (mOdot x (mCompl y))) (mCompl x)) = x

/-- Definitional unfolding of `InvolutiveLeftMBEAlgebra.IsMPImpl`. -/
lemma isMPImpl_def :
    IsMPImpl X = ∀ x y : X, mCompl (mOdot (mCompl (mOdot x (mCompl y))) (mCompl x)) = x := rfl

/-- Axiom `(Pmod)` in an involutive left-m-BE algebra:
$x \odot (y \oplus (x \odot z)) = (x \odot y) \oplus (x \odot z)$ for all $x, y, z \in X$. -/
def IsPMod : Prop :=
  ∀ x y z : X, mOdot x (mOplus y (mOdot x z)) = mOplus (mOdot x y) (mOdot x z)

/-- Definitional unfolding of `InvolutiveLeftMBEAlgebra.IsPMod`. -/
lemma isPMod_def :
    IsPMod X = ∀ x y z : X, mOdot x (mOplus y (mOdot x z)) = mOplus (mOdot x y) (mOdot x z) := rfl

variable {X}

@[simp, grind =] lemma isMPImpl_iff :
    IsMPImpl X ↔ ∀ x y : X, mCompl (mOdot (mCompl (mOdot x (mCompl y))) (mCompl x)) = x := Iff.rfl

@[simp, grind =] lemma isPMod_iff :
    IsPMod X ↔ ∀ x y z : X, mOdot x (mOplus y (mOdot x z)) = mOplus (mOdot x y) (mOdot x z) :=
  Iff.rfl

/-- In any involutive left-m-BE algebra, `(Pmod)` implies `(m-Pimpl)`. -/
theorem isMPImpl_of_isPMod (h : IsPMod X) : IsMPImpl X := by
  let M : ModularAlgebra X := { mOdot_mOplus_mOdot := isPMod_iff.1 h }
  exact isMPImpl_iff.2 (@ModularAlgebra.mOplus_mOdot_bCompl X M)

/-- Redundancy of `(m-Pimpl)` in the multiplicative presentation of modular ortholattices:
`(m-Pimpl) ∧ (Pmod)` is equivalent to `(Pmod)` alone in any involutive left-m-BE algebra. -/
theorem isMPImpl_and_isPMod_iff_isPMod : (IsMPImpl X ∧ IsPMod X) ↔ IsPMod X :=
  ⟨And.right, fun h ↦ ⟨isMPImpl_of_isPMod h, h⟩⟩

end InvolutiveLeftMBEAlgebra

open Papers.arxiv_2401_12845.InvolutiveLeftMBEAlgebra

namespace ModularAlgebra

/-- Construct a `ModularAlgebra` from `[InvolutiveLeftMBEAlgebra X]` satisfying `IsPMod X`. -/
@[instance_reducible] def ofIsPMod {X : Type*} [InvolutiveLeftMBEAlgebra X] (h : IsPMod X) :
    ModularAlgebra X where mOdot_mOplus_mOdot := isPMod_iff.1 h

/-- Every `ModularAlgebra` satisfies `IsPMod`. -/
lemma isPMod {X : Type*} [ModularAlgebra X] : IsPMod X :=
  isPMod_iff.2 _root_.ModularAlgebra.mOdot_mOplus_mOdot

/-- Every `ModularAlgebra` satisfies `IsMPImpl`. -/
lemma isMPImpl {X : Type*} [ModularAlgebra X] : IsMPImpl X := isMPImpl_of_isPMod isPMod

/-- Bundled equivalence between `ModularAlgebra X` and involutive left-m-BE algebras satisfying
both `(m-Pimpl)` and `(Pmod)`. -/
def equivMBEModularOrtholattice (X : Type*) :
    ModularAlgebra X ≃
      { A : InvolutiveLeftMBEAlgebra X // @IsMPImpl X A ∧ @IsPMod X A } where
  toFun M := ⟨M.toInvolutiveLeftMBEAlgebra, ⟨@isMPImpl X M, @isPMod X M⟩⟩
  invFun P := @ofIsPMod X P.1 P.2.2
  left_inv _ := ModularAlgebra.ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := Subtype.ext (InvolutiveLeftMBEAlgebra.ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl))

@[simp] lemma equivMBEModularOrtholattice_apply_val {X : Type*} (M : ModularAlgebra X) :
    (equivMBEModularOrtholattice X M).1 = M.toInvolutiveLeftMBEAlgebra := rfl
@[simp] lemma equivMBEModularOrtholattice_symm_apply {X : Type*}
    (P : { A : InvolutiveLeftMBEAlgebra X // @IsMPImpl X A ∧ @IsPMod X A }) :
    (equivMBEModularOrtholattice X).symm P = @ofIsPMod X P.1 P.2.2 := rfl

end ModularAlgebra

namespace ModularOrtholattice

/-- Bundled equivalence between `ModularOrtholattice X` and involutive left-m-BE algebras
satisfying `(m-Pimpl)` and `(Pmod)`. -/
def equivMBEModularOrtholattice (X : Type*) :
    ModularOrtholattice X ≃
      { A : InvolutiveLeftMBEAlgebra X // @IsMPImpl X A ∧ @IsPMod X A } :=
  (ModularAlgebra.equivModularOrtholattice X).symm.trans
    (ModularAlgebra.equivMBEModularOrtholattice X)

@[simp] lemma equivMBEModularOrtholattice_apply_mOdot {X : Type*}
    (L : ModularOrtholattice X) (x y : X) :
    @mOdot X (equivMBEModularOrtholattice X L).1.toLeftMBEAlgebra x y =
      @Min.min X L.toMin x y := rfl
@[simp] lemma equivMBEModularOrtholattice_apply_mCompl {X : Type*}
    (L : ModularOrtholattice X) (x : X) :
    @mCompl X (equivMBEModularOrtholattice X L).1.toLeftMBEAlgebra x =
      @Compl.compl X L.toCompl x := rfl
@[simp] lemma equivMBEModularOrtholattice_apply_one {X : Type*} (L : ModularOrtholattice X) :
    @One.one X (equivMBEModularOrtholattice X L).1.toOne = @Top.top X L.toTop := rfl
@[simp] lemma equivMBEModularOrtholattice_apply_zero {X : Type*} (L : ModularOrtholattice X) :
    @Zero.zero X (equivMBEModularOrtholattice X L).1.toZero = @Bot.bot X L.toBot := rfl
@[simp] lemma equivMBEModularOrtholattice_symm_apply_min {X : Type*}
    (P : { A : InvolutiveLeftMBEAlgebra X // @IsMPImpl X A ∧ @IsPMod X A }) (x y : X) :
    @Min.min X ((equivMBEModularOrtholattice X).symm P).toMin x y =
      @mOdot X P.1.toLeftMBEAlgebra x y := rfl
@[simp] lemma equivMBEModularOrtholattice_symm_apply_max {X : Type*}
    (P : { A : InvolutiveLeftMBEAlgebra X // @IsMPImpl X A ∧ @IsPMod X A }) (x y : X) :
    @Max.max X ((equivMBEModularOrtholattice X).symm P).toMax x y =
      @mOplus X P.1.toLeftMBEAlgebra x y := rfl
@[simp] lemma equivMBEModularOrtholattice_symm_apply_compl {X : Type*}
    (P : { A : InvolutiveLeftMBEAlgebra X // @IsMPImpl X A ∧ @IsPMod X A }) (x : X) :
    @Compl.compl X ((equivMBEModularOrtholattice X).symm P).toCompl x =
      @mCompl X P.1.toLeftMBEAlgebra x := rfl

end ModularOrtholattice

end ModularPreliminaries

namespace InvolutiveBEAlgebra

variable (X : Type*) [InvolutiveBEAlgebra X]

/-- Axiom `(Imod)` in an involutive BE algebra:
$(x \to (y \to (x \to z)^*)^*)^* = (x \to y) \to (x \to z)^*$ for all $x, y, z \in X$. -/
def IsIMod : Prop :=
  ∀ x y z : X,
    bCompl (imp x (bCompl (imp y (bCompl (imp x z))))) = imp (imp x y) (bCompl (imp x z))

/-- Definitional unfolding of `InvolutiveBEAlgebra.IsIMod`. -/
lemma isIMod_def :
    IsIMod X =
      ∀ x y z : X,
        bCompl (imp x (bCompl (imp y (bCompl (imp x z))))) = imp (imp x y) (bCompl (imp x z)) :=
  rfl

/-- Axiom `(Imod')` in an involutive BE algebra:
$((z \to x) \to y) \to x = ((y \to x) \to (z \to x)^*)^*$ for all $x, y, z \in X$. -/
def IsIMod' : Prop :=
  ∀ x y z : X, imp (imp (imp z x) y) x = bCompl (imp (imp y x) (bCompl (imp z x)))

/-- Definitional unfolding of `InvolutiveBEAlgebra.IsIMod'`. -/
lemma isIMod'_def :
    IsIMod' X =
      ∀ x y z : X, imp (imp (imp z x) y) x = bCompl (imp (imp y x) (bCompl (imp z x))) := rfl

variable {X}

@[simp, grind =] lemma isIMod_iff :
    IsIMod X ↔
      ∀ x y z : X,
        bCompl (imp x (bCompl (imp y (bCompl (imp x z))))) = imp (imp x y) (bCompl (imp x z)) :=
  Iff.rfl

@[simp, grind =] lemma isIMod'_iff :
    IsIMod' X ↔
      ∀ x y z : X, imp (imp (imp z x) y) x = bCompl (imp (imp y x) (bCompl (imp z x))) :=
  Iff.rfl

/-- In any involutive BE algebra, axioms `(Imod)` and `(Imod')` are equivalent. -/
theorem isIMod_iff_isIMod' : IsIMod X ↔ IsIMod' X := by
  rw [isIMod_iff, isIMod'_iff]
  have key : ∀ u v w : X,
      (bCompl (imp u (bCompl (imp v (bCompl (imp u w))))) = imp (imp u v) (bCompl (imp u w))) ↔
        (imp (imp (imp (bCompl w) (bCompl u)) (bCompl v)) (bCompl u) =
          bCompl (imp (imp (bCompl v) (bCompl u)) (bCompl (imp (bCompl w) (bCompl u))))) := by
    intro u v w
    rw [← bCompl_inj, bCompl_bCompl, imp_bCompl_comm u (imp v (bCompl (imp u w))),
      imp_bCompl_comm v (imp u w), ← bCompl_imp_bCompl w u, ← bCompl_imp_bCompl v u]
  refine ⟨fun h x y z ↦ ?_, fun h u v w ↦ (key u v w).2 (h (bCompl u) (bCompl v) (bCompl w))⟩
  simpa only [bCompl_bCompl] using (key (bCompl x) (bCompl y) (bCompl z)).1
    (h (bCompl x) (bCompl y) (bCompl z))

end InvolutiveBEAlgebra

/-- An *implicative-modular algebra* (`IMOD` algebra) is an involutive BE algebra satisfying
axiom `(Imod)`: $(x \to (y \to (x \to z)^*)^*)^* = (x \to y) \to (x \to z)^*$. -/
class ImplicativeModularAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(Imod)`: $(x \to (y \to (x \to z)^*)^*)^* = (x \to y) \to (x \to z)^*$. -/
  bCompl_imp_bCompl_imp_bCompl_imp (x y z : X) :
    bCompl (imp x (bCompl (imp y (bCompl (imp x z))))) = imp (imp x y) (bCompl (imp x z))

namespace ImplicativeModularAlgebra

/-- Extensionality for `ImplicativeModularAlgebra` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeModularAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Construct an `ImplicativeModularAlgebra` from `[InvolutiveBEAlgebra X]` and `IsIMod X`. -/
@[instance_reducible] def ofIsIMod {X : Type*} [InvolutiveBEAlgebra X] (h : IsIMod X) :
    ImplicativeModularAlgebra X where bCompl_imp_bCompl_imp_bCompl_imp := isIMod_iff.1 h

/-- Every `ImplicativeModularAlgebra` satisfies `IsIMod`. -/
lemma isIMod {X : Type*} [ImplicativeModularAlgebra X] : IsIMod X :=
  isIMod_iff.2 bCompl_imp_bCompl_imp_bCompl_imp

/-- Construct an `ImplicativeModularAlgebra` from `[InvolutiveBEAlgebra X]` and `IsIMod' X`. -/
@[instance_reducible] def ofIsIMod' {X : Type*} [InvolutiveBEAlgebra X] (h : IsIMod' X) :
    ImplicativeModularAlgebra X := ofIsIMod (isIMod_iff_isIMod'.2 h)

/-- Every `ImplicativeModularAlgebra` satisfies `IsIMod'`. -/
lemma isIMod' {X : Type*} [ImplicativeModularAlgebra X] : IsIMod' X :=
  isIMod_iff_isIMod'.1 isIMod

/-- Equivalent modularity identity `(Imod')` in an implicative-modular algebra:
$((z \to x) \to y) \to x = ((y \to x) \to (z \to x)^*)^*$. -/
theorem imp_imp_imp_eq {X : Type*} [ImplicativeModularAlgebra X] (x y z : X) :
    imp (imp (imp z x) y) x = bCompl (imp (imp y x) (bCompl (imp z x))) :=
  (isIMod'_iff.1 isIMod') x y z

end ImplicativeModularAlgebra

namespace InvolutiveBEAlgebra

/-- Every involutive BE algebra satisfying `(Imod)` is implicative (`(Impl)`). -/
theorem isImplicative_of_isIMod {X : Type*} [InvolutiveBEAlgebra X] (h : IsIMod X) :
    BEAlgebra.IsImplicative X := by
  rw [BEAlgebra.isImplicative_iff]
  intro x y
  have h0 := (isIMod_iff.1 h) x 0 y
  rw [zero_imp, bCompl_one, ← bCompl_def, bCompl_bCompl, bCompl_imp_bCompl] at h0
  exact h0.symm

/-- Every involutive BE algebra satisfying `(Imod)` satisfies `(IOM'')`:
$x \Cup (x \to y)^* = x$. -/
theorem isIOM''_of_isIMod {X : Type*} [InvolutiveBEAlgebra X] (h : IsIMod X) : IsIOM'' X := by
  rw [isIOM''_iff]
  intro x y
  calc
    cup x (bCompl (imp x y))
      = imp (imp x (bCompl (imp x y))) (bCompl (imp x y)) := cup_def _ _
    _ = bCompl (imp x (bCompl (imp (bCompl (imp x y)) (bCompl (imp x y))))) :=
        ((isIMod_iff.1 h) x (bCompl (imp x y)) y).symm
    _ = x := by rw [BEAlgebra.imp_self, bCompl_one, ← bCompl_def, bCompl_bCompl]

end InvolutiveBEAlgebra

namespace ImplicativeModularAlgebra

section Calculus

variable {X : Type*} [ImplicativeModularAlgebra X]

/-- Exchange identity $x \to (y \to (x \to z)^*)^* = x \to (z \to (x \to y)^*)^*$ in an
implicative-modular algebra. -/
theorem imp_bCompl_imp_bCompl_imp_comm (x y z : X) :
    imp x (bCompl (imp y (bCompl (imp x z)))) = imp x (bCompl (imp z (bCompl (imp x y)))) := by
  apply bCompl_injective
  rw [bCompl_imp_bCompl_imp_bCompl_imp, imp_bCompl_comm (imp x y) (imp x z),
    ← bCompl_imp_bCompl_imp_bCompl_imp]

/-- Annihilation identity $x \to (y \to (x \to (x \to y)^*)^*)^* = x^*$ in an
implicative-modular algebra. -/
@[simp, grind =] theorem imp_bCompl_imp_bCompl_imp_bCompl_imp (x y : X) :
    imp x (bCompl (imp y (bCompl (imp x (bCompl (imp x y)))))) = bCompl x := by
  rw [imp_bCompl_imp_bCompl_imp_comm, BEAlgebra.imp_self, bCompl_one, ← bCompl_def]

/-- Reduction $(x \to y^*) \to (x \to y)^* = (x \to (x^* \Cap y^*))^*$ in an implicative-modular
algebra. -/
theorem imp_bCompl_imp_bCompl_imp_eq (x y : X) :
    imp (imp x (bCompl y)) (bCompl (imp x y)) = bCompl (imp x (cap (bCompl x) (bCompl y))) := by
  rw [← bCompl_imp_bCompl_imp_bCompl_imp, bCompl_imp_bCompl y (imp x y), ← cup_def, bCompl_cup]

end Calculus

/-- Every implicative-modular algebra is an implicative-ortholattice (`(Impl)` holds). -/
instance (priority := 100) toImplicativeOrtholattice {X : Type*} [ImplicativeModularAlgebra X] :
    ImplicativeOrtholattice X where
  imp_imp_eq_left := BEAlgebra.isImplicative_iff.1 (isImplicative_of_isIMod isIMod)

/-- Every `ImplicativeModularAlgebra` satisfies `BEAlgebra.IsImplicative`. -/
lemma isImplicative {X : Type*} [ImplicativeModularAlgebra X] : BEAlgebra.IsImplicative X :=
  ImplicativeOrtholattice.isImplicative X

/-- Every `ImplicativeModularAlgebra` satisfies `(IOM'')`: $x \Cup (x \to y)^* = x$. -/
lemma isIOM'' {X : Type*} [ImplicativeModularAlgebra X] : IsIOM'' X := isIOM''_of_isIMod isIMod

/-- Every `ImplicativeModularAlgebra` satisfies `(IOM)`: $x \Cap (y \to x) = x$. -/
lemma isIOM {X : Type*} [ImplicativeModularAlgebra X] : IsIOM X := isIOM_iff_isIOM''.2 isIOM''

/-- Every `ImplicativeModularAlgebra` satisfies `(IOM')`: $x \Cap (x^* \to y) = x$. -/
lemma isIOM' {X : Type*} [ImplicativeModularAlgebra X] : IsIOM' X := isIOM'_iff_isIOM''.2 isIOM''

/-- Every `ImplicativeModularAlgebra` satisfies `(QW₂)`. -/
lemma satisfiesQW2 {X : Type*} [ImplicativeModularAlgebra X] : SatisfiesQW2 X :=
  satisfiesQW2_iff_isIOM.2 isIOM

/-- Every `ImplicativeModularAlgebra` satisfies both `(Impl)` and `(QW₂)` (the defining conditions
of an implicative-orthomodular lattice). -/
theorem isImplicative_and_satisfiesQW2 (X : Type*) [ImplicativeModularAlgebra X] :
    BEAlgebra.IsImplicative X ∧ SatisfiesQW2 X := ⟨isImplicative, satisfiesQW2⟩

/-- Every `ImplicativeModularAlgebra` satisfies `(QW₁)`: $x \to (x \Cap y) = x \to y$. -/
lemma satisfiesQW1 {X : Type*} [ImplicativeModularAlgebra X] : SatisfiesQW1 X := by
  rw [satisfiesQW1_iff]
  intro x y
  let u : X := imp (bCompl x) (bCompl y)
  have hx : bCompl (imp x (bCompl u)) = x :=
    ImplicativeOrtholattice.bCompl_imp_bCompl_imp_bCompl x (bCompl y)
  have hu : imp u (bCompl (imp u (bCompl y))) = y := by
    calc
      imp u (bCompl (imp u (bCompl y)))
        = imp (imp u (bCompl y)) (bCompl u) := imp_bCompl_comm u (imp u (bCompl y))
      _ = imp (imp y (bCompl u)) (bCompl u) := by rw [imp_bCompl_comm u y]
      _ = cup y (bCompl u) := (cup_def y (bCompl u)).symm
      _ = bCompl (cap (bCompl y) u) := by rw [cup_eq_bCompl_cap_bCompl, bCompl_bCompl]
      _ = bCompl (bCompl y) := by rw [(isIOM_iff.1 isIOM) (bCompl y) (bCompl x)]
      _ = y := bCompl_bCompl y
  calc
    imp x (cap x y)
      = imp (bCompl (imp x (bCompl u))) (bCompl (imp u (bCompl y))) := by rw [hx, cap_def]
    _ = imp x (imp u (bCompl (imp u (bCompl y)))) := by rw [bCompl_imp_imp, bCompl_bCompl]
    _ = imp x y := by rw [hu]

/-- Every `ImplicativeModularAlgebra` satisfies `(QW₃)` (`IsMetaWajsberg`). -/
lemma isMetaWajsberg {X : Type*} [ImplicativeModularAlgebra X] : IsMetaWajsberg X :=
  isMetaWajsberg_of_satisfiesQW1 satisfiesQW1

/-- Every implicative-modular algebra is an implicative-orthomodular algebra. -/
instance (priority := 100) toImplicativeOrthomodularAlgebra
    {X : Type*} [ImplicativeModularAlgebra X] : ImplicativeOrthomodularAlgebra X where
  imp_cap_cap_right := satisfiesQW2_iff.1 satisfiesQW2

/-- Every implicative-modular algebra is a quantum-Wajsberg algebra. -/
instance (priority := 100) toQuantumWajsbergAlgebra
    {X : Type*} [ImplicativeModularAlgebra X] : QuantumWajsbergAlgebra X where
  imp_cap_cap := qw_iff_satisfiesQW1_and_satisfiesQW2.2 ⟨satisfiesQW1, satisfiesQW2⟩

/-- Every implicative-modular algebra is a pre-Wajsberg algebra. -/
instance (priority := 100) toPreWajsbergAlgebra
    {X : Type*} [ImplicativeModularAlgebra X] : PreWajsbergAlgebra X where
  imp_cap_left := satisfiesQW1_iff.1 satisfiesQW1

/-- Every implicative-modular algebra is a meta-Wajsberg algebra. -/
instance (priority := 100) toMetaWajsbergAlgebra
    {X : Type*} [ImplicativeModularAlgebra X] : MetaWajsbergAlgebra X where
  cap_imp_cap_eq_one := isMetaWajsberg_iff.1 isMetaWajsberg

end ImplicativeModularAlgebra

section ModularEquivalences

namespace InvolutiveBEAlgebra

/-- In any involutive BE algebra, `(Imod)` is equivalent to `(Pmod)` in the derived operations
$\odot$ and $\oplus$: $x \odot (y \oplus (x \odot z)) = (x \odot y) \oplus (x \odot z)$. -/
theorem isIMod_iff_pmod {X : Type*} [InvolutiveBEAlgebra X] :
    IsIMod X ↔ ∀ x y z : X, odot x (oplus y (odot x z)) = oplus (odot x y) (odot x z) := by
  rw [isIMod_iff]
  have hLHS : ∀ x y z : X,
      odot x (oplus y (odot x z)) =
        bCompl (imp x (bCompl (imp (bCompl y) (bCompl (imp x (bCompl z)))))) := by
    intro x y z; rw [odot_def, oplus_def, odot_def]
  have hRHS : ∀ x y z : X,
      oplus (odot x y) (odot x z) =
        imp (imp x (bCompl y)) (bCompl (imp x (bCompl z))) := by
    intro x y z; rw [oplus_def, odot_def, odot_def, bCompl_bCompl]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [hLHS, hRHS]; exact h x (bCompl y) (bCompl z)
  · have h' := h x (bCompl y) (bCompl z)
    rwa [hLHS, hRHS, bCompl_bCompl, bCompl_bCompl] at h'

/-- Equivalence of `(Imod)` with `InvolutiveLeftMBEAlgebra.IsPMod` across transformation $\Phi$. -/
theorem isIMod_iff_isPMod {X : Type*} (A : InvolutiveBEAlgebra X) :
    @IsIMod X A ↔ @InvolutiveLeftMBEAlgebra.IsPMod X A.toInvolutiveLeftMBEAlgebra := by
  let : InvolutiveBEAlgebra X := A
  rw [isIMod_iff_pmod, @InvolutiveLeftMBEAlgebra.isPMod_iff X A.toInvolutiveLeftMBEAlgebra]
  simp only [toInvolutiveLeftMBEAlgebra_mOdot, toInvolutiveLeftMBEAlgebra_mOplus]

end InvolutiveBEAlgebra

namespace InvolutiveLeftMBEAlgebra

/-- Equivalence of `IsPMod` with `InvolutiveBEAlgebra.IsIMod` across transformation $\Psi$. -/
theorem isPMod_iff_isIMod {X : Type*} (M : InvolutiveLeftMBEAlgebra X) :
    @IsPMod X M ↔ @IsIMod X M.toInvolutiveBEAlgebra := by
  rw [InvolutiveBEAlgebra.isIMod_iff_isPMod, toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra]

end InvolutiveLeftMBEAlgebra

namespace ImplicativeModularAlgebra

/-- Transformation $\Phi$: associates to an implicative-modular algebra `(X, →, *, 1)` a modular
algebra `(X, ⊙, *, 1)` with $x \odot y := (x \to y^*)^*$. -/
@[instance_reducible] def toModularAlgebra {X : Type*} (A : ImplicativeModularAlgebra X) :
    ModularAlgebra X :=
  @ModularAlgebra.ofIsPMod X A.toInvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra
    ((InvolutiveBEAlgebra.isIMod_iff_isPMod A.toInvolutiveBEAlgebra).1 (@isIMod X A))

lemma toModularAlgebra_one {X : Type*} (A : ImplicativeModularAlgebra X) :
    @One.one X A.toModularAlgebra.toOne = @One.one X A.toOne :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_one A.toInvolutiveBEAlgebra
lemma toModularAlgebra_zero {X : Type*} (A : ImplicativeModularAlgebra X) :
    @Zero.zero X A.toModularAlgebra.toZero = @Zero.zero X A.toZero :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_zero A.toInvolutiveBEAlgebra
lemma toModularAlgebra_mOdot {X : Type*} (A : ImplicativeModularAlgebra X) (x y : X) :
    @mOdot X A.toModularAlgebra.toLeftMBEAlgebra x y = @odot X A.toInvolutiveBEAlgebra x y :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra x y
lemma toModularAlgebra_mCompl {X : Type*} (A : ImplicativeModularAlgebra X) (x : X) :
    @mCompl X A.toModularAlgebra.toLeftMBEAlgebra x = @bCompl X A.toBoundedBEAlgebra x :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCompl A.toInvolutiveBEAlgebra x
lemma toModularAlgebra_mOplus {X : Type*} (A : ImplicativeModularAlgebra X) (x y : X) :
    @mOplus X A.toModularAlgebra.toLeftMBEAlgebra x y = @oplus X A.toInvolutiveBEAlgebra x y :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOplus A.toInvolutiveBEAlgebra x y

end ImplicativeModularAlgebra

namespace ModularAlgebra

/-- Transformation $\Psi$: associates to a modular algebra `(X, ⊙, *, 1)` an implicative-modular
algebra `(X, →, *, 1)` with $x \to y := (x \odot y^*)^*$. -/
@[instance_reducible] def toImplicativeModularAlgebra {X : Type*} (M : ModularAlgebra X) :
    ImplicativeModularAlgebra X :=
  @ImplicativeModularAlgebra.ofIsIMod X M.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra
    ((InvolutiveLeftMBEAlgebra.isPMod_iff_isIMod M.toInvolutiveLeftMBEAlgebra).1 (@isPMod X M))

lemma toImplicativeModularAlgebra_one {X : Type*} (M : ModularAlgebra X) :
    @One.one X (toImplicativeModularAlgebra M).toOne = @One.one X M.toOne :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_one M.toInvolutiveLeftMBEAlgebra
lemma toImplicativeModularAlgebra_zero {X : Type*} (M : ModularAlgebra X) :
    @Zero.zero X (toImplicativeModularAlgebra M).toZero = @Zero.zero X M.toZero :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_zero M.toInvolutiveLeftMBEAlgebra
lemma toImplicativeModularAlgebra_imp {X : Type*} (M : ModularAlgebra X) (x y : X) :
    @imp X (toImplicativeModularAlgebra M).toBEAlgebra x y =
      @mCompl X M.toLeftMBEAlgebra (@mOdot X M.toLeftMBEAlgebra x
        (@mCompl X M.toLeftMBEAlgebra y)) :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_imp M.toInvolutiveLeftMBEAlgebra x y
lemma toImplicativeModularAlgebra_bCompl {X : Type*} (M : ModularAlgebra X) (x : X) :
    @bCompl X (toImplicativeModularAlgebra M).toBoundedBEAlgebra x =
      @mCompl X M.toLeftMBEAlgebra x :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_bCompl M.toInvolutiveLeftMBEAlgebra x
lemma toImplicativeModularAlgebra_odot {X : Type*} (M : ModularAlgebra X) (x y : X) :
    @odot X (toImplicativeModularAlgebra M).toInvolutiveBEAlgebra x y =
      @mOdot X M.toLeftMBEAlgebra x y :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_odot M.toInvolutiveLeftMBEAlgebra x y
lemma toImplicativeModularAlgebra_oplus {X : Type*} (M : ModularAlgebra X) (x y : X) :
    @oplus X (toImplicativeModularAlgebra M).toInvolutiveBEAlgebra x y =
      @mOplus X M.toLeftMBEAlgebra x y :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_oplus M.toInvolutiveLeftMBEAlgebra x y

end ModularAlgebra

namespace ImplicativeModularAlgebra

/-- Definitional equivalence between implicative-modular algebras and modular algebras on `X` via
the mutually inverse transformations $\Phi$ and $\Psi$. -/
def equivModularAlgebra (X : Type*) : ImplicativeModularAlgebra X ≃ ModularAlgebra X where
  toFun := toModularAlgebra
  invFun := ModularAlgebra.toImplicativeModularAlgebra
  left_inv A := by
    refine ext
      ((ModularAlgebra.toImplicativeModularAlgebra_one A.toModularAlgebra).trans
        (toModularAlgebra_one A))
      ((ModularAlgebra.toImplicativeModularAlgebra_zero A.toModularAlgebra).trans
        (toModularAlgebra_zero A))
      fun x y ↦ ?_
    rw [ModularAlgebra.toImplicativeModularAlgebra_imp, toModularAlgebra_mCompl,
      toModularAlgebra_mOdot, toModularAlgebra_mCompl]
    exact (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm
  right_inv M :=
    ModularAlgebra.ext
      ((toModularAlgebra_one (ModularAlgebra.toImplicativeModularAlgebra M)).trans
        (ModularAlgebra.toImplicativeModularAlgebra_one M))
      ((toModularAlgebra_zero (ModularAlgebra.toImplicativeModularAlgebra M)).trans
        (ModularAlgebra.toImplicativeModularAlgebra_zero M))
      (fun x y ↦ (toModularAlgebra_mOdot (ModularAlgebra.toImplicativeModularAlgebra M) x y).trans
        (ModularAlgebra.toImplicativeModularAlgebra_odot M x y))
      (fun x ↦ (toModularAlgebra_mCompl (ModularAlgebra.toImplicativeModularAlgebra M) x).trans
        (ModularAlgebra.toImplicativeModularAlgebra_bCompl M x))

@[simp] lemma equivModularAlgebra_apply {X : Type*} (A : ImplicativeModularAlgebra X) :
    equivModularAlgebra X A = A.toModularAlgebra := rfl
@[simp] lemma equivModularAlgebra_symm_apply {X : Type*} (M : ModularAlgebra X) :
    (equivModularAlgebra X).symm M = ModularAlgebra.toImplicativeModularAlgebra M := rfl

end ImplicativeModularAlgebra

namespace Ortholattice

/-- On any ortholattice `X`, axiom `(Imod)` on `Ortholattice.Implicative X` is equivalent to
the lattice modularity equation `(Wmod)`:
$x \sqcap (y \sqcup (x \sqcap z)) = (x \sqcap y) \sqcup (x \sqcap z)$. -/
theorem isIMod_implicative_iff_wmod {X : Type*} [Ortholattice X] :
    IsIMod (Ortholattice.Implicative X) ↔ ∀ x y z : X, x ⊓ (y ⊔ (x ⊓ z)) = (x ⊓ y) ⊔ (x ⊓ z) := by
  rw [isIMod_iff_pmod]
  constructor
  · intro h x y z
    have h' := h (toImplicative X x) (toImplicative X y) (toImplicative X z)
    simp only [implicative_odot, implicative_oplus] at h'
    exact (toImplicative X).injective h'
  · intro h x y z
    rcases (toImplicative X).surjective x with ⟨x, rfl⟩
    rcases (toImplicative X).surjective y with ⟨y, rfl⟩
    rcases (toImplicative X).surjective z with ⟨z, rfl⟩
    simp only [implicative_odot, implicative_oplus]
    exact congrArg (toImplicative X) (h x y z)

/-- On any ortholattice `X`, axiom `(Imod)` on `Ortholattice.Implicative X` is equivalent to
`IsModularLattice X`. -/
theorem isIMod_implicative_iff_isModularLattice {X : Type*} [Ortholattice X] :
    IsIMod (Ortholattice.Implicative X) ↔ IsModularLattice X :=
  isIMod_implicative_iff_wmod.trans IsModularLattice.iff_wmod.symm

end Ortholattice

namespace ImplicativeOrtholattice

/-- On an implicative-ortholattice `A`, `(Imod)` is equivalent to modularity of the associated
ortholattice `A.toOrtholattice`. -/
theorem isIMod_iff_isModularLattice {X : Type*} (A : ImplicativeOrtholattice X) :
    @IsIMod X A.toInvolutiveBEAlgebra ↔ @IsModularLattice X A.toOrtholattice.toLattice := by
  let : ImplicativeOrtholattice X := A
  rw [isIMod_iff_pmod, @IsModularLattice.iff_wmod X A.toOrtholattice.toLattice]
  rfl

end ImplicativeOrtholattice

namespace ImplicativeModularAlgebra

/-- Transformation $\psi$: associates to an implicative-modular algebra `(X, →, *, 1)` a modular
ortholattice with meet $x \sqcap y := (x \to y^*)^*$, join $x \sqcup y := x^* \to y$, and
orthocomplement $x^c := x^*$. -/
@[instance_reducible] def toModularOrtholattice {X : Type*} (A : ImplicativeModularAlgebra X) :
    ModularOrtholattice X :=
  let I : ImplicativeOrtholattice X := @toImplicativeOrtholattice X A
  ModularOrtholattice.ofIsModularLattice I.toOrtholattice
    ((ImplicativeOrtholattice.isIMod_iff_isModularLattice I).1 (@isIMod X A))

@[simp] lemma toModularOrtholattice_top {X : Type*} (A : ImplicativeModularAlgebra X) :
    @Top.top X A.toModularOrtholattice.toTop = @One.one X A.toOne := rfl
@[simp] lemma toModularOrtholattice_bot {X : Type*} (A : ImplicativeModularAlgebra X) :
    @Bot.bot X A.toModularOrtholattice.toBot = @Zero.zero X A.toZero := rfl
@[simp] lemma toModularOrtholattice_inf {X : Type*} (A : ImplicativeModularAlgebra X) (x y : X) :
    @Min.min X A.toModularOrtholattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toModularOrtholattice_sup {X : Type*} (A : ImplicativeModularAlgebra X) (x y : X) :
    @Max.max X A.toModularOrtholattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toModularOrtholattice_compl {X : Type*} (A : ImplicativeModularAlgebra X) (x : X) :
    @Compl.compl X A.toModularOrtholattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := rfl

end ImplicativeModularAlgebra

namespace ModularOrtholattice

/-- Transformation $\varphi$: associates to a modular ortholattice `(X, ⊓, ⊔, ᶜ, ⊥, ⊤)` an
implicative-modular algebra with $x \to y := (x \sqcap y^c)^c$, $1 := \top$, and $0 := \bot$. -/
@[instance_reducible] def toImplicativeModularAlgebra {X : Type*} (L : ModularOrtholattice X) :
    ImplicativeModularAlgebra X :=
  let : ModularOrtholattice X := L
  @ImplicativeModularAlgebra.ofIsIMod X
    (Ortholattice.toImplicativeOrtholattice L.toOrtholattice).toInvolutiveBEAlgebra
    (Ortholattice.isIMod_implicative_iff_isModularLattice.2 inferInstance)

@[simp] lemma toImplicativeModularAlgebra_one {X : Type*} (L : ModularOrtholattice X) :
    @One.one X (toImplicativeModularAlgebra L).toOne = @Top.top X L.toTop := rfl
@[simp] lemma toImplicativeModularAlgebra_zero {X : Type*} (L : ModularOrtholattice X) :
    @Zero.zero X (toImplicativeModularAlgebra L).toZero = @Bot.bot X L.toBot := rfl
@[simp] lemma toImplicativeModularAlgebra_imp {X : Type*} (L : ModularOrtholattice X) (x y : X) :
    @imp X (toImplicativeModularAlgebra L).toBEAlgebra x y =
      @Compl.compl X L.toCompl (@Min.min X L.toMin x (@Compl.compl X L.toCompl y)) := rfl
lemma toImplicativeModularAlgebra_bCompl {X : Type*} (L : ModularOrtholattice X) (x : X) :
    @bCompl X (toImplicativeModularAlgebra L).toBoundedBEAlgebra x = @Compl.compl X L.toCompl x :=
  Ortholattice.toImplicativeOrtholattice_bCompl L.toOrtholattice x
lemma toImplicativeModularAlgebra_odot {X : Type*} (L : ModularOrtholattice X) (x y : X) :
    @odot X (toImplicativeModularAlgebra L).toInvolutiveBEAlgebra x y =
      @Min.min X L.toMin x y :=
  Ortholattice.toImplicativeOrtholattice_odot L.toOrtholattice x y
lemma toImplicativeModularAlgebra_oplus {X : Type*} (L : ModularOrtholattice X) (x y : X) :
    @oplus X (toImplicativeModularAlgebra L).toInvolutiveBEAlgebra x y =
      @Max.max X L.toMax x y :=
  Ortholattice.toImplicativeOrtholattice_oplus L.toOrtholattice x y

end ModularOrtholattice

namespace ImplicativeModularAlgebra

/-- Definitional equivalence between implicative-modular algebras and modular ortholattices on `X`
via the mutually inverse transformations $\psi$ and $\varphi$. -/
def equivModularOrtholattice (X : Type*) :
    ImplicativeModularAlgebra X ≃ ModularOrtholattice X where
  toFun := toModularOrtholattice
  invFun := ModularOrtholattice.toImplicativeModularAlgebra
  left_inv A :=
    ext rfl rfl fun x y ↦ (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm
  right_inv L :=
    ModularOrtholattice.ext (ModularOrtholattice.toImplicativeModularAlgebra_odot L)
      (ModularOrtholattice.toImplicativeModularAlgebra_bCompl L)

@[simp] lemma equivModularOrtholattice_apply {X : Type*} (A : ImplicativeModularAlgebra X) :
    equivModularOrtholattice X A = A.toModularOrtholattice := rfl
@[simp] lemma equivModularOrtholattice_symm_apply {X : Type*} (L : ModularOrtholattice X) :
    (equivModularOrtholattice X).symm L = ModularOrtholattice.toImplicativeModularAlgebra L := rfl

/-- Coherence of signature equivalences: `equivModularOrtholattice` factors through
`equivModularAlgebra` and `ModularAlgebra.equivModularOrtholattice`. -/
theorem equivModularOrtholattice_eq_trans (X : Type*) :
    equivModularOrtholattice X =
      (equivModularAlgebra X).trans (ModularAlgebra.equivModularOrtholattice X) := by
  ext A : 1
  refine ModularOrtholattice.ext (fun x y ↦ ?_) (fun x ↦ ?_)
  · exact (toModularOrtholattice_inf A x y).trans
      ((toModularAlgebra_mOdot A x y).symm.trans
        (ModularAlgebra.equivModularOrtholattice_apply_min A.toModularAlgebra x y).symm)
  · exact (toModularOrtholattice_compl A x).trans
      ((toModularAlgebra_mCompl A x).symm.trans
        (ModularAlgebra.equivModularOrtholattice_apply_compl A.toModularAlgebra x).symm)

end ImplicativeModularAlgebra

/-- The 3-element chain `Fin 3` admits no `ImplicativeModularAlgebra` structure. -/
theorem Fin.not_nonempty_implicativeModularAlgebra_three :
    ¬ Nonempty (ImplicativeModularAlgebra (Fin 3)) := by
  rintro ⟨A⟩
  exact Fin.not_nonempty_ortholattice_three ⟨A.toModularOrtholattice.toOrtholattice⟩

/-- Witness separating bare modular lattices from implicative-modular algebras: `Fin 3` is a
bounded modular lattice, yet admits no `ImplicativeModularAlgebra` structure because it carries no
orthocomplementation. -/
theorem Fin.isModularLattice_three_and_not_nonempty_implicativeModularAlgebra :
    IsModularLattice (Fin 3) ∧ Nonempty (BoundedOrder (Fin 3)) ∧
      ¬ Nonempty (ImplicativeModularAlgebra (Fin 3)) :=
  ⟨Fin.isModularLattice_three, ⟨inferInstance⟩, Fin.not_nonempty_implicativeModularAlgebra_three⟩

end ModularEquivalences

section ConcreteModels

namespace Bool

/-- Canonical two-element Boolean implicative-modular algebra structure on `Bool`. -/
instance instImplicativeModularAlgebra : ImplicativeModularAlgebra Bool where
  bCompl_imp_bCompl_imp_bCompl_imp a b c := by
    simp only [Bool.bCompl_eq, Bool.imp_eq]; cases a <;> cases b <;> cases c <;> rfl

/-- Agreement of `Bool.instImplicativeModularAlgebra` with
`ModularOrtholattice.toImplicativeModularAlgebra` on `Bool`. -/
theorem instImplicativeModularAlgebra_eq :
    Bool.instImplicativeModularAlgebra =
      ModularOrtholattice.toImplicativeModularAlgebra Bool.instModularOrtholattice := by
  refine ImplicativeModularAlgebra.ext ?_ ?_ fun a b ↦ ?_
  · rw [ModularOrtholattice.toImplicativeModularAlgebra_one]
  · rw [ModularOrtholattice.toImplicativeModularAlgebra_zero]
  · rw [ModularOrtholattice.toImplicativeModularAlgebra_imp, Bool.imp_eq]
    cases a <;> cases b <;> rfl

end Bool

namespace Ortholattice

/-- Canonical `ImplicativeModularAlgebra` instance on `Ortholattice.Implicative L` for any modular
ortholattice `L`, sharing the same underlying `InvolutiveBEAlgebra` as
`Ortholattice.instImplicativeOrtholatticeImplicative`. -/
instance instImplicativeModularAlgebraImplicative {L : Type*} [M : ModularOrtholattice L] :
    ImplicativeModularAlgebra (Ortholattice.Implicative L) :=
  ModularOrtholattice.toImplicativeModularAlgebra M

end Ortholattice

namespace TenElementIOML

/-- Remark 4.21: the 10-element implicative-orthomodular lattice
`TenElementIOML` (`Example 4.14`) fails axiom `(Imod)` at
`(x, y, z) = (a, c, e)`:
`((a → c) → e) → (c → (a → e)) = e ≠ 1 = (c → a) → ((a → c) → (c → e))`. -/
theorem not_isIMod : ¬ IsIMod TenElementIOML := by
  intro h
  have h_ace := h .a .c .e
  simp only [imp_eq, bCompl_eq, impTable] at h_ace
  nomatch h_ace

/-- Remark 4.21: `TenElementIOML` with its canonical involutive BE algebra
structure admits no `ImplicativeModularAlgebra` structure, proving the strict inclusion
$\mathbf{IMOD} \subsetneq \mathbf{IOML}$. -/
theorem not_exists_implicativeModularAlgebra :
    ¬ ∃ A : ImplicativeModularAlgebra TenElementIOML,
      A.toInvolutiveBEAlgebra = TenElementIOML.instInvolutiveBEAlgebra := by
  rintro ⟨A, hA⟩
  exact not_isIMod (hA ▸ A.isIMod)

end TenElementIOML

/-- Six-element non-Boolean implicative-modular algebra `{0, a, b, c, d, 1}` corresponding to the
height-2 modular ortholattice $MO_2$ with two complementary atom pairs `(a, b)` and `(c, d)`. -/
inductive SixElementIMOD : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

namespace SixElementIMOD

instance instFintype : Fintype SixElementIMOD where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial SixElementIMOD := ⟨⟨.zero, .one, by decide⟩⟩
instance instZero : Zero SixElementIMOD := ⟨.zero⟩
instance instOne : One SixElementIMOD := ⟨.one⟩

/-- Implication table `→` on `SixElementIMOD` ($MO_2$). -/
def impTable : SixElementIMOD → SixElementIMOD → SixElementIMOD
  | .zero, _ => .one
  | .a, .zero | .a, .b => .b
  | .a, _ => .one
  | .b, .zero | .b, .a => .a
  | .b, _ => .one
  | .c, .zero | .c, .d => .d
  | .c, _ => .one
  | .d, .zero | .d, .c => .c
  | .d, _ => .one
  | .one, y => y

/-- Explicit Sasaki-projection meet table `⋒` (`cap`) on `SixElementIMOD` ($MO_2$). -/
def capTable : SixElementIMOD → SixElementIMOD → SixElementIMOD
  | .zero, _ => .zero
  | .a, .zero | .a, .b => .zero
  | .a, .a | .a, .one => .a
  | .a, .c => .c
  | .a, .d => .d
  | .b, .zero | .b, .a => .zero
  | .b, .b | .b, .one => .b
  | .b, .c => .c
  | .b, .d => .d
  | .c, .zero | .c, .d => .zero
  | .c, .a => .a
  | .c, .b => .b
  | .c, .c | .c, .one => .c
  | .d, .zero | .d, .c => .zero
  | .d, .a => .a
  | .d, .b => .b
  | .d, .d | .d, .one => .d
  | .one, y => y

instance instLE : LE SixElementIMOD := ⟨fun x y ↦ impTable x y = .one⟩

instance instDecidableLE (x y : SixElementIMOD) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

instance instBEAlgebra : BEAlgebra SixElementIMOD where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

instance instBoundedBEAlgebra : BoundedBEAlgebra SixElementIMOD where
  zero_le x := by cases x <;> rfl

instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra SixElementIMOD where
  bCompl_bCompl x := by rw [bCompl_def, bCompl_def]; cases x <;> rfl

@[simp] lemma imp_eq (x y : SixElementIMOD) : imp x y = impTable x y := rfl
@[simp] lemma bCompl_eq (x : SixElementIMOD) : bCompl x = impTable x .zero := by
  rw [bCompl_def]; rfl

/-- The derived operation `cap` on `SixElementIMOD` agrees entrywise with `capTable`. -/
@[simp] theorem cap_eq_capTable (x y : SixElementIMOD) : cap x y = capTable x y := by
  rw [cap_def]; simp only [bCompl_eq, imp_eq]; cases x <;> cases y <;> rfl

/-- `SixElementIMOD` forms a six-element implicative-modular algebra. -/
instance instImplicativeModularAlgebra : ImplicativeModularAlgebra SixElementIMOD where
  bCompl_imp_bCompl_imp_bCompl_imp x y z := by
    simp only [bCompl_eq, imp_eq]; cases x <;> cases y <;> cases z <;> rfl

/-- Non-commutativity of `cap` on `SixElementIMOD` (`a ⋒ c = c ≠ a = c ⋒ a`), witnessing that an
implicative-modular algebra need not be a Wajsberg (Boolean) algebra. -/
theorem cap_not_comm : ¬ ∀ x y : SixElementIMOD, cap x y = cap y x := by
  intro h; have hac := h .a .c
  rw [cap_eq_capTable, cap_eq_capTable] at hac; exact absurd hac (by decide)

/-- Failure of distributivity of `odot` over `oplus` on `SixElementIMOD`
(`a ⊙ (b ⊕ c) = a ≠ 0 = (a ⊙ b) ⊕ (a ⊙ c)`), witnessing that `SixElementIMOD` is non-Boolean. -/
theorem odot_oplus_not_distrib :
    ¬ ∀ x y z : SixElementIMOD, odot x (oplus y z) = oplus (odot x y) (odot x z) := by
  intro h; have hd := h .a .b .c
  simp only [odot_def, oplus_def, bCompl_eq, imp_eq] at hd; exact absurd hd (by decide)

end SixElementIMOD

namespace ClosedSubmodule

section FiniteDimensionalHilbert

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

variable (𝕜 E) in
/-- In a finite-dimensional inner product space `E` over `𝕜`, every linear subspace is closed,
giving an order isomorphism `ClosedSubmodule 𝕜 E ≃o Submodule 𝕜 E`. -/
def orderIsoSubmodule : ClosedSubmodule 𝕜 E ≃o Submodule 𝕜 E where
  toFun := ClosedSubmodule.toSubmodule
  invFun S := ⟨S, S.isClosed_of_finiteDimensional⟩
  left_inv _ := ClosedSubmodule.toSubmodule_injective rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The lattice `ClosedSubmodule 𝕜 E` of closed subspaces of a finite-dimensional inner product
space `E` is modular. -/
scoped instance instIsModularLattice : IsModularLattice (ClosedSubmodule 𝕜 E) := by
  let e := orderIsoSubmodule 𝕜 E
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  rw [← e.le_iff_le, e.map_inf, e.map_sup, e.map_sup, e.map_inf]
  exact sup_inf_le_assoc_of_le (e y) (e.le_iff_le.2 hxz)

/-- Closed subspaces `ClosedSubmodule 𝕜 E` of a finite-dimensional Hilbert space `E` form a modular
ortholattice, inducing an `ImplicativeModularAlgebra` on
`Ortholattice.Implicative (ClosedSubmodule 𝕜 E)`. -/
scoped instance instModularOrtholattice [CompleteSpace E] :
    ModularOrtholattice (ClosedSubmodule 𝕜 E) where
  __ := (inferInstance : ComplOrthomodularLattice (ClosedSubmodule 𝕜 E)).toOrtholattice
  sup_inf_le_assoc_of_le := IsModularLattice.sup_inf_le_assoc_of_le

end FiniteDimensionalHilbert

section
open scoped Papers.arxiv_2401_12845.ClosedSubmodule

/-- Closed subspaces of the real Hilbert plane `EuclideanSpace ℝ (Fin 2)` form a non-Boolean
implicative-modular algebra:
`Ortholattice.Implicative (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))` satisfies `(Imod)` while
`odot` fails to distribute over `oplus`. -/
theorem not_odot_oplus_distrib_euclideanFin2 :
    IsIMod (Ortholattice.Implicative (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      ∃ X Y Z : Ortholattice.Implicative (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))),
        odot X (oplus Y Z) ≠ oplus (odot X Y) (odot X Z) := by
  refine ⟨ImplicativeModularAlgebra.isIMod, ?_⟩
  rcases _root_.ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2 with ⟨X, Y, Z, hne⟩
  let f := Ortholattice.toImplicative (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
  refine ⟨f X, f Y, f Z, fun h ↦ ?_⟩
  simp only [f, Ortholattice.implicative_odot, Ortholattice.implicative_oplus] at h
  have hinj := (Ortholattice.toImplicative _).injective h
  exact hne hinj

end

end ClosedSubmodule

end ConcreteModels

end Papers.arxiv_2401_12845

end
