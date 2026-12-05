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

public import Mathlib.Order.Sublattice
public import Papers.arxiv_2403_16762.FoulisHolland

/-!
# Implicative-Boolean Center and Commutors in Implicative-Orthomodular Lattices

This module formalizes Section 5 of `main.tex` (`arXiv:2403.16762v1`)
under standard Lean axioms: closure of commutativity, the center $\mathcal{C}(X)$,
implicative-Boolean algebras and their equivalence with Mathlib's `BooleanAlgebra`, the
implicative-Boolean subalgebra on $\mathcal{C}(X)$, characterization of $\mathcal{C}(X)$ via
complements $\mathcal{K}(x)$, and commutors $Y^c$.

## Main declarations

- `ImplicativeOrthomodularLattice.Commutes.imp`, `Commutes.imp_right`, `Commutes.odot_left`,
  `Commutes.odot_right`, `Commutes.oplus_left`, `Commutes.oplus_right`, `Commutes.cap_left`,
  `Commutes.cap_right`, `Commutes.cup_left`, `Commutes.cup_right` (`\label{dioml-130}`).
- `center`, `ImplicativeOrthomodularLattice.isDistributiveTriple_of_mem_center`
  (`\label{dioml-140}`, `\label{dioml-140-10}`).
- `ImplicativeBooleanAlgebra`, `ImplicativeBooleanAlgebra.toImplicativeOrthomodularLattice`,
  `ImplicativeBooleanAlgebra.toBooleanAlgebra`, `BooleanAlgebra.toImplicativeBooleanAlgebra`,
  `ImplicativeBooleanAlgebra.equivBooleanAlgebra`, `ImplicativeBooleanAlgebra.isDistributive`
  (`main.tex:773-775`).
- `ImplicativeOrthomodularLattice.centerInstImplicativeBooleanAlgebra`,
  `ImplicativeOrthomodularLattice.toImplicativeBooleanAlgebra_of_forall_commutes`
  (`\label{dioml-150}`, `\label{dioml-150-10}`).
- `complements`, `complementWith`,
  `ImplicativeOrthomodularLattice.complementWith_mem_complements`,
  `exists_complementWith_of_mem_complements`,
  `ImplicativeOrthomodularLattice.complementWith_eq_bCompl_iff`,
  `ImplicativeOrthomodularLattice.mem_center_iff_complements_eq_singleton`
  (`\label{dioml-160}`, `\label{dioml-170}`).
- `commutor`, `ImplicativeOrthomodularLattice.commutorSublattice`, `center_subset_commutor`,
  `commutor_univ_eq_center`, `ImplicativeOrthomodularLattice.commutor_univ_eq_univ_iff`
  (`\label{dioml-180}`, `\label{dioml-190}`).
-/

public section

namespace Papers.arxiv_2403_16762

open _root_.BEAlgebra _root_.BoundedBEAlgebra _root_.InvolutiveBEAlgebra

/-! ### Closure of Commutativity (`\label{dioml-130}`) -/

section CommutativityClosure

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

private lemma commutes_imp_aux {x y z : X} (hx : Commutes x z) (hy : Commutes y z) :
    Commutes (imp x y) z := by
  have hxle : leQ (bCompl x) (imp x y) := by
    simpa only [bCompl_bCompl] using leQ_bCompl_imp (bCompl x) y
  have hyle : leQ y (imp x y) := leQ_imp y x
  have hstep (w : X) :
      leQ (imp (imp (bCompl x) (bCompl w)) (bCompl (imp y (bCompl w))))
        (bCompl (imp (imp x y) (bCompl w))) := by
    simpa only [bCompl_bCompl] using bCompl_imp_leQ_of_leQ
      (odot_leQ_odot_right_of_leQ hxle w) (odot_leQ_odot_right_of_leQ hyle w)
  have h1 := hstep z
  have h2 := hstep (bCompl z)
  rw [bCompl_bCompl] at h2
  have h3 := bCompl_imp_leQ_bCompl_imp h1 h2
  rw [bCompl_bCompl, bCompl_imp_bCompl_imp_comm] at h3
  have hxc : Commutes (bCompl x) z := Commutes.bCompl_left hx
  rw [← commutes_iff.mp hxc, ← commutes_iff.mp hy, bCompl_bCompl] at h3
  have h4 : leQ (imp (imp (imp x y) (bCompl z)) (bCompl (imp (imp x y) z))) (imp x y) :=
    imp_bCompl_imp_bCompl_leQ (imp x y) z
  exact commutes_iff.mpr (leQ_antisymm h3 h4)

/-- Left-argument closure of commutativity under implication in an implicative-orthomodular
lattice: if $x\,\mathcal{C}\,z$ and $y\,\mathcal{C}\,z$, then $(x \to y)\,\mathcal{C}\,z$. -/
theorem Commutes.imp {x y z : X} (hx : Commutes x z) (hy : Commutes y z) :
    Commutes (_root_.BEAlgebra.imp x y) z :=
  commutes_imp_aux hx hy

/-- Right-argument closure of commutativity under implication. -/
theorem Commutes.imp_right {x y z : X} (hx : Commutes z x) (hy : Commutes z y) :
    Commutes z (_root_.BEAlgebra.imp x y) :=
  Commutes.symm (Commutes.imp (Commutes.symm hx) (Commutes.symm hy))

/-- Left-argument closure of commutativity under $\odot$. -/
theorem Commutes.odot_left {x y z : X} (hx : Commutes x z) (hy : Commutes y z) :
    Commutes (odot x y) z := by
  rw [odot_def]
  exact Commutes.bCompl_left (Commutes.imp hx (Commutes.bCompl_left hy))

/-- Right-argument closure of commutativity under $\odot$. -/
theorem Commutes.odot_right {x y z : X} (hx : Commutes z x) (hy : Commutes z y) :
    Commutes z (odot x y) :=
  Commutes.symm (Commutes.odot_left (Commutes.symm hx) (Commutes.symm hy))

/-- Left-argument closure of commutativity under $\oplus$. -/
theorem Commutes.oplus_left {x y z : X} (hx : Commutes x z) (hy : Commutes y z) :
    Commutes (oplus x y) z := by
  rw [oplus_def]
  exact Commutes.imp (Commutes.bCompl_left hx) hy

/-- Right-argument closure of commutativity under $\oplus$. -/
theorem Commutes.oplus_right {x y z : X} (hx : Commutes z x) (hy : Commutes z y) :
    Commutes z (oplus x y) :=
  Commutes.symm (Commutes.oplus_left (Commutes.symm hx) (Commutes.symm hy))

/-- Left-argument closure of commutativity under $\Cup$. -/
theorem Commutes.cup_left {x y z : X} (hx : Commutes x z) (hy : Commutes y z) :
    Commutes (cup x y) z := by
  rw [cup_def]
  exact Commutes.imp (Commutes.imp hx hy) hy

/-- Right-argument closure of commutativity under $\Cup$. -/
theorem Commutes.cup_right {x y z : X} (hx : Commutes z x) (hy : Commutes z y) :
    Commutes z (cup x y) :=
  Commutes.symm (Commutes.cup_left (Commutes.symm hx) (Commutes.symm hy))

/-- Left-argument closure of commutativity under $\Cap$. -/
theorem Commutes.cap_left {x y z : X} (hx : Commutes x z) (hy : Commutes y z) :
    Commutes (cap x y) z := by
  rw [cap_eq_bCompl_cup_bCompl]
  exact Commutes.bCompl_left
    (Commutes.cup_left (Commutes.bCompl_left hx) (Commutes.bCompl_left hy))

/-- Right-argument closure of commutativity under $\Cap$. -/
theorem Commutes.cap_right {x y z : X} (hx : Commutes z x) (hy : Commutes z y) :
    Commutes z (cap x y) :=
  Commutes.symm (Commutes.cap_left (Commutes.symm hx) (Commutes.symm hy))

end ImplicativeOrthomodularLattice

end CommutativityClosure

/-! ### Center $\mathcal{C}(X)$ and Distributive Triples (`\label{dioml-140}`) -/

section CenterDefs

/-- The *center* $\mathcal{C}(X)$ of an involutive BE algebra is the set of elements commuting
with every element of $X$. -/
def center (X : Type*) [InvolutiveBEAlgebra X] : Set X :=
  {x : X | ∀ y : X, Commutes x y}

/-- Definitional unfolding of `center`. -/
lemma center_def (X : Type*) [InvolutiveBEAlgebra X] :
    center X = {x : X | ∀ y : X, Commutes x y} := by rfl

/-- Membership characterization for `center X`. -/
@[simp, grind =]
lemma mem_center_iff {X : Type*} [InvolutiveBEAlgebra X] {x : X} :
    x ∈ center X ↔ ∀ y : X, Commutes x y := by rw [center_def]; rfl

end CenterDefs

section CenterClosure

namespace ImplicativeInvolutiveBEAlgebra

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Zero lies in the center $\mathcal{C}(X)$. -/
lemma zero_mem_center : (0 : X) ∈ center X := by
  rw [mem_center_iff]; exact commutes_zero_left

/-- One lies in the center $\mathcal{C}(X)$. -/
lemma one_mem_center : (1 : X) ∈ center X := by
  rw [mem_center_iff]; exact commutes_one_left

end ImplicativeInvolutiveBEAlgebra

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- If either $x_1, x_2 \in \mathcal{C}(X)$ or $y \in \mathcal{C}(X)$, then $(x_1, x_2, y)$ is a
distributive triple. -/
theorem isDistributiveTriple_of_mem_center {x₁ x₂ y : X}
    (h : (x₁ ∈ center X ∧ x₂ ∈ center X) ∨ y ∈ center X) : IsDistributiveTriple x₁ x₂ y := by
  rcases h with ⟨hx₁, hx₂⟩ | hy
  · exact foulis_holland_of_commutes
      (Commutes.symm (mem_center_iff.mp hx₁ y))
      (Commutes.symm (mem_center_iff.mp hx₂ y))
  · exact foulis_holland_of_commutes (mem_center_iff.mp hy x₁) (mem_center_iff.mp hy x₂)

/-- Zero lies in $\mathcal{C}(X)$. -/
lemma zero_mem_center : (0 : X) ∈ center X := ImplicativeInvolutiveBEAlgebra.zero_mem_center

/-- One lies in $\mathcal{C}(X)$. -/
lemma one_mem_center : (1 : X) ∈ center X := ImplicativeInvolutiveBEAlgebra.one_mem_center

/-- Closure of $\mathcal{C}(X)$ under $^*$. -/
lemma bCompl_mem_center {x : X} (hx : x ∈ center X) : bCompl x ∈ center X :=
  mem_center_iff.mpr fun y ↦ Commutes.bCompl_left (mem_center_iff.mp hx y)

/-- Closure of $\mathcal{C}(X)$ under $\to$. -/
lemma imp_mem_center {x y : X} (hx : x ∈ center X) (hy : y ∈ center X) : imp x y ∈ center X :=
  mem_center_iff.mpr fun z ↦ Commutes.imp (mem_center_iff.mp hx z) (mem_center_iff.mp hy z)

/-- Closure of $\mathcal{C}(X)$ under $\odot$. -/
lemma odot_mem_center {x y : X} (hx : x ∈ center X) (hy : y ∈ center X) : odot x y ∈ center X :=
  mem_center_iff.mpr fun z ↦ Commutes.odot_left (mem_center_iff.mp hx z) (mem_center_iff.mp hy z)

/-- Closure of $\mathcal{C}(X)$ under $\oplus$. -/
lemma oplus_mem_center {x y : X} (hx : x ∈ center X) (hy : y ∈ center X) : oplus x y ∈ center X :=
  mem_center_iff.mpr fun z ↦
    Commutes.oplus_left (mem_center_iff.mp hx z) (mem_center_iff.mp hy z)

/-- Closure of $\mathcal{C}(X)$ under $\Cap$. -/
lemma cap_mem_center {x y : X} (hx : x ∈ center X) (hy : y ∈ center X) : cap x y ∈ center X :=
  mem_center_iff.mpr fun z ↦ Commutes.cap_left (mem_center_iff.mp hx z) (mem_center_iff.mp hy z)

/-- Closure of $\mathcal{C}(X)$ under $\Cup$. -/
lemma cup_mem_center {x y : X} (hx : x ∈ center X) (hy : y ∈ center X) : cup x y ∈ center X :=
  mem_center_iff.mpr fun z ↦ Commutes.cup_left (mem_center_iff.mp hx z) (mem_center_iff.mp hy z)

end ImplicativeOrthomodularLattice

end CenterClosure

/-! ### Implicative-Boolean Algebras and Equivalence with `BooleanAlgebra` -/

section ImplicativeBooleanAlgebras

/-- An *implicative-Boolean algebra* (Iorgulescu 2009) is an implicative involutive BE algebra
satisfying `(Idiv)`: $x \to (x \to y)^* = x \to y^*$. -/
class ImplicativeBooleanAlgebra (X : Type*) extends ImplicativeInvolutiveBEAlgebra X where
  /-- Divisibility axiom `(Idiv)`: $x \to (x \to y)^* = x \to y^*$. -/
  idiv (x y : X) : imp x (bCompl (imp x y)) = imp x (bCompl y)

namespace ImplicativeBooleanAlgebra

/-- Extensionality for `ImplicativeBooleanAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeBooleanAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact ImplicativeInvolutiveBEAlgebra.ext h1 h0 himp

/-- Every implicative-Boolean algebra satisfies `SatisfiesIdiv`. -/
lemma satisfiesIdiv (X : Type*) [ImplicativeBooleanAlgebra X] : SatisfiesIdiv X :=
  satisfiesIdiv_iff.mpr fun x y ↦ idivPair_iff.mpr (idiv x y)

/-- Every implicative-Boolean algebra is an implicative-orthomodular lattice. -/
@[instance_reducible]
def toImplicativeOrthomodularLattice (X : Type*) [ImplicativeBooleanAlgebra X] :
    ImplicativeOrthomodularLattice X where
  cap_imp_self x y := by
    calc
      cap x (imp y x)
        = bCompl (imp (imp (imp y x) x) (bCompl (imp y x))) :=
            cap_eq_bCompl_imp_imp x (imp y x)
      _ = bCompl (imp (imp y x) (bCompl (imp (imp y x) x))) := by rw [imp_bCompl_comm]
      _ = bCompl (imp (imp y x) (bCompl x)) := by rw [idiv]
      _ = bCompl (bCompl x) := by
            rw [← (leL_iff_bCompl_eq_imp_bCompl x (imp y x)).1
              (ImplicativeInvolutiveBEAlgebra.leL_imp x y)]
      _ = x := bCompl_bCompl x

@[simp]
lemma toImplicativeOrthomodularLattice_toImplicativeInvolutiveBEAlgebra
    (X : Type*) [A : ImplicativeBooleanAlgebra X] :
    (@toImplicativeOrthomodularLattice X A).toImplicativeInvolutiveBEAlgebra =
      A.toImplicativeInvolutiveBEAlgebra := by rfl

/-- Every pair of elements in an implicative-Boolean algebra commutes. -/
theorem commutes (X : Type*) [A : ImplicativeBooleanAlgebra X] (x y : X) : Commutes x y := by
  let : ImplicativeOrthomodularLattice X := toImplicativeOrthomodularLattice X
  exact ImplicativeOrthomodularLattice.commutes_iff_idivPair.mpr (idivPair_iff.mpr (idiv x y))

/-- Every implicative-Boolean algebra is distributive (`(Idis)`). -/
theorem isDistributive (X : Type*) [A : ImplicativeBooleanAlgebra X] : IsDistributive X := by
  let : ImplicativeOrthomodularLattice X := toImplicativeOrthomodularLattice X
  exact (ImplicativeOrthomodularLattice.isDistributive_iff_satisfiesIdiv X).mpr (satisfiesIdiv X)

/-- Every implicative-Boolean algebra induces a Mathlib `BooleanAlgebra` with order $\le_L$,
meet $\odot$, join $\oplus$, complementation $^*$, bottom $0$, and top $1$. -/
@[instance_reducible]
def toBooleanAlgebra (X : Type*) [A : ImplicativeBooleanAlgebra X] : BooleanAlgebra X :=
  let L := ImplicativeInvolutiveBEAlgebra.toOrtholattice X
  { toLattice := L.toLattice
    le_sup_inf := fun x y z ↦ by
      have hd2 : Idis2 y z x :=
        (idis_iff.mp (isDistributiveTriple_iff.mp
          ((isDistributive_iff.mp (isDistributive X)) y z x)).1).2
      have heq := (ImplicativeInvolutiveBEAlgebra.toOrtholattice_idis2_iff X y z x).mp hd2
      have hc1 : @Max.max X L.toMax x y = @Max.max X L.toMax y x :=
        @sup_comm X L.toSemilatticeSup x y
      have hc2 : @Max.max X L.toMax x z = @Max.max X L.toMax z x :=
        @sup_comm X L.toSemilatticeSup x z
      have hc3 : @Max.max X L.toMax x (@Min.min X L.toMin y z) =
          @Max.max X L.toMax (@Min.min X L.toMin y z) x :=
        @sup_comm X L.toSemilatticeSup x (@Min.min X L.toMin y z)
      rw [hc1, hc2, hc3, ← heq]
    compl := L.compl
    sdiff := fun x y ↦ odot x (bCompl y)
    himp := fun x y ↦ oplus y (bCompl x)
    top := L.top
    bot := L.bot
    inf_compl_le_bot := fun x ↦ @le_of_eq X L.toPreorder _ _ (L.inf_compl_eq_bot x)
    top_le_sup_compl := fun x ↦ @le_of_eq X L.toPreorder _ _ (L.sup_compl_eq_top x).symm
    le_top := L.le_top
    bot_le := L.bot_le
    sdiff_eq := fun x y ↦ by
      change odot x (bCompl y) = @Min.min X L.toMin x (@Compl.compl X L.toCompl y)
      rw [ImplicativeInvolutiveBEAlgebra.toOrtholattice_inf,
        ImplicativeInvolutiveBEAlgebra.toOrtholattice_compl]
    himp_eq := fun x y ↦ by
      rw [ImplicativeInvolutiveBEAlgebra.toOrtholattice_sup,
        ImplicativeInvolutiveBEAlgebra.toOrtholattice_compl] }

lemma toBooleanAlgebra_le_iff (X : Type*) [A : ImplicativeBooleanAlgebra X] (x y : X) :
    @LE.le X (toBooleanAlgebra X).toLE x y ↔ leL x y :=
  ImplicativeInvolutiveBEAlgebra.toOrtholattice_le_iff X x y

lemma toBooleanAlgebra_inf (X : Type*) [A : ImplicativeBooleanAlgebra X] (x y : X) :
    @Min.min X (toBooleanAlgebra X).toMin x y = odot x y :=
  ImplicativeInvolutiveBEAlgebra.toOrtholattice_inf X x y

lemma toBooleanAlgebra_sup (X : Type*) [A : ImplicativeBooleanAlgebra X] (x y : X) :
    @Max.max X (toBooleanAlgebra X).toMax x y = oplus x y :=
  ImplicativeInvolutiveBEAlgebra.toOrtholattice_sup X x y

lemma toBooleanAlgebra_compl (X : Type*) [A : ImplicativeBooleanAlgebra X] (x : X) :
    @Compl.compl X (toBooleanAlgebra X).toCompl x = bCompl x :=
  ImplicativeInvolutiveBEAlgebra.toOrtholattice_compl X x

lemma toBooleanAlgebra_bot (X : Type*) [A : ImplicativeBooleanAlgebra X] :
    @Bot.bot X (toBooleanAlgebra X).toBot = 0 :=
  ImplicativeInvolutiveBEAlgebra.toOrtholattice_bot X

lemma toBooleanAlgebra_top (X : Type*) [A : ImplicativeBooleanAlgebra X] :
    @Top.top X (toBooleanAlgebra X).toTop = 1 :=
  ImplicativeInvolutiveBEAlgebra.toOrtholattice_top X

end ImplicativeBooleanAlgebra

namespace BooleanAlgebra

/-- Every Mathlib `BooleanAlgebra` induces an `ImplicativeBooleanAlgebra` under
$x \to y := x^{\mathrm{c}} \sqcup y$, $0 := \bot$, and $1 := \top$. -/
@[instance_reducible]
def toImplicativeBooleanAlgebra (X : Type*) [B : BooleanAlgebra X] :
    ImplicativeBooleanAlgebra X where
  __ := @Ortholattice.toImplicativeInvolutiveBEAlgebra X (@BooleanAlgebra.toOrtholattice X B)
  idiv x y := by
    let L := @BooleanAlgebra.toOrtholattice X B
    rw [@Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl X L,
      @Ortholattice.toImplicativeInvolutiveBEAlgebra_imp X L,
      @Ortholattice.toImplicativeInvolutiveBEAlgebra_imp X L,
      @Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl X L,
      @Ortholattice.toImplicativeInvolutiveBEAlgebra_imp X L]
    change xᶜ ⊔ (xᶜ ⊔ y)ᶜ = xᶜ ⊔ yᶜ
    rw [_root_.compl_sup, _root_.compl_compl, sup_inf_left,
      _root_.compl_sup_eq_top, top_inf_eq]

lemma toImplicativeBooleanAlgebra_one (X : Type*) [B : BooleanAlgebra X] :
    @One.one X (toImplicativeBooleanAlgebra X).toOne = ⊤ :=
  @Ortholattice.toImplicativeInvolutiveBEAlgebra_one X (@BooleanAlgebra.toOrtholattice X B)

lemma toImplicativeBooleanAlgebra_zero (X : Type*) [B : BooleanAlgebra X] :
    @Zero.zero X (toImplicativeBooleanAlgebra X).toZero = ⊥ :=
  @Ortholattice.toImplicativeInvolutiveBEAlgebra_zero X (@BooleanAlgebra.toOrtholattice X B)

lemma toImplicativeBooleanAlgebra_imp (X : Type*) [B : BooleanAlgebra X] (x y : X) :
    @imp X (toImplicativeBooleanAlgebra X).toBEAlgebra x y = xᶜ ⊔ y :=
  @Ortholattice.toImplicativeInvolutiveBEAlgebra_imp X (@BooleanAlgebra.toOrtholattice X B) x y

lemma toImplicativeBooleanAlgebra_bCompl (X : Type*) [B : BooleanAlgebra X] (x : X) :
    @bCompl X (toImplicativeBooleanAlgebra X).toBoundedBEAlgebra x = xᶜ :=
  @Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl X (@BooleanAlgebra.toOrtholattice X B) x

lemma toImplicativeBooleanAlgebra_leL_iff (X : Type*) [B : BooleanAlgebra X] (x y : X) :
    @leL X (toImplicativeBooleanAlgebra X).toInvolutiveBEAlgebra x y ↔ x ≤ y :=
  @Ortholattice.toImplicativeInvolutiveBEAlgebra_leL_iff X
    (@BooleanAlgebra.toOrtholattice X B) x y

end BooleanAlgebra

namespace ImplicativeBooleanAlgebra

private lemma booleanAlgebra_ext {X : Type*} {B₁ B₂ : BooleanAlgebra X}
    (hle : ∀ x y : X, @LE.le X B₁.toLE x y ↔ @LE.le X B₂.toLE x y)
    (hc : ∀ x : X, @Compl.compl X B₁.toCompl x = @Compl.compl X B₂.toCompl x) : B₁ = B₂ := by
  have hlat : B₁.toLattice = B₂.toLattice := Lattice.ext fun x y ↦ hle x y
  have htop : @Top.top X B₁.toTop = @Top.top X B₂.toTop := by
    let : PartialOrder X := B₁.toPartialOrder
    exact le_antisymm ((hle _ _).2 (@BooleanAlgebra.le_top X B₂ _))
      (@BooleanAlgebra.le_top X B₁ _)
  have hbot : @Bot.bot X B₁.toBot = @Bot.bot X B₂.toBot := by
    let : PartialOrder X := B₁.toPartialOrder
    exact le_antisymm (@BooleanAlgebra.bot_le X B₁ _)
      ((hle _ _).2 (@BooleanAlgebra.bot_le X B₂ _))
  cases B₁ with
  | @mk dl1 c1 sd1 hi1 t1 b1 ic1 tc1 lt1 bl1 se1 he1 =>
  cases B₂ with
  | @mk dl2 c2 sd2 hi2 t2 b2 ic2 tc2 lt2 bl2 se2 he2 =>
  have hdl : dl1 = dl2 := by
    cases dl1 with | @mk l1 _ =>
    cases dl2 with | @mk l2 _ =>
    subst hlat; rfl
  subst hdl
  have hc' : c1 = c2 := by cases c1; cases c2; exact congrArg Compl.mk (funext hc)
  have ht' : t1 = t2 := by cases t1; cases t2; exact congrArg Top.mk htop
  have hb' : b1 = b2 := by cases b1; cases b2; exact congrArg Bot.mk hbot
  subst hc' ht' hb'
  have hsd' : sd1 = sd2 := by
    cases sd1; cases sd2; congr 1; funext x y; exact (se1 x y).trans (se2 x y).symm
  have hhi' : hi1 = hi2 := by
    cases hi1; cases hi2; congr 1; funext x y; exact (he1 x y).trans (he2 x y).symm
  subst hsd' hhi'
  rfl

/-- Definitional equivalence between `ImplicativeBooleanAlgebra` structures and Mathlib
`BooleanAlgebra` structures on `X`. -/
def equivBooleanAlgebra (X : Type*) : ImplicativeBooleanAlgebra X ≃ BooleanAlgebra X where
  toFun A := @toBooleanAlgebra X A
  invFun B := @BooleanAlgebra.toImplicativeBooleanAlgebra X B
  left_inv A := by
    refine ext ?_ ?_ fun x y ↦ ?_
    · rw [@BooleanAlgebra.toImplicativeBooleanAlgebra_one X (@toBooleanAlgebra X A),
        @toBooleanAlgebra_top X A]
      rfl
    · rw [@BooleanAlgebra.toImplicativeBooleanAlgebra_zero X (@toBooleanAlgebra X A),
        @toBooleanAlgebra_bot X A]
      rfl
    · rw [@BooleanAlgebra.toImplicativeBooleanAlgebra_imp X (@toBooleanAlgebra X A),
        @toBooleanAlgebra_sup X A, @toBooleanAlgebra_compl X A,
        @oplus_def X A.toInvolutiveBEAlgebra, @bCompl_bCompl X A.toInvolutiveBEAlgebra]
  right_inv B := by
    refine booleanAlgebra_ext (fun x y ↦ ?_) (fun x ↦ ?_)
    · rw [toBooleanAlgebra_le_iff, BooleanAlgebra.toImplicativeBooleanAlgebra_leL_iff]
    · rw [toBooleanAlgebra_compl, BooleanAlgebra.toImplicativeBooleanAlgebra_bCompl]

@[simp]
lemma equivBooleanAlgebra_apply {X : Type*} (A : ImplicativeBooleanAlgebra X) :
    equivBooleanAlgebra X A = @toBooleanAlgebra X A := by rfl

@[simp]
lemma equivBooleanAlgebra_symm_apply {X : Type*} (B : BooleanAlgebra X) :
    (equivBooleanAlgebra X).symm B = @BooleanAlgebra.toImplicativeBooleanAlgebra X B := by rfl

end ImplicativeBooleanAlgebra

namespace Bool

/-- Canonical implicative-Boolean algebra structure on `_root_.Bool`. -/
instance instImplicativeBooleanAlgebra : ImplicativeBooleanAlgebra _root_.Bool where
  __ := Bool.instImplicativeInvolutiveBEAlgebra
  idiv a b := by cases a <;> cases b <;> rfl

end Bool

end ImplicativeBooleanAlgebras

/-! ### Center as an Implicative-Boolean Algebra (`\label{dioml-150}`, `\label{dioml-150-10}`) -/

section CenterBooleanAlgebra

namespace ImplicativeOrthomodularLattice

/-- The center $\mathcal{C}(X)$ of an implicative-orthomodular lattice forms an
implicative-Boolean algebra under the induced operations. -/
instance centerInstImplicativeBooleanAlgebra (X : Type*) [ImplicativeOrthomodularLattice X] :
    ImplicativeBooleanAlgebra (center X) :=
  let instB : BoundedBEAlgebra (center X) :=
    { one := ⟨1, one_mem_center⟩
      zero := ⟨0, zero_mem_center⟩
      le a b := (a : X) ≤ (b : X)
      imp a b := ⟨imp a.1 b.1, imp_mem_center a.2 b.2⟩
      imp_self a := Subtype.ext (BEAlgebra.imp_self a.1)
      imp_one a := Subtype.ext (BEAlgebra.imp_one a.1)
      one_imp a := Subtype.ext (BEAlgebra.one_imp a.1)
      imp_left_comm a b c := Subtype.ext (BEAlgebra.imp_left_comm a.1 b.1 c.1)
      le_iff_imp_eq_one a b := by
        change a.1 ≤ b.1 ↔
          (⟨imp a.1 b.1, imp_mem_center a.2 b.2⟩ : center X) = ⟨1, one_mem_center⟩
        rw [Subtype.ext_iff, BEAlgebra.le_iff_imp_eq_one]
      zero_le a := BoundedBEAlgebra.zero_le a.1 }
  { toBoundedBEAlgebra := instB
    bCompl_bCompl := fun a ↦ by
      refine Subtype.ext ?_
      rw [@bCompl_def (center X) instB, @bCompl_def (center X) instB]
      change imp (imp a.1 0) 0 = a.1
      rw [← bCompl_def, ← bCompl_def, bCompl_bCompl]
    imp_imp_left := fun a b ↦ Subtype.ext (ImplicativeBEAlgebra.imp_imp_left a.1 b.1)
    idiv := fun a b ↦ by
      refine Subtype.ext ?_
      rw [@bCompl_def (center X) instB, @bCompl_def (center X) instB]
      change imp a.1 (imp (imp a.1 b.1) 0) = imp a.1 (imp b.1 0)
      rw [← bCompl_def, ← bCompl_def]
      exact idivPair_iff.mp (commutes_iff_idivPair.mp (mem_center_iff.mp a.2 b.1)) }

@[simp]
lemma center_coe_one {X : Type*} [ImplicativeOrthomodularLattice X] :
    ((1 : center X) : X) = (1 : X) := by rfl

@[simp]
lemma center_coe_zero {X : Type*} [ImplicativeOrthomodularLattice X] :
    ((0 : center X) : X) = (0 : X) := by rfl

@[simp]
lemma center_coe_imp {X : Type*} [ImplicativeOrthomodularLattice X] (a b : center X) :
    ((imp a b : center X) : X) = imp (a : X) (b : X) := by rfl

@[simp]
lemma center_coe_bCompl {X : Type*} [ImplicativeOrthomodularLattice X] (a : center X) :
    ((bCompl a : center X) : X) = bCompl (a : X) := by
  rw [bCompl_def, bCompl_def, center_coe_imp, center_coe_zero]

@[simp]
lemma center_coe_odot {X : Type*} [ImplicativeOrthomodularLattice X] (a b : center X) :
    ((odot a b : center X) : X) = odot (a : X) (b : X) := by
  rw [odot_def, odot_def, center_coe_bCompl, center_coe_imp, center_coe_bCompl]

@[simp]
lemma center_coe_oplus {X : Type*} [ImplicativeOrthomodularLattice X] (a b : center X) :
    ((oplus a b : center X) : X) = oplus (a : X) (b : X) := by
  rw [oplus_def, oplus_def, center_coe_imp, center_coe_bCompl]

@[simp]
lemma center_coe_cap {X : Type*} [ImplicativeOrthomodularLattice X] (a b : center X) :
    ((cap a b : center X) : X) = cap (a : X) (b : X) := by
  rw [cap_def, cap_def, center_coe_bCompl, center_coe_imp, center_coe_imp,
    center_coe_bCompl, center_coe_bCompl]

@[simp]
lemma center_coe_cup {X : Type*} [ImplicativeOrthomodularLattice X] (a b : center X) :
    ((cup a b : center X) : X) = cup (a : X) (b : X) := by
  rw [cup_def, cup_def, center_coe_imp, center_coe_imp]

lemma center_le_iff {X : Type*} [ImplicativeOrthomodularLattice X] (a b : center X) :
    a ≤ b ↔ (a : X) ≤ (b : X) := by rfl

/-- If every pair of elements in an implicative-orthomodular lattice commutes, then it is an
implicative-Boolean algebra. -/
@[instance_reducible]
def toImplicativeBooleanAlgebra_of_forall_commutes
    {X : Type*} [ImplicativeOrthomodularLattice X] (h : ∀ x y : X, Commutes x y) :
    ImplicativeBooleanAlgebra X where
  idiv x y := idivPair_iff.mp (commutes_iff_idivPair.mp (h x y))

end ImplicativeOrthomodularLattice

end CenterBooleanAlgebra

/-! ### Complements $\mathcal{K}(x)$ and Center (`\label{dioml-160}`, `\label{dioml-170}`) -/

section ComplementsCharacterization

/-- The set $\mathcal{K}(x) = \{z \in X \mid x \to z^* = 1 \text{ and } x^* \to z = 1\}$ of all
complements of `x`. -/
def complements {X : Type*} [InvolutiveBEAlgebra X] (x : X) : Set X :=
  {z : X | imp x (bCompl z) = 1 ∧ imp (bCompl x) z = 1}

/-- Definitional unfolding of `complements`. -/
lemma complements_def {X : Type*} [InvolutiveBEAlgebra X] (x : X) :
    complements x = {z : X | imp x (bCompl z) = 1 ∧ imp (bCompl x) z = 1} := by rfl

/-- Membership characterization for `complements x`. -/
@[simp, grind =]
lemma mem_complements_iff {X : Type*} [InvolutiveBEAlgebra X] {x z : X} :
    z ∈ complements x ↔ imp x (bCompl z) = 1 ∧ imp (bCompl x) z = 1 := by
  rw [complements_def]; rfl

/-- Every element's involution $x^*$ belongs to $\mathcal{K}(x)$. -/
lemma bCompl_mem_complements {X : Type*} [InvolutiveBEAlgebra X] (x : X) :
    bCompl x ∈ complements x := by
  rw [mem_complements_iff, bCompl_bCompl, BEAlgebra.imp_self, BEAlgebra.imp_self]
  exact ⟨rfl, rfl⟩

/-- The parametrized complement
$x_z := (z \to (z \to x^*)^*) \to (z^* \to x)^*$. -/
def complementWith {X : Type*} [InvolutiveBEAlgebra X] (x z : X) : X :=
  imp (imp z (bCompl (imp z (bCompl x)))) (bCompl (imp (bCompl z) x))

/-- Definitional unfolding of `complementWith`. -/
lemma complementWith_def {X : Type*} [InvolutiveBEAlgebra X] (x z : X) :
    complementWith x z = imp (imp z (bCompl (imp z (bCompl x)))) (bCompl (imp (bCompl z) x)) := by
  rfl

/-- Every $y \in \mathcal{K}(x)$ has the form $y = x_z$ (taking $z = y$). -/
theorem exists_complementWith_of_mem_complements {X : Type*} [InvolutiveBEAlgebra X]
    {x y : X} (hy : y ∈ complements x) : ∃ z : X, y = complementWith x z := by
  rcases mem_complements_iff.mp hy with ⟨h1, h2⟩
  refine ⟨y, ?_⟩
  rw [complementWith_def, imp_bCompl_comm y x, bCompl_imp_comm y x, h1, h2, bCompl_one,
    ← bCompl_def, ← bCompl_def, bCompl_bCompl]

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- For any $x, z \in X$, the parametrized complement $x_z$ belongs to $\mathcal{K}(x)$. -/
theorem complementWith_mem_complements (x z : X) : complementWith x z ∈ complements x := by
  rw [mem_complements_iff]
  have hright : imp (bCompl x) (complementWith x z) = 1 := by
    calc
      imp (bCompl x) (complementWith x z)
        = imp (bCompl x)
            (imp (imp z (bCompl (imp z (bCompl x)))) (bCompl (imp (bCompl z) x))) := by
            rw [complementWith_def]
      _ = imp (imp z (bCompl (imp z (bCompl x))))
            (imp (bCompl x) (bCompl (imp (bCompl z) x))) :=
            imp_left_comm _ _ _
      _ = imp (imp (imp z (bCompl x)) (bCompl z))
            (imp (imp (bCompl z) x) (bCompl (bCompl x))) := by
            rw [imp_bCompl_comm z (imp z (bCompl x)),
              imp_bCompl_comm (bCompl x) (imp (bCompl z) x)]
      _ = imp (imp (imp x (bCompl z)) (bCompl z)) (imp (imp (bCompl z) x) x) := by
            rw [imp_bCompl_comm z x, bCompl_bCompl]
      _ = imp (cup x (bCompl z)) (cup (bCompl z) x) := by rw [← cup_def, ← cup_def]
      _ = 1 := cup_le_comm x (bCompl z)
  have hleft : imp x (bCompl (complementWith x z)) = 1 := by
    let u := bCompl (imp z (bCompl (imp z (bCompl x))))
    let v := bCompl (imp (bCompl z) x)
    have hvu : Commutes v u := by
      have hc :=
        ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (bCompl_imp_odot_leQ_bCompl_imp x z)
      exact Commutes.symm (Commutes.bCompl_right hc)
    have hvx : Commutes v x := by
      have hc := ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_imp x (bCompl z))
      exact Commutes.bCompl_left (Commutes.symm hc)
    have hdis : Idis1 u v x :=
      (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes hvu hvx)).2.1).1
    rw [idis1_iff] at hdis
    have hLHS : bCompl (imp (imp (bCompl u) v) (bCompl x)) =
        bCompl (imp x (bCompl (complementWith x z))) := by
      simp only [u, v, bCompl_bCompl, ← complementWith_def,
        imp_bCompl_comm (complementWith x z) x]
    have hRHS : imp (imp u (bCompl x)) (bCompl (imp v (bCompl x))) = 0 := by
      have hvx1 : imp v (bCompl x) = 1 := by
        simp only [v]
        rw [imp_bCompl_comm, bCompl_bCompl, BEAlgebra.imp_imp_self]
      rw [hvx1, bCompl_one, ← bCompl_def, imp_bCompl_comm u x]
      simp only [u, bCompl_bCompl]
      rw [imp_bCompl_comm z (imp z (bCompl x)), imp_left_comm x (imp z (bCompl x)) (bCompl z),
        imp_bCompl_comm z x, BEAlgebra.imp_self, bCompl_one]
    rw [hLHS, hRHS] at hdis
    exact bCompl_injective (hdis.trans bCompl_one.symm)
  exact ⟨hleft, hright⟩

/-- In an implicative-orthomodular lattice, $x_z = x^*$ if and only if $x\,\mathcal{C}\,z$. -/
theorem complementWith_eq_bCompl_iff (x z : X) :
    complementWith x z = bCompl x ↔ Commutes x z := by
  constructor
  · intro h
    rw [complementWith_def] at h
    let w := imp z (bCompl (imp z (bCompl x)))
    have h1 : imp (imp (bCompl z) x) (bCompl w) = bCompl x := by rw [imp_bCompl_comm, h]
    have hle1 : leQ (bCompl w) (bCompl x) := by
      rw [← h1]; exact leQ_imp (bCompl w) (imp (bCompl z) x)
    have hle2 : leQ (bCompl w) z := by
      have hw : leQ (bCompl z) w := by
        simpa only [bCompl_bCompl] using leQ_bCompl_imp (bCompl z) (bCompl (imp z (bCompl x)))
      simpa only [bCompl_bCompl] using bCompl_leQ_bCompl hw
    have hle3 : leQ (imp z x) w := by
      have hL3 := leL_odot_of_leL (leQ_iff_leL.mp hle1) (leQ_iff_leL.mp hle2)
      rw [bCompl_imp_bCompl] at hL3
      simpa only [bCompl_bCompl] using bCompl_leQ_bCompl (leQ_iff_leL.mpr hL3)
    have hle4 : leQ w (imp z x) := by
      have hbx : leQ (bCompl (imp z (bCompl x))) x := by
        simpa only [bCompl_bCompl] using bCompl_leQ_bCompl (leQ_imp (bCompl x) z)
      exact imp_leQ_imp_of_leQ_right hbx z
    have hidiv : IdivPair z (bCompl x) := by
      rw [idivPair_iff, bCompl_bCompl]; exact leQ_antisymm hle4 hle3
    exact Commutes.symm (commutes_bCompl_right_iff.mp (commutes_iff_idivPair.mpr hidiv))
  · intro h
    have hidiv : IdivPair z (bCompl x) :=
      commutes_iff_idivPair.mp (Commutes.bCompl_right (Commutes.symm h))
    have hxc : Commutes (bCompl x) z := Commutes.bCompl_left h
    rw [complementWith_def, idivPair_iff.mp hidiv, bCompl_bCompl, ← bCompl_imp_bCompl x z,
      bCompl_imp_comm z x]
    exact (commutes_iff.mp hxc).symm

/-- An element $x$ belongs to $\mathcal{C}(X)$ if and only if $\mathcal{K}(x) = \{x^*\}$. -/
theorem mem_center_iff_complements_eq_singleton (x : X) :
    x ∈ center X ↔ complements x = {bCompl x} := by
  constructor
  · intro hx
    ext y
    rw [Set.mem_singleton_iff]
    constructor
    · intro hy
      rcases exists_complementWith_of_mem_complements hy with ⟨z, rfl⟩
      exact (complementWith_eq_bCompl_iff x z).mpr (mem_center_iff.mp hx z)
    · rintro rfl; exact bCompl_mem_complements x
  · intro h
    rw [mem_center_iff]
    intro z
    have hz : complementWith x z ∈ ({bCompl x} : Set X) :=
      h ▸ complementWith_mem_complements x z
    exact (complementWith_eq_bCompl_iff x z).mp (Set.mem_singleton_iff.mp hz)

end ImplicativeOrthomodularLattice

end ComplementsCharacterization

/-! ### Commutors $Y^c$ (`\label{dioml-180}`, `\label{dioml-190}`) -/

section Commutors

/-- The *commutor* $Y^c$ of a subset $Y \subseteq X$ is the set of elements commuting with every
$y \in Y$. -/
def commutor {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) : Set X :=
  {x : X | ∀ y ∈ Y, Commutes x y}

/-- Definitional unfolding of `commutor`. -/
lemma commutor_def {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) :
    commutor Y = {x : X | ∀ y ∈ Y, Commutes x y} := by rfl

/-- Membership characterization for `commutor Y`. -/
@[simp, grind =]
lemma mem_commutor_iff {X : Type*} [InvolutiveBEAlgebra X] {Y : Set X} {x : X} :
    x ∈ commutor Y ↔ ∀ y ∈ Y, Commutes x y := by rw [commutor_def]; rfl

/-- The center $\mathcal{C}(X)$ is contained in $Y^c$ for every subset $Y \subseteq X$. -/
theorem center_subset_commutor {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) :
    center X ⊆ commutor Y := by
  intro x hx; rw [mem_commutor_iff]; intro y _; exact mem_center_iff.mp hx y

/-- The commutor of the full algebra equals the center: $X^c = \mathcal{C}(X)$. -/
@[simp]
theorem commutor_univ_eq_center (X : Type*) [InvolutiveBEAlgebra X] :
    commutor (Set.univ : Set X) = center X := by
  ext x; simp [mem_commutor_iff, mem_center_iff]

namespace ImplicativeInvolutiveBEAlgebra

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Zero belongs to $Y^c$. -/
lemma zero_mem_commutor (Y : Set X) : (0 : X) ∈ commutor Y := by
  rw [mem_commutor_iff]; intro y _; exact commutes_zero_left y

/-- One belongs to $Y^c$. -/
lemma one_mem_commutor (Y : Set X) : (1 : X) ∈ commutor Y := by
  rw [mem_commutor_iff]; intro y _; exact commutes_one_left y

end ImplicativeInvolutiveBEAlgebra

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- Closure of $Y^c$ under $^*$. -/
lemma bCompl_mem_commutor {Y : Set X} {x : X} (hx : x ∈ commutor Y) :
    bCompl x ∈ commutor Y :=
  mem_commutor_iff.mpr fun y hy ↦ Commutes.bCompl_left (mem_commutor_iff.mp hx y hy)

/-- Closure of $Y^c$ under $\to$. -/
lemma imp_mem_commutor {Y : Set X} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ commutor Y) (hx₂ : x₂ ∈ commutor Y) : imp x₁ x₂ ∈ commutor Y :=
  mem_commutor_iff.mpr fun y hy ↦
    Commutes.imp (mem_commutor_iff.mp hx₁ y hy) (mem_commutor_iff.mp hx₂ y hy)

/-- Closure of $Y^c$ under $\odot$. -/
lemma odot_mem_commutor {Y : Set X} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ commutor Y) (hx₂ : x₂ ∈ commutor Y) : odot x₁ x₂ ∈ commutor Y :=
  mem_commutor_iff.mpr fun y hy ↦
    Commutes.odot_left (mem_commutor_iff.mp hx₁ y hy) (mem_commutor_iff.mp hx₂ y hy)

/-- Closure of $Y^c$ under $\oplus$. -/
lemma oplus_mem_commutor {Y : Set X} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ commutor Y) (hx₂ : x₂ ∈ commutor Y) : oplus x₁ x₂ ∈ commutor Y :=
  mem_commutor_iff.mpr fun y hy ↦
    Commutes.oplus_left (mem_commutor_iff.mp hx₁ y hy) (mem_commutor_iff.mp hx₂ y hy)

/-- Closure of $Y^c$ under $\Cap$. -/
lemma cap_mem_commutor {Y : Set X} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ commutor Y) (hx₂ : x₂ ∈ commutor Y) : cap x₁ x₂ ∈ commutor Y :=
  mem_commutor_iff.mpr fun y hy ↦
    Commutes.cap_left (mem_commutor_iff.mp hx₁ y hy) (mem_commutor_iff.mp hx₂ y hy)

/-- Closure of $Y^c$ under $\Cup$. -/
lemma cup_mem_commutor {Y : Set X} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ commutor Y) (hx₂ : x₂ ∈ commutor Y) : cup x₁ x₂ ∈ commutor Y :=
  mem_commutor_iff.mpr fun y hy ↦
    Commutes.cup_left (mem_commutor_iff.mp hx₁ y hy) (mem_commutor_iff.mp hx₂ y hy)

/-- The commutor $Y^c$ forms a sublattice of `toOrtholattice X`. -/
def commutorSublattice (Y : Set X) :
    @Sublattice X (ImplicativeInvolutiveBEAlgebra.toOrtholattice X).toLattice :=
  let : Lattice X := (ImplicativeInvolutiveBEAlgebra.toOrtholattice X).toLattice
  { carrier := commutor Y
    supClosed' := fun x hx y hy ↦ by
      rw [ImplicativeInvolutiveBEAlgebra.toOrtholattice_sup]
      exact oplus_mem_commutor hx hy
    infClosed' := fun x hx y hy ↦ by
      rw [ImplicativeInvolutiveBEAlgebra.toOrtholattice_inf]
      exact odot_mem_commutor hx hy }

@[simp]
lemma coe_commutorSublattice (Y : Set X) : (commutorSublattice Y : Set X) = commutor Y := by rfl

@[simp]
lemma mem_commutorSublattice_iff {Y : Set X} {x : X} :
    x ∈ commutorSublattice Y ↔ x ∈ commutor Y := by rfl

/-- Every commutor $Y^c$ is nonempty (containing $0$ and $1$). -/
lemma nonempty_commutor (Y : Set X) : (commutor Y : Set X).Nonempty :=
  ⟨0, ImplicativeInvolutiveBEAlgebra.zero_mem_commutor Y⟩

/-- The full-algebra commutor equality $X^c = X$ holds for an implicative-orthomodular lattice $X$
if and only if $X$ satisfies `(Idiv)` (equivalently, every pair commutes / $X$ is distributive). -/
theorem commutor_univ_eq_univ_iff :
    commutor (Set.univ : Set X) = Set.univ ↔ SatisfiesIdiv X := by
  rw [commutor_univ_eq_center, Set.eq_univ_iff_forall, satisfiesIdiv_iff]
  simp only [mem_center_iff, commutes_iff_idivPair]

end ImplicativeOrthomodularLattice

end Commutors

end Papers.arxiv_2403_16762
