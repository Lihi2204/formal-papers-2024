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

public import Papers.arxiv_2403_16762.Commutativity

/-!
# Distributivity and the Foulis-Holland Theorem for IOMLs

This module formalizes the second half of Section 4 of `main.tex`
(`arXiv:2403.16762v1`) under standard Lean axioms: the implicative distributivity identities
`(Idis_1)` and `(Idis_2)`, the Foulis-Holland theorem for implicative-orthomodular lattices, and
the characterization of distributivity via the divisibility condition `(Idiv)`.

## Main declarations

- `Idis1`, `Idis2`, `Idis`, `IsDistributiveTriple`, `IsDistributive`: implicative distributivity
  identities `(Idis_1)` and `(Idis_2)`, distributive triples across all six permutations of
  `{x, y, z}`, and global distributivity `(Idis)`.
- `InvolutiveBEAlgebra.idis1_bCompl_iff_idis2`, `ImplicativeInvolutiveBEAlgebra.idis1_symm`,
  `ImplicativeInvolutiveBEAlgebra.toOrtholattice_idis1_iff`,
  `ImplicativeInvolutiveBEAlgebra.toOrtholattice_idis2_iff`: duality `(x*, y*, z*) Idis_1 ↔
  (x, y, z) Idis_2`, left-argument symmetry of `Idis1`, and equivalence with lattice
  distributivity `(D_1)` and `(D_2)` under `toOrtholattice`.
- `ImplicativeOrthomodularLattice.idis1_of_commutes_right`, `idis1_of_commutes_left`,
  `foulis_holland_of_commutes`, `foulis_holland`: Foulis-Holland theorem (Theorem 4.16,
  `\label{dioml-100}`).
- `ImplicativeOrthomodularLattice.isDistributiveTriple_of_leQ_or_geQ`: order-based distributive
  triples (Corollary 4.17, `\label{dioml-100-10}`).
- `ImplicativeOrthomodularLattice.idis1_of_idivPair`: repaired Proposition 4.18
  (`\label{dioml-110}`) showing `(z, x) Idiv ∧ (z, y) Idiv → (x, y, z) Idis_1` in any IOML.
- `ImplicativeOrthomodularLattice.isDistributive_iff_satisfiesIdiv`: Theorem 4.19
  (`\label{dioml-120}`), equivalence of global distributivity and `(Idiv)` in IOMLs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16762v1`), Section 4
(`Foulis-Holland theorem for implicative-orthomodular lattices`, L572–716):

- `\label{dioml-80}` (Definition 4.13) & `\label{dioml-90-10}` (Definition 4.15):
  `Idis1`, `Idis2`, `Idis`, `IsDistributiveTriple`, `IsDistributive`.
- `\label{dioml-90}` (Remark 4.14): `ImplicativeInvolutiveBEAlgebra.toOrtholattice_idis1_iff`,
  `ImplicativeInvolutiveBEAlgebra.toOrtholattice_idis2_iff`.
- `\label{dioml-100}` (Theorem 4.16, Foulis-Holland theorem): `idis1_of_commutes_right`,
  `idis1_of_commutes_left`, `foulis_holland_of_commutes`, `foulis_holland`.
- `\label{dioml-100-10}` (Corollary 4.17): `isDistributiveTriple_of_leQ_or_geQ`.
- `\label{dioml-110}` (Proposition 4.18, repaired for IOMLs): `idis1_of_idivPair`.
- `\label{dioml-120}` (Theorem 4.19): `isDistributive_iff_satisfiesIdiv`.
-/

public section

namespace Papers.arxiv_2403_16762

open _root_.BEAlgebra _root_.BoundedBEAlgebra _root_.InvolutiveBEAlgebra

/-! ### Implicative Distributivity Conditions `(Idis_1)` and `(Idis_2)` -/

section DistributivityDefs

/-- First implicative distributivity condition `(x, y, z) Idis_1`:
$((x^* \to y) \to z^*)^* = (x \to z^*) \to (y \to z^*)^*$. -/
def Idis1 {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) : Prop :=
  bCompl (imp (imp (bCompl x) y) (bCompl z)) = imp (imp x (bCompl z)) (bCompl (imp y (bCompl z)))

/-- Definitional unfolding of `Idis1`. -/
lemma idis1_def {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    Idis1 x y z =
      (bCompl (imp (imp (bCompl x) y) (bCompl z)) =
        imp (imp x (bCompl z)) (bCompl (imp y (bCompl z)))) := by
  rfl

/-- Characterization of `Idis1`. -/
@[simp, grind =]
lemma idis1_iff {X : Type*} [InvolutiveBEAlgebra X] {x y z : X} :
    Idis1 x y z ↔
      bCompl (imp (imp (bCompl x) y) (bCompl z)) =
        imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) := by
  rw [idis1_def]

/-- Second implicative distributivity condition `(x, y, z) Idis_2`:
$((x \to y^*) \to z)^* = (z^* \to x) \to (z^* \to y)^*$. -/
def Idis2 {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) : Prop :=
  bCompl (imp (imp x (bCompl y)) z) = imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y))

/-- Definitional unfolding of `Idis2`. -/
lemma idis2_def {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    Idis2 x y z =
      (bCompl (imp (imp x (bCompl y)) z) =
        imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y))) := by
  rfl

/-- Characterization of `Idis2`. -/
@[simp, grind =]
lemma idis2_iff {X : Type*} [InvolutiveBEAlgebra X] {x y z : X} :
    Idis2 x y z ↔
      bCompl (imp (imp x (bCompl y)) z) =
        imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y)) := by
  rw [idis2_def]

/-- Combined implicative distributivity condition `(x, y, z) Idis` for a triple. -/
def Idis {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) : Prop :=
  Idis1 x y z ∧ Idis2 x y z

/-- Definitional unfolding of `Idis`. -/
lemma idis_def {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    Idis x y z = (Idis1 x y z ∧ Idis2 x y z) := by
  rfl

/-- Characterization of `Idis`. -/
@[simp, grind =]
lemma idis_iff {X : Type*} [InvolutiveBEAlgebra X] {x y z : X} :
    Idis x y z ↔ Idis1 x y z ∧ Idis2 x y z := by
  rw [idis_def]

/-- A triple `(x, y, z)` is *distributive* if all six permutations of `{x, y, z}` satisfy
`(Idis)`. -/
def IsDistributiveTriple {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) : Prop :=
  Idis x y z ∧ Idis x z y ∧ Idis y x z ∧ Idis y z x ∧ Idis z x y ∧ Idis z y x

/-- Definitional unfolding of `IsDistributiveTriple`. -/
lemma isDistributiveTriple_def {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    IsDistributiveTriple x y z =
      (Idis x y z ∧ Idis x z y ∧ Idis y x z ∧ Idis y z x ∧ Idis z x y ∧ Idis z y x) := by
  rfl

/-- Characterization of `IsDistributiveTriple`. -/
@[simp, grind =]
lemma isDistributiveTriple_iff {X : Type*} [InvolutiveBEAlgebra X] {x y z : X} :
    IsDistributiveTriple x y z ↔
      Idis x y z ∧ Idis x z y ∧ Idis y x z ∧ Idis y z x ∧ Idis z x y ∧ Idis z y x := by
  rw [isDistributiveTriple_def]

/-- An involutive BE algebra is *distributive* (`(Idis)`) if every triple `(x, y, z)` is a
distributive triple. -/
def IsDistributive (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y z : X, IsDistributiveTriple x y z

/-- Definitional unfolding of `IsDistributive`. -/
lemma isDistributive_def (X : Type*) [InvolutiveBEAlgebra X] :
    IsDistributive X = ∀ x y z : X, IsDistributiveTriple x y z := by
  rfl

/-- Characterization of `IsDistributive`. -/
@[simp, grind =]
lemma isDistributive_iff {X : Type*} [InvolutiveBEAlgebra X] :
    IsDistributive X ↔ ∀ x y z : X, IsDistributiveTriple x y z := by
  rw [isDistributive_def]

end DistributivityDefs

section DistributivityDualityAndLatticeEquivalence

namespace InvolutiveBEAlgebra

/-- Duality between `(Idis_1)` and `(Idis_2)`: `(x*, y*, z*) Idis_1 ↔ (x, y, z) Idis_2`. -/
theorem idis1_bCompl_iff_idis2 {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    Idis1 (bCompl x) (bCompl y) (bCompl z) ↔ Idis2 x y z := by
  rw [idis1_iff, idis2_iff]
  simp only [bCompl_bCompl]
  rw [bCompl_imp_comm x z, bCompl_imp_comm y z]

/-- Dual equivalence: `(x, y, z) Idis_1 ↔ (x*, y*, z*) Idis_2`. -/
theorem idis2_bCompl_iff_idis1 {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    Idis2 (bCompl x) (bCompl y) (bCompl z) ↔ Idis1 x y z := by
  simpa only [bCompl_bCompl] using (idis1_bCompl_iff_idis2 (bCompl x) (bCompl y) (bCompl z)).symm

/-- Symmetry in the first two arguments of `Idis1`. -/
theorem idis1_symm {X : Type*} [InvolutiveBEAlgebra X] {x y z : X} :
    Idis1 x y z ↔ Idis1 y x z := by
  have swap (a b c : X) : Idis1 a b c → Idis1 b a c := by
    intro h
    rw [idis1_iff] at h ⊢
    rw [bCompl_imp_comm b a, imp_bCompl_comm (imp b (bCompl c)) (imp a (bCompl c))]
    exact h
  exact ⟨swap x y z, swap y x z⟩

end InvolutiveBEAlgebra

namespace ImplicativeInvolutiveBEAlgebra

/-- Under `toOrtholattice X`, `(x, y, z) Idis_1` is equivalent to the lattice distributivity
identity `(D_1)`: `(x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z)`. -/
theorem toOrtholattice_idis1_iff (X : Type*) [ImplicativeInvolutiveBEAlgebra X]
    (x y z : X) :
    @Idis1 X (inferInstance : ImplicativeInvolutiveBEAlgebra X).toInvolutiveBEAlgebra x y z ↔
      @Min.min X (toOrtholattice X).toMin
          (@Max.max X (toOrtholattice X).toMax x y) z =
        @Max.max X (toOrtholattice X).toMax
          (@Min.min X (toOrtholattice X).toMin x z)
          (@Min.min X (toOrtholattice X).toMin y z) := by
  rw [idis1_iff, toOrtholattice_inf, toOrtholattice_sup, toOrtholattice_sup, toOrtholattice_inf,
    toOrtholattice_inf, odot_def, oplus_def, oplus_def, odot_def, odot_def, bCompl_bCompl]

/-- Under `toOrtholattice X`, `(x, y, z) Idis_2` is equivalent to the lattice distributivity
identity `(D_2)`: `(x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z)`. -/
theorem toOrtholattice_idis2_iff (X : Type*) [ImplicativeInvolutiveBEAlgebra X]
    (x y z : X) :
    @Idis2 X (inferInstance : ImplicativeInvolutiveBEAlgebra X).toInvolutiveBEAlgebra x y z ↔
      @Max.max X (toOrtholattice X).toMax
          (@Min.min X (toOrtholattice X).toMin x y) z =
        @Min.min X (toOrtholattice X).toMin
          (@Max.max X (toOrtholattice X).toMax x z)
          (@Max.max X (toOrtholattice X).toMax y z) := by
  rw [idis2_iff]
  simp only [toOrtholattice_sup, toOrtholattice_inf, oplus_def, odot_def, bCompl_bCompl]
  conv_rhs => rw [← bCompl_inj, bCompl_bCompl, bCompl_imp_comm x z, bCompl_imp_comm y z]

end ImplicativeInvolutiveBEAlgebra

end DistributivityDualityAndLatticeEquivalence

/-! ### Foulis-Holland Theorem (`\label{dioml-100}`) and Divisibility Equivalence -/

section FoulisHollandSection

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- First case of the Foulis-Holland theorem: if $z\,\mathcal{C}\,x$ and $z\,\mathcal{C}\,y$,
then `(x, y, z) Idis_1`. -/
theorem idis1_of_commutes_right {x y z : X}
    (hx : Commutes z x) (hy : Commutes z y) : Idis1 x y z := by
  have hxle : leQ x (imp (bCompl x) y) := leQ_bCompl_imp x y
  have hyle : leQ y (imp (bCompl x) y) := leQ_imp y (bCompl x)
  have h1 : leQ (bCompl (imp x (bCompl z))) (bCompl (imp (imp (bCompl x) y) (bCompl z))) :=
    bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left hxle (bCompl z))
  have h2 : leQ (bCompl (imp y (bCompl z))) (bCompl (imp (imp (bCompl x) y) (bCompl z))) :=
    bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left hyle (bCompl z))
  let u := imp (imp x (bCompl z)) (bCompl (imp y (bCompl z)))
  let v := bCompl (imp (imp (bCompl x) y) (bCompl z))
  have huv : leQ u v := by
    simpa only [u, v, bCompl_bCompl] using bCompl_imp_leQ_of_leQ h1 h2
  have hzx : IdivPair z (bCompl x) := commutes_iff_idivPair.mp (Commutes.bCompl_right hx)
  have hzy : IdivPair z (bCompl y) := commutes_iff_idivPair.mp (Commutes.bCompl_right hy)
  have hvu : imp v u = 1 := by
    calc
      imp v u
        = imp (imp (bCompl x) y) (imp z u) := by
            rw [bCompl_imp_imp, bCompl_bCompl]
      _ = imp (imp (bCompl x) y)
            (imp (bCompl (imp z (bCompl (imp x (bCompl z))))) (bCompl (imp y (bCompl z)))) := by
            dsimp only [u]
            rw [imp_imp_eq_bCompl_imp_bCompl_imp z (imp x (bCompl z))]
      _ = imp (imp (bCompl x) y)
            (imp (bCompl (imp z (bCompl (imp z (bCompl x))))) (bCompl (imp y (bCompl z)))) := by
            rw [imp_bCompl_comm x z]
      _ = imp (imp (bCompl x) y)
            (imp (bCompl (imp z (bCompl (bCompl x)))) (bCompl (imp y (bCompl z)))) := by
            rw [idivPair_iff.mp hzx]
      _ = imp (imp (bCompl x) y)
            (imp (bCompl (imp (bCompl x) (bCompl z))) (bCompl (imp y (bCompl z)))) := by
            rw [bCompl_bCompl, bCompl_imp_bCompl x z]
      _ = imp (imp (bCompl x) y) (imp (bCompl x) (imp z (bCompl (imp y (bCompl z))))) := by
            rw [bCompl_imp_imp, bCompl_bCompl]
      _ = imp (imp (bCompl x) y) (imp (bCompl x) (imp z (bCompl (imp z (bCompl y))))) := by
            rw [imp_bCompl_comm y z]
      _ = imp (imp (bCompl x) y) (imp (bCompl x) (imp z y)) := by
            rw [idivPair_iff.mp hzy, bCompl_bCompl]
      _ = imp z (imp (imp (bCompl x) y) (imp (bCompl x) y)) := by
            rw [imp_left_comm (bCompl x) z y, imp_left_comm (imp (bCompl x) y) z]
      _ = 1 := by rw [BEAlgebra.imp_self, imp_one]
  have hcup := cup_eq_left_of_leQ huv
  rw [cup_def, hvu, one_imp] at hcup
  exact idis1_iff.mpr hcup

/-- Second case of the Foulis-Holland theorem: if $z\,\mathcal{C}\,x$ and $z\,\mathcal{C}\,y$,
then `(z, x, y) Idis_1`. -/
theorem idis1_of_commutes_left {x y z : X}
    (hx : Commutes z x) (hy : Commutes z y) : Idis1 z x y := by
  have hzle : leQ z (imp (bCompl z) x) := leQ_bCompl_imp z x
  have hxle : leQ x (imp (bCompl z) x) := leQ_imp x (bCompl z)
  have h1 : leQ (bCompl (imp z (bCompl y))) (bCompl (imp (imp (bCompl z) x) (bCompl y))) :=
    bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left hzle (bCompl y))
  have h2 : leQ (bCompl (imp x (bCompl y))) (bCompl (imp (imp (bCompl z) x) (bCompl y))) :=
    bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left hxle (bCompl y))
  let u := imp (imp z (bCompl y)) (bCompl (imp x (bCompl y)))
  let v := bCompl (imp (imp (bCompl z) x) (bCompl y))
  have huv : leQ u v := by
    simpa only [u, v, bCompl_bCompl] using bCompl_imp_leQ_of_leQ h1 h2
  have hyz : IdivPair y (bCompl z) :=
    commutes_iff_idivPair.mp (Commutes.bCompl_right (Commutes.symm hy))
  have hzx : IdivPair (bCompl z) x := commutes_iff_idivPair.mp (Commutes.bCompl_left hx)
  have hvu : imp v u = 1 := by
    calc
      imp v u
        = imp (imp (bCompl z) x) (imp y u) := by
            rw [bCompl_imp_imp, bCompl_bCompl]
      _ = imp (imp (bCompl z) x)
            (imp (bCompl (imp y (bCompl (imp z (bCompl y))))) (bCompl (imp x (bCompl y)))) := by
            dsimp only [u]
            rw [imp_imp_eq_bCompl_imp_bCompl_imp y (imp z (bCompl y))]
      _ = imp (imp (bCompl z) x)
            (imp (bCompl (imp y (bCompl (imp y (bCompl z))))) (bCompl (imp x (bCompl y)))) := by
            rw [imp_bCompl_comm z y]
      _ = imp (imp (bCompl z) x)
            (imp (bCompl (imp y (bCompl (bCompl z)))) (bCompl (imp x (bCompl y)))) := by
            rw [idivPair_iff.mp hyz]
      _ = imp (imp (bCompl z) x)
            (imp (bCompl (imp (bCompl z) (bCompl y))) (bCompl (imp x (bCompl y)))) := by
            rw [bCompl_bCompl, ← bCompl_imp_bCompl z y]
      _ = imp (imp (bCompl z) x) (imp (bCompl z) (imp y (bCompl (imp x (bCompl y))))) := by
            rw [bCompl_imp_imp, bCompl_bCompl]
      _ = imp (bCompl (imp (imp (bCompl z) x) z)) (imp y (bCompl (imp x (bCompl y)))) := by
            rw [← bCompl_imp_imp (imp (bCompl z) x) z]
      _ = imp (bCompl (imp (bCompl z) (bCompl (imp (bCompl z) x))))
            (imp y (bCompl (imp x (bCompl y)))) := by
            conv_lhs =>
              arg 1; arg 1; arg 2; rw [← bCompl_bCompl z]
            conv_lhs =>
              arg 1; arg 1; rw [imp_bCompl_comm (imp (bCompl z) x) (bCompl z)]
      _ = imp (bCompl (imp (bCompl z) (bCompl x))) (imp y (bCompl (imp x (bCompl y)))) := by
            rw [idivPair_iff.mp hzx]
      _ = imp (bCompl z) (imp x (imp y (bCompl (imp x (bCompl y))))) := by
            rw [bCompl_imp_imp, bCompl_bCompl]
      _ = imp (bCompl z) (imp (bCompl (imp x (bCompl y))) (bCompl (imp x (bCompl y)))) := by
            rw [imp_imp_eq_bCompl_imp_bCompl_imp x y]
      _ = 1 := by rw [BEAlgebra.imp_self, imp_one]
  have hcup := cup_eq_left_of_leQ huv
  rw [cup_def, hvu, one_imp] at hcup
  exact idis1_iff.mpr hcup

/-- Auxiliary Foulis-Holland bundle: if $z\,\mathcal{C}\,x$ and $z\,\mathcal{C}\,y$, then
`(x, y, z)` is a distributive triple. -/
theorem foulis_holland_of_commutes {x y z : X}
    (hx : Commutes z x) (hy : Commutes z y) : IsDistributiveTriple x y z := by
  have h1xyz : Idis1 x y z := idis1_of_commutes_right hx hy
  have h1yxz : Idis1 y x z := InvolutiveBEAlgebra.idis1_symm.mp h1xyz
  have h1zxy : Idis1 z x y := idis1_of_commutes_left hx hy
  have h1xzy : Idis1 x z y := InvolutiveBEAlgebra.idis1_symm.mp h1zxy
  have h1zyx : Idis1 z y x := idis1_of_commutes_left hy hx
  have h1yzx : Idis1 y z x := InvolutiveBEAlgebra.idis1_symm.mp h1zyx
  have hxc : Commutes (bCompl z) (bCompl x) := Commutes.bCompl_bCompl hx
  have hyc : Commutes (bCompl z) (bCompl y) := Commutes.bCompl_bCompl hy
  have h2xyz : Idis2 x y z :=
    (InvolutiveBEAlgebra.idis1_bCompl_iff_idis2 x y z).mp (idis1_of_commutes_right hxc hyc)
  have h2yxz : Idis2 y x z :=
    (InvolutiveBEAlgebra.idis1_bCompl_iff_idis2 y x z).mp
      (InvolutiveBEAlgebra.idis1_symm.mp (idis1_of_commutes_right hxc hyc))
  have h2zxy : Idis2 z x y :=
    (InvolutiveBEAlgebra.idis1_bCompl_iff_idis2 z x y).mp (idis1_of_commutes_left hxc hyc)
  have h2xzy : Idis2 x z y :=
    (InvolutiveBEAlgebra.idis1_bCompl_iff_idis2 x z y).mp
      (InvolutiveBEAlgebra.idis1_symm.mp (idis1_of_commutes_left hxc hyc))
  have h2zyx : Idis2 z y x :=
    (InvolutiveBEAlgebra.idis1_bCompl_iff_idis2 z y x).mp (idis1_of_commutes_left hyc hxc)
  have h2yzx : Idis2 y z x :=
    (InvolutiveBEAlgebra.idis1_bCompl_iff_idis2 y z x).mp
      (InvolutiveBEAlgebra.idis1_symm.mp (idis1_of_commutes_left hyc hxc))
  exact ⟨⟨h1xyz, h2xyz⟩, ⟨h1xzy, h2xzy⟩, ⟨h1yxz, h2yxz⟩, ⟨h1yzx, h2yzx⟩, ⟨h1zxy, h2zxy⟩,
    ⟨h1zyx, h2zyx⟩⟩

private lemma isDistributiveTriple_rotate {x y z : X}
    (h : IsDistributiveTriple x y z) : IsDistributiveTriple y z x := by
  rcases h with ⟨hxyz, hxzy, hyxz, hyzx, hzxy, hzyx⟩
  exact ⟨hyzx, hyxz, hzyx, hzxy, hxyz, hxzy⟩

/-- Foulis-Holland theorem for implicative-orthomodular lattices: if one element among
`{x, y, z}` commutes with the other two, then `(x, y, z)` is a distributive triple. -/
theorem foulis_holland {x y z : X}
    (h : (Commutes x y ∧ Commutes x z) ∨ (Commutes y x ∧ Commutes y z) ∨
      (Commutes z x ∧ Commutes z y)) : IsDistributiveTriple x y z := by
  rcases h with ⟨hxy, hxz⟩ | ⟨hyx, hyz⟩ | ⟨hzx, hzy⟩
  · exact isDistributiveTriple_rotate (isDistributiveTriple_rotate
      (foulis_holland_of_commutes hxy hxz))
  · exact isDistributiveTriple_rotate (foulis_holland_of_commutes hyz hyx)
  · exact foulis_holland_of_commutes hzx hzy

/-- If for each `i = 1, 2`, either $x_i \le_Q y$ or $y \le_Q x_i$, then `(x_1, x_2, y)` is a
distributive triple. -/
theorem isDistributiveTriple_of_leQ_or_geQ {x₁ x₂ y : X}
    (h₁ : leQ x₁ y ∨ leQ y x₁) (h₂ : leQ x₂ y ∨ leQ y x₂) :
    IsDistributiveTriple x₁ x₂ y := by
  have hc₁ : Commutes y x₁ := by
    rcases h₁ with h | h
    · exact Commutes.symm (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ h)
    · exact ImplicativeInvolutiveBEAlgebra.commutes_of_leQ h
  have hc₂ : Commutes y x₂ := by
    rcases h₂ with h | h
    · exact Commutes.symm (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ h)
    · exact ImplicativeInvolutiveBEAlgebra.commutes_of_leQ h
  exact foulis_holland_of_commutes hc₁ hc₂

/-- In an implicative-orthomodular lattice, if `(z, x) Idiv` and `(z, y) Idiv`, then
`(x, y, z) Idis_1`. -/
theorem idis1_of_idivPair {x y z : X} (hx : IdivPair z x) (hy : IdivPair z y) : Idis1 x y z := by
  have hzx : Commutes z x := commutes_iff_idivPair.mpr hx
  have hzy : Commutes z y := commutes_iff_idivPair.mpr hy
  have hzxc : IdivPair z (bCompl x) := commutes_iff_idivPair.mp (Commutes.bCompl_right hzx)
  have hzyc : IdivPair z (bCompl y) := commutes_iff_idivPair.mp (Commutes.bCompl_right hzy)
  have hxle : leQ x (imp (bCompl x) y) := leQ_bCompl_imp x y
  have hyle : leQ y (imp (bCompl x) y) := leQ_imp y (bCompl x)
  have h1 : leQ (bCompl (imp x (bCompl z))) (bCompl (imp (imp (bCompl x) y) (bCompl z))) :=
    bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left hxle (bCompl z))
  have h2 : leQ (bCompl (imp y (bCompl z))) (bCompl (imp (imp (bCompl x) y) (bCompl z))) :=
    bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left hyle (bCompl z))
  have hq : leQ (imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))))
      (bCompl (imp (imp (bCompl x) y) (bCompl z))) := by
    simpa only [bCompl_bCompl] using bCompl_imp_leQ_of_leQ h1 h2
  have hchain : imp z (imp (bCompl x) y) =
      imp z (imp (imp z (bCompl x)) (bCompl (imp z (bCompl y)))) := by
    calc
      imp z (imp (bCompl x) y)
        = imp (bCompl (imp z (bCompl z))) (imp (bCompl x) y) := by
            rw [ImplicativeInvolutiveBEAlgebra.imp_bCompl_self, bCompl_bCompl]
      _ = imp z (imp z (imp (bCompl x) y)) := by rw [bCompl_imp_imp, bCompl_bCompl]
      _ = imp z (imp (bCompl x) (imp z y)) := by rw [imp_left_comm z (bCompl x)]
      _ = imp (bCompl (imp z x)) (imp z y) := by
            rw [imp_imp_eq_bCompl_imp_bCompl_imp, bCompl_bCompl]
      _ = imp (bCompl (imp z (bCompl (imp z (bCompl x)))))
            (imp z (bCompl (imp z (bCompl y)))) := by
            rw [idivPair_iff.mp hzxc, idivPair_iff.mp hzyc, bCompl_bCompl, bCompl_bCompl]
      _ = imp z (imp (imp z (bCompl x)) (imp z (bCompl (imp z (bCompl y))))) := by
            rw [bCompl_imp_imp, bCompl_bCompl]
      _ = imp z (imp z (imp (imp z (bCompl x)) (bCompl (imp z (bCompl y))))) := by
            rw [imp_left_comm (imp z (bCompl x)) z]
      _ = imp z (imp (imp z (bCompl x)) (bCompl (imp z (bCompl y)))) := by
            rw [ImplicativeInvolutiveBEAlgebra.imp_imp_self_left]
  have hq' : leQ (imp (bCompl x) y)
      (imp z (imp (imp z (bCompl x)) (bCompl (imp z (bCompl y))))) := by
    rw [← hchain]
    exact leQ_imp (imp (bCompl x) y) z
  have hl : bCompl (imp (imp (bCompl x) y) (bCompl z)) ≤
      imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) := by
    have hle := le_of_leQ hq'
    rw [le_iff_imp_eq_one, imp_imp_eq_bCompl_imp_bCompl_imp] at hle
    rwa [le_iff_imp_eq_one, imp_bCompl_comm x z, imp_bCompl_comm y z]
  exact (InvolutiveBEAlgebra.eq_of_leQ_of_le_swap hq hl).symm

end ImplicativeOrthomodularLattice

end FoulisHollandSection

namespace ImplicativeOrthomodularLattice

/-- An implicative-orthomodular lattice is distributive if and only if it satisfies condition
`(Idiv)`. -/
theorem isDistributive_iff_satisfiesIdiv (X : Type*) [ImplicativeOrthomodularLattice X] :
    IsDistributive X ↔ SatisfiesIdiv X := by
  constructor
  · intro h
    rw [satisfiesIdiv_iff]
    intro z x
    have h1 : Idis1 x (bCompl z) z := (h x (bCompl z) z).1.1
    rw [idis1_iff, bCompl_imp_bCompl x z, imp_bCompl_comm (imp z x) z,
      BEAlgebra.imp_self (bCompl z), bCompl_one, ← bCompl_def, imp_bCompl_comm x z] at h1
    exact idivPair_iff.mpr (bCompl_injective h1)
  · intro h
    rw [isDistributive_iff]
    intro x y z
    have hzx : Commutes z x := commutes_iff_idivPair.mpr (satisfiesIdiv_iff.mp h z x)
    have hzy : Commutes z y := commutes_iff_idivPair.mpr (satisfiesIdiv_iff.mp h z y)
    exact foulis_holland_of_commutes hzx hzy

end ImplicativeOrthomodularLattice

end Papers.arxiv_2403_16762
