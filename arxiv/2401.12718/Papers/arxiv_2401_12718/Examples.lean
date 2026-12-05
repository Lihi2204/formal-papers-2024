module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Kornev, "$n$-valued Coset Groups
   and Dynamics", arXiv:2401.12718v1, https://arxiv.org/abs/2401.12718v1, DOI:
   https://doi.org/10.1134/S000143462407006X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Basic
public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.CosetGroup
public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2401_12718.Defs
public import Papers.arxiv_2401_12718.NValuedCompat

import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Preliminaries, Foundational Examples, and the $\mathbb{Z}/2 * \mathbb{Z}/2$ Coset Group

This module formalizes all examples, diagrams, and preliminary results from Section 1 of Kornev's
*"$n$-valued Coset Groups and Dynamics"*, together with the linear growth calculation for
$\mathbb{Z}/2 * \mathbb{Z}/2$ at the opening of Section 2:

* Equivalence between $1$-valued groups and ordinary groups (`groupEquivOneValuedGroup`,
  `oneValuedHomEquiv`, `oneValuedIsoEquiv`).
* Explicit $4$-multiset associativity identity for the $2$-valued group $\mathbb{Z}_+$ on `ℕ` with
  $x * y = [x + y, |x - y|]$ (`natTwoValued_fourSet_assoc`).
* Commutativity of the multiplication square $(f)^n \circ \nu_X = \nu_Y \circ (f \times f)$ for
  homomorphisms of $n$-valued groups (`nValuedGroupHom_comm_sq`).
* Buchstaber's coset group theorem on orbit spaces $G / \varphi(H)$ with explicit preimage
  representatives (`buchstaber_coset_nvMul_of_proj`, `buchstaber_coset_nvInv_of_proj`).
* Complete orbit enumeration $u_{2n} = [(ab)^n, (ba)^n]$, $u_{2n+1} = [b(ab)^n, a(ba)^n]$, exact
  $2$-valued multiplication $u_k * u_\ell = [u_{k+\ell}, u_{|k-\ell|}]$, and explicit bundled
  $2$-valued group isomorphism `z2CosetEquivNatTwoValued` between the coset group of
  $\mathbb{Z}/2 * \mathbb{Z}/2$ and $\mathbb{Z}_+$.
* Complex polynomial root $n$-valued dynamics $x \mapsto [y_1, \dots, y_n]$ defined by
  $F(x, y) = b_0(x) y^n + b_1(x) y^{n-1} + \dots + b_n(x) = 0$ on $\mathbb{C}$
  (`coeffPoly`, `polyRootDynamics`, `mem_polyRootDynamics_iff`, `sqrtPolyDynamics`).
* Canonical left regular action of an $n$-valued group on itself (`selfAction_nvSmul_eq`,
  `selfAction_assoc_multiset`).
* Linear growth $\xi_k = k + 1$ and polynomial growth for the $\mathbb{Z}/2 * \mathbb{Z}/2$ coset
  group (`leftMulGrowth_cosetGen_two_two`, `hasPolynomialGrowth_cosetGen_two_two`).

## Source correspondence

* Mikhail Kornev, *"$n$-valued Coset Groups and Dynamics"* (`arXiv:2401.12718v1`),
  Section 1 (`\label{preliminaries}`, Examples 1–5, Definition 2 diagram, Theorem 1
  `\label{coset_theorem}`, Example `\label{nonnegative}`, Example `\label{Z_2}`) and Section 2
  Example 6 (linear growth $\xi_k = k + 1$).

## Formalization Notes

None in Section 1 or the $\mathbb{Z}/2 * \mathbb{Z}/2$ growth example; for the complex polynomial
dynamics $F(x, y) = 0$ to determine an $n$-element root multiset at every $x \in \mathbb{C}$, the
standard nonvanishing leading-coefficient condition $b_0(x) \neq 0$ is included explicitly. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_12718

open PaperLib.Group
open scoped Sym PaperLib.Sym

section OneValuedEquivalence

/-- Converting an ordinary `Group` structure on `X` to a `1`-valued group and back via `toGroup`
recovers the original `Group` structure. -/
theorem toGroup_ofGroup (X : Type*) (inst : Group X) :
    @NValuedGroup.toGroup X (@NValuedGroup.ofGroup X inst) = inst := by
  refine @Group.ext X (@NValuedGroup.toGroup X (@NValuedGroup.ofGroup X inst)) inst ?_
  funext x y
  exact @NValuedGroup.toGroup_ofGroup_mul X inst x y

/-- Bijection between ordinary `Group` structures on `X` and `1`-valued group structures
`NValuedGroup X 1`. -/
def groupEquivOneValuedGroup (X : Type*) : Group X ≃ NValuedGroup X 1 where
  toFun inst := @NValuedGroup.ofGroup X inst
  invFun inst := @NValuedGroup.toGroup X inst
  left_inv := toGroup_ofGroup X
  right_inv := NValuedGroup.ofGroup_toGroup X

/-- Applying `groupEquivOneValuedGroup` constructs `NValuedGroup.ofGroup`. -/
@[simp]
theorem groupEquivOneValuedGroup_apply (X : Type*) (inst : Group X) :
    groupEquivOneValuedGroup X inst = @NValuedGroup.ofGroup X inst := by
  rfl

/-- Applying `(groupEquivOneValuedGroup X).symm` constructs `NValuedGroup.toGroup`. -/
@[simp]
theorem groupEquivOneValuedGroup_symm_apply (X : Type*) (inst : NValuedGroup X 1) :
    (groupEquivOneValuedGroup X).symm inst = @NValuedGroup.toGroup X inst := by
  rfl

/-- Equivalence between ordinary group homomorphisms `G →* H` and `1`-valued group homomorphisms
between the induced `1`-valued groups. -/
def oneValuedHomEquiv (G H : Type*) [Group G] [Group H] :
    (G →* H) ≃ @NValuedGroupHom G H 1 (NValuedGroup.ofGroup G) (NValuedGroup.ofGroup H) :=
  NValuedGroup.monoidHomEquivNValuedGroupHom G H

/-- Equivalence between ordinary group isomorphisms `G ≃* H` and `1`-valued group isomorphisms
between the induced `1`-valued groups. -/
def oneValuedIsoEquiv (G H : Type*) [Group G] [Group H] :
    (G ≃* H) ≃ @NValuedGroupEquiv G H 1 (NValuedGroup.ofGroup G) (NValuedGroup.ofGroup H) :=
  NValuedGroup.mulEquivEquivNValuedGroupEquiv G H

end OneValuedEquivalence

section NonnegativeIntegers

/-- Expanding `x * (y * z)` in the canonical `2`-valued group `natTwoValued` on `ℕ` yields the
$4$-element multiset $[x + y + z, |x - y - z|, x + |y - z|, |x - |y - z||]$. -/
theorem natTwoValued_bind_left_fourSet (x y z : ℕ) :
    (NValuedGroup.natTwoValued.nvMul y z).bind (NValuedGroup.natTwoValued.nvMul x) =
      (x + y + z) ::ₛ
        Int.natAbs ((x : ℤ) - y - z) ::ₛ
        (x + Int.natAbs ((y : ℤ) - z)) ::ₛ
        Int.natAbs ((x : ℤ) - Int.natAbs ((y : ℤ) - z)) ::ₛ Sym.nil := by
  apply Sym.ext
  simp only [NValuedGroup.natTwoValued_nvMul, Sym.coe_bind, Sym.coe_cons, Sym.coe_nil,
    Multiset.cons_bind, Multiset.zero_bind, add_zero, Multiset.cons_add, Multiset.zero_add]
  have h1 : x + (y + z) = x + y + z := (add_assoc x y z).symm
  have h2 : Int.natAbs ((x : ℤ) - ↑(y + z)) = Int.natAbs ((x : ℤ) - y - z) := by omega
  rw [h1, h2]

/-- Expanding `(x * y) * z` in the canonical `2`-valued group `natTwoValued` on `ℕ` yields the
$4$-element multiset $[x + y + z, |x + y - z|, |x - y| + z, ||x - y| - z|]$. -/
theorem natTwoValued_bind_right_fourSet (x y z : ℕ) :
    (NValuedGroup.natTwoValued.nvMul x y).bind
        (fun t ↦ NValuedGroup.natTwoValued.nvMul t z) =
      (x + y + z) ::ₛ
        Int.natAbs ((x : ℤ) + y - z) ::ₛ
        (Int.natAbs ((x : ℤ) - y) + z) ::ₛ
        Int.natAbs ((Int.natAbs ((x : ℤ) - y) : ℤ) - z) ::ₛ Sym.nil := by
  apply Sym.ext
  simp only [NValuedGroup.natTwoValued_nvMul, Sym.coe_bind, Sym.coe_cons, Sym.coe_nil,
    Multiset.cons_bind, Multiset.zero_bind, add_zero, Multiset.cons_add, Multiset.zero_add]
  have h1 : Int.natAbs ((↑(x + y) : ℤ) - z) = Int.natAbs ((x : ℤ) + y - z) := by omega
  rw [h1]

/-- Explicit $4$-multiset associativity identity on `ℕ` for $x * y = [x + y, |x - y|]$:
$[x + y + z, |x - y - z|, x + |y - z|, |x - |y - z||] =
 [x + y + z, |x + y - z|, |x - y| + z, ||x - y| - z|]$ in `Sym ℕ 4`. -/
theorem natTwoValued_fourSet_assoc (x y z : ℕ) :
    ((x + y + z) ::ₛ
      Int.natAbs ((x : ℤ) - y - z) ::ₛ
      (x + Int.natAbs ((y : ℤ) - z)) ::ₛ
      Int.natAbs ((x : ℤ) - Int.natAbs ((y : ℤ) - z)) ::ₛ Sym.nil) =
    ((x + y + z) ::ₛ
      Int.natAbs ((x : ℤ) + y - z) ::ₛ
      (Int.natAbs ((x : ℤ) - y) + z) ::ₛ
      Int.natAbs ((Int.natAbs ((x : ℤ) - y) : ℤ) - z) ::ₛ Sym.nil) := by
  rw [← natTwoValued_bind_left_fourSet, ← natTwoValued_bind_right_fourSet]
  exact NValuedGroup.natTwoValued.nvMul_assoc x y z

end NonnegativeIntegers

section HomCommutingSquare

/-- Commuting square for any homomorphism $f : X \to Y$ of $n$-valued groups:
$\mathrm{Sym}^n(f) \circ \nu_X = \nu_Y \circ (f \times f)$ as maps
$X \times X \to \mathrm{Sym}^n(Y)$. -/
theorem nValuedGroupHom_comm_sq {X Y : Type*} {n : ℕ}
    [NValuedGroup X n] [NValuedGroup Y n] (f : NValuedGroupHom X Y n) :
    (Sym.map f) ∘ Function.uncurry (NValuedGroup.nvMul (X := X) (n := n)) =
      Function.uncurry (NValuedGroup.nvMul (X := Y) (n := n)) ∘ Prod.map f f := by
  funext ⟨x, y⟩
  exact (f.map_nvMul x y).symm

/-- Pointwise form of the homomorphism commuting diagram
$(f)^n(\nu_X(x, y)) = \nu_Y(f(x), f(y))$. -/
theorem nValuedGroupHom_comm_sq_apply {X Y : Type*} {n : ℕ}
    [NValuedGroup X n] [NValuedGroup Y n] (f : NValuedGroupHom X Y n) (p : X × X) :
    (NValuedGroup.nvMul (n := n) p.1 p.2).map f =
      NValuedGroup.nvMul (n := n) (Prod.map f f p).1 (Prod.map f f p).2 :=
  (f.map_nvMul p.1 p.2).symm

end HomCommutingSquare

section BuchstaberCosetTheorem

/-- Buchstaber's coset multiplication formula on `CosetAutQuot φ` holds for arbitrary preimage
representatives $u \in \pi^{-1}(x)$ and $v \in \pi^{-1}(y)$:
$\nu(x, y) = [\pi(u \cdot \varphi(h)(v)) \mid h \in H]$. -/
theorem buchstaber_coset_nvMul_of_proj {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) {x y : NValuedGroup.CosetAutQuot φ} {u v : G}
    (hu : NValuedGroup.cosetAutProj φ u = x) (hv : NValuedGroup.cosetAutProj φ v = y) :
    NValuedGroup.nvMul (n := Fintype.card H) x y =
      Sym.mk ((Finset.univ : Finset H).val.map fun h ↦ NValuedGroup.cosetAutProj φ (u * φ h v))
        (by rw [Multiset.card_map, Finset.card_val, Finset.card_univ]) := by
  subst hu hv
  exact NValuedGroup.cosetAutQuot_nvMul φ u v

/-- Buchstaber's coset unit formula on `CosetAutQuot φ`: $e_X = \pi(1)$. -/
theorem buchstaber_coset_one {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) :
    NValuedGroup.one (X := NValuedGroup.CosetAutQuot φ) (Fintype.card H) =
      NValuedGroup.cosetAutProj φ 1 :=
  NValuedGroup.cosetAutQuot_one φ

/-- Buchstaber's coset inversion formula on `CosetAutQuot φ` for any preimage representative
$u \in \pi^{-1}(x)$: $\mathrm{inv}_X(x) = \pi(u^{-1})$. -/
theorem buchstaber_coset_nvInv_of_proj {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) {x : NValuedGroup.CosetAutQuot φ} {u : G}
    (hu : NValuedGroup.cosetAutProj φ u = x) :
    NValuedGroup.nvInv (X := NValuedGroup.CosetAutQuot φ) (Fintype.card H) x =
      NValuedGroup.cosetAutProj φ u⁻¹ := by
  subst hu
  exact NValuedGroup.cosetAutQuot_nvInv φ u

/-- Specialization of Buchstaber's coset group construction to a finite subgroup
$H \le \mathrm{Aut}(G)$, yielding an $|H|$-valued group on $G / H$. -/
@[instance_reducible]
noncomputable def subgroupAutCosetGroup {G : Type*} [Group G]
    (H : Subgroup (MulAut G)) [Fintype H] :
    NValuedGroup (NValuedGroup.CosetAutQuot H.subtype) (Fintype.card H) :=
  NValuedGroup.instNValuedGroupCosetAutQuot H.subtype

end BuchstaberCosetTheorem

section Z2FreeProductCosetGroup

/-- The canonical $2$-valued group structure on `CyclicCosetGroup 2 2`, transferred along
`Fintype.card (Multiplicative (Fin 2)) = 2`. -/
@[instance_reducible]
noncomputable def cyclicCosetGroupTwoTwo : NValuedGroup (CyclicCosetGroup 2 2) 2 :=
  NValuedGroup.ofArityEq (by simp : Fintype.card (Multiplicative (Fin 2)) = 2)
    (NValuedGroup.instNValuedGroupCosetAutQuot (cyclicShiftHom 2 2))

/-- The unit of `cyclicCosetGroupTwoTwo` is `cosetProj 2 2 1`. -/
theorem cyclicCosetGroupTwoTwo_one :
    cyclicCosetGroupTwoTwo.one = cosetProj 2 2 1 := by
  rw [cyclicCosetGroupTwoTwo, NValuedGroup.ofArityEq_one, NValuedGroup.cosetAutQuot_one,
    cosetProj_def]

/-- Inversion in `cyclicCosetGroupTwoTwo` sends `cosetProj 2 2 g` to `cosetProj 2 2 g⁻¹`. -/
theorem cyclicCosetGroupTwoTwo_nvInv (g : FreeCyclicProduct 2 2) :
    cyclicCosetGroupTwoTwo.nvInv (cosetProj 2 2 g) = cosetProj 2 2 g⁻¹ := by
  rw [cyclicCosetGroupTwoTwo, NValuedGroup.ofArityEq_nvInv, cosetProj_def, cosetProj_def,
    NValuedGroup.cosetAutQuot_nvInv]

private theorem cyclicShiftHom_two_zero (v : FreeCyclicProduct 2 2) :
    cyclicShiftHom 2 2 (Multiplicative.ofAdd 0) v = v := by
  rw [ofAdd_zero, map_one, MulAut.one_apply]

private theorem cyclicShiftHom_two_one (v : FreeCyclicProduct 2 2) :
    cyclicShiftHom 2 2 (Multiplicative.ofAdd 1) v = cyclicShiftAut 2 2 v := by
  have hhom : (cyclicShiftHom 2 2 (Multiplicative.ofAdd 1)).toMonoidHom =
      (cyclicShiftAut 2 2).toMonoidHom := by
    apply Monoid.CoprodI.ext_hom; intro i; apply MonoidHom.ext; intro a
    change cyclicShiftHom 2 2 (Multiplicative.ofAdd 1)
        (Monoid.CoprodI.of (M := fun _ : Fin 2 ↦ Multiplicative (ZMod 2)) (i := i) a) =
      cyclicShiftAut 2 2
        (Monoid.CoprodI.of (M := fun _ : Fin 2 ↦ Multiplicative (ZMod 2)) (i := i) a)
    rw [cyclicShiftHom_of, cyclicShiftAut_of]
  exact DFunLike.congr_fun hhom v

private theorem coe_cyclicCosetGroupTwoTwo_nvMul (u v : FreeCyclicProduct 2 2) :
    (cyclicCosetGroupTwoTwo.nvMul (cosetProj 2 2 u) (cosetProj 2 2 v) :
      Multiset (CyclicCosetGroup 2 2)) =
      cosetProj 2 2 (u * v) ::ₘ cosetProj 2 2 (u * cyclicShiftAut 2 2 v) ::ₘ 0 := by
  rw [cyclicCosetGroupTwoTwo, NValuedGroup.ofArityEq_nvMul, Sym.coe_cast,
    cosetProj_def 2 2 u, cosetProj_def 2 2 v, NValuedGroup.cosetAutQuot_nvMul, Sym.coe_mk]
  have huniv : (Finset.univ : Finset (Multiplicative (Fin 2))).val =
      Multiplicative.ofAdd (0 : Fin 2) ::ₘ Multiplicative.ofAdd (1 : Fin 2) ::ₘ 0 := by decide
  rw [huniv, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    cyclicShiftHom_two_zero, cyclicShiftHom_two_one, ← cosetProj_def, ← cosetProj_def]

private theorem gen22_mul_self (i : Fin 2) : gen 2 2 i * gen 2 2 i = 1 := by
  simpa [sq] using gen_pow_self 2 2 i

private theorem gen22_inv (i : Fin 2) : (gen 2 2 i)⁻¹ = gen 2 2 i :=
  inv_eq_of_mul_eq_one_right (gen22_mul_self i)

private theorem cyclicShiftAut_gen22_zero : cyclicShiftAut 2 2 (gen 2 2 0) = gen 2 2 1 := by
  simp

private theorem cyclicShiftAut_gen22_one : cyclicShiftAut 2 2 (gen 2 2 1) = gen 2 2 0 := by
  rw [cyclicShiftAut_gen]; rfl

private abbrev z2Rot : FreeCyclicProduct 2 2 := gen 2 2 0 * gen 2 2 1

private theorem z2Rot_inv : z2Rot⁻¹ = gen 2 2 1 * gen 2 2 0 := by
  rw [z2Rot, mul_inv_rev, gen22_inv, gen22_inv]

private theorem cyclicShiftAut_z2Rot_zpow (z : ℤ) :
    cyclicShiftAut 2 2 (z2Rot ^ z) = z2Rot ^ (-z) := by
  rw [map_zpow, z2Rot, map_mul, cyclicShiftAut_gen22_zero, cyclicShiftAut_gen22_one, ← z2Rot_inv,
    inv_zpow, zpow_neg]

private theorem z2Rot_zpow_mul_gen1 (z : ℤ) :
    z2Rot ^ z * gen 2 2 1 = gen 2 2 1 * z2Rot ^ (-z) := by
  have hconj : (MulAut.conj (gen 2 2 1)) z2Rot = z2Rot⁻¹ := by
    rw [MulAut.conj_apply, gen22_inv, z2Rot]
    calc gen 2 2 1 * (gen 2 2 0 * gen 2 2 1) * gen 2 2 1
        = gen 2 2 1 * gen 2 2 0 * (gen 2 2 1 * gen 2 2 1) := by group
      _ = z2Rot⁻¹ := by rw [gen22_mul_self, mul_one, z2Rot_inv]
  have hz : gen 2 2 1 * z2Rot ^ z * gen 2 2 1 = z2Rot ^ (-z) := by
    have h1 : (MulAut.conj (gen 2 2 1)) (z2Rot ^ z) = z2Rot ^ (-z) := by
      rw [map_zpow, hconj, inv_zpow, zpow_neg]
    simpa [MulAut.conj_apply, gen22_inv] using h1
  calc z2Rot ^ z * gen 2 2 1
      = (gen 2 2 1 * gen 2 2 1) * z2Rot ^ z * gen 2 2 1 := by rw [gen22_mul_self, one_mul]
    _ = gen 2 2 1 * (gen 2 2 1 * z2Rot ^ z * gen 2 2 1) := by group
    _ = gen 2 2 1 * z2Rot ^ (-z) := by rw [hz]

private theorem cyclicShiftAut_gen1_mul_z2Rot_zpow (z : ℤ) :
    cyclicShiftAut 2 2 (gen 2 2 1 * z2Rot ^ z) = gen 2 2 1 * z2Rot ^ (-z - 1) := by
  have hr0 : z2Rot * gen 2 2 1 = gen 2 2 0 := by rw [z2Rot, mul_assoc, gen22_mul_self, mul_one]
  have hr1 : z2Rot * gen 2 2 1 = gen 2 2 1 * z2Rot ^ (-1 : ℤ) := by
    simpa using z2Rot_zpow_mul_gen1 1
  rw [map_mul, cyclicShiftAut_gen22_one, cyclicShiftAut_z2Rot_zpow, ← hr0, hr1, mul_assoc,
    ← zpow_add]
  exact congrArg (gen 2 2 1 * z2Rot ^ ·) (by omega)

private theorem gen1_z2Rot_mul_gen1_z2Rot (z w : ℤ) :
    (gen 2 2 1 * z2Rot ^ z) * (gen 2 2 1 * z2Rot ^ w) = z2Rot ^ (-z + w) := by
  calc (gen 2 2 1 * z2Rot ^ z) * (gen 2 2 1 * z2Rot ^ w)
      = gen 2 2 1 * (z2Rot ^ z * gen 2 2 1) * z2Rot ^ w := by group
    _ = (gen 2 2 1 * gen 2 2 1) * z2Rot ^ (-z) * z2Rot ^ w := by rw [z2Rot_zpow_mul_gen1]; group
    _ = z2Rot ^ (-z + w) := by rw [gen22_mul_self, one_mul, ← zpow_add]

private def z2AltWord (k : ℕ) : FreeCyclicProduct 2 2 :=
  if k % 2 = 0 then z2Rot ^ (k / 2) else gen 2 2 1 * z2Rot ^ (k / 2)

/-- The `k`-th orbit element $u_k \in \mathbb{G}_\varphi(\mathbb{Z}/2 * \mathbb{Z}/2)$, given by
$u_{2n} = [(ab)^n, (ba)^n]$ and $u_{2n+1} = [b(ab)^n, a(ba)^n]$. -/
def z2CosetElem (k : ℕ) : CyclicCosetGroup 2 2 :=
  cosetProj 2 2 (z2AltWord k)

/-- Unfolding formula for `z2CosetElem` on even indices: $u_{2n} = \pi((ab)^n)$. -/
@[simp]
theorem z2CosetElem_two_mul (n : ℕ) :
    z2CosetElem (2 * n) = cosetProj 2 2 ((gen 2 2 0 * gen 2 2 1) ^ n) := by
  simp [z2CosetElem, z2AltWord, Nat.mul_mod_right, z2Rot]

/-- Second representative of $u_{2n}$: $u_{2n} = \pi((ba)^n)$. -/
theorem z2CosetElem_two_mul_ba (n : ℕ) :
    z2CosetElem (2 * n) = cosetProj 2 2 ((gen 2 2 1 * gen 2 2 0) ^ n) := by
  rw [z2CosetElem_two_mul, ← cosetProj_cyclicShiftAut 2 2 ((gen 2 2 0 * gen 2 2 1) ^ n),
    map_pow, map_mul, cyclicShiftAut_gen22_zero, cyclicShiftAut_gen22_one]

/-- Unfolding formula for `z2CosetElem` on odd indices: $u_{2n+1} = \pi(b(ab)^n)$. -/
@[simp]
theorem z2CosetElem_two_mul_add_one (n : ℕ) :
    z2CosetElem (2 * n + 1) = cosetProj 2 2 (gen 2 2 1 * (gen 2 2 0 * gen 2 2 1) ^ n) := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [z2CosetElem, z2AltWord, hmod, hdiv, z2Rot]

/-- Second representative of $u_{2n+1}$: $u_{2n+1} = \pi(a(ba)^n)$. -/
theorem z2CosetElem_two_mul_add_one_aba (n : ℕ) :
    z2CosetElem (2 * n + 1) = cosetProj 2 2 (gen 2 2 0 * (gen 2 2 1 * gen 2 2 0) ^ n) := by
  rw [z2CosetElem_two_mul_add_one,
    ← cosetProj_cyclicShiftAut 2 2 (gen 2 2 1 * (gen 2 2 0 * gen 2 2 1) ^ n),
    map_mul, map_pow, map_mul, cyclicShiftAut_gen22_zero, cyclicShiftAut_gen22_one]

/-- At `k = 0`, `z2CosetElem 0` is the coset group identity `cosetProj 2 2 1`. -/
@[simp]
theorem z2CosetElem_zero : z2CosetElem 0 = cosetProj 2 2 1 := by
  simpa using z2CosetElem_two_mul 0

/-- At `k = 1`, `z2CosetElem 1` is the canonical generator orbit `cosetGen 2 2 = [a, b]`. -/
@[simp]
theorem z2CosetElem_one : z2CosetElem 1 = cosetGen 2 2 := by
  have h := z2CosetElem_two_mul_add_one 0
  rw [Nat.mul_zero, zero_add, pow_zero, mul_one, cosetProj_gen] at h
  exact h

private theorem cosetProj_z2Rot_zpow (z : ℤ) :
    cosetProj 2 2 (z2Rot ^ z) = z2CosetElem (2 * z.natAbs) := by
  rcases Int.le_total 0 z with hz | hz
  · conv_lhs => rw [← Int.natAbs_of_nonneg hz]
    rw [zpow_natCast, z2CosetElem_two_mul]
  · have hcast : -(z.natAbs : ℤ) = z := by omega
    conv_lhs => rw [← hcast]
    rw [← cyclicShiftAut_z2Rot_zpow (z.natAbs : ℤ), cosetProj_cyclicShiftAut,
      zpow_natCast, z2CosetElem_two_mul]

private theorem cosetProj_gen1_mul_z2Rot_zpow (z : ℤ) :
    cosetProj 2 2 (gen 2 2 1 * z2Rot ^ z) = z2CosetElem (Int.natAbs (2 * z + 1)) := by
  rcases Int.le_total 0 z with hz | hz
  · have habs : Int.natAbs (2 * z + 1) = 2 * z.natAbs + 1 := by omega
    conv_lhs => rw [← Int.natAbs_of_nonneg hz]
    rw [habs, zpow_natCast, z2CosetElem_two_mul_add_one]
  · rcases eq_or_lt_of_le hz with rfl | hlt
    · simp
    · let n : ℕ := (-z - 1).toNat
      have hn : z = -(n : ℤ) - 1 := by omega
      have habs : Int.natAbs (2 * z + 1) = 2 * n + 1 := by omega
      conv_lhs => rw [hn]
      rw [habs, ← cyclicShiftAut_gen1_mul_z2Rot_zpow (n : ℤ), cosetProj_cyclicShiftAut,
        zpow_natCast, z2CosetElem_two_mul_add_one]

/-- Every element `z2CosetElem k` is self-inverse in `cyclicCosetGroupTwoTwo`. -/
theorem z2CosetElem_nvInv (k : ℕ) :
    cyclicCosetGroupTwoTwo.nvInv (z2CosetElem k) = z2CosetElem k := by
  have hpow : ∀ m : ℕ, (gen 2 2 0 * gen 2 2 1) ^ m = z2Rot ^ (m : ℤ) :=
    fun m ↦ (zpow_natCast z2Rot m).symm
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · conv_lhs => rw [z2CosetElem_two_mul, cyclicCosetGroupTwoTwo_nvInv, hpow, ← zpow_neg]
    rw [cosetProj_z2Rot_zpow]; simp
  · conv_lhs => rw [z2CosetElem_two_mul_add_one, cyclicCosetGroupTwoTwo_nvInv, hpow]
    have hinv : (gen 2 2 1 * z2Rot ^ (n : ℤ))⁻¹ = gen 2 2 1 * z2Rot ^ (n : ℤ) := by
      rw [mul_inv_rev, gen22_inv, ← zpow_neg, z2Rot_zpow_mul_gen1, neg_neg]
    rw [hinv, cosetProj_gen1_mul_z2Rot_zpow]
    exact congrArg z2CosetElem (by omega)

/-- Exact $2$-valued multiplication law $u_k * u_\ell = [u_{k+\ell}, u_{|k-\ell|}]$ in the coset
group $\mathbb{G}_\varphi(\mathbb{Z}/2 * \mathbb{Z}/2)$. -/
theorem z2CosetElem_nvMul (k l : ℕ) :
    cyclicCosetGroupTwoTwo.nvMul (z2CosetElem k) (z2CosetElem l) =
      z2CosetElem (k + l) ::ₛ z2CosetElem (Int.natAbs ((k : ℤ) - l)) ::ₛ Sym.nil := by
  have hpow : ∀ r : ℕ, (gen 2 2 0 * gen 2 2 1) ^ r = z2Rot ^ (r : ℤ) :=
    fun r ↦ (zpow_natCast z2Rot r).symm
  apply Sym.ext
  simp only [Sym.coe_cons, Sym.coe_nil]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' l with ⟨n, rfl | rfl⟩
  · conv_lhs => rw [z2CosetElem_two_mul, z2CosetElem_two_mul, coe_cyclicCosetGroupTwoTwo_nvMul,
      hpow m, hpow n]
    rw [← zpow_add, cyclicShiftAut_z2Rot_zpow, ← zpow_add, cosetProj_z2Rot_zpow,
      cosetProj_z2Rot_zpow]
    exact congrArg₂ (· ::ₘ ·) (congrArg z2CosetElem (by omega))
      (congrArg (· ::ₘ 0) (congrArg z2CosetElem (by omega)))
  · conv_lhs => rw [z2CosetElem_two_mul, z2CosetElem_two_mul_add_one,
      coe_cyclicCosetGroupTwoTwo_nvMul, hpow m, hpow n]
    rw [← mul_assoc, z2Rot_zpow_mul_gen1, mul_assoc, ← zpow_add,
      cyclicShiftAut_gen1_mul_z2Rot_zpow, ← mul_assoc, z2Rot_zpow_mul_gen1, mul_assoc, ← zpow_add,
      cosetProj_gen1_mul_z2Rot_zpow, cosetProj_gen1_mul_z2Rot_zpow, Multiset.cons_swap]
    exact congrArg₂ (· ::ₘ ·) (congrArg z2CosetElem (by omega))
      (congrArg (· ::ₘ 0) (congrArg z2CosetElem (by omega)))
  · conv_lhs => rw [z2CosetElem_two_mul_add_one, z2CosetElem_two_mul,
      coe_cyclicCosetGroupTwoTwo_nvMul, hpow m, hpow n]
    rw [mul_assoc, ← zpow_add, cyclicShiftAut_z2Rot_zpow, mul_assoc, ← zpow_add,
      cosetProj_gen1_mul_z2Rot_zpow, cosetProj_gen1_mul_z2Rot_zpow]
    exact congrArg₂ (· ::ₘ ·) (congrArg z2CosetElem (by omega))
      (congrArg (· ::ₘ 0) (congrArg z2CosetElem (by omega)))
  · conv_lhs => rw [z2CosetElem_two_mul_add_one, z2CosetElem_two_mul_add_one,
      coe_cyclicCosetGroupTwoTwo_nvMul, hpow m, hpow n]
    rw [gen1_z2Rot_mul_gen1_z2Rot, cyclicShiftAut_gen1_mul_z2Rot_zpow,
      gen1_z2Rot_mul_gen1_z2Rot, cosetProj_z2Rot_zpow, cosetProj_z2Rot_zpow, Multiset.cons_swap]
    exact congrArg₂ (· ::ₘ ·) (congrArg z2CosetElem (by omega))
      (congrArg (· ::ₘ 0) (congrArg z2CosetElem (by omega)))

private def reflNegOnePerm : Equiv.Perm ℤ :=
  ⟨fun x ↦ -x - 1, fun x ↦ -x - 1, fun x ↦ by dsimp only; omega, fun x ↦ by dsimp only; omega⟩

private def reflOnePerm : Equiv.Perm ℤ :=
  ⟨fun x ↦ 1 - x, fun x ↦ 1 - x, fun x ↦ by dsimp only; omega, fun x ↦ by dsimp only; omega⟩

private def negIntPerm : Equiv.Perm ℤ :=
  ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩

private def zmod2InvolutionHom (σ : Equiv.Perm ℤ) (hσ : σ * σ = 1) :
    Multiplicative (ZMod 2) →* Equiv.Perm ℤ where
  toFun z := σ ^ (Multiplicative.toAdd z).val
  map_one' := by
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod 2))).val = 0 := rfl
    rw [h0, pow_zero]
  map_mul' z₁ z₂ := by
    have hcases : ∀ a : ZMod 2, a.val = 0 ∨ a.val = 1 := fun a ↦ by have := a.val_lt; omega
    rw [toAdd_mul, ZMod.val_add]
    rcases hcases (Multiplicative.toAdd z₁) with h1 | h1 <;>
      rcases hcases (Multiplicative.toAdd z₂) with h2 | h2 <;> simp [h1, h2, hσ]

private def dihedralPermHom : FreeCyclicProduct 2 2 →* Equiv.Perm ℤ :=
  Monoid.CoprodI.lift fun i : Fin 2 ↦
    if i = 0 then zmod2InvolutionHom reflNegOnePerm (by ext x; simp [reflNegOnePerm])
    else zmod2InvolutionHom reflOnePerm (by ext x; simp [reflOnePerm])

private theorem dihedralPermHom_gen_zero : dihedralPermHom (gen 2 2 0) = reflNegOnePerm := by
  rw [gen_def]; simp only [dihedralPermHom, zmod2InvolutionHom, ↓reduceIte, Monoid.CoprodI.lift_of,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  exact pow_one reflNegOnePerm

private theorem dihedralPermHom_gen_one : dihedralPermHom (gen 2 2 1) = reflOnePerm := by
  rw [gen_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [dihedralPermHom, zmod2InvolutionHom, h10, ↓reduceIte, Monoid.CoprodI.lift_of,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  exact pow_one reflOnePerm

private theorem dihedralPermHom_cyclicShiftAut (g : FreeCyclicProduct 2 2) :
    dihedralPermHom (cyclicShiftAut 2 2 g) = MulAut.conj negIntPerm (dihedralPermHom g) := by
  have hinv : negIntPerm⁻¹ = negIntPerm := by ext y; simp [negIntPerm]
  have hhom : dihedralPermHom.comp (cyclicShiftAut 2 2).toMonoidHom =
      (MulAut.conj negIntPerm).toMonoidHom.comp dihedralPermHom := by
    apply Monoid.CoprodI.ext_hom; intro i; apply MonoidHom.ext; intro a
    have hi : i = 0 ∨ i = 1 := by omega
    have ha' : a = Multiplicative.ofAdd 0 ∨ a = Multiplicative.ofAdd 1 := by
      have hv : (Multiplicative.toAdd a).val = 0 ∨ (Multiplicative.toAdd a).val = 1 := by
        have := (Multiplicative.toAdd a).val_lt; omega
      exact hv.imp (fun h ↦ Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
        (fun h ↦ Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
    rcases hi with rfl | rfl <;> rcases ha' with rfl | rfl
    · simp
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← gen_def]
      ext x; rw [cyclicShiftAut_gen22_zero, dihedralPermHom_gen_one, dihedralPermHom_gen_zero,
        MulAut.conj_apply, hinv]; simp [reflOnePerm, reflNegOnePerm, negIntPerm]
    · simp
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← gen_def]
      ext x; rw [cyclicShiftAut_gen22_one, dihedralPermHom_gen_zero, dihedralPermHom_gen_one,
        MulAut.conj_apply, hinv]; simp [reflOnePerm, reflNegOnePerm, negIntPerm]; omega
  exact DFunLike.congr_fun hhom g

private noncomputable def z2CosetToNat (x : CyclicCosetGroup 2 2) : ℕ :=
  ((dihedralPermHom (NValuedGroup.cosetAutProj_surjective (cyclicShiftHom 2 2) x).choose) 0).natAbs

private theorem z2CosetToNat_cosetProj (g : FreeCyclicProduct 2 2) :
    z2CosetToNat (cosetProj 2 2 g) = ((dihedralPermHom g) 0).natAbs := by
  let g' := (NValuedGroup.cosetAutProj_surjective (cyclicShiftHom 2 2) (cosetProj 2 2 g)).choose
  have hspec : cosetProj 2 2 g' = cosetProj 2 2 g := by
    rw [cosetProj_def]
    exact (NValuedGroup.cosetAutProj_surjective (cyclicShiftHom 2 2) (cosetProj 2 2 g)).choose_spec
  obtain ⟨k, hh⟩ := (cosetProj_eq_iff 2 2).1 hspec
  change ((dihedralPermHom g') 0).natAbs = _
  rw [← hh]
  rcases k with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact congrArg (fun u ↦ ((dihedralPermHom u) 0).natAbs) (cyclicShiftHom_two_zero g)
  · change ((dihedralPermHom (cyclicShiftHom 2 2 (Multiplicative.ofAdd 1) g)) 0).natAbs = _
    rw [cyclicShiftHom_two_one, dihedralPermHom_cyclicShiftAut, MulAut.conj_apply]
    have hinv : negIntPerm⁻¹ = negIntPerm := by ext y; simp [negIntPerm]
    rw [hinv]
    exact Int.natAbs_neg ((dihedralPermHom g) 0)

private theorem dihedralPermHom_z2Rot_pow (n : ℕ) (x : ℤ) :
    (dihedralPermHom (z2Rot ^ n)) x = x - 2 * (n : ℤ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, z2Rot, map_mul, dihedralPermHom_gen_zero,
      dihedralPermHom_gen_one, Equiv.Perm.mul_apply]
    simp only [reflNegOnePerm, reflOnePerm, Equiv.coe_fn_mk]; omega

private theorem z2CosetToNat_z2CosetElem (k : ℕ) : z2CosetToNat (z2CosetElem k) = k := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [z2CosetElem_two_mul, z2CosetToNat_cosetProj, dihedralPermHom_z2Rot_pow]; omega
  · rw [z2CosetElem_two_mul_add_one, z2CosetToNat_cosetProj, map_mul, dihedralPermHom_gen_one,
      Equiv.Perm.mul_apply, dihedralPermHom_z2Rot_pow]
    simp only [reflOnePerm, Equiv.coe_fn_mk]; omega

private theorem z2CosetElem_surjective : Function.Surjective z2CosetElem := by
  intro x
  induction x using NValuedGroup.cosetAutQuot_induction with | h g =>
  rw [← cosetProj_def]
  obtain ⟨hs, hhs⟩ := exists_ofFn_eq_of_wordLength g
  rw [← hhs]
  suffices hprod : ∀ (m : ℕ) (f : Fin m → Multiplicative (Fin 2)),
      ∃ k : ℕ, z2CosetElem k =
        cosetProj 2 2 (List.ofFn fun j ↦ cyclicShiftHom 2 2 (f j) (gen 2 2 0)).prod from
    hprod (wordLength g) hs
  intro m; induction m with
  | zero => exact fun _ ↦ ⟨0, by simp⟩
  | succ m ih =>
    intro f
    obtain ⟨k, hk⟩ := ih (f ∘ Fin.succ)
    rw [List.ofFn_succ, List.prod_cons]
    set u := cyclicShiftHom 2 2 (f 0) (gen 2 2 0)
    set v := (List.ofFn fun j : Fin m ↦ cyclicShiftHom 2 2 (f j.succ) (gen 2 2 0)).prod
    have hv : cosetProj 2 2 v = z2CosetElem k := hk.symm
    have hu : cosetProj 2 2 u = z2CosetElem 1 := by
      have hu_gen : u = gen 2 2 (Multiplicative.toAdd (f 0)) := by
        simpa [u] using cyclicShiftHom_gen 2 2 (Multiplicative.toAdd (f 0)) 0
      rw [hu_gen, cosetProj_gen, z2CosetElem_one]
    have hmem : cosetProj 2 2 (u * v) ∈
        cyclicCosetGroupTwoTwo.nvMul (cosetProj 2 2 u) (cosetProj 2 2 v) := by
      rw [← Sym.mem_coe, coe_cyclicCosetGroupTwoTwo_nvMul]; exact Multiset.mem_cons_self _ _
    rw [hu, hv, z2CosetElem_nvMul] at hmem
    simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hmem
    exact hmem.elim (fun heq ↦ ⟨1 + k, heq.symm⟩) (fun heq ↦ ⟨Int.natAbs ((1 : ℤ) - k), heq.symm⟩)

/-- The orbit enumeration `z2CosetElem : ℕ → CyclicCosetGroup 2 2` ($k \mapsto u_k$) is a
bijection. -/
theorem z2CosetElem_bijective : Function.Bijective z2CosetElem :=
  ⟨Function.LeftInverse.injective z2CosetToNat_z2CosetElem, z2CosetElem_surjective⟩

private theorem z2CosetElem_z2CosetToNat (x : CyclicCosetGroup 2 2) :
    z2CosetElem (z2CosetToNat x) = x := by
  obtain ⟨k, rfl⟩ := z2CosetElem_surjective x; rw [z2CosetToNat_z2CosetElem]

/-- Explicit bundled isomorphism of $2$-valued groups between the coset group
$\mathbb{G}_\varphi(\mathbb{Z}/2 * \mathbb{Z}/2)$ (`cyclicCosetGroupTwoTwo`) and the canonical
$2$-valued group $\mathbb{Z}_+$ (`Group.NValuedGroup.natTwoValued`), sending $u_k \mapsto k$. -/
noncomputable def z2CosetEquivNatTwoValued :
    @NValuedGroupEquiv (CyclicCosetGroup 2 2) ℕ 2
      cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued :=
  @NValuedGroupEquiv.mk (CyclicCosetGroup 2 2) ℕ 2
    cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued
    { toFun := z2CosetToNat
      invFun := z2CosetElem
      left_inv := z2CosetElem_z2CosetToNat
      right_inv := z2CosetToNat_z2CosetElem }
    (by
      change z2CosetToNat cyclicCosetGroupTwoTwo.one = 0
      rw [cyclicCosetGroupTwoTwo_one, ← z2CosetElem_zero, z2CosetToNat_z2CosetElem])
    (fun x ↦ by
      obtain ⟨k, rfl⟩ := z2CosetElem_surjective x
      change z2CosetToNat (cyclicCosetGroupTwoTwo.nvInv (z2CosetElem k)) =
        z2CosetToNat (z2CosetElem k)
      rw [z2CosetElem_nvInv])
    (fun x y ↦ by
      obtain ⟨k, rfl⟩ := z2CosetElem_surjective x
      obtain ⟨l, rfl⟩ := z2CosetElem_surjective y
      change NValuedGroup.natTwoValued.nvMul
          (z2CosetToNat (z2CosetElem k)) (z2CosetToNat (z2CosetElem l)) =
        (cyclicCosetGroupTwoTwo.nvMul (z2CosetElem k) (z2CosetElem l)).map z2CosetToNat
      rw [z2CosetElem_nvMul, z2CosetToNat_z2CosetElem, z2CosetToNat_z2CosetElem,
        NValuedGroup.natTwoValued_nvMul]
      apply Sym.ext
      simp [Sym.coe_cons, z2CosetToNat_z2CosetElem])

/-- `z2CosetEquivNatTwoValued` sends `z2CosetElem k` to `k`. -/
@[simp]
theorem z2CosetEquivNatTwoValued_z2CosetElem (k : ℕ) :
    z2CosetEquivNatTwoValued (z2CosetElem k) = k :=
  z2CosetToNat_z2CosetElem k

/-- The inverse of `z2CosetEquivNatTwoValued` sends `k : ℕ` to `z2CosetElem k`. -/
@[simp]
theorem z2CosetEquivNatTwoValued_symm_apply (k : ℕ) :
    (@NValuedGroupEquiv.symm (CyclicCosetGroup 2 2) ℕ 2
      cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued z2CosetEquivNatTwoValued) k =
      z2CosetElem k := by
  conv_lhs => rw [← z2CosetEquivNatTwoValued_z2CosetElem k]
  exact @NValuedGroupEquiv.symm_apply_apply (CyclicCosetGroup 2 2) ℕ 2
    cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued z2CosetEquivNatTwoValued (z2CosetElem k)

/-- `z2CosetEquivNatTwoValued` maps the distinguished generator `cosetGen 2 2` to `1 : ℕ`. -/
@[simp]
theorem z2CosetEquivNatTwoValued_cosetGen :
    z2CosetEquivNatTwoValued (cosetGen 2 2) = 1 := by
  rw [← z2CosetElem_one, z2CosetEquivNatTwoValued_z2CosetElem]

end Z2FreeProductCosetGroup

section PolynomialRootDynamics

/-- Parameterized complex polynomial $F(x, y) = \sum_{i=0}^n b_i(x) y^{n-i} \in \mathbb{C}[y]$. -/
noncomputable def coeffPoly (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ) (x : ℂ) : Polynomial ℂ :=
  ∑ i : Fin (n + 1), Polynomial.C (b i x) * Polynomial.X ^ (n - i.val)

/-- Unfolding formula for `coeffPoly`. -/
theorem coeffPoly_def (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ) (x : ℂ) :
    coeffPoly n b x = ∑ i : Fin (n + 1), Polynomial.C (b i x) * Polynomial.X ^ (n - i.val) := by
  rfl

/-- Evaluating `coeffPoly n b x` at `y : ℂ` yields $\sum_{i=0}^n b_i(x) y^{n-i}$. -/
@[simp]
theorem coeffPoly_eval (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ) (x y : ℂ) :
    (coeffPoly n b x).eval y = ∑ i : Fin (n + 1), b i x * y ^ (n - i.val) := by
  rw [coeffPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- When the leading coefficient $b_0(x)$ is nonzero, `coeffPoly n b x` has exact degree `n`. -/
theorem coeffPoly_natDegree (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ) {x : ℂ} (hb₀ : b 0 x ≠ 0) :
    (coeffPoly n b x).natDegree = n := by
  rw [coeffPoly_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  cases n with
  | zero =>
    simp
  | succ m =>
    have hhead : (Polynomial.C (b 0 x) * Polynomial.X ^ (m + 1)).natDegree = m + 1 :=
      Polynomial.natDegree_C_mul_X_pow (m + 1) (b 0 x) hb₀
    have htail : (∑ j : Fin (m + 1),
        Polynomial.C (b j.succ x) * Polynomial.X ^ (m + 1 - (j.val + 1))).natDegree ≤ m := by
      refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (b j.succ x) _).trans (by omega)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hhead]

/-- When $b_0(x) \neq 0$, the polynomial `coeffPoly n b x` is nonzero. -/
theorem coeffPoly_ne_zero (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ) {x : ℂ} (hb₀ : b 0 x ≠ 0) :
    coeffPoly n b x ≠ 0 := by
  cases n with
  | zero =>
    rw [coeffPoly_def, Fin.sum_univ_one]
    simp [hb₀]
  | succ m =>
    intro h0
    have hdeg := coeffPoly_natDegree (m + 1) b hb₀
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega

/-- Over the algebraically closed field $\mathbb{C}$, `coeffPoly n b x` has exactly `n` roots
counted with multiplicity whenever $b_0(x) \neq 0$. -/
theorem coeffPoly_card_roots (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ) {x : ℂ} (hb₀ : b 0 x ≠ 0) :
    Multiset.card (coeffPoly n b x).roots = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, coeffPoly_natDegree n b hb₀]

/-- The $n$-valued complex polynomial root dynamics $T : \mathbb{C} \to \mathrm{Sym}^n(\mathbb{C})$
sending $x \in \mathbb{C}$ to the $n$-multiset of complex roots of $F(x, y) = 0$. -/
noncomputable def polyRootDynamics (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ)
    (hb₀ : ∀ x : ℂ, b 0 x ≠ 0) : NValuedDynamics ℂ n where
  step x := ⟨(coeffPoly n b x).roots, coeffPoly_card_roots n b (hb₀ x)⟩

/-- Coercing `polyRootDynamics n b hb₀ x` to `Multiset ℂ` recovers `(coeffPoly n b x).roots`. -/
@[simp]
theorem coe_polyRootDynamics_apply (n : ℕ) (b : Fin (n + 1) → ℂ → ℂ)
    (hb₀ : ∀ x : ℂ, b 0 x ≠ 0) (x : ℂ) :
    (polyRootDynamics n b hb₀ x : Multiset ℂ) = (coeffPoly n b x).roots := by
  rfl

/-- A complex number $y$ belongs to the image multiset `polyRootDynamics n b hb₀ x` if and only if
$F(x, y) = 0$. -/
@[simp]
theorem mem_polyRootDynamics_iff {n : ℕ} {b : Fin (n + 1) → ℂ → ℂ}
    (hb₀ : ∀ x : ℂ, b 0 x ≠ 0) {x y : ℂ} :
    y ∈ polyRootDynamics n b hb₀ x ↔ (coeffPoly n b x).eval y = 0 := by
  rw [← Sym.mem_coe, coe_polyRootDynamics_apply,
    Polynomial.mem_roots (coeffPoly_ne_zero n b (hb₀ x)), Polynomial.IsRoot.def]

/-- Concrete $2$-valued complex dynamics associated with $F(x, y) = y^2 - x = 0$. -/
noncomputable def sqrtPolyDynamics : NValuedDynamics ℂ 2 :=
  polyRootDynamics 2
    (fun i x ↦ match i with | 0 => 1 | 1 => 0 | 2 => -x)
    (fun _ ↦ one_ne_zero)

/-- Membership characterization for `sqrtPolyDynamics`: $y \in T(x) \iff y^2 = x$. -/
theorem mem_sqrtPolyDynamics_iff {x y : ℂ} :
    y ∈ sqrtPolyDynamics x ↔ y ^ 2 = x := by
  rw [sqrtPolyDynamics, mem_polyRootDynamics_iff, coeffPoly_eval, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Nat.sub_zero, one_mul, Fin.val_one, zero_mul, add_zero,
    Fin.val_two, Nat.sub_self, pow_zero, mul_one]
  exact ⟨fun h ↦ sub_eq_zero.1 (by ring_nf at h ⊢; exact h), fun h ↦ by rw [h]; ring⟩

/-- Non-degeneracy check: at $x = 4$, `sqrtPolyDynamics 4` contains the distinct branches
$2$ and $-2$. -/
theorem sqrtPolyDynamics_four_branches :
    (2 : ℂ) ≠ (-2 : ℂ) ∧ (2 : ℂ) ∈ sqrtPolyDynamics 4 ∧ (-2 : ℂ) ∈ sqrtPolyDynamics 4 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> rw [mem_sqrtPolyDynamics_iff] <;> norm_num

end PolynomialRootDynamics

section LeftSelfAction

/-- Under the left regular action `NValuedGroup.selfAction G n` of an $n$-valued group $G$ on
itself, the action operation coincides with the $n$-valued multiplication `nvMul`. -/
theorem selfAction_nvSmul_eq (G : Type*) (n : ℕ) [NValuedGroup G n] (g x : G) :
    (NValuedGroup.selfAction G n).nvSmul g x = NValuedGroup.nvMul (n := n) g x :=
  rfl

/-- Associativity of the left regular action of an $n$-valued group $G$ on itself in
`Sym G (n * n)`. -/
theorem selfAction_assoc_multiset (G : Type*) (n : ℕ) [NValuedGroup G n] (g₁ g₂ x : G) :
    ((NValuedGroup.selfAction G n).nvSmul g₂ x).bind ((NValuedGroup.selfAction G n).nvSmul g₁) =
      (NValuedGroup.nvMul (n := n) g₁ g₂).bind ((NValuedGroup.selfAction G n).nvSmul · x) :=
  (NValuedGroup.selfAction G n).nvMul_nvSmul g₁ g₂ x

/-- Left regular action iterates starting from any $x \in G$ coincide with the iterates of
`leftMulDynamics g`. -/
theorem selfAction_actionIter_eq_leftMulDynamics_iter (G : Type*) (n : ℕ) [NValuedGroup G n]
    (g x : G) (k : ℕ) :
    NValuedGroupAction.actionIter (G := G) (Y := G) (n := n) g x k =
      (NValuedGroup.leftMulDynamics (n := n) g).iter x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [NValuedGroupAction.actionIter_succ, NValuedDynamics.iter_succ, ih]
    rfl

end LeftSelfAction

section Z2LinearGrowth

/-- In the $2$-valued coset group `cyclicCosetGroupTwoTwo` of $\mathbb{Z}/2 * \mathbb{Z}/2$, the
growth function at `cosetGen 2 2` is linear: $\xi_k = k + 1$. -/
theorem leftMulGrowth_cyclicCosetGroupTwoTwo (k : ℕ) :
    @NValuedGroup.leftMulGrowth (CyclicCosetGroup 2 2) 2 cyclicCosetGroupTwoTwo
      (cosetGen 2 2) k = k + 1 := by
  have hinj : Function.Injective
      (@NValuedGroupEquiv.toNValuedGroupHom (CyclicCosetGroup 2 2) ℕ 2
        cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued z2CosetEquivNatTwoValued) := by
    intro x y h
    rw [@NValuedGroupEquiv.toNValuedGroupHom_apply (CyclicCosetGroup 2 2) ℕ 2
        cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued,
      @NValuedGroupEquiv.toNValuedGroupHom_apply (CyclicCosetGroup 2 2) ℕ 2
        cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued] at h
    have h' := congrArg
      (@NValuedGroupEquiv.symm (CyclicCosetGroup 2 2) ℕ 2
        cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued z2CosetEquivNatTwoValued) h
    simpa only [@NValuedGroupEquiv.symm_apply_apply (CyclicCosetGroup 2 2) ℕ 2
        cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued] using h'
  have hcongr := @NValuedGroup.leftMulGrowth_map_of_injective (CyclicCosetGroup 2 2) ℕ 2
    cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued
    (@NValuedGroupEquiv.toNValuedGroupHom (CyclicCosetGroup 2 2) ℕ 2
      cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued z2CosetEquivNatTwoValued)
    hinj (cosetGen 2 2) k
  rw [@NValuedGroupEquiv.toNValuedGroupHom_apply (CyclicCosetGroup 2 2) ℕ 2
      cyclicCosetGroupTwoTwo NValuedGroup.natTwoValued,
    z2CosetEquivNatTwoValued_cosetGen,
    NValuedGroup.natTwoValued_leftMulGrowth] at hcongr
  exact hcongr.symm

/-- Linear growth $\xi_k = k + 1$ for the $\mathbb{Z}/2 * \mathbb{Z}/2$ coset group at
`cosetGen 2 2` under its canonical coset group instance. -/
theorem leftMulGrowth_cosetGen_two_two (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
      (cosetGen 2 2) k = k + 1 := by
  have hcard : Fintype.card (Multiplicative (Fin 2)) = 2 := by simp
  have hfinset : NValuedGroup.leftMulGrowthFinset (n := Fintype.card (Multiplicative (Fin 2)))
      (cosetGen 2 2) k =
      @NValuedGroup.leftMulGrowthFinset (CyclicCosetGroup 2 2) 2 cyclicCosetGroupTwoTwo
        (cosetGen 2 2) k := by
    ext z
    rw [NValuedGroup.mem_leftMulGrowthFinset,
      @NValuedGroup.mem_leftMulGrowthFinset (CyclicCosetGroup 2 2) 2 cyclicCosetGroupTwoTwo]
    exact ⟨fun ⟨i, hik, hi⟩ ↦ ⟨i, hik,
        (NValuedGroup.mem_nvPow_ofArityEq hcard
          (NValuedGroup.instNValuedGroupCosetAutQuot (cyclicShiftHom 2 2))).2 hi⟩,
      fun ⟨i, hik, hi⟩ ↦ ⟨i, hik,
        (NValuedGroup.mem_nvPow_ofArityEq hcard
          (NValuedGroup.instNValuedGroupCosetAutQuot (cyclicShiftHom 2 2))).1 hi⟩⟩
  change (NValuedGroup.leftMulGrowthFinset (n := Fintype.card (Multiplicative (Fin 2)))
      (cosetGen 2 2) k).card = k + 1
  rw [hfinset]
  exact leftMulGrowth_cyclicCosetGroupTwoTwo k

/-- The growth function of the $\mathbb{Z}/2 * \mathbb{Z}/2$ coset group at `cosetGen 2 2` has
polynomial growth. -/
theorem hasPolynomialGrowth_cosetGen_two_two :
    NValuedDynamics.HasPolynomialGrowth
      (NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
        (cosetGen 2 2)) := by
  have hfun : NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin 2)))
      (cosetGen 2 2) = fun k : ℕ ↦ k + 1 :=
    funext leftMulGrowth_cosetGen_two_two
  rw [hfun]
  exact NValuedDynamics.hasPolynomialGrowth_linear

/-- Each nontrivial word length $\ell \ge 1$ in $\mathbb{Z}/2 * \mathbb{Z}/2$ has a unique
canonical reduced word starting with $a_0$. -/
theorem natCard_canonicalWord_two_two (l : ℕ) (hl : 1 ≤ l) :
    Nat.card (CanonicalWord 2 2 l) = 1 := by
  have hk1 := leftMulGrowth_cosetGen_eq_one_add_sum 2 2 l
  have hk2 := leftMulGrowth_cosetGen_eq_one_add_sum 2 2 (l - 1)
  rw [leftMulGrowth_cosetGen_two_two] at hk1 hk2
  have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel hl).symm
  conv_lhs at hk1 => rw [hl_eq]
  conv_rhs at hk1 => rw [hl_eq, Finset.sum_Icc_succ_top (by omega), ← hl_eq]
  omega

end Z2LinearGrowth

end Papers.arxiv_2401_12718
