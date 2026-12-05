module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Seiichi Kamada,
   Jin Kosaka and Hirotake Kurihara, "Classification of generalized Alexander quandles",
   arXiv:2406.01074v1 (2024-06-03), https://arxiv.org/abs/2406.01074v1. Original paper copyright
   (c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01074.MainTheorem

import Mathlib.Algebra.Group.Ext
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Isomorphism Classes of Finite Generalized Alexander Quandles

This module formalizes Section 2.4 (Problem 2.1, lines 209–225), the Section 5 introduction
(lines 422–432), and Section 5.3 (lines 614–664, covering `n = 1`, `n = 4`, and all primes `p` in
Table 1 and Section 5.1) of Higashitani, Kamada, Kosaka, and Kurihara, *Classification of
generalized Alexander quandles* (`arXiv:2406.01074v1`).

It introduces the set `Papers.arxiv_2406_01074.GenAlexClasses G` of generalized Alexander quandles
over a fixed group `G` up to quandle isomorphism, as well as the set
`Papers.arxiv_2406_01074.GAQOfOrder n` of isomorphism classes of generalized Alexander quandles
arising from finite groups of order `n`, establishes their finiteness and universality, and proves
exact cardinalities for `n = 0`, `n = 1`, `n = 4`, and all prime orders `p`.

## Main declarations

* `Papers.arxiv_2406_01074.gaqAutSetoid`, `Papers.arxiv_2406_01074.gaqAutSetoid_iff`,
  `Papers.arxiv_2406_01074.GenAlexClasses`, `Papers.arxiv_2406_01074.instFiniteGenAlexClasses`,
  `Papers.arxiv_2406_01074.mk_genAlexClasses_eq_of_isConj`: the quotient `GenAlexClasses G` of
  `MulAut G` modulo quandle isomorphism of `JoyceCoset (⊥ : Subgroup G) ·`, its finiteness for
  finite `G`, and invariance under conjugacy in `MulAut G`.
* `Papers.arxiv_2406_01074.joyceCosetBotEquivOfMulEquiv`,
  `Papers.arxiv_2406_01074.joyceCosetBot_equiv_congr`,
  `Papers.arxiv_2406_01074.isTrivial_joyceCosetBot_iff`,
  `Papers.arxiv_2406_01074.natCard_innerOrbitSubgroup_congr`,
  `Papers.arxiv_2406_01074.joyceCosetBotOneEquivOfEquiv`: functorial transport, triviality
  criterion, and inner-orbit cardinality invariance for generalized Alexander quandles.
* `Papers.arxiv_2406_01074.FinGroupAut`, `Papers.arxiv_2406_01074.gaqOrderSetoid`,
  `Papers.arxiv_2406_01074.gaqOrderSetoid_iff`, `Papers.arxiv_2406_01074.GAQOfOrder`,
  `Papers.arxiv_2406_01074.instFiniteGAQOfOrder`,
  `Papers.arxiv_2406_01074.exists_finGroupAut_equiv`: canonical parametrization of all generalized
  Alexander quandles arising from groups of order `n` via group structures on `Fin n` and their
  automorphisms, finiteness, and universality.
* `Papers.arxiv_2406_01074.natCard_gaqOfOrder_zero`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_one`: exact counts `Nat.card (GAQOfOrder 0) = 0`
  and `Nat.card (GAQOfOrder 1) = 1`.
* `Papers.arxiv_2406_01074.eq_of_joyceCosetBot_equiv_of_prime_card`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_prime`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_two`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_three`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_five`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_seven`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_eleven`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_thirteen`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_127`: exact classification
  `Nat.card (GAQOfOrder p) = p - 1` for all prime orders `p` and specializations to small primes.
* `Papers.arxiv_2406_01074.exists_mulEquiv_zmod_four_or_kleinFour`,
  `Papers.arxiv_2406_01074.c4Inv`, `Papers.arxiv_2406_01074.v4Swap`,
  `Papers.arxiv_2406_01074.v4Cycle`, `Papers.arxiv_2406_01074.joyceCosetBot_c4Inv_equiv_v4Swap`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_four`: classification of groups of order `4`,
  verification of properties `(P1)` and `(P2)` yielding the isomorphism `(C₄, inv) ≃◃ (V₄, swap)`,
  and exact count `Nat.card (GAQOfOrder 4) = 3`.

## Source correspondence

`main.tex` (Section 2.4, Problem 2.1, Section 5, Table 1):
- Section 2.4 (Problem 2.1, lines 209–225): `Papers.arxiv_2406_01074.gaqAutSetoid`,
  `Papers.arxiv_2406_01074.GenAlexClasses`, `Papers.arxiv_2406_01074.instFiniteGenAlexClasses`,
  `Papers.arxiv_2406_01074.mk_genAlexClasses_eq_of_isConj`.
- Section 5 (lines 422–432) and Section 5.3 (Table 1, lines 614–664, plus `n = 1, 4` and primes
  `p` from Section 5.1, lines 433–439): `Papers.arxiv_2406_01074.FinGroupAut`,
  `Papers.arxiv_2406_01074.gaqOrderSetoid`, `Papers.arxiv_2406_01074.GAQOfOrder`,
  `Papers.arxiv_2406_01074.instFiniteGAQOfOrder`,
  `Papers.arxiv_2406_01074.exists_finGroupAut_equiv`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_zero`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_one`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_prime`,
  `Papers.arxiv_2406_01074.natCard_gaqOfOrder_four`, and small-prime specializations.
-/

@[expose] public section

namespace Papers.arxiv_2406_01074

open Quandle
open scoped Quandles

/-! ### Isomorphism Classes on a Fixed Group -/

section GenAlexClasses

/-- Equivalence relation on `MulAut G` relating `ψ₁` and `ψ₂` when the generalized Alexander
quandles `JoyceCoset (⊥ : Subgroup G) ψ₁` and `JoyceCoset (⊥ : Subgroup G) ψ₂` are isomorphic. -/
def gaqAutSetoid (G : Type*) [Group G] : Setoid (MulAut G) where
  r ψ₁ ψ₂ := Nonempty (JoyceCoset (⊥ : Subgroup G) ψ₁ ≃◃ JoyceCoset (⊥ : Subgroup G) ψ₂)
  iseqv :=
    { refl := fun _ ↦ ⟨ShelfEquiv.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Characterization of equivalence in `Quandle.gaqAutSetoid G`. -/
@[simp, grind =] theorem gaqAutSetoid_iff {G : Type*} [Group G] (ψ₁ ψ₂ : MulAut G) :
    gaqAutSetoid G ψ₁ ψ₂ ↔
      Nonempty (JoyceCoset (⊥ : Subgroup G) ψ₁ ≃◃ JoyceCoset (⊥ : Subgroup G) ψ₂) :=
  Iff.rfl

/-- The set of isomorphism classes of generalized Alexander quandles arising from a group `G`. -/
abbrev GenAlexClasses (G : Type*) [Group G] : Type _ :=
  Quotient (gaqAutSetoid G)

private lemma mulAut_toPerm_injective (G : Type*) [Group G] :
    Function.Injective (⇑(@MulAut.toPerm G _)) :=
  fun _ _ h ↦ MulEquiv.ext (Equiv.congr_fun h)

/-- `Quandle.GenAlexClasses G` is finite whenever `G` is finite. -/
instance instFiniteGenAlexClasses {G : Type*} [Group G] [Finite G] :
    Finite (GenAlexClasses G) :=
  have _ : Finite (MulAut G) :=
    Finite.of_injective (⇑(@MulAut.toPerm G _)) (mulAut_toPerm_injective G)
  Quotient.finite (gaqAutSetoid G)

/-- Conjugate automorphisms in `MulAut G` determine the same class in `GenAlexClasses G`. -/
theorem mk_genAlexClasses_eq_of_isConj {G : Type*} [Group G] {ψ₁ ψ₂ : MulAut G}
    (h : IsConj ψ₁ ψ₂) :
    Quotient.mk (gaqAutSetoid G) ψ₁ = Quotient.mk (gaqAutSetoid G) ψ₂ :=
  Quotient.sound (joyceCosetBot_equiv_of_isConj h)

end GenAlexClasses

/-! ### Transport, Triviality, and Inner-Orbit Cardinality Invariance -/

section Transport

/-- An equivariant group isomorphism `e : G ≃* G'` satisfying `∀ g, e (ψ g) = ψ' (e g)` induces a
quandle isomorphism `JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ'`. -/
def joyceCosetBotEquivOfMulEquiv {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'} (e : G ≃* G') (he : ∀ g, e (ψ g) = ψ' (e g)) :
    JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ' :=
  ((joyceCosetBotEquivGenAlexander G ψ).trans
    (GenAlexander.mapEquiv ψ ψ' e he)).trans
    (joyceCosetBotEquivGenAlexander G' ψ').symm

/-- Evaluation of `Quandle.joyceCosetBotEquivOfMulEquiv` on a coset representative. -/
@[simp, grind =] theorem joyceCosetBotEquivOfMulEquiv_mk {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'} (e : G ≃* G') (he : ∀ g, e (ψ g) = ψ' (e g)) (g : G) :
    joyceCosetBotEquivOfMulEquiv e he (JoyceCoset.mk (⊥ : Subgroup G) ψ g) =
      JoyceCoset.mk (⊥ : Subgroup G') ψ' (e g) := by
  change JoyceCoset.mk (⊥ : Subgroup G') ψ' ((e g⁻¹)⁻¹) = _
  rw [map_inv, inv_inv]

/-- Transporting an automorphism `ψ : MulAut G` along a group isomorphism `e : G ≃* G'` yields an
isomorphic generalized Alexander quandle. -/
theorem joyceCosetBot_equiv_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (ψ : MulAut G) :
    Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃
      JoyceCoset (⊥ : Subgroup G') (MulAut.congr e ψ)) :=
  ⟨joyceCosetBotEquivOfMulEquiv e fun g ↦ by simp⟩

/-- A generalized Alexander quandle `JoyceCoset (⊥ : Subgroup G) ψ` is a trivial quandle iff
`ψ = 1`. -/
theorem isTrivial_joyceCosetBot_iff {G : Type*} [Group G] {ψ : MulAut G} :
    Shelf.IsTrivial (JoyceCoset (⊥ : Subgroup G) ψ) ↔ ψ = 1 := by
  constructor
  · intro h
    ext g
    have hact := h (JoyceCoset.mk (⊥ : Subgroup G) ψ 1) (JoyceCoset.mk (⊥ : Subgroup G) ψ g)
    rw [JoyceCoset.mk_act_mk, inv_one, one_mul, one_mul, mk_bot_inj] at hact
    exact hact
  · rintro rfl x y
    induction x using JoyceCoset.ind with | h a =>
    induction y using JoyceCoset.ind with | h b =>
    rw [JoyceCoset.mk_act_mk, MulAut.one_apply, mul_inv_cancel_left]

/-- Isomorphic generalized Alexander quandles have inner orbit subgroups of equal cardinality. -/
theorem natCard_innerOrbitSubgroup_congr {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ')) :
    Nat.card (innerOrbitSubgroup ψ) = Nat.card (innerOrbitSubgroup ψ') := by
  obtain ⟨f, hf⟩ := joyceCosetBot_exists_equiv_one h
  exact Nat.card_congr (restrictInnerOrbitMulEquiv f hf).toEquiv

/-- Any bijection `e : G ≃ G'` lifts to a quandle isomorphism between the trivial generalized
Alexander quandles `JoyceCoset (⊥ : Subgroup G) 1` and `JoyceCoset (⊥ : Subgroup G') 1`. -/
def joyceCosetBotOneEquivOfEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃ G') :
    JoyceCoset (⊥ : Subgroup G) (1 : MulAut G) ≃◃
      JoyceCoset (⊥ : Subgroup G') (1 : MulAut G') where
  toFun q := JoyceCoset.mk (⊥ : Subgroup G') 1 (e (joyceCosetBotEquiv G 1 q))
  invFun q' := JoyceCoset.mk (⊥ : Subgroup G) 1 (e.symm (joyceCosetBotEquiv G' 1 q'))
  left_inv q := by induction q using JoyceCoset.ind with | h g => simp
  right_inv q' := by induction q' using JoyceCoset.ind with | h g' => simp
  map_act' {u v} := by
    induction u using JoyceCoset.ind with | h a =>
    induction v using JoyceCoset.ind with | h b =>
    simp [JoyceCoset.mk_act_mk]

/-- Evaluation of `Quandle.joyceCosetBotOneEquivOfEquiv` on a coset representative. -/
@[simp, grind =] theorem joyceCosetBotOneEquivOfEquiv_mk {G G' : Type*} [Group G] [Group G']
    (e : G ≃ G') (g : G) :
    joyceCosetBotOneEquivOfEquiv e (JoyceCoset.mk (⊥ : Subgroup G) 1 g) =
      JoyceCoset.mk (⊥ : Subgroup G') 1 (e g) :=
  rfl

private def transferAut {α G : Type*} [Group G] (e : α ≃ G) (ψ : MulAut G) :
    @MulAut α e.group.toMul :=
  let _ : Group α := e.group
  { toEquiv := e.trans (ψ.toEquiv.trans e.symm)
    map_mul' := fun x y ↦ by
      change e.symm (ψ (e (e.symm (e x * e y)))) =
        e.symm (e (e.symm (ψ (e x))) * e (e.symm (ψ (e y))))
      simp only [e.apply_symm_apply, map_mul] }

private lemma transferAut_apply {α G : Type*} [Group G] (e : α ≃ G) (ψ : MulAut G) (a : α) :
    @DFunLike.coe (@MulAut α e.group.toMul) α (fun _ ↦ α) _ (transferAut e ψ) a =
      e.symm (ψ (e a)) :=
  rfl

private lemma joyceCosetBot_equiv_transfer {α G : Type*} [Group G] (e : α ≃ G) (ψ : MulAut G) :
    Nonempty (@JoyceCoset α e.group ⊥ (transferAut e ψ) ≃◃ JoyceCoset (⊥ : Subgroup G) ψ) := by
  let _ : Group α := e.group
  refine ⟨{
    toFun := fun q ↦ JoyceCoset.mk (⊥ : Subgroup G) ψ (e (joyceCosetBotEquiv α _ q))
    invFun := fun q' ↦ JoyceCoset.mk (⊥ : Subgroup α) (transferAut e ψ)
      (e.symm (joyceCosetBotEquiv G ψ q'))
    left_inv := fun q ↦ by induction q using JoyceCoset.ind with | h a => simp
    right_inv := fun q' ↦ by induction q' using JoyceCoset.ind with | h g => simp
    map_act' := fun {u v} ↦ by
      induction u using JoyceCoset.ind with | h a =>
      induction v using JoyceCoset.ind with | h b =>
      simp only [JoyceCoset.mk_act_mk, joyceCosetBotEquiv_mk]
      congr 1
      have hmul : ∀ x y : α, (@HMul.hMul α α α (@instHMul α e.group.toMul) x y) =
          e.symm (e x * e y) := fun _ _ ↦ rfl
      have hinv : ∀ x : α, (@Inv.inv α e.group.toInv x) = e.symm (e x)⁻¹ := fun _ ↦ rfl
      rw [hmul, hinv, hmul, transferAut_apply]
      simp only [e.apply_symm_apply] }⟩

end Transport

/-! ### Finite Generalized Alexander Quandles of Order `n` -/

section OrderN

/-- Pairs consisting of a group structure on `Fin n` and an automorphism of that group. -/
abbrev FinGroupAut (n : ℕ) : Type :=
  Σ (inst : Group (Fin n)), @MulAut (Fin n) inst.toMul

/-- Equivalence relation on `Quandle.FinGroupAut n` given by quandle isomorphism of the
associated generalized Alexander quandles. -/
def gaqOrderSetoid (n : ℕ) : Setoid (FinGroupAut n) where
  r p q := Nonempty (@JoyceCoset (Fin n) p.1 ⊥ p.2 ≃◃ @JoyceCoset (Fin n) q.1 ⊥ q.2)
  iseqv :=
    { refl := fun _ ↦ ⟨ShelfEquiv.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Characterization of equivalence in `Quandle.gaqOrderSetoid n`. -/
@[simp, grind =] theorem gaqOrderSetoid_iff (n : ℕ) (p q : FinGroupAut n) :
    gaqOrderSetoid n p q ↔
      Nonempty (@JoyceCoset (Fin n) p.1 ⊥ p.2 ≃◃ @JoyceCoset (Fin n) q.1 ⊥ q.2) :=
  Iff.rfl

/-- Isomorphism classes of generalized Alexander quandles arising from finite groups of order `n`.
-/
abbrev GAQOfOrder (n : ℕ) : Type :=
  Quotient (gaqOrderSetoid n)

private lemma finite_group_fin (n : ℕ) : Finite (Group (Fin n)) :=
  Finite.of_injective
    (fun inst : Group (Fin n) ↦
      (fun a b ↦ @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul (Fin n) inst.toMul) a b,
       @OfNat.ofNat (Fin n) 1 inst.toOne.toOfNat1,
       fun a ↦ @Inv.inv (Fin n) inst.toInv a))
    fun g₁ g₂ h ↦ by
      have hmul : (fun a b ↦ @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul (Fin n) g₁.toMul) a b) =
          (fun a b ↦ @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul (Fin n) g₂.toMul) a b) :=
        congrArg Prod.fst h
      exact Group.ext hmul

private lemma finite_mulAut_fin {n : ℕ} (inst : Group (Fin n)) :
    Finite (@MulAut (Fin n) inst.toMul) :=
  Finite.of_injective (⇑(@MulAut.toPerm (Fin n) inst.toMul))
    (@mulAut_toPerm_injective (Fin n) inst)

/-- `Quandle.GAQOfOrder n` is finite for every natural number `n`. -/
instance instFiniteGAQOfOrder (n : ℕ) : Finite (GAQOfOrder n) :=
  have _ : Finite (Group (Fin n)) := finite_group_fin n
  have _ : ∀ inst : Group (Fin n), Finite (@MulAut (Fin n) inst.toMul) := finite_mulAut_fin
  Quotient.finite (gaqOrderSetoid n)

/-- Universality of `Quandle.FinGroupAut n`: every generalized Alexander quandle of a group `G`
with `Nat.card G = n` (`0 < n`) is isomorphic to `@JoyceCoset (Fin n) p.1 ⊥ p.2` for some
`p : FinGroupAut n`. -/
theorem exists_finGroupAut_equiv {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    (hcard : Nat.card G = n) (ψ : MulAut G) :
    ∃ p : FinGroupAut n,
      Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃ @JoyceCoset (Fin n) p.1 ⊥ p.2) := by
  have _ : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hn.ne')
  let e : Fin n ≃ G := (Finite.equivFinOfCardEq hcard).symm
  obtain ⟨f⟩ := joyceCosetBot_equiv_transfer e ψ
  exact ⟨⟨e.group, transferAut e ψ⟩, ⟨f.symm⟩⟩

/-- There are no groups of order `0`, so `Nat.card (GAQOfOrder 0) = 0`. -/
theorem natCard_gaqOfOrder_zero : Nat.card (GAQOfOrder 0) = 0 := by
  have _ : IsEmpty (FinGroupAut 0) :=
    ⟨fun p ↦ Fin.elim0 (@OfNat.ofNat (Fin 0) 1 p.1.toOne.toOfNat1)⟩
  have _ : IsEmpty (GAQOfOrder 0) :=
    ⟨fun q ↦ Quotient.inductionOn q fun p ↦ IsEmpty.false p⟩
  exact Nat.card_of_isEmpty

private lemma subsingleton_mulAut_of_subsingleton {α : Type*} [Group α] [Subsingleton α]
    (ψ₁ ψ₂ : MulAut α) : ψ₁ = ψ₂ :=
  MulEquiv.ext fun _ ↦ Subsingleton.elim _ _

/-- Up to isomorphism there is a unique generalized Alexander quandle of order `1`. -/
theorem natCard_gaqOfOrder_one : Nat.card (GAQOfOrder 1) = 1 := by
  have _ : Subsingleton (FinGroupAut 1) :=
    ⟨fun p q ↦ by
      have hinst : p.1 = q.1 := Group.ext (Subsingleton.elim _ _)
      rcases p with ⟨inst₁, ψ₁⟩
      rcases q with ⟨inst₂, ψ₂⟩
      dsimp only at hinst
      subst hinst
      congr 1
      exact @subsingleton_mulAut_of_subsingleton (Fin 1) inst₁ _ ψ₁ ψ₂⟩
  let e : Fin 1 ≃ PUnit.{1} := Equiv.equivPUnit (Fin 1)
  let inst₁ : Group (Fin 1) := e.group
  let _ : Nonempty (FinGroupAut 1) := ⟨⟨inst₁, @One.one (@MulAut (Fin 1) inst₁.toMul) _⟩⟩
  have _ : Unique (GAQOfOrder 1) :=
    ⟨⟨Quotient.mk (gaqOrderSetoid 1) (Classical.arbitrary _)⟩, fun q ↦
      Quotient.inductionOn q fun p ↦ congrArg (Quotient.mk (gaqOrderSetoid 1))
        (Subsingleton.elim p _)⟩
  exact Nat.card_unique

end OrderN

/-! ### Exact Classification for Prime Orders -/

section PrimeOrder

/-- On a group `G` of prime order `p`, two generalized Alexander quandles `JoyceCoset ⊥ ψ₁` and
`JoyceCoset ⊥ ψ₂` are isomorphic iff `ψ₁ = ψ₂`. -/
theorem eq_of_joyceCosetBot_equiv_of_prime_card {G : Type*} [Group G] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Nat.card G = p) {ψ₁ ψ₂ : MulAut G}
    (h : Nonempty (JoyceCoset (⊥ : Subgroup G) ψ₁ ≃◃ JoyceCoset (⊥ : Subgroup G) ψ₂)) :
    ψ₁ = ψ₂ := by
  classical
  by_cases h1 : ψ₁ = 1
  · subst h1
    have htr₁ : Shelf.IsTrivial (JoyceCoset (⊥ : Subgroup G) (1 : MulAut G)) :=
      isTrivial_joyceCosetBot_iff.mpr rfl
    obtain ⟨f⟩ := h
    have htr₂ : Shelf.IsTrivial (JoyceCoset (⊥ : Subgroup G) ψ₂) :=
      (Shelf.isTrivial_congr f).mp htr₁
    exact (isTrivial_joyceCosetBot_iff.mp htr₂).symm
  · have h2 : ψ₂ ≠ 1 := by
      intro h2eq
      subst h2eq
      obtain ⟨f⟩ := h
      have htr₂ : Shelf.IsTrivial (JoyceCoset (⊥ : Subgroup G) (1 : MulAut G)) :=
        isTrivial_joyceCosetBot_iff.mpr rfl
      have htr₁ : Shelf.IsTrivial (JoyceCoset (⊥ : Subgroup G) ψ₁) :=
        (Shelf.isTrivial_congr f.symm).mp htr₂
      exact h1 (isTrivial_joyceCosetBot_iff.mp htr₁)
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : Fact (Nat.card G).Prime := ⟨hcard.symm ▸ hp⟩
    have hP1 : innerOrbitSubgroup ψ₁ = ⊤ := by
      have hne : innerOrbitSubgroup ψ₁ ≠ ⊥ := by
        intro hbot
        apply h1
        ext x
        have hmem : gaqOp ψ₁ 1 x ∈ (⊥ : Subgroup G) :=
          hbot ▸ gaqOp_one_left_mem_innerOrbitSubgroup ψ₁ x
        rw [Subgroup.mem_bot, gaqOp_one_left] at hmem
        have hinv : ψ₁ x⁻¹ = x⁻¹ := mul_left_cancel (hmem.trans (mul_inv_cancel x).symm)
        simp only [map_inv, inv_inj] at hinv
        exact hinv
      exact (Subgroup.eq_bot_or_eq_top_of_prime_card (innerOrbitSubgroup ψ₁)).resolve_left hne
    obtain ⟨f, hf⟩ := joyceCosetBot_exists_equiv_one h
    let φ : MulAut G :=
      { toEquiv := equivUnderlying f
        map_mul' := fun x y ↦
          equivUnderlying_mul_left_of_mem f hf (by rw [hP1]; exact Subgroup.mem_top x) y }
    have hcomm : φ * ψ₁ = ψ₂ * φ := by
      ext x
      exact equivUnderlying_map_aut f hf x
    have _ : IsCyclic G := isCyclic_of_prime_card hcard
    let ι : MulAut G ≃* (ZMod (Nat.card G))ˣ := IsCyclic.mulAutMulEquiv G
    have hcomm' : φ * ψ₁ = ψ₁ * φ := ι.injective (by simp only [map_mul]; exact mul_comm _ _)
    exact (mul_right_cancel (hcomm.symm.trans hcomm')).symm

private lemma exists_prime_card_joyceCosetBot_equiv {G : Type*} [Group G] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Nat.card G = p) (ψ : MulAut G) :
    ∃ ψM : MulAut (Multiplicative (ZMod p)),
      Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃
        JoyceCoset (⊥ : Subgroup (Multiplicative (ZMod p))) ψM) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hcardM : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let iso : G ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard hcardM
  exact ⟨MulAut.congr iso ψ, joyceCosetBot_equiv_congr iso ψ⟩

/-- For every prime `p`, the number of isomorphism classes of generalized Alexander quandles of
order `p` equals `p - 1`. -/
theorem natCard_gaqOfOrder_prime {p : ℕ} (hp : Nat.Prime p) :
    Nat.card (GAQOfOrder p) = p - 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let M := Multiplicative (ZMod p)
  have hcardM : Nat.card M = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e₀ : Fin p ≃ M := (ZMod.finEquiv p).toEquiv.trans Multiplicative.ofAdd
  let Φ : MulAut M → GAQOfOrder p := fun ψ ↦
    Quotient.mk (gaqOrderSetoid p) ⟨e₀.group, transferAut e₀ ψ⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro ψ₁ ψ₂ h
      have hrel := Quotient.exact h
      change gaqOrderSetoid p ⟨e₀.group, transferAut e₀ ψ₁⟩
        ⟨e₀.group, transferAut e₀ ψ₂⟩ at hrel
      rw [gaqOrderSetoid_iff] at hrel
      obtain ⟨eFin⟩ := hrel
      obtain ⟨e₁⟩ := joyceCosetBot_equiv_transfer e₀ ψ₁
      obtain ⟨e₂⟩ := joyceCosetBot_equiv_transfer e₀ ψ₂
      exact eq_of_joyceCosetBot_equiv_of_prime_card hp hcardM
        ⟨(e₁.symm.trans eFin).trans e₂⟩
    · intro q
      induction q using Quotient.inductionOn with | h r =>
      rcases r with ⟨inst, ψ⟩
      obtain ⟨ψM, ⟨hA⟩⟩ := @exists_prime_card_joyceCosetBot_equiv (Fin p) inst p hp
        (Nat.card_fin p) ψ
      obtain ⟨hB⟩ := joyceCosetBot_equiv_transfer e₀ ψM
      refine ⟨ψM, Quotient.sound ?_⟩
      change gaqOrderSetoid p ⟨e₀.group, transferAut e₀ ψM⟩ ⟨inst, ψ⟩
      rw [gaqOrderSetoid_iff]
      exact ⟨hB.trans hA.symm⟩
  have _ : IsCyclic M := isCyclic_of_prime_card hcardM
  rw [Nat.card_congr (Equiv.ofBijective Φ hΦ_bij).symm, IsCyclic.card_mulAut M, hcardM,
    Nat.totient_prime hp]

/-- Exact count of generalized Alexander quandles of order `2`: `1`. -/
theorem natCard_gaqOfOrder_two : Nat.card (GAQOfOrder 2) = 1 :=
  natCard_gaqOfOrder_prime Nat.prime_two

/-- Exact count of generalized Alexander quandles of order `3`: `2`. -/
theorem natCard_gaqOfOrder_three : Nat.card (GAQOfOrder 3) = 2 :=
  natCard_gaqOfOrder_prime Nat.prime_three

/-- Exact count of generalized Alexander quandles of order `5`: `4`. -/
theorem natCard_gaqOfOrder_five : Nat.card (GAQOfOrder 5) = 4 :=
  natCard_gaqOfOrder_prime (by decide)

/-- Exact count of generalized Alexander quandles of order `7`: `6`. -/
theorem natCard_gaqOfOrder_seven : Nat.card (GAQOfOrder 7) = 6 :=
  natCard_gaqOfOrder_prime (by decide)

/-- Exact count of generalized Alexander quandles of order `11`: `10`. -/
theorem natCard_gaqOfOrder_eleven : Nat.card (GAQOfOrder 11) = 10 :=
  natCard_gaqOfOrder_prime (by decide)

/-- Exact count of generalized Alexander quandles of order `13`: `12`. -/
theorem natCard_gaqOfOrder_thirteen : Nat.card (GAQOfOrder 13) = 12 :=
  natCard_gaqOfOrder_prime (by decide)

/-- Exact count of generalized Alexander quandles of order `127`: `126`. -/
theorem natCard_gaqOfOrder_127 : Nat.card (GAQOfOrder 127) = 126 :=
  natCard_gaqOfOrder_prime (by decide)

end PrimeOrder

/-! ### Exact Classification for Order Four -/

section OrderFour

/-- Every group of order `4` is isomorphic either to `Multiplicative (ZMod 4)` or to the Klein
four-group `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem exists_mulEquiv_zmod_four_or_kleinFour {G : Type*} [Group G] (hcard : Nat.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_cases hcyc : ∃ x : G, orderOf x = 4
  · obtain ⟨x, hx⟩ := hcyc
    have _ : IsCyclic G := isCyclic_of_orderOf_eq_card x (hx.trans hcard.symm)
    have hcardZ : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Or.inl ⟨mulEquivOfCyclicCardEq (hcard.trans hcardZ.symm)⟩
  · have hsq : ∀ x : G, x ^ 2 = 1 := fun x ↦ by
      have hdvd : orderOf x ∣ 4 := hcard ▸ orderOf_dvd_natCard x
      have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
      interval_cases hord : orderOf x
      · rw [orderOf_eq_one_iff.mp hord, one_pow]
      · rw [← hord, pow_orderOf_eq_one]
      · exact absurd hdvd (by decide)
      · exact False.elim (hcyc ⟨x, hord⟩)
    have hexp : Monoid.exponent G = 2 := by
      have hdvd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd.mpr fun x ↦
        orderOf_dvd_iff_pow_eq_one.mpr (hsq x)
      have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have hne1 : Monoid.exponent G ≠ 1 := by
        intro h1
        obtain ⟨x, hx⟩ := exists_ne (1 : G)
        have hpow : x ^ Monoid.exponent G = 1 := Monoid.pow_exponent_eq_one x
        rw [h1, pow_one] at hpow
        exact hx hpow
      have hle2 : Monoid.exponent G ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hpos2 : 0 < Monoid.exponent G :=
        Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
      omega
    have _ : IsKleinFour G := ⟨hcard, hexp⟩
    exact Or.inr IsKleinFour.nonempty_mulEquiv

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]

/-- Inversion automorphism `x ↦ x⁻¹` on `Multiplicative (ZMod 4)`. -/
def c4Inv : MulAut (Multiplicative (ZMod 4)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' _ _ := mul_inv _ _

/-- Evaluation of `Quandle.c4Inv`. -/
@[simp, grind =] theorem c4Inv_apply (x : Multiplicative (ZMod 4)) : c4Inv x = x⁻¹ := rfl

private lemma mulAut_c4_cases (ψ : MulAut (Multiplicative (ZMod 4))) :
    ψ = 1 ∨ ψ = c4Inv := by
  let g₁ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hg₁_pow : ∀ k : ℕ, g₁ ^ k = Multiplicative.ofAdd (k : ZMod 4) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      rfl
  have hpow2 : (ψ g₁) ^ 2 ≠ 1 := by
    intro h
    have h2 : ψ (g₁ ^ 2) = ψ 1 := by rw [map_pow, h, map_one]
    have hneq : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1 := by decide
    exact hneq (ψ.injective h2)
  obtain ⟨x, hx_eq⟩ := Multiplicative.ofAdd.surjective (ψ g₁)
  have hx : x = 1 ∨ x = 3 := by
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · exfalso; apply hpow2; rw [← hx_eq]; decide
    · exact Or.inl rfl
    · exfalso; apply hpow2; rw [← hx_eq]; decide
    · exact Or.inr rfl
  rcases hx with rfl | rfl
  · left
    ext a
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective a
    let k := y.val
    have hy : y = (k : ZMod 4) := (ZMod.natCast_zmod_val y).symm
    change ψ (Multiplicative.ofAdd y) = Multiplicative.ofAdd y
    rw [hy, ← hg₁_pow k, map_pow, ← hx_eq]
  · right
    ext a
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective a
    let k := y.val
    have hy : y = (k : ZMod 4) := (ZMod.natCast_zmod_val y).symm
    change ψ (Multiplicative.ofAdd y) = (Multiplicative.ofAdd y)⁻¹
    rw [hy, ← hg₁_pow k, map_pow, ← hx_eq, ← inv_pow]
    rfl

/-- Coordinate-swap automorphism `(x, y) ↦ (y, x)` on `Multiplicative (ZMod 2 × ZMod 2)`. -/
def v4Swap : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun p := Multiplicative.ofAdd ((Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1)
  invFun p := Multiplicative.ofAdd ((Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1)
  left_inv p := by obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p; rfl
  right_inv p := by obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p; rfl
  map_mul' p q := by
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    obtain ⟨⟨x₂, y₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
    rfl

/-- Evaluation of `Quandle.v4Swap`. -/
@[simp, grind =] theorem v4Swap_apply (p : Multiplicative (ZMod 2 × ZMod 2)) :
    v4Swap p = Multiplicative.ofAdd ((Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1) :=
  rfl

/-- Order-3 automorphism `(x, y) ↦ (y, x + y)` on `Multiplicative (ZMod 2 × ZMod 2)`. -/
def v4Cycle : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun p :=
    let a := Multiplicative.toAdd p
    Multiplicative.ofAdd (a.2, a.1 + a.2)
  invFun p :=
    let a := Multiplicative.toAdd p
    Multiplicative.ofAdd (a.1 + a.2, a.1)
  left_inv p := by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide
  right_inv p := by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide
  map_mul' p q := by
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    obtain ⟨⟨x₂, y₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
    apply Multiplicative.toAdd.injective
    ext <;> dsimp
    ring

/-- Evaluation of `Quandle.v4Cycle`. -/
@[simp, grind =] theorem v4Cycle_apply (p : Multiplicative (ZMod 2 × ZMod 2)) :
    v4Cycle p = Multiplicative.ofAdd ((Multiplicative.toAdd p).2,
      (Multiplicative.toAdd p).1 + (Multiplicative.toAdd p).2) :=
  rfl

private def mkV4Invol (f : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (hinv : ∀ x y : ZMod 2, f (f (x, y)) = (x, y))
    (hadd : ∀ p q : ZMod 2 × ZMod 2, f (p + q) = f p + f q) :
    MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun p := Multiplicative.ofAdd (f (Multiplicative.toAdd p))
  invFun p := Multiplicative.ofAdd (f (Multiplicative.toAdd p))
  left_inv p := by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    exact congrArg Multiplicative.ofAdd (hinv x y)
  right_inv p := by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    exact congrArg Multiplicative.ofAdd (hinv x y)
  map_mul' p q := by
    obtain ⟨p', rfl⟩ := Multiplicative.ofAdd.surjective p
    obtain ⟨q', rfl⟩ := Multiplicative.ofAdd.surjective q
    exact congrArg Multiplicative.ofAdd (hadd p' q')

private def v4Shear₁ : MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  mkV4Invol (fun a ↦ (a.1 + a.2, a.2))
    (fun x y ↦ by
      rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide)
    (fun _ _ ↦ by ext <;> dsimp; ring)

private def v4Shear₂ : MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  mkV4Invol (fun a ↦ (a.1, a.1 + a.2))
    (fun x y ↦ by
      rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide)
    (fun _ _ ↦ by ext <;> dsimp; ring)

private lemma mulAut_v4_ext {φ₁ φ₂ : MulAut (Multiplicative (ZMod 2 × ZMod 2))}
    (h1 : φ₁ (Multiplicative.ofAdd (1, 0)) = φ₂ (Multiplicative.ofAdd (1, 0)))
    (h2 : φ₁ (Multiplicative.ofAdd (0, 1)) = φ₂ (Multiplicative.ofAdd (0, 1))) :
    φ₁ = φ₂ := by
  refine MulEquiv.ext fun p ↦ ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · change φ₁ 1 = φ₂ 1
    rw [map_one, map_one]
  · exact h2
  · exact h1
  · have hprod : Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) =
        Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := rfl
    rw [hprod, map_mul, map_mul, h1, h2]

private lemma mulAut_v4_cases (ψ : MulAut (Multiplicative (ZMod 2 × ZMod 2))) :
    ψ = 1 ∨ IsConj ψ v4Swap ∨ IsConj ψ v4Cycle := by
  let e₁ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let e₂ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have h1ne : ψ e₁ ≠ 1 := fun h ↦ absurd (ψ.injective (h.trans (map_one ψ).symm)) (by decide)
  have h2ne : ψ e₂ ≠ 1 := fun h ↦ absurd (ψ.injective (h.trans (map_one ψ).symm)) (by decide)
  have h12 : ψ e₁ ≠ ψ e₂ := fun h ↦ absurd (ψ.injective h) (by decide)
  obtain ⟨⟨u₁, u₂⟩, hu⟩ := Multiplicative.ofAdd.surjective (ψ e₁)
  obtain ⟨⟨v₁, v₂⟩, hv⟩ := Multiplicative.ofAdd.surjective (ψ e₂)
  rcases zmod2_cases u₁ with rfl | rfl <;> rcases zmod2_cases u₂ with rfl | rfl
  · exact absurd (hu.symm.trans (by decide)) h1ne
  · rcases zmod2_cases v₁ with rfl | rfl <;> rcases zmod2_cases v₂ with rfl | rfl
    · exact absurd (hv.symm.trans (by decide)) h2ne
    · exact absurd (hu.symm.trans hv) h12
    · right; left
      refine (isConj_iff.mpr ⟨1, mulAut_v4_ext ?_ ?_⟩).symm
      · rw [← hu]; rfl
      · rw [← hv]; rfl
    · right; right
      refine (isConj_iff.mpr ⟨1, mulAut_v4_ext ?_ ?_⟩).symm
      · rw [← hu]; rfl
      · rw [← hv]; rfl
  · rcases zmod2_cases v₁ with rfl | rfl <;> rcases zmod2_cases v₂ with rfl | rfl
    · exact absurd (hv.symm.trans (by decide)) h2ne
    · left
      exact mulAut_v4_ext hu.symm hv.symm
    · exact absurd (hu.symm.trans hv) h12
    · right; left
      refine (isConj_iff.mpr ⟨v4Shear₂, mulAut_v4_ext ?_ ?_⟩).symm
      · rw [← hu]; decide
      · rw [← hv]; decide
  · rcases zmod2_cases v₁ with rfl | rfl <;> rcases zmod2_cases v₂ with rfl | rfl
    · exact absurd (hv.symm.trans (by decide)) h2ne
    · right; left
      refine (isConj_iff.mpr ⟨v4Shear₁, mulAut_v4_ext ?_ ?_⟩).symm
      · rw [← hu]; decide
      · rw [← hv]; decide
    · right; right
      refine (isConj_iff.mpr ⟨v4Swap, mulAut_v4_ext ?_ ?_⟩).symm
      · rw [← hu]; decide
      · rw [← hv]; decide
    · exact absurd (hu.symm.trans hv) h12

private lemma natCard_innerOrbitSubgroup_one (G : Type*) [Group G] :
    Nat.card (innerOrbitSubgroup (1 : MulAut G)) = 1 := by
  have hbot : innerOrbitSubgroup (1 : MulAut G) = ⊥ := by
    rw [innerOrbitSubgroup_eq_closure (1 : MulAut G), Subgroup.closure_eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    simp
  rw [hbot]
  exact Subgroup.card_bot

private lemma mem_innerOrbitSubgroup_c4Inv_iff (g : Multiplicative (ZMod 4)) :
    g ∈ innerOrbitSubgroup c4Inv ↔ g = 1 ∨ g = Multiplicative.ofAdd 2 := by
  rw [innerOrbitSubgroup_eq_closure c4Inv]
  let S : Subgroup (Multiplicative (ZMod 4)) :=
    { carrier := {g | g = 1 ∨ g = Multiplicative.ofAdd 2}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := by rintro a (rfl | rfl) <;> decide }
  have hle : Subgroup.closure {g | ∃ x, g = gaqOp c4Inv 1 x} ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
    change gaqOp c4Inv 1 (Multiplicative.ofAdd y) = 1 ∨
      gaqOp c4Inv 1 (Multiplicative.ofAdd y) = Multiplicative.ofAdd 2
    rcases zmod4_cases y with rfl | rfl | rfl | rfl <;> decide
  constructor
  · exact fun hg ↦ hle hg
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨Multiplicative.ofAdd 1, by decide⟩

private lemma natCard_subgroup_eq_two {G : Type*} [Group G] (P : Subgroup G) {u : G}
    (hu : u ≠ 1) (hmem : ∀ g, g ∈ P ↔ g = 1 ∨ g = u) : Nat.card P = 2 := by
  classical
  let e : P ≃ Bool :=
    { toFun := fun p ↦ decide (p.1 = 1)
      invFun := fun b ↦ if b then ⟨1, P.one_mem⟩ else ⟨u, (hmem u).mpr (Or.inr rfl)⟩
      left_inv := fun p ↦ by
        rcases (hmem p.1).mp p.2 with hp | hp <;>
          apply Subtype.ext <;> dsimp only <;> split_ifs with hif
        · exact hp.symm
        · exact absurd (decide_eq_true hp) hif
        · exact absurd (of_decide_eq_true hif) (hp ▸ hu)
        · exact hp.symm
      right_inv := fun b ↦ by
        cases b <;> dsimp only
        · exact decide_eq_false hu
        · exact decide_eq_true rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma hasP2_of_forall_mem_gaqOp_eq_one {G : Type*} [Group G] {ψ : MulAut G}
    (hfix : ∀ p ∈ innerOrbitSubgroup ψ, gaqOp ψ 1 p = 1) : HasP2 ψ := by
  rw [hasP2_def]
  have hbot : innerOrbitSubgroup (restrictInnerAut ψ) = ⊥ := by
    rw [innerOrbitSubgroup_eq_closure (restrictInnerAut ψ), Subgroup.closure_eq_bot_iff]
    rintro _ ⟨q, rfl⟩
    exact Subtype.ext (hfix q.1 q.2)
  ext g
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_innerOrbitSubgroupSq_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp1 : p = 1 := by rw [← Subgroup.mem_bot, ← hbot]; exact hp
    subst hp1
    exact ⟨1, Subgroup.one_mem _, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    rw [hfix p hp]
    exact ⟨1, Subgroup.one_mem _, by simp⟩

private lemma hasP1_c4Inv : HasP1 c4Inv := by
  rw [hasP1_def]
  infer_instance

private lemma hasP2_c4Inv : HasP2 c4Inv :=
  hasP2_of_forall_mem_gaqOp_eq_one fun p hp ↦ by
    rcases (mem_innerOrbitSubgroup_c4Inv_iff p).mp hp with rfl | rfl <;> decide

private lemma natCard_innerOrbitSubgroup_c4Inv :
    Nat.card (innerOrbitSubgroup c4Inv) = 2 :=
  natCard_subgroup_eq_two (innerOrbitSubgroup c4Inv) (by decide) mem_innerOrbitSubgroup_c4Inv_iff

private lemma mem_innerOrbitSubgroup_v4Swap_iff (g : Multiplicative (ZMod 2 × ZMod 2)) :
    g ∈ innerOrbitSubgroup v4Swap ↔ g = 1 ∨ g = Multiplicative.ofAdd (1, 1) := by
  rw [innerOrbitSubgroup_eq_closure v4Swap]
  let S : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
    { carrier := {g | g = 1 ∨ g = Multiplicative.ofAdd (1, 1)}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := by rintro a (rfl | rfl) <;> decide }
  have hle : Subgroup.closure {g | ∃ x, g = gaqOp v4Swap 1 x} ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    change gaqOp v4Swap 1 (Multiplicative.ofAdd (x₁, x₂)) = 1 ∨
      gaqOp v4Swap 1 (Multiplicative.ofAdd (x₁, x₂)) = Multiplicative.ofAdd (1, 1)
    rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases x₂ with rfl | rfl <;> decide
  constructor
  · exact fun hg ↦ hle hg
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨Multiplicative.ofAdd (1, 0), by decide⟩

private lemma hasP1_v4Swap : HasP1 v4Swap := by
  rw [hasP1_def]
  infer_instance

private lemma hasP2_v4Swap : HasP2 v4Swap :=
  hasP2_of_forall_mem_gaqOp_eq_one fun p hp ↦ by
    rcases (mem_innerOrbitSubgroup_v4Swap_iff p).mp hp with rfl | rfl <;> decide

private lemma natCard_innerOrbitSubgroup_v4Swap :
    Nat.card (innerOrbitSubgroup v4Swap) = 2 :=
  natCard_subgroup_eq_two (innerOrbitSubgroup v4Swap) (by decide) mem_innerOrbitSubgroup_v4Swap_iff

/-- Witness of the finite classification theorem under `(P1)` and `(P2)`: the generalized
Alexander quandles `(C₄, x ↦ x⁻¹)` and `(V₄, (x, y) ↦ (y, x))` over non-isomorphic groups of
order `4` are isomorphic. -/
theorem joyceCosetBot_c4Inv_equiv_v4Swap :
    Nonempty (JoyceCoset (⊥ : Subgroup (Multiplicative (ZMod 4))) c4Inv ≃◃
      JoyceCoset (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) v4Swap) := by
  rw [joyceCosetBot_equiv_iff_of_hasP1_hasP2 hasP1_c4Inv hasP1_v4Swap hasP2_c4Inv hasP2_v4Swap]
  have hcardG : Nat.card (Multiplicative (ZMod 4)) =
      Nat.card (Multiplicative (ZMod 2 × ZMod 2)) := by
    simp
  have hfix1 : fixSubgroup c4Inv = innerOrbitSubgroup c4Inv := by
    ext x
    rw [mem_fixSubgroup_iff, mem_innerOrbitSubgroup_c4Inv_iff]
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases zmod4_cases y with rfl | rfl | rfl | rfl <;> decide
  have hfix2 : fixSubgroup v4Swap = innerOrbitSubgroup v4Swap := by
    ext x
    rw [mem_fixSubgroup_iff, mem_innerOrbitSubgroup_v4Swap_iff]
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases x₂ with rfl | rfl <;> decide
  have hcardFix : Nat.card (fixSubgroup c4Inv) = Nat.card (fixSubgroup v4Swap) := by
    rw [hfix1, hfix2, natCard_innerOrbitSubgroup_c4Inv, natCard_innerOrbitSubgroup_v4Swap]
  let toFun : innerOrbitSubgroup c4Inv → innerOrbitSubgroup v4Swap := fun p ↦
    if p.1 = 1 then ⟨1, Subgroup.one_mem _⟩
    else ⟨Multiplicative.ofAdd (1, 1), (mem_innerOrbitSubgroup_v4Swap_iff _).mpr (Or.inr rfl)⟩
  let invFun : innerOrbitSubgroup v4Swap → innerOrbitSubgroup c4Inv := fun q ↦
    if q.1 = 1 then ⟨1, Subgroup.one_mem _⟩
    else ⟨Multiplicative.ofAdd 2, (mem_innerOrbitSubgroup_c4Inv_iff _).mpr (Or.inr rfl)⟩
  have hto1 : ∀ p, p.1 = 1 → (toFun p).1 = 1 := fun p hp ↦ by
    dsimp only [toFun]; split_ifs; rfl
  have hto2 : ∀ p, p.1 = Multiplicative.ofAdd 2 → (toFun p).1 = Multiplicative.ofAdd (1, 1) :=
    fun p hp ↦ by
      dsimp only [toFun]; split_ifs with hif
      · exact absurd (hp.symm.trans hif) (by decide)
      · rfl
  have hinv1 : ∀ q, q.1 = 1 → (invFun q).1 = 1 := fun q hq ↦ by
    dsimp only [invFun]; split_ifs; rfl
  have hinv2 : ∀ q, q.1 = Multiplicative.ofAdd (1, 1) →
      (invFun q).1 = Multiplicative.ofAdd 2 := fun q hq ↦ by
    dsimp only [invFun]; split_ifs with hif
    · exact absurd (hq.symm.trans hif) (by decide)
    · rfl
  let h : innerOrbitSubgroup c4Inv ≃* innerOrbitSubgroup v4Swap :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun p ↦ by
        apply Subtype.ext
        rcases (mem_innerOrbitSubgroup_c4Inv_iff p.1).mp p.2 with hp | hp
        · rw [hinv1 _ (hto1 p hp), hp]
        · rw [hinv2 _ (hto2 p hp), hp]
      right_inv := fun q ↦ by
        apply Subtype.ext
        rcases (mem_innerOrbitSubgroup_v4Swap_iff q.1).mp q.2 with hq | hq
        · rw [hto1 _ (hinv1 q hq), hq]
        · rw [hto2 _ (hinv2 q hq), hq]
      map_mul' := fun p₁ p₂ ↦ by
        apply Subtype.ext
        rcases (mem_innerOrbitSubgroup_c4Inv_iff p₁.1).mp p₁.2 with h1 | h1 <;>
          rcases (mem_innerOrbitSubgroup_c4Inv_iff p₂.1).mp p₂.2 with h2 | h2
        · rw [hto1 _ (by rw [Subgroup.coe_mul, h1, h2]; decide), Subgroup.coe_mul,
            hto1 _ h1, hto1 _ h2]; decide
        · rw [hto2 _ (by rw [Subgroup.coe_mul, h1, h2]; decide), Subgroup.coe_mul,
            hto1 _ h1, hto2 _ h2]; decide
        · rw [hto2 _ (by rw [Subgroup.coe_mul, h1, h2]; decide), Subgroup.coe_mul,
            hto2 _ h1, hto1 _ h2]; decide
        · rw [hto1 _ (by rw [Subgroup.coe_mul, h1, h2]; decide), Subgroup.coe_mul,
            hto2 _ h1, hto2 _ h2]; decide }
  refine ⟨hcardG, hcardFix, h, fun p ↦ ?_, fun a ↦ ?_⟩
  · apply Subtype.ext
    rw [coe_restrictInnerAut_apply]
    change (toFun (restrictInnerAut c4Inv p)).1 = v4Swap (toFun p).1
    rcases (mem_innerOrbitSubgroup_c4Inv_iff p.1).mp p.2 with hp | hp
    · rw [hto1 _ (by rw [coe_restrictInnerAut_apply, hp]; decide), hto1 _ hp]; decide
    · rw [hto2 _ (by rw [coe_restrictInnerAut_apply, hp]; decide), hto2 _ hp]; decide
  · obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective a
    rcases zmod4_cases y with rfl | rfl | rfl | rfl
    · exact ⟨1, by
        change (toFun ⟨gaqOp c4Inv 1 (Multiplicative.ofAdd 0),
          gaqOp_one_left_mem_innerOrbitSubgroup c4Inv _⟩).1 = gaqOp v4Swap 1 1
        rw [hto1 _ (by decide)]; decide⟩
    · exact ⟨Multiplicative.ofAdd (1, 0), by
        change (toFun ⟨gaqOp c4Inv 1 (Multiplicative.ofAdd 1),
          gaqOp_one_left_mem_innerOrbitSubgroup c4Inv _⟩).1 =
          gaqOp v4Swap 1 (Multiplicative.ofAdd (1, 0))
        rw [hto2 _ (by decide)]; decide⟩
    · exact ⟨1, by
        change (toFun ⟨gaqOp c4Inv 1 (Multiplicative.ofAdd 2),
          gaqOp_one_left_mem_innerOrbitSubgroup c4Inv _⟩).1 = gaqOp v4Swap 1 1
        rw [hto1 _ (by decide)]; decide⟩
    · exact ⟨Multiplicative.ofAdd (1, 0), by
        change (toFun ⟨gaqOp c4Inv 1 (Multiplicative.ofAdd 3),
          gaqOp_one_left_mem_innerOrbitSubgroup c4Inv _⟩).1 =
          gaqOp v4Swap 1 (Multiplicative.ofAdd (1, 0))
        rw [hto2 _ (by decide)]; decide⟩

private lemma natCard_innerOrbitSubgroup_v4Cycle :
    Nat.card (innerOrbitSubgroup v4Cycle) = 4 := by
  have htop : innerOrbitSubgroup v4Cycle = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hg : Multiplicative.ofAdd (x, y) =
        gaqOp v4Cycle 1 (Multiplicative.ofAdd (y, x + y)) := by
      rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide
    rw [hg]
    exact gaqOp_one_left_mem_innerOrbitSubgroup v4Cycle _
  rw [htop, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_prod]
  simp

private lemma orderFour_cases {G : Type*} [Group G] (hcard : Nat.card G = 4) (ψ : MulAut G) :
    Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃
        JoyceCoset (⊥ : Subgroup (Multiplicative (ZMod 4))) 1) ∨
      Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃
        JoyceCoset (⊥ : Subgroup (Multiplicative (ZMod 4))) c4Inv) ∨
      Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃
        JoyceCoset (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) v4Cycle) := by
  rcases exists_mulEquiv_zmod_four_or_kleinFour hcard with hG | hG
  · obtain ⟨iso⟩ := hG
    obtain ⟨hA⟩ := joyceCosetBot_equiv_congr iso ψ
    rcases mulAut_c4_cases (MulAut.congr iso ψ) with h1 | hinv
    · left; rw [h1] at hA; exact ⟨hA⟩
    · right; left; rw [hinv] at hA; exact ⟨hA⟩
  · obtain ⟨iso⟩ := hG
    obtain ⟨hA⟩ := joyceCosetBot_equiv_congr iso ψ
    rcases mulAut_v4_cases (MulAut.congr iso ψ) with h1 | hconj | hconj
    · left; rw [h1] at hA
      exact ⟨hA.trans (joyceCosetBotOneEquivOfEquiv (Fintype.equivOfCardEq (by simp)))⟩
    · right; left
      obtain ⟨hD⟩ := joyceCosetBot_equiv_of_isConj hconj
      obtain ⟨hC⟩ := joyceCosetBot_c4Inv_equiv_v4Swap
      exact ⟨(hA.trans hD).trans hC.symm⟩
    · right; right
      obtain ⟨hD⟩ := joyceCosetBot_equiv_of_isConj hconj
      exact ⟨hA.trans hD⟩

/-- There are exactly `3` isomorphism classes of generalized Alexander quandles of order `4`. -/
theorem natCard_gaqOfOrder_four : Nat.card (GAQOfOrder 4) = 3 := by
  let eC4 : Fin 4 ≃ Multiplicative (ZMod 4) :=
    (ZMod.finEquiv 4).toEquiv.trans Multiplicative.ofAdd
  let eV4 : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) :=
    (Finite.equivFinOfCardEq (by simp)).symm
  let q₀ : FinGroupAut 4 := ⟨eC4.group, transferAut eC4 1⟩
  let q₁ : FinGroupAut 4 := ⟨eC4.group, transferAut eC4 c4Inv⟩
  let q₂ : FinGroupAut 4 := ⟨eV4.group, transferAut eV4 v4Cycle⟩
  let rep : Fin 3 → FinGroupAut 4
    | 0 => q₀
    | 1 => q₁
    | 2 => q₂
  let Φ : Fin 3 → GAQOfOrder 4 := fun i ↦ Quotient.mk (gaqOrderSetoid 4) (rep i)
  have hCardRep : ∀ i : Fin 3,
      @Nat.card (@innerOrbitSubgroup (Fin 4) (rep i).1 (rep i).2) =
        match i with | 0 => 1 | 1 => 2 | 2 => 4 := fun i ↦ by
    fin_cases i
    · obtain ⟨h0⟩ := joyceCosetBot_equiv_transfer eC4 1
      exact (@natCard_innerOrbitSubgroup_congr (Fin 4) (Multiplicative (ZMod 4)) eC4.group _
        (transferAut eC4 1) 1 ⟨h0⟩).trans (natCard_innerOrbitSubgroup_one _)
    · obtain ⟨h1⟩ := joyceCosetBot_equiv_transfer eC4 c4Inv
      exact (@natCard_innerOrbitSubgroup_congr (Fin 4) (Multiplicative (ZMod 4)) eC4.group _
        (transferAut eC4 c4Inv) c4Inv ⟨h1⟩).trans natCard_innerOrbitSubgroup_c4Inv
    · obtain ⟨h2⟩ := joyceCosetBot_equiv_transfer eV4 v4Cycle
      exact (@natCard_innerOrbitSubgroup_congr (Fin 4) (Multiplicative (ZMod 2 × ZMod 2)) eV4.group
        _ (transferAut eV4 v4Cycle) v4Cycle ⟨h2⟩).trans natCard_innerOrbitSubgroup_v4Cycle
  have hΦ_inj : Function.Injective Φ := by
    intro i j hij
    have hrel := Quotient.exact hij
    change gaqOrderSetoid 4 (rep i) (rep j) at hrel
    rw [gaqOrderSetoid_iff] at hrel
    have hcard_eq := @natCard_innerOrbitSubgroup_congr (Fin 4) (Fin 4) (rep i).1 (rep j).1
      (rep i).2 (rep j).2 hrel
    rw [hCardRep i, hCardRep j] at hcard_eq
    fin_cases i <;> fin_cases j <;> simp_all
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    induction q using Quotient.inductionOn with | h p =>
    rcases p with ⟨inst, ψ⟩
    rcases @orderFour_cases (Fin 4) inst (Nat.card_fin 4) ψ with h0 | h1 | h2
    · obtain ⟨h0⟩ := h0; obtain ⟨hB⟩ := joyceCosetBot_equiv_transfer eC4 1
      exact ⟨0, Quotient.sound (by change gaqOrderSetoid 4 q₀ ⟨inst, ψ⟩; exact ⟨hB.trans h0.symm⟩)⟩
    · obtain ⟨h1⟩ := h1; obtain ⟨hB⟩ := joyceCosetBot_equiv_transfer eC4 c4Inv
      exact ⟨1, Quotient.sound (by change gaqOrderSetoid 4 q₁ ⟨inst, ψ⟩; exact ⟨hB.trans h1.symm⟩)⟩
    · obtain ⟨h2⟩ := h2; obtain ⟨hB⟩ := joyceCosetBot_equiv_transfer eV4 v4Cycle
      exact ⟨2, Quotient.sound (by change gaqOrderSetoid 4 q₂ ⟨inst, ψ⟩; exact ⟨hB.trans h2.symm⟩)⟩
  rw [Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm, Nat.card_fin]

end OrderFour

end Papers.arxiv_2406_01074

end
