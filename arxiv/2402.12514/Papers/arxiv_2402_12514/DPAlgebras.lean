module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Luis Castiglioni, Rodolfo
   Ertola-Biraben, "Assume-guarantee contract algebras are dp-algebras", arXiv:2402.12514 (v1),
   https://arxiv.org/abs/2402.12514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.DoubleStoneAlgebra
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2402_12514.Contracts

/-!
# Double p-Algebras, Regularity, Centrality, and Contract Algebras as c3dp-Algebras

This module formalizes Section 3 (`\label{DPA}`) of Castiglioni and Ertola-Biraben,
*Assume-guarantee contract algebras are dp-algebras* (`arXiv:2402.12514v1`):

1. **Double p-algebras (`DPAlgebra`)**: bounded distributive lattices equipped with a
   meet-pseudocomplement `pneg` (`¬a`) and a join-pseudocomplement `dneg` (`Da`) characterized by
   `a ⊓ b = ⊥ ↔ b ≤ ¬a` and `a ⊔ b = ⊤ ↔ Da ≤ b`.
2. **Regularity and centrality (`DPAlgebra.IsRegular`, `DPAlgebra.IsCentral`)**: Maltsev--Varlet
   regularity `a ⊓ Da ≤ b ⊔ ¬b`, the determination principle
   (`DPAlgebra.IsRegular.eq_of_pneg_eq_of_dneg_eq`), uniqueness of central elements in regular
   dp-algebras (`DPAlgebra.IsRegular.isCentral_unique`), and independence of regularity and
   centrality (`DPAlgebra.exists_regular_without_central`, `DPAlgebra.exists_central_not_regular`).
3. **Three-valued and centred three-valued dp-algebras (`ThreeValuedDPAlgebra`, `C3DPAlgebra`)**:
   regular double Stone algebras (`RegularDoubleStoneAlgebra`), canonical bridges with
   `DPAlgebra` (`RegularDoubleStoneAlgebra.toDPAlgebra`, `DPAlgebra.toRegularDoubleStoneAlgebra`),
   their expansion by a central constant `center`, and the proof that for any Boolean algebra `B`,
   both `ContractAlgebra B` and `Orthopair B` are c3dp-algebras
   (`ContractAlgebra.instC3DPAlgebra`, `Orthopair.instC3DPAlgebra`).

## Main declarations

- `Papers.«arxiv-2402.12514».DPAlgebra`: double p-algebras `(A, ⊓, ⊔, ¬, D, ⊥, ⊤)`.
- `Papers.«arxiv-2402.12514».DPAlgebra.IsRegular`,
  `Papers.«arxiv-2402.12514».DPAlgebra.IsRegular.eq_of_pneg_eq_of_dneg_eq`: regular dp-algebras
  and the Maltsev--Varlet determination principle.
- `Papers.«arxiv-2402.12514».DPAlgebra.IsCentral`,
  `Papers.«arxiv-2402.12514».DPAlgebra.IsRegular.isCentral_unique`: central elements and their
  uniqueness in regular dp-algebras.
- `Papers.«arxiv-2402.12514».DPAlgebra.exists_regular_without_central`,
  `Papers.«arxiv-2402.12514».DPAlgebra.exists_central_not_regular`: independence of regularity
  and centrality.
- `Papers.«arxiv-2402.12514».RegularDoubleStoneAlgebra.toDPAlgebra`,
  `Papers.«arxiv-2402.12514».DPAlgebra.toRegularDoubleStoneAlgebra`: canonical bridges between
  `RegularDoubleStoneAlgebra` and `DPAlgebra`.
- `Papers.«arxiv-2402.12514».ThreeValuedDPAlgebra`, `Papers.«arxiv-2402.12514».C3DPAlgebra`:
  three-valued dp-algebras (`3DP`, aliased to `RegularDoubleStoneAlgebra`) and centred
  three-valued dp-algebras (`C3DP`).
- `Papers.«arxiv-2402.12514».ContractAlgebra.instC3DPAlgebra`,
  `Papers.«arxiv-2402.12514».Orthopair.instC3DPAlgebra`: `C(B)` and `O(B)` are c3dp-algebras.

## Source correspondence

- Definition 3.1 (`AGCs_are_dps.tex:280`): `DPAlgebra`.
- Regularity (`AGCs_are_dps.tex:295`, `390`): `DPAlgebra.IsRegular`,
  `DPAlgebra.IsRegular.eq_of_pneg_eq_of_dneg_eq`.
- Centrality and independence (`AGCs_are_dps.tex:299-303`): `DPAlgebra.IsCentral`,
  `DPAlgebra.IsRegular.isCentral_unique`, `DPAlgebra.exists_regular_without_central`,
  `DPAlgebra.exists_central_not_regular`.
- 3dp- and c3dp-algebras (`AGCs_are_dps.tex:305-315`): `ThreeValuedDPAlgebra`, `C3DPAlgebra`.
- Proposition 3.3 (`AGCs_are_dps.tex:322`): `ContractAlgebra.instC3DPAlgebra`.
- Remark 2.8 (`\label{RO}`, `AGCs_are_dps.tex:264`): `Orthopair.instC3DPAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2402_12514

universe u

/-! ### Section 3: Double p-Algebras, Regularity, Centrality, 3dp-Algebras, and c3dp-Algebras -/

/-- A double p-algebra (dp-algebra) is a bounded distributive lattice `(A, ⊓, ⊔, ⊥, ⊤)` equipped
with a meet-pseudocomplement `pneg` (`¬a`) and a join-pseudocomplement `dneg` (`Da`) such that
`a ⊓ b = ⊥ ↔ b ≤ ¬a` and `a ⊔ b = ⊤ ↔ Da ≤ b` for all `a, b : A`. -/
@[ext]
class DPAlgebra (A : Type u) extends DistribLattice A, BoundedOrder A where
  /-- Meet-pseudocomplement `¬a`: the greatest `b` such that `a ⊓ b = ⊥`. -/
  pneg : A → A
  /-- Join-pseudocomplement `Da`: the smallest `b` such that `a ⊔ b = ⊤`. -/
  dneg : A → A
  /-- Defining adjunction of the meet-pseudocomplement: `a ⊓ b = ⊥ ↔ b ≤ ¬a`. -/
  inf_eq_bot_iff_le_pneg : ∀ a b : A, a ⊓ b = ⊥ ↔ b ≤ pneg a
  /-- Defining adjunction of the join-pseudocomplement: `a ⊔ b = ⊤ ↔ Da ≤ b`. -/
  sup_eq_top_iff_dneg_le : ∀ a b : A, a ⊔ b = ⊤ ↔ dneg a ≤ b

namespace DPAlgebra

variable {A : Type u} [DPAlgebra A]

@[simp, grind =]
theorem inf_pneg_self (a : A) : a ⊓ pneg a = ⊥ :=
  (inf_eq_bot_iff_le_pneg a (pneg a)).mpr le_rfl

@[simp, grind =]
theorem pneg_inf_self (a : A) : pneg a ⊓ a = ⊥ := by
  rw [inf_comm, inf_pneg_self]

@[simp, grind =]
theorem sup_dneg_self (a : A) : a ⊔ dneg a = ⊤ :=
  (sup_eq_top_iff_dneg_le a (dneg a)).mpr le_rfl

@[simp, grind =]
theorem dneg_sup_self (a : A) : dneg a ⊔ a = ⊤ := by
  rw [sup_comm, sup_dneg_self]

theorem le_pneg_iff_inf_eq_bot {a b : A} : b ≤ pneg a ↔ a ⊓ b = ⊥ :=
  (inf_eq_bot_iff_le_pneg a b).symm

theorem dneg_le_iff_sup_eq_top {a b : A} : dneg a ≤ b ↔ a ⊔ b = ⊤ :=
  (sup_eq_top_iff_dneg_le a b).symm

theorem le_pneg_comm {a b : A} : a ≤ pneg b ↔ b ≤ pneg a := by
  rw [le_pneg_iff_inf_eq_bot, inf_comm, le_pneg_iff_inf_eq_bot]

theorem dneg_le_comm {a b : A} : dneg a ≤ b ↔ dneg b ≤ a := by
  rw [dneg_le_iff_sup_eq_top, sup_comm, dneg_le_iff_sup_eq_top]

theorem le_pneg_pneg (a : A) : a ≤ pneg (pneg a) :=
  le_pneg_comm.mp le_rfl

theorem dneg_dneg_le (a : A) : dneg (dneg a) ≤ a :=
  dneg_le_comm.mp le_rfl

theorem pneg_antitone : Antitone (pneg : A → A) :=
  fun _ _ hab ↦ le_pneg_comm.mp (hab.trans (le_pneg_pneg _))

theorem dneg_antitone : Antitone (dneg : A → A) :=
  fun _ _ hab ↦ dneg_le_comm.mp ((dneg_dneg_le _).trans hab)

@[simp, grind =]
theorem pneg_bot : pneg (⊥ : A) = ⊤ :=
  top_unique ((inf_eq_bot_iff_le_pneg ⊥ ⊤).mp (bot_inf_eq ⊤))

@[simp, grind =]
theorem pneg_top : pneg (⊤ : A) = ⊥ :=
  (top_inf_eq (pneg ⊤)).symm.trans (inf_pneg_self ⊤)

@[simp, grind =]
theorem dneg_bot : dneg (⊥ : A) = ⊤ :=
  (bot_sup_eq (dneg ⊥)).symm.trans (sup_dneg_self ⊥)

@[simp, grind =]
theorem dneg_top : dneg (⊤ : A) = ⊥ :=
  bot_unique ((sup_eq_top_iff_dneg_le ⊤ ⊥).mp (top_sup_eq ⊥))

@[simp, grind =]
theorem pneg_pneg_pneg (a : A) : pneg (pneg (pneg a)) = pneg a :=
  le_antisymm (pneg_antitone (le_pneg_pneg a)) (le_pneg_pneg (pneg a))

@[simp, grind =]
theorem dneg_dneg_dneg (a : A) : dneg (dneg (dneg a)) = dneg a :=
  le_antisymm (dneg_dneg_le (dneg a)) (dneg_antitone (dneg_dneg_le a))

/-- First De Morgan law for the meet-pseudocomplement: `¬(a ⊔ b) = ¬a ⊓ ¬b`. -/
theorem pneg_sup (a b : A) : pneg (a ⊔ b) = pneg a ⊓ pneg b := by
  refine le_antisymm (le_inf (pneg_antitone le_sup_left) (pneg_antitone le_sup_right)) ?_
  rw [le_pneg_iff_inf_eq_bot, inf_sup_right, ← le_bot_iff]
  refine sup_le ?_ ?_
  · calc
      a ⊓ (pneg a ⊓ pneg b) ≤ a ⊓ pneg a := inf_le_inf_left a inf_le_left
      _ = ⊥ := inf_pneg_self a
  · calc
      b ⊓ (pneg a ⊓ pneg b) ≤ b ⊓ pneg b := inf_le_inf_left b inf_le_right
      _ = ⊥ := inf_pneg_self b

/-- Dual De Morgan law for the join-pseudocomplement: `D(a ⊓ b) = Da ⊔ Db`. -/
theorem dneg_inf (a b : A) : dneg (a ⊓ b) = dneg a ⊔ dneg b := by
  refine le_antisymm ?_ (sup_le (dneg_antitone inf_le_left) (dneg_antitone inf_le_right))
  rw [dneg_le_iff_sup_eq_top, sup_inf_right, ← top_le_iff]
  refine le_inf ?_ ?_
  · exact (sup_dneg_self a).ge.trans (sup_le_sup_left le_sup_left a)
  · exact (sup_dneg_self b).ge.trans (sup_le_sup_left le_sup_right b)

/-- Double meet-pseudocomplement distributes over meet: `¬¬(a ⊓ b) = ¬¬a ⊓ ¬¬b`. -/
theorem pneg_pneg_inf (a b : A) : pneg (pneg (a ⊓ b)) = pneg (pneg a) ⊓ pneg (pneg b) := by
  refine le_antisymm (le_inf (pneg_antitone (pneg_antitone inf_le_left))
    (pneg_antitone (pneg_antitone inf_le_right))) ?_
  have h1 : b ⊓ (a ⊓ pneg (a ⊓ b)) = ⊥ := by
    rw [← inf_assoc, inf_comm b a, inf_pneg_self]
  have h2 : a ⊓ pneg (a ⊓ b) ≤ pneg b := (inf_eq_bot_iff_le_pneg b _).mp h1
  have h3 : pneg b ⊓ (a ⊓ (pneg (a ⊓ b) ⊓ pneg (pneg b))) = ⊥ := by
    calc
      pneg b ⊓ (a ⊓ (pneg (a ⊓ b) ⊓ pneg (pneg b)))
        = (a ⊓ pneg (a ⊓ b)) ⊓ (pneg b ⊓ pneg (pneg b)) := by ac_rfl
      _ = ⊥ := by rw [inf_pneg_self, inf_bot_eq]
  have h4 : a ⊓ (pneg (a ⊓ b) ⊓ pneg (pneg b)) = ⊥ := by
    have hle : a ⊓ (pneg (a ⊓ b) ⊓ pneg (pneg b)) ≤ pneg b :=
      (inf_le_inf_left a inf_le_left).trans h2
    rw [← inf_eq_right.mpr hle, h3]
  have h5 : pneg (a ⊓ b) ⊓ pneg (pneg b) ≤ pneg a :=
    (inf_eq_bot_iff_le_pneg a _).mp h4
  have h6 : pneg a ⊓ (pneg (a ⊓ b) ⊓ (pneg (pneg a) ⊓ pneg (pneg b))) = ⊥ := by
    calc
      pneg a ⊓ (pneg (a ⊓ b) ⊓ (pneg (pneg a) ⊓ pneg (pneg b)))
        = (pneg (a ⊓ b) ⊓ pneg (pneg b)) ⊓ (pneg a ⊓ pneg (pneg a)) := by ac_rfl
      _ = ⊥ := by rw [inf_pneg_self, inf_bot_eq]
  rw [le_pneg_iff_inf_eq_bot]
  have hle : pneg (a ⊓ b) ⊓ (pneg (pneg a) ⊓ pneg (pneg b)) ≤ pneg a :=
    (inf_le_inf_left _ inf_le_right).trans h5
  rw [← inf_eq_right.mpr hle, h6]

/-- If `¬γ = ⊥`, then `¬(a ⊓ γ) = ¬a` for every `a : A`. -/
theorem pneg_inf_of_pneg_eq_bot {a γ : A} (hγ : pneg γ = ⊥) : pneg (a ⊓ γ) = pneg a := by
  refine le_antisymm ?_ (pneg_antitone inf_le_left)
  rw [le_pneg_iff_inf_eq_bot]
  have h : γ ⊓ (a ⊓ pneg (a ⊓ γ)) = ⊥ := by
    rw [← inf_assoc, inf_comm γ a, inf_pneg_self]
  have hle : a ⊓ pneg (a ⊓ γ) ≤ pneg γ := (inf_eq_bot_iff_le_pneg γ _).mp h
  exact le_bot_iff.mp (hle.trans hγ.le)

variable (A) in
/-- A dp-algebra `A` is regular if `a ⊓ Da ≤ b ⊔ ¬b` for all `a, b : A`. -/
def IsRegular : Prop :=
  ∀ a b : A, a ⊓ dneg a ≤ b ⊔ pneg b

/-- Maltsev--Varlet determination principle: in a regular dp-algebra, any two elements with equal
meet-pseudocomplements and equal join-pseudocomplements are equal. -/
theorem IsRegular.eq_of_pneg_eq_of_dneg_eq (hreg : IsRegular A) {a b : A}
    (hp : pneg a = pneg b) (hd : dneg a = dneg b) : a = b := by
  have hle (x y : A) (hxy_p : pneg x = pneg y) (hxy_d : dneg x = dneg y) : x ≤ y := by
    have h1 : x ⊓ dneg x ≤ y ⊔ pneg x := hxy_p ▸ hreg x y
    have h2 : x ⊓ dneg x ≤ x ⊓ y := by
      calc
        x ⊓ dneg x = x ⊓ (x ⊓ dneg x) := by rw [← inf_assoc, inf_idem]
        _ ≤ x ⊓ (y ⊔ pneg x) := inf_le_inf_left x h1
        _ = (x ⊓ y) ⊔ (x ⊓ pneg x) := inf_sup_left x y (pneg x)
        _ = x ⊓ y := by rw [inf_pneg_self, sup_bot_eq]
    calc
      x = x ⊓ ⊤ := (inf_top_eq x).symm
      _ = x ⊓ (y ⊔ dneg y) := by rw [sup_dneg_self]
      _ = (x ⊓ y) ⊔ (x ⊓ dneg x) := by rw [inf_sup_left, hxy_d]
      _ ≤ (x ⊓ y) ⊔ (x ⊓ y) := sup_le_sup_left h2 _
      _ = x ⊓ y := sup_idem _
      _ ≤ y := inf_le_right
  exact le_antisymm (hle a b hp hd) (hle b a hp.symm hd.symm)

/-- An element `a` of a dp-algebra is central if `¬a = ⊥` and `Da = ⊤`. -/
def IsCentral (a : A) : Prop :=
  pneg a = ⊥ ∧ dneg a = ⊤

@[simp, grind =]
lemma isCentral_iff (a : A) : IsCentral a ↔ pneg a = ⊥ ∧ dneg a = ⊤ := Iff.rfl

/-- In a regular dp-algebra, there is at most one central element. -/
theorem IsRegular.isCentral_unique (hreg : IsRegular A) {c₁ c₂ : A}
    (h₁ : IsCentral c₁) (h₂ : IsCentral c₂) : c₁ = c₂ :=
  hreg.eq_of_pneg_eq_of_dneg_eq (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)

/-- In a regular dp-algebra, if `γ` is central, then `γ ≤ b ⊔ ¬b` for every `b : A`. -/
theorem IsRegular.le_sup_pneg_of_isCentral (hreg : IsRegular A) {γ : A}
    (hγ : IsCentral γ) (b : A) : γ ≤ b ⊔ pneg b := by
  calc
    γ = γ ⊓ ⊤ := (inf_top_eq γ).symm
    _ = γ ⊓ dneg γ := by rw [hγ.2]
    _ ≤ b ⊔ pneg b := hreg γ b

/-- In a regular dp-algebra with central element `γ`, `¬¬a ⊓ γ = a ⊓ γ` for every `a : A`. -/
theorem IsRegular.pneg_pneg_inf_center (hreg : IsRegular A) {γ : A}
    (hγ : IsCentral γ) (a : A) : pneg (pneg a) ⊓ γ = a ⊓ γ := by
  refine le_antisymm ?_ (inf_le_inf_right γ (le_pneg_pneg a))
  refine le_inf ?_ inf_le_right
  calc
    pneg (pneg a) ⊓ γ ≤ pneg (pneg a) ⊓ (a ⊔ pneg a) :=
      inf_le_inf_left _ (hreg.le_sup_pneg_of_isCentral hγ a)
    _ = (pneg (pneg a) ⊓ a) ⊔ (pneg (pneg a) ⊓ pneg a) := inf_sup_left _ _ _
    _ = pneg (pneg a) ⊓ a := by rw [pneg_inf_self, sup_bot_eq]
    _ ≤ a := inf_le_right

/-- Every Boolean algebra is canonically a regular dp-algebra with `pneg = compl` and
`dneg = compl`. -/
@[instance_reducible]
def ofBooleanAlgebra (B : Type u) [BooleanAlgebra B] : DPAlgebra B where
  pneg x := xᶜ
  dneg x := xᶜ
  inf_eq_bot_iff_le_pneg x y := by rw [← disjoint_iff, disjoint_comm, le_compl_iff_disjoint_right]
  sup_eq_top_iff_dneg_le x y := compl_le_iff_sup_eq_top.symm

/-- The two-element Boolean algebra `Bool` is a regular dp-algebra that has no central element,
witnessing that regularity does not imply centrality. -/
theorem exists_regular_without_central :
    let _ := ofBooleanAlgebra Bool
    IsRegular Bool ∧ ¬ ∃ c : Bool, IsCentral c := by
  let _ := ofBooleanAlgebra Bool
  refine ⟨fun a b ↦ ?_, ?_⟩
  · change a ⊓ aᶜ ≤ b ⊔ bᶜ
    rw [inf_compl_eq_bot, sup_compl_eq_top]
    exact bot_le
  · rintro ⟨c, hc₁, hc₂⟩
    change cᶜ = ⊥ at hc₁
    change cᶜ = ⊤ at hc₂
    exact Bool.false_ne_true (hc₁.symm.trans hc₂)

/-- The four-element chain `Fin 4` is a centred dp-algebra (with central elements `1` and `2`) that
is not regular (`2 ⊓ D(2) = 2 ≰ 1 = 1 ⊔ ¬1`), witnessing that centrality does not imply
regularity. -/
@[instance_reducible]
def finFourDPAlgebra : DPAlgebra (Fin 4) where
  __ := (inferInstance : DistribLattice (Fin 4))
  __ := (inferInstance : BoundedOrder (Fin 4))
  pneg x := if x = 0 then 3 else 0
  dneg x := if x = 3 then 0 else 3
  inf_eq_bot_iff_le_pneg := by decide
  sup_eq_top_iff_dneg_le := by decide

/-- Independence of centrality from regularity: `Fin 4` has a central element but is not regular. -/
theorem exists_central_not_regular :
    let _ := finFourDPAlgebra
    (∃ c : Fin 4, IsCentral c) ∧ ¬ IsRegular (Fin 4) := by
  let _ := finFourDPAlgebra
  refine ⟨⟨1, rfl, rfl⟩, ?_⟩
  intro hreg
  have h : (2 : Fin 4) ≤ 1 := hreg 2 1
  exact absurd h (by decide)

end DPAlgebra

/-! ### Canonical Bridges Between `DPAlgebra` and `RegularDoubleStoneAlgebra` -/

/-- Every regular double Stone algebra is canonically a double p-algebra with
`pneg = DoubleStoneAlgebra.pcompl` and `dneg = DoubleStoneAlgebra.dpcompl`. -/
@[instance_reducible]
def RegularDoubleStoneAlgebra.toDPAlgebra (A : Type*) [RegularDoubleStoneAlgebra A] :
    DPAlgebra A where
  pneg := DoubleStoneAlgebra.pcompl
  dneg := DoubleStoneAlgebra.dpcompl
  inf_eq_bot_iff_le_pneg a b := by
    rw [inf_comm]
    exact (DoubleStoneAlgebra.le_pcompl_iff a b).symm
  sup_eq_top_iff_dneg_le a b := by
    rw [sup_comm]
    exact (DoubleStoneAlgebra.dpcompl_le_iff a b).symm

/-- Every regular double p-algebra satisfying Stone's equation `¬x ⊔ ¬¬x = ⊤` and the co-Stone
equation `Dx ⊓ DDx = ⊥` is canonically a `RegularDoubleStoneAlgebra`. -/
@[instance_reducible]
def DPAlgebra.toRegularDoubleStoneAlgebra {A : Type u} [DPAlgebra A]
    (hreg : DPAlgebra.IsRegular A)
    (hstone : ∀ x : A, DPAlgebra.pneg x ⊔ DPAlgebra.pneg (DPAlgebra.pneg x) = ⊤)
    (hcostone : ∀ x : A, DPAlgebra.dneg x ⊓ DPAlgebra.dneg (DPAlgebra.dneg x) = ⊥) :
    RegularDoubleStoneAlgebra A where
  pcompl := DPAlgebra.pneg
  dpcompl := DPAlgebra.dneg
  le_pcompl_iff a b := by
    rw [inf_comm]
    exact (DPAlgebra.inf_eq_bot_iff_le_pneg a b).symm
  dpcompl_le_iff a b := by
    rw [sup_comm]
    exact (DPAlgebra.sup_eq_top_iff_dneg_le a b).symm
  pcompl_sup_pcompl_pcompl := hstone
  dpcompl_inf_dpcompl_dpcompl := hcostone
  pcompl_eq_and_dpcompl_eq_imp_eq hp hd := hreg.eq_of_pneg_eq_of_dneg_eq hp hd

/-! ### Three-Valued and Centred Three-Valued Double p-Algebras -/

/-- A three-valued dp-algebra (3dp-algebra) is a regular double Stone algebra
(`RegularDoubleStoneAlgebra`): a regular dp-algebra satisfying Stone's equation `x* ⊔ x** = ⊤`
and the co-Stone equation `x⁺ ⊓ x⁺⁺ = ⊥`. -/
abbrev ThreeValuedDPAlgebra := RegularDoubleStoneAlgebra

namespace ThreeValuedDPAlgebra

variable {A : Type*} [ThreeValuedDPAlgebra A]

/-- Every `ThreeValuedDPAlgebra` is a regular dp-algebra (`DPAlgebra.IsRegular`). -/
theorem isRegular :
    let _ := RegularDoubleStoneAlgebra.toDPAlgebra A
    DPAlgebra.IsRegular A :=
  RegularDoubleStoneAlgebra.inf_dpcompl_le_sup_pcompl

/-- In any 3dp-algebra, `(x*)⁺ = x**`. -/
@[simp]
theorem dneg_pneg (x : A) :
    DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x) =
      DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) := by
  refine le_antisymm ((DoubleStoneAlgebra.dpcompl_le_iff _ _).mpr
    ((sup_comm _ _).trans (DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl x))) ?_
  calc
    DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) =
        DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓ ⊤ := (inf_top_eq _).symm
    _ = DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
        (DoubleStoneAlgebra.pcompl x ⊔
          DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x)) := by
      rw [DoubleStoneAlgebra.sup_dpcompl_eq_top]
    _ = (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
          DoubleStoneAlgebra.pcompl x) ⊔
        (DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
          DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x)) := inf_sup_left _ _ _
    _ = DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x) ⊓
          DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x) := by
      rw [DoubleStoneAlgebra.pcompl_inf_eq_bot, bot_sup_eq]
    _ ≤ DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.pcompl x) := inf_le_right

/-- In any 3dp-algebra, `(x⁺)* = x⁺⁺`. -/
@[simp]
theorem pneg_dneg (x : A) :
    DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.dpcompl x) =
      DoubleStoneAlgebra.dpcompl (DoubleStoneAlgebra.dpcompl x) :=
  (DoubleStoneAlgebra.dpcompl_dpcompl_eq_pcompl_dpcompl x).symm

/-- Second De Morgan law for the pseudocomplement in a 3dp-algebra: `(a ⊓ b)* = a* ⊔ b*`. -/
theorem pneg_inf (a b : A) :
    DoubleStoneAlgebra.pcompl (a ⊓ b) =
      DoubleStoneAlgebra.pcompl a ⊔ DoubleStoneAlgebra.pcompl b :=
  DoubleStoneAlgebra.pcompl_inf a b

/-- Dual second De Morgan law for the dual pseudocomplement in a 3dp-algebra:
`(a ⊔ b)⁺ = a⁺ ⊓ b⁺`. -/
theorem dneg_sup (a b : A) :
    DoubleStoneAlgebra.dpcompl (a ⊔ b) =
      DoubleStoneAlgebra.dpcompl a ⊓ DoubleStoneAlgebra.dpcompl b :=
  DoubleStoneAlgebra.dpcompl_sup a b

end ThreeValuedDPAlgebra

/-- A centred three-valued dp-algebra (c3dp-algebra) is an expansion of a regular double Stone
algebra with a distinguished central constant `center` (`c` or `γ`) satisfying `c* = ⊥` and
`c⁺ = ⊤`. -/
@[ext]
class C3DPAlgebra (A : Type*) extends RegularDoubleStoneAlgebra A where
  /-- The distinguished central element `c` (or `γ`) of a c3dp-algebra. -/
  center : A
  /-- Centrality equation `c* = ⊥`. -/
  pcompl_center : DoubleStoneAlgebra.pcompl center = ⊥
  /-- Centrality equation `c⁺ = ⊤`. -/
  dpcompl_center : DoubleStoneAlgebra.dpcompl center = ⊤

namespace C3DPAlgebra

variable {A : Type*} [C3DPAlgebra A]

attribute [local simp, local grind =] pcompl_center dpcompl_center

/-- The distinguished constant `center` of a `C3DPAlgebra` satisfies `DPAlgebra.IsCentral`. -/
theorem isCentral_center :
    let _ := RegularDoubleStoneAlgebra.toDPAlgebra A
    DPAlgebra.IsCentral (center : A) :=
  ⟨pcompl_center, dpcompl_center⟩

/-- In a `C3DPAlgebra`, an element is central if and only if it equals `center`. -/
theorem isCentral_iff_eq_center (a : A) :
    let _ := RegularDoubleStoneAlgebra.toDPAlgebra A
    DPAlgebra.IsCentral a ↔ a = center := by
  let _ := RegularDoubleStoneAlgebra.toDPAlgebra A
  exact ⟨fun ha ↦ ThreeValuedDPAlgebra.isRegular.isCentral_unique ha isCentral_center,
    fun h ↦ h ▸ isCentral_center⟩

/-- In any `C3DPAlgebra`, `center ≤ a ⊔ a*` for all `a : A`. -/
theorem center_le_sup_pcompl (a : A) : (center : A) ≤ a ⊔ DoubleStoneAlgebra.pcompl a := by
  let _ := RegularDoubleStoneAlgebra.toDPAlgebra A
  exact ThreeValuedDPAlgebra.isRegular.le_sup_pneg_of_isCentral isCentral_center a

/-- Dual inequality in any `C3DPAlgebra`: `a ⊓ a⁺ ≤ center` for all `a : A`. -/
theorem inf_dpcompl_le_center (a : A) : a ⊓ DoubleStoneAlgebra.dpcompl a ≤ (center : A) := by
  calc
    a ⊓ DoubleStoneAlgebra.dpcompl a ≤
        (center : A) ⊔ DoubleStoneAlgebra.pcompl (center : A) :=
      RegularDoubleStoneAlgebra.inf_dpcompl_le_sup_pcompl a (center : A)
    _ = (center : A) := by rw [pcompl_center, sup_bot_eq]

/-- In any `C3DPAlgebra`, `(a ⊓ center)* = a*` for all `a : A`. -/
theorem pcompl_inf_center (a : A) :
    DoubleStoneAlgebra.pcompl (a ⊓ (center : A)) = DoubleStoneAlgebra.pcompl a := by
  let _ := RegularDoubleStoneAlgebra.toDPAlgebra A
  exact DPAlgebra.pneg_inf_of_pneg_eq_bot pcompl_center

/-- In any `C3DPAlgebra`, `a** ⊓ center = a ⊓ center` for all `a : A`. -/
@[simp, grind =]
theorem pcompl_pcompl_inf_center (a : A) :
    DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a) ⊓ (center : A) =
      a ⊓ (center : A) := by
  let _ := RegularDoubleStoneAlgebra.toDPAlgebra A
  exact ThreeValuedDPAlgebra.isRegular.pneg_pneg_inf_center isCentral_center a

/-- If `a ≤ center` in a `C3DPAlgebra`, then `a⁺ = ⊤`. -/
theorem dpcompl_eq_top_of_le_center {a : A} (ha : a ≤ (center : A)) :
    DoubleStoneAlgebra.dpcompl a = ⊤ :=
  top_unique (dpcompl_center (A := A) ▸ DoubleStoneAlgebra.dpcompl_antitone ha)

end C3DPAlgebra

namespace ContractAlgebra

variable {B : Type u} [BooleanAlgebra B]

/-- For any Boolean algebra `B`, the contract algebra `ContractAlgebra B` is a centred three-valued
dp-algebra (`C3DPAlgebra`). -/
instance instC3DPAlgebra : C3DPAlgebra (ContractAlgebra B) where
  pcompl := ContractAlgebra.pneg
  dpcompl := ContractAlgebra.dneg
  center := ContractAlgebra.center
  le_pcompl_iff c₁ c₂ := by
    rw [inf_comm, ContractAlgebra.ext_iff, le_iff]
    simp only [inf_assumption, bot_assumption, inf_guarantee, bot_guarantee,
      pneg_assumption, pneg_guarantee]
    rw [← disjoint_iff, le_compl_iff_disjoint_right, disjoint_comm]
    refine ⟨fun ⟨hle, hdisj⟩ ↦ ⟨?_, hdisj⟩, fun ⟨_, hdisj⟩ ↦ ⟨?_, hdisj⟩⟩
    · exact top_unique (c₁.sup_eq_top ▸ sup_le_sup_left hle _)
    · calc
        c₁.guarantee = c₁.guarantee ⊓ ⊤ := (inf_top_eq _).symm
        _ = c₁.guarantee ⊓ (c₂.assumption ⊔ c₂.guarantee) := by rw [c₂.sup_eq_top]
        _ = (c₁.guarantee ⊓ c₂.assumption) ⊔ (c₁.guarantee ⊓ c₂.guarantee) := inf_sup_left _ _ _
        _ = c₁.guarantee ⊓ c₂.assumption := by rw [disjoint_iff.mp hdisj, sup_bot_eq]
        _ ≤ c₂.assumption := inf_le_right
  dpcompl_le_iff c₁ c₂ := by
    rw [sup_comm, ContractAlgebra.ext_iff, le_iff]
    simp only [sup_assumption, top_assumption, sup_guarantee, top_guarantee,
      dneg_assumption, dneg_guarantee]
    rw [← disjoint_iff, ← le_compl_iff_disjoint_left]
    refine ⟨fun ⟨hle, hge⟩ ↦ ⟨hle, ?_⟩, fun ⟨hle, _⟩ ↦ ⟨hle, ?_⟩⟩
    · exact top_unique (c₁.sup_eq_top ▸ sup_le (hge.trans le_sup_right) le_sup_left)
    · calc
        c₁.assumption = c₁.assumption ⊓ (c₂.assumption ⊔ c₂.guarantee) := by
          rw [c₂.sup_eq_top, inf_top_eq]
        _ = (c₁.assumption ⊓ c₂.assumption) ⊔ (c₁.assumption ⊓ c₂.guarantee) := inf_sup_left _ _ _
        _ = c₁.assumption ⊓ c₂.guarantee := by
          rw [disjoint_iff.mp (le_compl_iff_disjoint_left.mp hle), bot_sup_eq]
        _ ≤ c₂.guarantee := inf_le_right
  pcompl_sup_pcompl_pcompl c := by
    ext <;> simp
  dpcompl_inf_dpcompl_dpcompl c := by
    ext <;> simp
  pcompl_eq_and_dpcompl_eq_imp_eq hp hd :=
    ContractAlgebra.ext (congrArg guarantee hd) (congrArg assumption hp)
  pcompl_center := by
    ext <;> simp
  dpcompl_center := by
    ext <;> simp

/-- In `ContractAlgebra B`, `(⊤, ⊤)` is the unique element satisfying `¬c = ⊥` and `Dc = ⊤`. -/
theorem pneg_eq_bot_and_dneg_eq_top_iff (c : ContractAlgebra B) :
    c.pneg = ⊥ ∧ c.dneg = ⊤ ↔ c = center :=
  C3DPAlgebra.isCentral_iff_eq_center c

end ContractAlgebra

/-- The c3dp-algebra structure on `Orthopair B`, transferred from `ContractAlgebra B` across
`contractAlgebraOrderIsoOrthopair`. -/
instance Orthopair.instC3DPAlgebra {B : Type u} [BooleanAlgebra B] :
    C3DPAlgebra (Orthopair B) where
  pcompl := Orthopair.pneg
  dpcompl := Orthopair.dneg
  center := Orthopair.center
  le_pcompl_iff p₁ p₂ := by
    rw [inf_comm]
    obtain ⟨c₁, rfl⟩ := (contractAlgebraOrderIsoOrthopair B).surjective p₁
    obtain ⟨c₂, rfl⟩ := (contractAlgebraOrderIsoOrthopair B).surjective p₂
    rw [← OrderIso.map_inf, ← OrderIso.map_bot (contractAlgebraOrderIsoOrthopair B),
      (contractAlgebraOrderIsoOrthopair B).injective.eq_iff,
      ← contractAlgebraOrderIsoOrthopair_pneg,
      (contractAlgebraOrderIsoOrthopair B).map_rel_iff]
    exact (DoubleStoneAlgebra.le_pcompl_iff c₁ c₂).trans (by rw [inf_comm])
  dpcompl_le_iff p₁ p₂ := by
    rw [sup_comm]
    obtain ⟨c₁, rfl⟩ := (contractAlgebraOrderIsoOrthopair B).surjective p₁
    obtain ⟨c₂, rfl⟩ := (contractAlgebraOrderIsoOrthopair B).surjective p₂
    rw [← OrderIso.map_sup, ← OrderIso.map_top (contractAlgebraOrderIsoOrthopair B),
      (contractAlgebraOrderIsoOrthopair B).injective.eq_iff,
      ← contractAlgebraOrderIsoOrthopair_dneg,
      (contractAlgebraOrderIsoOrthopair B).map_rel_iff]
    exact (DoubleStoneAlgebra.dpcompl_le_iff c₁ c₂).trans (by rw [sup_comm])
  pcompl_sup_pcompl_pcompl p := by
    obtain ⟨c, rfl⟩ := (contractAlgebraOrderIsoOrthopair B).surjective p
    rw [← contractAlgebraOrderIsoOrthopair_pneg, ← contractAlgebraOrderIsoOrthopair_pneg,
      ← OrderIso.map_sup]
    exact (congrArg (contractAlgebraOrderIsoOrthopair B)
      (DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl c)).trans
      (OrderIso.map_top (contractAlgebraOrderIsoOrthopair B))
  dpcompl_inf_dpcompl_dpcompl p := by
    obtain ⟨c, rfl⟩ := (contractAlgebraOrderIsoOrthopair B).surjective p
    rw [← contractAlgebraOrderIsoOrthopair_dneg, ← contractAlgebraOrderIsoOrthopair_dneg,
      ← OrderIso.map_inf]
    exact (congrArg (contractAlgebraOrderIsoOrthopair B)
      (DoubleStoneAlgebra.dpcompl_inf_dpcompl_dpcompl c)).trans
      (OrderIso.map_bot (contractAlgebraOrderIsoOrthopair B))
  pcompl_eq_and_dpcompl_eq_imp_eq hp hd :=
    Orthopair.ext (congrArg Orthopair.snd hd) (congrArg Orthopair.fst hp)
  pcompl_center := by
    ext <;> simp
  dpcompl_center := by
    ext <;> simp

/-- `ContractAlgebra Bool` is nontrivial, witnessing non-vacuity of `C3DPAlgebra`. -/
theorem nontrivial_contractAlgebra_bool : Nontrivial (ContractAlgebra Bool) :=
  ⟨⟨⊥, ⊤, fun h ↦ Bool.false_ne_true (congrArg ContractAlgebra.assumption h).symm⟩⟩

end Papers.arxiv_2402_12514
