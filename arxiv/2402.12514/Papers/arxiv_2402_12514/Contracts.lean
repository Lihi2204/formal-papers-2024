module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Luis Castiglioni, Rodolfo
   Ertola-Biraben, "Assume-guarantee contract algebras are dp-algebras", arXiv:2402.12514 (v3),
   https://arxiv.org/abs/2402.12514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Assume-Guarantee Contracts, Contract Algebras, and Orthopairs

This module formalizes Section 2 (`\label{AGC}`) of Castiglioni and Ertola-Biraben,
*Assume-guarantee contract algebras are dp-algebras* (`arXiv:2402.12514v3`):

1. **Assume-guarantee contracts (`Contract`)**: pairs `(a, g)` over a Boolean algebra `B`, the
   refinement preorder `Contract.Refines`, mutual refinement equivalence `Contract.Equiv`,
   saturated contracts `Contract.IsSaturated`, the five equivalent characterizations of saturation,
   and the saturation operator `Contract.saturate` (`C^* = (a, g ⊔ aᶜ)`).
2. **Contract algebras (`ContractAlgebra B`)**: saturated contracts `{(a, b) ∈ B × B | a ⊔ b = ⊤}`
   endowed with the contract lattice order `(a₁, b₁) ≤ (a₂, b₂) ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂`, bounded
   distributive lattice operations, meet-pseudocomplement `¬(a, b) = (b, bᶜ)`,
   join-pseudocomplement `D(a, b) = (aᶜ, a)`, and center `γ = (⊤, ⊤)`, together with the Stone,
   co-Stone, regularity, and unique-center laws on `C(B)`.
3. **Orthopairs (`Orthopair B`)**: pairs `(a, b) ∈ B × B` satisfying `a ⊓ b = ⊥`, their dual
   bounded distributive lattice and unary/constant operations, and the order isomorphism
   `contractAlgebraOrderIsoOrthopair : ContractAlgebra B ≃o Orthopair B` sending
   `(a, b) ↦ (aᶜ, bᶜ)`.

## Main declarations

- `Papers.«arxiv-2402.12514».Contract`: assume-guarantee contracts `(a, g)` on a Boolean algebra.
- `Papers.«arxiv-2402.12514».Contract.Refines`, `Papers.«arxiv-2402.12514».Contract.Equiv`,
  `Papers.«arxiv-2402.12514».Contract.IsSaturated`, `Papers.«arxiv-2402.12514».Contract.saturate`:
  refinement preorder, mutual refinement, saturation predicate, and saturation operator `C^*`.
- `Papers.«arxiv-2402.12514».Contract.isSaturated_iff_assumption_eq`,
  `Papers.«arxiv-2402.12514».Contract.isSaturated_iff_guarantee_eq_himp`,
  `Papers.«arxiv-2402.12514».Contract.isSaturated_iff_sup_eq_top`,
  `Papers.«arxiv-2402.12514».Contract.isSaturated_iff_compl_inf_compl_eq_bot`,
  `Papers.«arxiv-2402.12514».Contract.isSaturated_equivalences`: the five equivalent conditions for
  a contract to be saturated.
- `Papers.«arxiv-2402.12514».ContractAlgebra`: the algebra `C(B)` of saturated contracts on `B`.
- `Papers.«arxiv-2402.12514».Orthopair`,
  `Papers.«arxiv-2402.12514».contractAlgebraOrderIsoOrthopair`: orthopairs `O(B)` on `B` and the
  order isomorphism `C(B) ≃o O(B)` sending `(a, b) ↦ (aᶜ, bᶜ)`.

## Source correspondence

- Definition 2.1 (`\label{contract}`, `AGCs_are_dps.tex:160`): `Contract`, `Contract.assumption`,
  `Contract.guarantee`.
- Definition 2.2 (`AGCs_are_dps.tex:170`): `Contract.Refines`, `Contract.instPreorder`,
  `Contract.Equiv`, `Contract.instSetoid`.
- Definition 2.3 (`AGCs_are_dps.tex:179`): `Contract.IsSaturated`.
- Lemma 2.4 (`AGCs_are_dps.tex:183`): `Contract.isSaturated_iff_assumption_eq`,
  `Contract.isSaturated_iff_guarantee_eq_himp`, `Contract.isSaturated_iff_sup_eq_top`,
  `Contract.isSaturated_iff_compl_inf_compl_eq_bot`, `Contract.isSaturated_equivalences`.
- Saturation note (`AGCs_are_dps.tex:197`): `Contract.saturate`, `Contract.isSaturated_saturate`,
  `Contract.saturate_equiv_self`.
- Definition 2.5 (`\label{calg}`, `AGCs_are_dps.tex:220`): `ContractAlgebra`,
  `ContractAlgebra.instDistribLattice`, `ContractAlgebra.instBoundedOrder`,
  `ContractAlgebra.pneg`, `ContractAlgebra.dneg`, `ContractAlgebra.center`.
- Remark 2.8 (`\label{RO}`, `AGCs_are_dps.tex:264`): `Orthopair`,
  `contractAlgebraOrderIsoOrthopair`.
-/

@[expose] public section

namespace Papers.arxiv_2402_12514

universe u

/-- In a Boolean algebra, `xᶜ ≤ y` if and only if `x ⊔ y = ⊤`. -/
theorem compl_le_iff_sup_eq_top {B : Type u} [BooleanAlgebra B] {x y : B} :
    xᶜ ≤ y ↔ x ⊔ y = ⊤ := by
  constructor
  · intro h
    exact top_unique (sup_compl_eq_top.ge.trans (sup_le_sup_left h x))
  · intro h
    calc
      xᶜ = xᶜ ⊓ ⊤ := (inf_top_eq _).symm
      _ = xᶜ ⊓ (x ⊔ y) := by rw [h]
      _ = (xᶜ ⊓ x) ⊔ (xᶜ ⊓ y) := inf_sup_left _ _ _
      _ = xᶜ ⊓ y := by rw [compl_inf_eq_bot, bot_sup_eq]
      _ ≤ y := inf_le_right

/-! ### Assume-Guarantee Contracts, Refinement, and Saturation -/

/-- An assume-guarantee contract on a carrier `B` is a pair `(assumption, guarantee) ∈ B × B`. -/
@[ext]
structure Contract (B : Type u) : Type u where
  /-- The assumption component `a` of a contract `(a, g)`. -/
  assumption : B
  /-- The guarantee component `g` of a contract `(a, g)`. -/
  guarantee : B
  deriving DecidableEq

namespace Contract

section Basic

variable {B : Type u}

/-- Canonical equivalence between `Contract B` and the Cartesian product `B × B`. -/
def equivProd : Contract B ≃ B × B where
  toFun c := (c.assumption, c.guarantee)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivProd_apply (c : Contract B) : equivProd c = (c.assumption, c.guarantee) := rfl

@[simp, grind =]
lemma equivProd_symm_apply (p : B × B) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

end Basic

section BooleanAlgebra

variable {B : Type u} [BooleanAlgebra B]

/-- Contract `c₁ = (a₁, g₁)` refines `c₂ = (a₂, g₂)` if `a₂ ≤ a₁` and `g₁ ⊔ a₁ᶜ ≤ g₂ ⊔ a₂ᶜ`. -/
def Refines (c₁ c₂ : Contract B) : Prop :=
  c₂.assumption ≤ c₁.assumption ∧
    c₁.guarantee ⊔ c₁.assumptionᶜ ≤ c₂.guarantee ⊔ c₂.assumptionᶜ

@[simp, grind =]
lemma refines_iff (c₁ c₂ : Contract B) :
    c₁.Refines c₂ ↔
      c₂.assumption ≤ c₁.assumption ∧
        c₁.guarantee ⊔ c₁.assumptionᶜ ≤ c₂.guarantee ⊔ c₂.assumptionᶜ :=
  Iff.rfl

/-- Refinement of contracts is reflexive. -/
@[refl]
lemma refines_refl (c : Contract B) : c.Refines c :=
  ⟨le_rfl, le_rfl⟩

/-- Refinement of contracts is transitive. -/
@[trans]
lemma refines_trans {c₁ c₂ c₃ : Contract B} (h₁₂ : c₁.Refines c₂) (h₂₃ : c₂.Refines c₃) :
    c₁.Refines c₃ :=
  ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩

/-- The refinement relation equips `Contract B` with a preorder structure. -/
instance instPreorder : Preorder (Contract B) where
  le := Refines
  le_refl := refines_refl
  le_trans _ _ _ := refines_trans

/-- Two contracts `c₁` and `c₂` are mutually refining (`c₁ ≅ c₂`) if each refines the other. -/
def Equiv (c₁ c₂ : Contract B) : Prop :=
  c₁.Refines c₂ ∧ c₂.Refines c₁

@[simp, grind =]
lemma equiv_iff (c₁ c₂ : Contract B) :
    c₁.Equiv c₂ ↔
      c₁.assumption = c₂.assumption ∧
        c₁.guarantee ⊔ c₁.assumptionᶜ = c₂.guarantee ⊔ c₂.assumptionᶜ := by
  constructor
  · rintro ⟨⟨ha₁, hg₁⟩, ⟨ha₂, hg₂⟩⟩
    exact ⟨le_antisymm ha₂ ha₁, le_antisymm hg₁ hg₂⟩
  · rintro ⟨ha, hg⟩
    exact ⟨⟨ha.ge, hg.le⟩, ⟨ha.le, hg.ge⟩⟩

@[refl]
lemma equiv_refl (c : Contract B) : c.Equiv c :=
  ⟨refines_refl c, refines_refl c⟩

@[symm]
lemma equiv_symm {c₁ c₂ : Contract B} (h : c₁.Equiv c₂) : c₂.Equiv c₁ :=
  ⟨h.2, h.1⟩

@[trans]
lemma equiv_trans {c₁ c₂ c₃ : Contract B} (h₁₂ : c₁.Equiv c₂) (h₂₃ : c₂.Equiv c₃) :
    c₁.Equiv c₃ :=
  ⟨refines_trans h₁₂.1 h₂₃.1, refines_trans h₂₃.2 h₁₂.2⟩

/-- Mutual refinement defines an equivalence relation (`Setoid`) on `Contract B`. -/
instance instSetoid : Setoid (Contract B) where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- A contract `c = (a, g)` is saturated if `g = g ⊔ aᶜ`. -/
def IsSaturated (c : Contract B) : Prop :=
  c.guarantee = c.guarantee ⊔ c.assumptionᶜ

lemma isSaturated_def (c : Contract B) :
    c.IsSaturated ↔ c.guarantee = c.guarantee ⊔ c.assumptionᶜ :=
  Iff.rfl

/-- Characterization (i) ↔ (iv): a contract `(a, g)` is saturated if and only if `a ⊔ g = ⊤`. -/
@[simp, grind =]
theorem isSaturated_iff_sup_eq_top (c : Contract B) :
    c.IsSaturated ↔ c.assumption ⊔ c.guarantee = ⊤ := by
  rw [isSaturated_def, left_eq_sup, compl_le_iff_sup_eq_top]

/-- Characterization (i) ↔ (ii): `(a, g)` is saturated if and only if `a = a ⊔ gᶜ`. -/
theorem isSaturated_iff_assumption_eq (c : Contract B) :
    c.IsSaturated ↔ c.assumption = c.assumption ⊔ c.guaranteeᶜ := by
  rw [isSaturated_iff_sup_eq_top, left_eq_sup, compl_le_iff_sup_eq_top, sup_comm]

/-- Characterization (i) ↔ (iii): `(a, g)` is saturated if and only if `g = a ⇨ g`. -/
theorem isSaturated_iff_guarantee_eq_himp (c : Contract B) :
    c.IsSaturated ↔ c.guarantee = c.assumption ⇨ c.guarantee := by
  rw [isSaturated_def, himp_eq, sup_comm]

/-- Characterization (i) ↔ (v): `(a, g)` is saturated if and only if `aᶜ ⊓ gᶜ = ⊥`. -/
theorem isSaturated_iff_compl_inf_compl_eq_bot (c : Contract B) :
    c.IsSaturated ↔ c.assumptionᶜ ⊓ c.guaranteeᶜ = ⊥ := by
  rw [isSaturated_iff_sup_eq_top, ← compl_sup, compl_eq_bot]

/-- Combined five-way equivalence for contract saturation:
(i) `c.IsSaturated`, (ii) `a = a ⊔ gᶜ`, (iii) `g = a ⇨ g`, (iv) `a ⊔ g = ⊤`, and
(v) `aᶜ ⊓ gᶜ = ⊥`. -/
theorem isSaturated_equivalences (c : Contract B) :
    (c.IsSaturated ↔ c.assumption = c.assumption ⊔ c.guaranteeᶜ) ∧
      (c.IsSaturated ↔ c.guarantee = c.assumption ⇨ c.guarantee) ∧
      (c.IsSaturated ↔ c.assumption ⊔ c.guarantee = ⊤) ∧
      (c.IsSaturated ↔ c.assumptionᶜ ⊓ c.guaranteeᶜ = ⊥) :=
  ⟨isSaturated_iff_assumption_eq c, isSaturated_iff_guarantee_eq_himp c,
    isSaturated_iff_sup_eq_top c, isSaturated_iff_compl_inf_compl_eq_bot c⟩

/-- The saturation `c^* = (a, g ⊔ aᶜ)` of a contract `c = (a, g)`. -/
def saturate (c : Contract B) : Contract B :=
  ⟨c.assumption, c.guarantee ⊔ c.assumptionᶜ⟩

@[simp, grind =]
lemma saturate_assumption (c : Contract B) : c.saturate.assumption = c.assumption := rfl

@[simp, grind =]
lemma saturate_guarantee (c : Contract B) :
    c.saturate.guarantee = c.guarantee ⊔ c.assumptionᶜ := rfl

/-- For any contract `c`, its saturation `c^*` is saturated. -/
theorem isSaturated_saturate (c : Contract B) : c.saturate.IsSaturated := by
  simp [IsSaturated, saturate]

/-- Any contract `c` is mutually refining with its saturation `c^*` (`c^* ≅ c`). -/
theorem saturate_equiv_self (c : Contract B) : c.saturate.Equiv c := by
  rw [equiv_iff]
  simp [saturate]

/-- A contract `c` equals its saturation `c^*` if and only if `c` is saturated. -/
theorem saturate_eq_self_iff (c : Contract B) : c.saturate = c ↔ c.IsSaturated := by
  constructor
  · intro h
    have hg := congrArg guarantee h
    exact hg.symm
  · intro h
    ext
    · rfl
    · exact h.symm

/-- On saturated contracts, refinement reduces to `a₂ ≤ a₁ ∧ g₁ ≤ g₂`. -/
theorem refines_iff_of_isSaturated {c₁ c₂ : Contract B}
    (h₁ : c₁.IsSaturated) (h₂ : c₂.IsSaturated) :
    c₁.Refines c₂ ↔ c₂.assumption ≤ c₁.assumption ∧ c₁.guarantee ≤ c₂.guarantee := by
  rw [refines_iff, ← h₁, ← h₂]

end BooleanAlgebra

end Contract

/-! ### Contract Algebras `C(B)` -/

/-- The contract algebra `C(B)` on a Boolean algebra `B`, whose carrier consists of all saturated
contracts `(a, b) ∈ B × B` satisfying `a ⊔ b = ⊤`. -/
@[ext]
structure ContractAlgebra (B : Type u) [BooleanAlgebra B] : Type u where
  /-- The assumption component `a` of a saturated contract `(a, b) ∈ C(B)`. -/
  assumption : B
  /-- The guarantee component `b` of a saturated contract `(a, b) ∈ C(B)`. -/
  guarantee : B
  /-- Saturation invariant `a ⊔ b = ⊤`. -/
  sup_eq_top : assumption ⊔ guarantee = ⊤
  deriving DecidableEq

namespace ContractAlgebra

variable {B : Type u} [BooleanAlgebra B]

/-- Embed a member of `ContractAlgebra B` as a `Contract B`. -/
def toContract (c : ContractAlgebra B) : Contract B :=
  ⟨c.assumption, c.guarantee⟩

@[simp, grind =]
lemma toContract_assumption (c : ContractAlgebra B) : c.toContract.assumption = c.assumption := rfl

@[simp, grind =]
lemma toContract_guarantee (c : ContractAlgebra B) : c.toContract.guarantee = c.guarantee := rfl

/-- Every element of `ContractAlgebra B` is a saturated contract. -/
theorem isSaturated_toContract (c : ContractAlgebra B) : c.toContract.IsSaturated :=
  (Contract.isSaturated_iff_sup_eq_top c.toContract).mpr c.sup_eq_top

/-- In any saturated contract `(a, b) ∈ C(B)`, `aᶜ ≤ b`. -/
theorem compl_assumption_le_guarantee (c : ContractAlgebra B) : c.assumptionᶜ ≤ c.guarantee :=
  compl_le_iff_sup_eq_top.mpr c.sup_eq_top

/-- In any saturated contract `(a, b) ∈ C(B)`, `bᶜ ≤ a`. -/
theorem compl_guarantee_le_assumption (c : ContractAlgebra B) : c.guaranteeᶜ ≤ c.assumption :=
  compl_le_iff_sup_eq_top.mpr (sup_comm c.assumption c.guarantee ▸ c.sup_eq_top)

/-- Partial order `(a₁, b₁) ≼ (a₂, b₂) ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂` on `ContractAlgebra B`. -/
instance instLE : LE (ContractAlgebra B) where
  le c₁ c₂ := c₂.assumption ≤ c₁.assumption ∧ c₁.guarantee ≤ c₂.guarantee

@[simp, grind =]
lemma le_iff (c₁ c₂ : ContractAlgebra B) :
    c₁ ≤ c₂ ↔ c₂.assumption ≤ c₁.assumption ∧ c₁.guarantee ≤ c₂.guarantee :=
  Iff.rfl

/-- The partial order on `ContractAlgebra B` agrees with contract refinement `Contract.Refines`. -/
theorem le_iff_toContract_refines (c₁ c₂ : ContractAlgebra B) :
    c₁ ≤ c₂ ↔ c₁.toContract.Refines c₂.toContract :=
  (Contract.refines_iff_of_isSaturated c₁.isSaturated_toContract c₂.isSaturated_toContract).symm

/-- Partial order instance on `ContractAlgebra B`. -/
instance instPartialOrder : PartialOrder (ContractAlgebra B) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    ContractAlgebra.ext (le_antisymm h₂₁.1 h₁₂.1) (le_antisymm h₁₂.2 h₂₁.2)

/-- Infimum `(a, b) ∧ (c, d) = (a ⊔ c, b ⊓ d)` on `ContractAlgebra B`. -/
instance instMin : Min (ContractAlgebra B) where
  min c₁ c₂ :=
    { assumption := c₁.assumption ⊔ c₂.assumption
      guarantee := c₁.guarantee ⊓ c₂.guarantee
      sup_eq_top := by
        rw [sup_inf_left, sup_right_comm c₁.assumption c₂.assumption c₁.guarantee,
          c₁.sup_eq_top, top_sup_eq, top_inf_eq, sup_assoc, c₂.sup_eq_top, sup_top_eq] }

/-- Supremum `(a, b) ∨ (c, d) = (a ⊓ c, b ⊔ d)` on `ContractAlgebra B`. -/
instance instMax : Max (ContractAlgebra B) where
  max c₁ c₂ :=
    { assumption := c₁.assumption ⊓ c₂.assumption
      guarantee := c₁.guarantee ⊔ c₂.guarantee
      sup_eq_top := by
        rw [sup_inf_right, ← sup_assoc c₁.assumption c₁.guarantee c₂.guarantee,
          c₁.sup_eq_top, top_sup_eq, top_inf_eq,
          sup_left_comm c₂.assumption c₁.guarantee c₂.guarantee, c₂.sup_eq_top, sup_top_eq] }

/-- Bottom element `⊥ = (⊤, ⊥)` of `ContractAlgebra B`. -/
instance instBot : Bot (ContractAlgebra B) where
  bot := ⟨⊤, ⊥, top_sup_eq ⊥⟩

/-- Top element `⊤ = (⊥, ⊤)` of `ContractAlgebra B`. -/
instance instTop : Top (ContractAlgebra B) where
  top := ⟨⊥, ⊤, bot_sup_eq ⊤⟩

/-- Central constant `γ = (⊤, ⊤)` of `ContractAlgebra B`. -/
def center : ContractAlgebra B :=
  ⟨⊤, ⊤, top_sup_eq ⊤⟩

/-- Meet-pseudocomplement `¬(a, b) = (b, bᶜ)` on `ContractAlgebra B`. -/
def pneg (c : ContractAlgebra B) : ContractAlgebra B :=
  ⟨c.guarantee, c.guaranteeᶜ, sup_compl_eq_top⟩

/-- Join-pseudocomplement `D(a, b) = (aᶜ, a)` on `ContractAlgebra B`. -/
def dneg (c : ContractAlgebra B) : ContractAlgebra B :=
  ⟨c.assumptionᶜ, c.assumption, compl_sup_eq_top⟩

/-- Bounded distributive lattice structure on `ContractAlgebra B`. -/
instance instDistribLattice : DistribLattice (ContractAlgebra B) where
  sup := Max.max
  inf := Min.min
  le_sup_left _ _ := ⟨inf_le_left, le_sup_left⟩
  le_sup_right _ _ := ⟨inf_le_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  inf_le_left _ _ := ⟨le_sup_left, inf_le_left⟩
  inf_le_right _ _ := ⟨le_sup_right, inf_le_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  le_sup_inf c₁ c₂ c₃ := ⟨(inf_sup_left c₁.assumption c₂.assumption c₃.assumption).le,
    le_sup_inf⟩

/-- Bounded order structure on `ContractAlgebra B` with `⊥ = (⊤, ⊥)` and `⊤ = (⊥, ⊤)`. -/
instance instBoundedOrder : BoundedOrder (ContractAlgebra B) where
  le_top _ := ⟨bot_le, le_top⟩
  bot_le _ := ⟨le_top, bot_le⟩

@[simp, grind =] lemma inf_assumption (c₁ c₂ : ContractAlgebra B) :
    (c₁ ⊓ c₂).assumption = c₁.assumption ⊔ c₂.assumption := rfl

@[simp, grind =] lemma inf_guarantee (c₁ c₂ : ContractAlgebra B) :
    (c₁ ⊓ c₂).guarantee = c₁.guarantee ⊓ c₂.guarantee := rfl

@[simp, grind =] lemma sup_assumption (c₁ c₂ : ContractAlgebra B) :
    (c₁ ⊔ c₂).assumption = c₁.assumption ⊓ c₂.assumption := rfl

@[simp, grind =] lemma sup_guarantee (c₁ c₂ : ContractAlgebra B) :
    (c₁ ⊔ c₂).guarantee = c₁.guarantee ⊔ c₂.guarantee := rfl

@[simp, grind =] lemma bot_assumption : (⊥ : ContractAlgebra B).assumption = ⊤ := rfl
@[simp, grind =] lemma bot_guarantee : (⊥ : ContractAlgebra B).guarantee = ⊥ := rfl
@[simp, grind =] lemma top_assumption : (⊤ : ContractAlgebra B).assumption = ⊥ := rfl
@[simp, grind =] lemma top_guarantee : (⊤ : ContractAlgebra B).guarantee = ⊤ := rfl
@[simp, grind =] lemma center_assumption : (center : ContractAlgebra B).assumption = ⊤ := rfl
@[simp, grind =] lemma center_guarantee : (center : ContractAlgebra B).guarantee = ⊤ := rfl
@[simp, grind =] lemma pneg_assumption (c : ContractAlgebra B) :
    c.pneg.assumption = c.guarantee := rfl
@[simp, grind =] lemma pneg_guarantee (c : ContractAlgebra B) :
    c.pneg.guarantee = c.guaranteeᶜ := rfl
@[simp, grind =] lemma dneg_assumption (c : ContractAlgebra B) :
    c.dneg.assumption = c.assumptionᶜ := rfl
@[simp, grind =] lemma dneg_guarantee (c : ContractAlgebra B) :
    c.dneg.guarantee = c.assumption := rfl

end ContractAlgebra

/-! ### Remark 2.8: Orthopairs `O(B)` and Isomorphism `C(B) ≃o O(B)` -/

/-- An orthopair on a Boolean algebra `B` is a pair `(a, b) ∈ B × B` such that `a ⊓ b = ⊥`. -/
@[ext]
structure Orthopair (B : Type u) [BooleanAlgebra B] : Type u where
  /-- First component `a` of an orthopair `(a, b)`. -/
  fst : B
  /-- Second component `b` of an orthopair `(a, b)`. -/
  snd : B
  /-- Orthogonality invariant `a ⊓ b = ⊥`. -/
  inf_eq_bot : fst ⊓ snd = ⊥
  deriving DecidableEq

namespace Orthopair

variable {B : Type u} [BooleanAlgebra B]

/-- The partial order `(a₁, b₁) ≤ (a₂, b₂) ↔ a₁ ≤ a₂ ∧ b₂ ≤ b₁` on `Orthopair B`. -/
instance instLE : LE (Orthopair B) where
  le p₁ p₂ := p₁.fst ≤ p₂.fst ∧ p₂.snd ≤ p₁.snd

@[simp, grind =]
lemma le_iff (p₁ p₂ : Orthopair B) :
    p₁ ≤ p₂ ↔ p₁.fst ≤ p₂.fst ∧ p₂.snd ≤ p₁.snd :=
  Iff.rfl

instance instPartialOrder : PartialOrder (Orthopair B) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    Orthopair.ext (le_antisymm h₁₂.1 h₂₁.1) (le_antisymm h₂₁.2 h₁₂.2)

instance instMin : Min (Orthopair B) where
  min p₁ p₂ :=
    { fst := p₁.fst ⊓ p₂.fst
      snd := p₁.snd ⊔ p₂.snd
      inf_eq_bot := by
        rw [inf_sup_left, inf_right_comm p₁.fst p₂.fst p₁.snd, p₁.inf_eq_bot, bot_inf_eq,
          bot_sup_eq, inf_assoc, p₂.inf_eq_bot, inf_bot_eq] }

instance instMax : Max (Orthopair B) where
  max p₁ p₂ :=
    { fst := p₁.fst ⊔ p₂.fst
      snd := p₁.snd ⊓ p₂.snd
      inf_eq_bot := by
        rw [inf_sup_right, ← inf_assoc p₁.fst p₁.snd p₂.snd, p₁.inf_eq_bot, bot_inf_eq,
          bot_sup_eq, inf_left_comm p₂.fst p₁.snd p₂.snd, p₂.inf_eq_bot, inf_bot_eq] }

instance instBot : Bot (Orthopair B) where
  bot := ⟨⊥, ⊤, bot_inf_eq ⊤⟩

instance instTop : Top (Orthopair B) where
  top := ⟨⊤, ⊥, inf_bot_eq ⊤⟩

/-- Central constant `(⊥, ⊥)` of `Orthopair B`. -/
def center : Orthopair B :=
  ⟨⊥, ⊥, bot_inf_eq ⊥⟩

/-- Meet-pseudocomplement `¬(a, b) = (b, bᶜ)` on `Orthopair B`. -/
def pneg (p : Orthopair B) : Orthopair B :=
  ⟨p.snd, p.sndᶜ, inf_compl_eq_bot⟩

/-- Join-pseudocomplement `D(a, b) = (aᶜ, a)` on `Orthopair B`. -/
def dneg (p : Orthopair B) : Orthopair B :=
  ⟨p.fstᶜ, p.fst, compl_inf_eq_bot⟩

instance instDistribLattice : DistribLattice (Orthopair B) where
  sup := Max.max
  inf := Min.min
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  le_sup_inf p₁ p₂ p₃ := ⟨le_sup_inf, (inf_sup_left p₁.snd p₂.snd p₃.snd).le⟩

instance instBoundedOrder : BoundedOrder (Orthopair B) where
  le_top _ := ⟨le_top, bot_le⟩
  bot_le _ := ⟨bot_le, le_top⟩

@[simp, grind =] lemma inf_fst (p₁ p₂ : Orthopair B) : (p₁ ⊓ p₂).fst = p₁.fst ⊓ p₂.fst := rfl
@[simp, grind =] lemma inf_snd (p₁ p₂ : Orthopair B) : (p₁ ⊓ p₂).snd = p₁.snd ⊔ p₂.snd := rfl
@[simp, grind =] lemma sup_fst (p₁ p₂ : Orthopair B) : (p₁ ⊔ p₂).fst = p₁.fst ⊔ p₂.fst := rfl
@[simp, grind =] lemma sup_snd (p₁ p₂ : Orthopair B) : (p₁ ⊔ p₂).snd = p₁.snd ⊓ p₂.snd := rfl
@[simp, grind =] lemma bot_fst : (⊥ : Orthopair B).fst = ⊥ := rfl
@[simp, grind =] lemma bot_snd : (⊥ : Orthopair B).snd = ⊤ := rfl
@[simp, grind =] lemma top_fst : (⊤ : Orthopair B).fst = ⊤ := rfl
@[simp, grind =] lemma top_snd : (⊤ : Orthopair B).snd = ⊥ := rfl
@[simp, grind =] lemma center_fst : (center : Orthopair B).fst = ⊥ := rfl
@[simp, grind =] lemma center_snd : (center : Orthopair B).snd = ⊥ := rfl
@[simp, grind =] lemma pneg_fst (p : Orthopair B) : p.pneg.fst = p.snd := rfl
@[simp, grind =] lemma pneg_snd (p : Orthopair B) : p.pneg.snd = p.sndᶜ := rfl
@[simp, grind =] lemma dneg_fst (p : Orthopair B) : p.dneg.fst = p.fstᶜ := rfl
@[simp, grind =] lemma dneg_snd (p : Orthopair B) : p.dneg.snd = p.fst := rfl

end Orthopair

/-- The canonical order isomorphism `C(B) ≃o O(B)` sending `(a, b) ↦ (aᶜ, bᶜ)`. -/
def contractAlgebraOrderIsoOrthopair (B : Type u) [BooleanAlgebra B] :
    ContractAlgebra B ≃o Orthopair B where
  toFun c :=
    { fst := c.assumptionᶜ
      snd := c.guaranteeᶜ
      inf_eq_bot := by rw [← compl_sup, c.sup_eq_top, compl_top] }
  invFun p :=
    { assumption := p.fstᶜ
      guarantee := p.sndᶜ
      sup_eq_top := by rw [← compl_inf, p.inf_eq_bot, compl_bot] }
  left_inv c := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' := by
    intro c₁ c₂
    simp [ContractAlgebra.le_iff, Orthopair.le_iff]

@[simp, grind =]
theorem contractAlgebraOrderIsoOrthopair_pneg {B : Type u} [BooleanAlgebra B]
    (c : ContractAlgebra B) :
    contractAlgebraOrderIsoOrthopair B c.pneg =
      (contractAlgebraOrderIsoOrthopair B c).pneg := by
  ext <;> simp [contractAlgebraOrderIsoOrthopair, ContractAlgebra.pneg, Orthopair.pneg]

@[simp, grind =]
theorem contractAlgebraOrderIsoOrthopair_dneg {B : Type u} [BooleanAlgebra B]
    (c : ContractAlgebra B) :
    contractAlgebraOrderIsoOrthopair B c.dneg =
      (contractAlgebraOrderIsoOrthopair B c).dneg := by
  ext <;> simp [contractAlgebraOrderIsoOrthopair, ContractAlgebra.dneg, Orthopair.dneg]

@[simp, grind =]
theorem contractAlgebraOrderIsoOrthopair_center (B : Type u) [BooleanAlgebra B] :
    contractAlgebraOrderIsoOrthopair B (ContractAlgebra.center : ContractAlgebra B) =
      (Orthopair.center : Orthopair B) := by
  ext <;> simp [contractAlgebraOrderIsoOrthopair, ContractAlgebra.center, Orthopair.center]

end Papers.arxiv_2402_12514
