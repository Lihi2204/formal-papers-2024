module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Strict Betweenness Frames and Linear Orders

This module formalizes the first-order and second-order theory of strict ternary betweenness and
its Borsuk--Szmielew correspondence with strict linear orders without endpoints, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PairwiseDistinct`, `IsB1`--`IsB8`, `IsB6Full`, `IsB9`, `IsB9Literal`: betweenness axioms.
- `IsLBWE`, `IsDLBWE`, `IsCDLBWE`, `IsSeparableBetweenness`, `IsSCDLBWE`: frame classes.
- `IsLBWE.b4_prime`, `IsLBWE.b5_prime`, `IsLBWE.proj_right`, `IsLBWE.proj_left`,
  `IsLBWE.exists_to_one_side_right`, `IsLBWE.exists_to_one_side_left`,
  `IsLBWE.between_of_between_ends`, `IsLBWE.between_of_nested`: derived rules.
- `betweenOfLt`, `IsLOWE`, `IsDLOWE`, `isLOWE_lt_iff`, `isDLOWE_lt_iff`,
  `isLBWE_betweenOfLt`, `isDLBWE_betweenOfLt`, `isCDLBWE_betweenOfLt`, `isSCDLBWE_real`:
  linear orders without endpoints and forward bridge.
- `not_isB9_rat`, `not_isB9Literal_of_isDLBWE`, `not_isB9Literal_real`: separation witnesses.
- `exists_linearOrder_of_isLBWE`, `exists_linearOrder_of_isDLBWE`,
  `exists_linearOrder_of_isCDLBWE`, `eq_or_eq_flip_of_isLOWE_betweenOfLt_eq`:
  Borsuk--Szmielew reverse bridge and uniqueness up to order duality.
- `exists_equiv_rat_of_countable_isDLBWE`, `exists_equiv_real_of_isSCDLBWE`,
  `LexRealUnit`, `isCDLBWE_lexRealUnit`, `not_isSCDLBWE_lexRealUnit`: categoricity and
  non-separability witness.
-/

public section

namespace Papers.arxiv_2410_20837

/-! ### Pairwise distinctness and betweenness axioms -/

/-- Three elements of `W` are pairwise distinct. -/
def PairwiseDistinct {W : Type*} (x y z : W) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z
theorem pairwiseDistinct_def {W : Type*} :
    @PairwiseDistinct W = fun x y z ↦ x ≠ y ∧ x ≠ z ∧ y ≠ z := by rfl
@[simp, grind =] theorem pairwiseDistinct_iff {W : Type*} (x y z : W) :
    PairwiseDistinct x y z ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by rfl

/-- Strictness axiom: if `y` is between `x` and `z`, then `x, y, z` are pairwise distinct. -/
def IsB1 {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∀ x y z : W, B x y z → PairwiseDistinct x y z
theorem isB1_def {W : Type*} :
    @IsB1 W = fun B ↦ ∀ x y z : W, B x y z → PairwiseDistinct x y z := by rfl
@[simp, grind =] theorem isB1_iff {W : Type*} (B : W → W → W → Prop) :
    IsB1 B ↔ ∀ x y z : W, B x y z → PairwiseDistinct x y z := by rfl

/-- Outer symmetry of strict betweenness. -/
def IsB2 {W : Type*} (B : W → W → W → Prop) : Prop := ∀ x y z : W, B x y z → B z y x
theorem isB2_def {W : Type*} : @IsB2 W = fun B ↦ ∀ x y z : W, B x y z → B z y x := by rfl
@[simp, grind =] theorem isB2_iff {W : Type*} (B : W → W → W → Prop) :
    IsB2 B ↔ ∀ x y z : W, B x y z → B z y x := by rfl

/-- Asymmetry in the second and third coordinates. -/
def IsB3 {W : Type*} (B : W → W → W → Prop) : Prop := ∀ x y z : W, B x y z → ¬ B x z y
theorem isB3_def {W : Type*} : @IsB3 W = fun B ↦ ∀ x y z : W, B x y z → ¬ B x z y := by rfl
@[simp, grind =] theorem isB3_iff {W : Type*} (B : W → W → W → Prop) :
    IsB3 B ↔ ∀ x y z : W, B x y z → ¬ B x z y := by rfl

/-- Outer transitivity of strict betweenness. -/
def IsB4 {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∀ x y z u : W, B x y z → B y z u → B x y u
theorem isB4_def {W : Type*} :
    @IsB4 W = fun B ↦ ∀ x y z u : W, B x y z → B y z u → B x y u := by rfl
@[simp, grind =] theorem isB4_iff {W : Type*} (B : W → W → W → Prop) :
    IsB4 B ↔ ∀ x y z u : W, B x y z → B y z u → B x y u := by rfl

/-- Inner transitivity of strict betweenness. -/
def IsB5 {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∀ x y z u : W, B x y z → B y u z → B x y u
theorem isB5_def {W : Type*} :
    @IsB5 W = fun B ↦ ∀ x y z u : W, B x y z → B y u z → B x y u := by rfl
@[simp, grind =] theorem isB5_iff {W : Type*} (B : W → W → W → Prop) :
    IsB5 B ↔ ∀ x y z u : W, B x y z → B y u z → B x y u := by rfl

/-- Three-disjunct linearity axiom in the presence of outer symmetry. -/
def IsB6 {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∀ x y z : W, PairwiseDistinct x y z → B x y z ∨ B x z y ∨ B y x z
theorem isB6_def {W : Type*} :
    @IsB6 W = fun B ↦ ∀ x y z : W, PairwiseDistinct x y z → B x y z ∨ B x z y ∨ B y x z := by rfl
@[simp, grind =] theorem isB6_iff {W : Type*} (B : W → W → W → Prop) :
    IsB6 B ↔ ∀ x y z : W, PairwiseDistinct x y z → B x y z ∨ B x z y ∨ B y x z := by rfl

/-- Six-disjunct linearity axiom without assuming outer symmetry. -/
def IsB6Full {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∀ x y z : W, PairwiseDistinct x y z →
    B x y z ∨ B x z y ∨ B y x z ∨ B y z x ∨ B z x y ∨ B z y x
theorem isB6Full_def {W : Type*} :
    @IsB6Full W = fun B ↦ ∀ x y z : W, PairwiseDistinct x y z →
      B x y z ∨ B x z y ∨ B y x z ∨ B y z x ∨ B z x y ∨ B z y x := by rfl
@[simp, grind =] theorem isB6Full_iff {W : Type*} (B : W → W → W → Prop) :
    IsB6Full B ↔ ∀ x y z : W, PairwiseDistinct x y z →
      B x y z ∨ B x z y ∨ B y x z ∨ B y z x ∨ B z x y ∨ B z y x := by rfl

theorem isB6Full_iff_isB6_of_isB2 {W : Type*} {B : W → W → W → Prop} (h2 : IsB2 B) :
    IsB6Full B ↔ IsB6 B := by
  refine ⟨fun h6 x y z hd ↦ ?_, fun h6 x y z hd ↦ ?_⟩
  · rcases h6 x y z hd with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (h2 _ _ _ h))
    · exact Or.inr (Or.inr (h2 _ _ _ h))
    · exact Or.inl (h2 _ _ _ h)
  · rcases h6 x y z hd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- Unboundedness axiom: every point lies strictly between two points. -/
def IsB7 {W : Type*} (B : W → W → W → Prop) : Prop := ∀ y : W, ∃ x z : W, B x y z
theorem isB7_def {W : Type*} : @IsB7 W = fun B ↦ ∀ y : W, ∃ x z : W, B x y z := by rfl
@[simp, grind =] theorem isB7_iff {W : Type*} (B : W → W → W → Prop) :
    IsB7 B ↔ ∀ y : W, ∃ x z : W, B x y z := by rfl

/-- Density axiom: between any two distinct points there lies a third point. -/
def IsB8 {W : Type*} (B : W → W → W → Prop) : Prop := ∀ x z : W, x ≠ z → ∃ y : W, B x y z
theorem isB8_def {W : Type*} : @IsB8 W = fun B ↦ ∀ x z : W, x ≠ z → ∃ y : W, B x y z := by rfl
@[simp, grind =] theorem isB8_iff {W : Type*} (B : W → W → W → Prop) :
    IsB8 B ↔ ∀ x z : W, x ≠ z → ∃ y : W, B x y z := by rfl

/-- Repaired Borsuk--Szmielew continuity axiom allowing boundary coincidence `x = u` or
`y = u`. -/
def IsB9 {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∀ X Y : Set W, (∃ w : W, ∀ x ∈ X, ∀ y ∈ Y, B w x y) →
    ∃ u : W, ∀ x ∈ X, ∀ y ∈ Y, x ≠ u → y ≠ u → B x u y
theorem isB9_def {W : Type*} :
    @IsB9 W = fun B ↦ ∀ X Y : Set W, (∃ w : W, ∀ x ∈ X, ∀ y ∈ Y, B w x y) →
      ∃ u : W, ∀ x ∈ X, ∀ y ∈ Y, x ≠ u → y ≠ u → B x u y := by rfl
@[simp, grind =] theorem isB9_iff {W : Type*} (B : W → W → W → Prop) :
    IsB9 B ↔ ∀ X Y : Set W, (∃ w : W, ∀ x ∈ X, ∀ y ∈ Y, B w x y) →
      ∃ u : W, ∀ x ∈ X, ∀ y ∈ Y, x ≠ u → y ≠ u → B x u y := by rfl

/-- Literal continuity axiom without boundary guards `x ≠ u` and `y ≠ u`. -/
def IsB9Literal {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∀ X Y : Set W, (∃ w : W, ∀ x ∈ X, ∀ y ∈ Y, B w x y) →
    ∃ u : W, ∀ x ∈ X, ∀ y ∈ Y, B x u y
theorem isB9Literal_def {W : Type*} :
    @IsB9Literal W = fun B ↦ ∀ X Y : Set W, (∃ w : W, ∀ x ∈ X, ∀ y ∈ Y, B w x y) →
      ∃ u : W, ∀ x ∈ X, ∀ y ∈ Y, B x u y := by rfl
@[simp, grind =] theorem isB9Literal_iff {W : Type*} (B : W → W → W → Prop) :
    IsB9Literal B ↔ ∀ X Y : Set W, (∃ w : W, ∀ x ∈ X, ∀ y ∈ Y, B w x y) →
      ∃ u : W, ∀ x ∈ X, ∀ y ∈ Y, B x u y := by rfl

/-! ### Betweenness frame classes -/

/-- A linear betweenness frame without endpoints (`LBWE`). -/
structure IsLBWE {W : Type*} (B : W → W → W → Prop) : Prop where
  b1 : IsB1 B
  b2 : IsB2 B
  b3 : IsB3 B
  b4 : IsB4 B
  b5 : IsB5 B
  b6 : IsB6 B
  b7 : IsB7 B

@[simp, grind =] theorem isLBWE_iff {W : Type*} (B : W → W → W → Prop) :
    IsLBWE B ↔ IsB1 B ∧ IsB2 B ∧ IsB3 B ∧ IsB4 B ∧ IsB5 B ∧ IsB6 B ∧ IsB7 B :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- A dense linear betweenness frame without endpoints (`DLBWE`). -/
structure IsDLBWE {W : Type*} (B : W → W → W → Prop) : Prop extends IsLBWE B where
  b8 : IsB8 B

@[simp, grind =] theorem isDLBWE_iff {W : Type*} (B : W → W → W → Prop) :
    IsDLBWE B ↔ IsLBWE B ∧ IsB8 B :=
  ⟨fun ⟨h, h8⟩ ↦ ⟨h, h8⟩, fun ⟨h, h8⟩ ↦ ⟨h, h8⟩⟩

/-- A Dedekind-complete dense linear betweenness frame without endpoints (`CDLBWE`). -/
structure IsCDLBWE {W : Type*} (B : W → W → W → Prop) : Prop extends IsDLBWE B where
  b9 : IsB9 B

@[simp, grind =] theorem isCDLBWE_iff {W : Type*} (B : W → W → W → Prop) :
    IsCDLBWE B ↔ IsDLBWE B ∧ IsB9 B :=
  ⟨fun ⟨h, h9⟩ ↦ ⟨h, h9⟩, fun ⟨h, h9⟩ ↦ ⟨h, h9⟩⟩

/-- A betweenness frame is separable if a countable subset meets every nonempty open interval. -/
def IsSeparableBetweenness {W : Type*} (B : W → W → W → Prop) : Prop :=
  ∃ D : Set W, D.Countable ∧ ∀ ⦃x z : W⦄, x ≠ z → ∃ y ∈ D, B x y z
theorem isSeparableBetweenness_def {W : Type*} :
    @IsSeparableBetweenness W =
      fun B ↦ ∃ D : Set W, D.Countable ∧ ∀ ⦃x z : W⦄, x ≠ z → ∃ y ∈ D, B x y z := by rfl
@[simp, grind =] theorem isSeparableBetweenness_iff {W : Type*} (B : W → W → W → Prop) :
    IsSeparableBetweenness B ↔
      ∃ D : Set W, D.Countable ∧ ∀ ⦃x z : W⦄, x ≠ z → ∃ y ∈ D, B x y z := by rfl

/-- A separable Dedekind-complete dense linear betweenness frame without endpoints (`SCDLBWE`). -/
structure IsSCDLBWE {W : Type*} (B : W → W → W → Prop) : Prop extends IsCDLBWE B where
  separable : IsSeparableBetweenness B

@[simp, grind =] theorem isSCDLBWE_iff {W : Type*} (B : W → W → W → Prop) :
    IsSCDLBWE B ↔ IsCDLBWE B ∧ IsSeparableBetweenness B :=
  ⟨fun ⟨h, hs⟩ ↦ ⟨h, hs⟩, fun ⟨h, hs⟩ ↦ ⟨h, hs⟩⟩

namespace IsLBWE

variable {W : Type*} {B : W → W → W → Prop} (h : IsLBWE B)
include h

theorem distinct {x y z : W} (hxyz : B x y z) : PairwiseDistinct x y z := h.b1 x y z hxyz
theorem symm {x y z : W} (hxyz : B x y z) : B z y x := h.b2 x y z hxyz
theorem asym {x y z : W} (hxyz : B x y z) : ¬ B x z y := h.b3 x y z hxyz
theorem outerTrans {x y z u : W} (hxyz : B x y z) (hyzu : B y z u) : B x y u :=
  h.b4 x y z u hxyz hyzu
theorem innerTrans {x y z u : W} (hxyz : B x y z) (hyuz : B y u z) : B x y u :=
  h.b5 x y z u hxyz hyuz
theorem linear {x y z : W} (hxyz : PairwiseDistinct x y z) : B x y z ∨ B x z y ∨ B y x z :=
  h.b6 x y z hxyz
theorem unbounded (y : W) : ∃ x z : W, B x y z := h.b7 y

/-! ### Elementary derived rules of `IsLBWE` -/

/-- Dual outer transitivity: `B x y z → B y z u → B x z u`. -/
theorem b4_prime {x y z u : W} (hxyz : B x y z) (hyzu : B y z u) : B x z u :=
  h.symm (h.outerTrans (h.symm hyzu) (h.symm hxyz))

/-- Dual inner transitivity: `B x y z → B y u z → B x u z`. -/
theorem b5_prime {x y z u : W} (hxyz : B x y z) (hyuz : B y u z) : B x u z :=
  h.b4_prime (h.innerTrans hxyz hyuz) hyuz

/-- Right projection linearity: points beyond `x` from `a` are linearly ordered. -/
theorem proj_right {a x y w : W} (hxy : B a x y) (hxw : B a x w) :
    y = w ∨ B x w y ∨ B x y w := by
  by_cases hyw : y = w
  · exact Or.inl hyw
  · obtain ⟨hax, hay, hxy_ne⟩ := h.distinct hxy
    obtain ⟨_, haw, hxw_ne⟩ := h.distinct hxw
    rcases h.linear ⟨hxw_ne, hxy_ne, Ne.symm hyw⟩ with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exfalso
      rcases h.linear ⟨haw, hay, Ne.symm hyw⟩ with h2 | h2 | h2
      · exact h.asym hxw (h.innerTrans h2 h1)
      · exact h.asym hxy (h.innerTrans h2 (h.symm h1))
      · exact h.asym (h.symm hxw) (h.innerTrans h2 hxy)

/-- Left projection linearity: points strictly between `a` and `y` are linearly ordered. -/
theorem proj_left {a u y w : W} (hau : B a u y) (haw : B a w y) :
    u = w ∨ B a u w ∨ B a w u := by
  by_cases huw : u = w
  · exact Or.inl huw
  · obtain ⟨hau_ne, _, _⟩ := h.distinct hau
    obtain ⟨haw_ne, _, _⟩ := h.distinct haw
    rcases h.linear ⟨hau_ne, haw_ne, huw⟩ with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact False.elim (h.asym (h.symm haw) (h.symm (h.outerTrans (h.symm h1) hau)))

/-- Extending a pair of distinct points to the right (`B x w u`). -/
theorem exists_to_one_side_right {w x : W} (hwx : w ≠ x) : ∃ u : W, B x w u := by
  obtain ⟨a, b, hab⟩ := h.unbounded w
  by_cases hax : a = x
  · subst hax; exact ⟨b, hab⟩
  by_cases hbx : b = x
  · subst hbx; exact ⟨a, h.symm hab⟩
  obtain ⟨haw, _, hwb⟩ := h.distinct hab
  rcases h.linear ⟨hax, haw, hwx.symm⟩ with ha1 | ha2 | ha3
  · exact ⟨b, h.symm (h.innerTrans (h.symm hab) (h.symm ha1))⟩
  · exact ⟨a, h.symm ha2⟩
  · rcases h.linear ⟨hbx, hwb.symm, hwx.symm⟩ with hb1 | hb2 | hb3
    · exact ⟨a, h.symm (h.innerTrans hab (h.symm hb1))⟩
    · exact ⟨b, h.symm hb2⟩
    · have hxab : B x a b := h.outerTrans ha3 hab
      exact False.elim (h.asym hab (h.symm (h.innerTrans (h.symm hb3) (h.symm hxab))))

/-- Extending a pair of distinct points to the left (`B v x w`). -/
theorem exists_to_one_side_left {w x : W} (hwx : w ≠ x) : ∃ v : W, B v x w :=
  let ⟨v, hv⟩ := h.exists_to_one_side_right hwx.symm
  ⟨v, h.symm hv⟩

/-- Convexity of open segments: if `a, b` lie between `x` and `y` and `u` lies between `a` and
`b`, then `u` lies between `x` and `y`. -/
theorem between_of_between_ends {x a y b u : W}
    (hxa : B x a y) (hxb : B x b y) (hau : B a u b) : B x u y := by
  obtain ⟨hxa_ne, _, hay⟩ := h.distinct hxa
  obtain ⟨hxb_ne, _, hby⟩ := h.distinct hxb
  obtain ⟨_, hab, _⟩ := h.distinct hau
  have hxab_or : B x a b ∨ B x b a := by
    rcases h.linear ⟨hxa_ne, hxb_ne, hab⟩ with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact False.elim (h.asym (h.symm hxb) (h.b4_prime (h.symm hxa) h1))
  have haby_or : B a b y ∨ B b a y := by
    rcases h.linear ⟨hab, hay, hby⟩ with h1 | h1 | h1
    · exact Or.inl h1
    · exact False.elim (h.asym hxb (h.b4_prime hxa h1))
    · exact Or.inr h1
  rcases hxab_or with hxab | hxba <;> rcases haby_or with haby | hbay
  · exact h.b4_prime (h.innerTrans hxab hau) (h.symm (h.b5_prime (h.symm haby) (h.symm hau)))
  · exact False.elim (h.asym hxab (h.innerTrans hxb hbay))
  · exact False.elim (h.asym hxba (h.innerTrans hxa haby))
  · have hbu : B b u a := h.symm hau
    exact h.b4_prime (h.innerTrans hxba hbu) (h.symm (h.b5_prime (h.symm hbay) (h.symm hbu)))

/-- Nested betweenness lemma: if `B y x z`, `B y₀ y y₁`, and `B z₀ z z₁`, then `x` lies
between some `yᵢ` and `zⱼ`. -/
theorem between_of_nested {y x z y₀ y₁ z₀ z₁ : W}
    (hx : B y x z) (hy : B y₀ y y₁) (hz : B z₀ z z₁) :
    B y₀ x z₀ ∨ B y₀ x z₁ ∨ B y₁ x z₀ ∨ B y₁ x z₁ := by
  have hy_side : B y₀ y x ∨ B y₁ y x := by
    obtain ⟨hyx, _, _⟩ := h.distinct hx
    obtain ⟨hy₀y, _, _⟩ := h.distinct hy
    by_cases hxy₀ : x = y₀
    · exact Or.inr (hxy₀ ▸ h.symm hy)
    · rcases h.linear ⟨hy₀y, Ne.symm hxy₀, hyx⟩ with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (h.innerTrans (h.symm hy) (h.symm h1))
      · exact Or.inr (h.outerTrans (h.symm hy) h1)
  have hz_side : B x z z₀ ∨ B x z z₁ := by
    obtain ⟨_, _, hxz⟩ := h.distinct hx
    obtain ⟨hz₀z, _, _⟩ := h.distinct hz
    by_cases hxz₀ : x = z₀
    · exact Or.inr (hxz₀ ▸ hz)
    · rcases h.linear ⟨hz₀z, Ne.symm hxz₀, hxz.symm⟩ with h1 | h1 | h1
      · exact Or.inl (h.symm h1)
      · exact Or.inr (h.symm (h.innerTrans (h.symm hz) (h.symm h1)))
      · exact Or.inr (h.symm (h.outerTrans (h.symm hz) h1))
  rcases hy_side with hy₀ | hy₁ <;> rcases hz_side with hz₀ | hz₁
  · exact Or.inl (h.outerTrans (h.b4_prime hy₀ hx) hz₀)
  · exact Or.inr (Or.inl (h.outerTrans (h.b4_prime hy₀ hx) hz₁))
  · exact Or.inr (Or.inr (Or.inl (h.outerTrans (h.b4_prime hy₁ hx) hz₀)))
  · exact Or.inr (Or.inr (Or.inr (h.outerTrans (h.b4_prime hy₁ hx) hz₁)))

end IsLBWE

/-! ### Linear orders without endpoints and forward bridge -/

/-- Strict betweenness induced by a strict order `<`. -/
def betweenOfLt {W : Type*} [LT W] (x y z : W) : Prop := (x < y ∧ y < z) ∨ (z < y ∧ y < x)
theorem betweenOfLt_def {W : Type*} [LT W] :
    @betweenOfLt W _ = fun x y z ↦ (x < y ∧ y < z) ∨ (z < y ∧ y < x) := by rfl
@[simp, grind =] theorem betweenOfLt_iff {W : Type*} [LT W] (x y z : W) :
    betweenOfLt x y z ↔ (x < y ∧ y < z) ∨ (z < y ∧ y < x) := by rfl

/-- Axioms `(L1)`--`(L4)` for a strict linear order without endpoints (`LOWE`). -/
structure IsLOWE {W : Type*} (lt : W → W → Prop) : Prop where
  l1 : ∀ x y : W, lt x y → ¬ lt y x
  l2 : ∀ x y z : W, lt x y → lt y z → lt x z
  l3 : ∀ x y : W, x ≠ y → lt x y ∨ lt y x
  l4 : ∀ x : W, ∃ y z : W, lt y x ∧ lt x z

@[simp, grind =] theorem isLOWE_iff {W : Type*} (lt : W → W → Prop) :
    IsLOWE lt ↔ (∀ x y : W, lt x y → ¬ lt y x) ∧ (∀ x y z : W, lt x y → lt y z → lt x z) ∧
      (∀ x y : W, x ≠ y → lt x y ∨ lt y x) ∧ (∀ x : W, ∃ y z : W, lt y x ∧ lt x z) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Axioms `(L1)`--`(L5)` for a dense strict linear order without endpoints (`DLOWE`). -/
structure IsDLOWE {W : Type*} (lt : W → W → Prop) : Prop extends IsLOWE lt where
  l5 : ∀ x y : W, lt x y → ∃ z : W, lt x z ∧ lt z y

@[simp, grind =] theorem isDLOWE_iff {W : Type*} (lt : W → W → Prop) :
    IsDLOWE lt ↔ IsLOWE lt ∧ (∀ x y : W, lt x y → ∃ z : W, lt x z ∧ lt z y) :=
  ⟨fun ⟨h, h5⟩ ↦ ⟨h, h5⟩, fun ⟨h, h5⟩ ↦ ⟨h, h5⟩⟩

theorem isLOWE_lt_iff {W : Type*} [LinearOrder W] :
    IsLOWE (· < · : W → W → Prop) ↔ NoMinOrder W ∧ NoMaxOrder W := by
  refine ⟨fun h ↦ ⟨⟨fun x ↦ let ⟨y, _, hyx, _⟩ := h.l4 x; ⟨y, hyx⟩⟩,
    ⟨fun x ↦ let ⟨_, z, _, hxz⟩ := h.l4 x; ⟨z, hxz⟩⟩⟩, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  refine ⟨fun _ _ ↦ lt_asymm, fun _ _ _ ↦ lt_trans, fun _ _ ↦ lt_or_gt_of_ne, fun x ↦ ?_⟩
  exact ⟨(hmin.exists_lt x).choose, (hmax.exists_gt x).choose,
    (hmin.exists_lt x).choose_spec, (hmax.exists_gt x).choose_spec⟩

theorem isDLOWE_lt_iff {W : Type*} [LinearOrder W] :
    IsDLOWE (· < · : W → W → Prop) ↔ NoMinOrder W ∧ NoMaxOrder W ∧ DenselyOrdered W := by
  rw [isDLOWE_iff, isLOWE_lt_iff]
  exact ⟨fun ⟨⟨hmin, hmax⟩, hd⟩ ↦ ⟨hmin, hmax, ⟨hd⟩⟩,
    fun ⟨hmin, hmax, hd⟩ ↦ ⟨⟨hmin, hmax⟩, hd.dense⟩⟩

/-- Any linear order without endpoints induces an `LBWE` frame. -/
theorem isLBWE_betweenOfLt {W : Type*} [LinearOrder W] [NoMinOrder W] [NoMaxOrder W] :
    IsLBWE (betweenOfLt : W → W → W → Prop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y z (⟨hxy, hyz⟩ | ⟨hzy, hyx⟩)
    · exact ⟨hxy.ne, (hxy.trans hyz).ne, hyz.ne⟩
    · exact ⟨hyx.ne', (hzy.trans hyx).ne', hzy.ne'⟩
  · rintro x y z (h1 | h1) <;> [exact Or.inr h1; exact Or.inl h1]
  · intro x y z h1 h2
    rcases h1 with ⟨hxy, hyz⟩ | ⟨hzy, hyx⟩ <;> rcases h2 with ⟨hxz, hzy'⟩ | ⟨hyz', hzx⟩
    · exact lt_asymm hyz hzy'
    · exact lt_asymm hxy (hyz.trans hzx)
    · exact lt_asymm hyx (hxz.trans hzy')
    · exact lt_asymm hzy hyz'
  · intro x y z u h1 h2
    rcases h1 with ⟨hxy, hyz⟩ | ⟨hzy, hyx⟩ <;> rcases h2 with ⟨hyz', hzu⟩ | ⟨huz, hzy'⟩
    · exact Or.inl ⟨hxy, hyz.trans hzu⟩
    · exact False.elim (lt_asymm hyz hzy')
    · exact False.elim (lt_asymm hyz' hzy)
    · exact Or.inr ⟨huz.trans hzy, hyx⟩
  · intro x y z u h1 h2
    rcases h1 with ⟨hxy, hyz⟩ | ⟨hzy, hyx⟩ <;> rcases h2 with ⟨hyu, huz⟩ | ⟨hzu, huy⟩
    · exact Or.inl ⟨hxy, hyu⟩
    · exact False.elim (lt_asymm hyz (hzu.trans huy))
    · exact False.elim (lt_asymm hzy (hyu.trans huz))
    · exact Or.inr ⟨huy, hyx⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    rcases lt_or_gt_of_ne hxy with hxy | hyx <;>
      rcases lt_or_gt_of_ne hxz with hxz | hzx <;>
      rcases lt_or_gt_of_ne hyz with hyz | hzy
    · exact Or.inl (Or.inl ⟨hxy, hyz⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨hxz, hzy⟩))
    · exact False.elim (lt_asymm hzx (hxy.trans hyz))
    · exact Or.inr (Or.inr (Or.inr ⟨hzx, hxy⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hyx, hxz⟩))
    · exact False.elim (lt_asymm hzy (hyx.trans hxz))
    · exact Or.inr (Or.inl (Or.inr ⟨hyz, hzx⟩))
    · exact Or.inl (Or.inr ⟨hzy, hyx⟩)
  · intro y
    obtain ⟨x, hx⟩ := exists_lt y
    obtain ⟨z, hz⟩ := exists_gt y
    exact ⟨x, z, Or.inl ⟨hx, hz⟩⟩

/-- Any dense linear order without endpoints induces a `DLBWE` frame. -/
theorem isDLBWE_betweenOfLt
    {W : Type*} [LinearOrder W] [NoMinOrder W] [NoMaxOrder W] [DenselyOrdered W] :
    IsDLBWE (betweenOfLt : W → W → W → Prop) := by
  refine ⟨isLBWE_betweenOfLt, fun x z hxz ↦ ?_⟩
  rcases lt_or_gt_of_ne hxz with hlt | hgt
  · obtain ⟨y, hxy, hyz⟩ := exists_between hlt
    exact ⟨y, Or.inl ⟨hxy, hyz⟩⟩
  · obtain ⟨y, hzy, hyx⟩ := exists_between hgt
    exact ⟨y, Or.inr ⟨hzy, hyx⟩⟩

private theorem isB9_betweenOfLt_of_exists_isLUB {W : Type*} [LinearOrder W]
    (hLUB : ∀ S : Set W, S.Nonempty → BddAbove S → ∃ u : W, IsLUB S u) :
    IsB9 (betweenOfLt : W → W → W → Prop) := by
  intro X Y ⟨w, hw⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨w, fun _ hx ↦ False.elim hx⟩
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨w, fun _ _ _ hy ↦ False.elim hy⟩
  rcases hw x₀ hx₀ y₀ hy₀ with ⟨hwx₀, hx₀y₀⟩ | ⟨hy₀x₀, hx₀w⟩
  · have hxy_lt : ∀ x ∈ X, ∀ y ∈ Y, x < y := by
      intro x hx y hy
      have hwx : w < x := by
        rcases hw x hx y₀ hy₀ with ⟨h1, _⟩ | ⟨hy₀x, hxw⟩
        · exact h1
        · exact False.elim (lt_asymm (hwx₀.trans hx₀y₀) (hy₀x.trans hxw))
      rcases hw x hx y hy with ⟨_, h2⟩ | ⟨_, hxw⟩
      · exact h2
      · exact False.elim (lt_asymm hwx hxw)
    obtain ⟨u, hu⟩ := hLUB X ⟨x₀, hx₀⟩ ⟨y₀, fun x hx ↦ (hxy_lt x hx y₀ hy₀).le⟩
    refine ⟨u, fun x hx y hy hxu hyu ↦ Or.inl ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_ne (hu.1 hx) hxu
    · exact lt_of_le_of_ne (hu.2 fun x' hx' ↦ (hxy_lt x' hx' y hy).le) hyu.symm
  · have hyx_lt : ∀ x ∈ X, ∀ y ∈ Y, y < x := by
      intro x hx y hy
      have hxw : x < w := by
        rcases hw x hx y₀ hy₀ with ⟨hwx, hxy₀⟩ | ⟨_, h2⟩
        · exact False.elim (lt_asymm (hy₀x₀.trans hx₀w) (hwx.trans hxy₀))
        · exact h2
      rcases hw x hx y hy with ⟨hwx, _⟩ | ⟨hyx, _⟩
      · exact False.elim (lt_asymm hwx hxw)
      · exact hyx
    obtain ⟨u, hu⟩ := hLUB Y ⟨y₀, hy₀⟩ ⟨x₀, fun y hy ↦ (hyx_lt x₀ hx₀ y hy).le⟩
    refine ⟨u, fun x hx y hy hxu hyu ↦ Or.inr ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_ne (hu.1 hy) hyu
    · exact lt_of_le_of_ne (hu.2 fun y' hy' ↦ (hyx_lt x hx y' hy').le) hxu.symm

/-- Every densely ordered conditionally complete linear order without endpoints induces a
`CDLBWE` frame. -/
theorem isCDLBWE_betweenOfLt {W : Type*} [ConditionallyCompleteLinearOrder W]
    [DenselyOrdered W] [NoMinOrder W] [NoMaxOrder W] :
    IsCDLBWE (betweenOfLt : W → W → W → Prop) :=
  ⟨isDLBWE_betweenOfLt,
    isB9_betweenOfLt_of_exists_isLUB fun _ hne hbdd ↦ ⟨sSup _, isLUB_csSup hne hbdd⟩⟩

/-- The real line with `betweenOfLt` is an `SCDLBWE` frame. -/
theorem isSCDLBWE_real : IsSCDLBWE (betweenOfLt : ℝ → ℝ → ℝ → Prop) := by
  refine ⟨isCDLBWE_betweenOfLt, Set.range ((↑) : ℚ → ℝ), Set.countable_range _, ?_⟩
  intro x z hxz
  rcases lt_or_gt_of_ne hxz with hlt | hgt
  · obtain ⟨q, hxq, hqz⟩ := exists_rat_btwn hlt
    exact ⟨q, ⟨q, rfl⟩, Or.inl ⟨hxq, hqz⟩⟩
  · obtain ⟨q, hzq, hqx⟩ := exists_rat_btwn hgt
    exact ⟨q, ⟨q, rfl⟩, Or.inr ⟨hzq, hqx⟩⟩

/-! ### Negative and erratum witnesses for continuity -/

private lemma two_dvd_of_sq_eq_two_mul {a b : ℕ} (h : a ^ 2 = 2 * b ^ 2) : 2 ∣ a := by
  have hmod := congrArg (· % 2) h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · exact Nat.dvd_of_mod_eq_zero ha
  · exfalso
    have hsq : a ^ 2 % 2 = 1 := by simp [pow_two, Nat.mul_mod, ha]
    have hr : 2 * b ^ 2 % 2 = 0 := by omega
    omega

private theorem rat_sq_ne_two (u : ℚ) : u ^ 2 ≠ 2 := by
  intro h
  have hnum : u.num ^ 2 = 2 * (u.den : ℤ) ^ 2 := by
    have hdenq : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    have hq2 : (u.num : ℚ) ^ 2 = 2 * (u.den : ℚ) ^ 2 := by
      calc
        (u.num : ℚ) ^ 2 = ((u.num : ℚ) / u.den) ^ 2 * (u.den : ℚ) ^ 2 := by field_simp [hdenq]
        _ = 2 * (u.den : ℚ) ^ 2 := by rw [Rat.num_div_den u, h]
    exact_mod_cast hq2
  have hnat : u.num.natAbs ^ 2 = 2 * u.den ^ 2 := by zify; simpa [sq_abs] using hnum
  obtain ⟨k, hk⟩ := two_dvd_of_sq_eq_two_mul hnat
  have hnat2 : u.den ^ 2 = 2 * k ^ 2 := by
    have hmul : 2 * (2 * k ^ 2) = 2 * u.den ^ 2 := by
      calc
        2 * (2 * k ^ 2) = (2 * k) ^ 2 := by ring
        _ = 2 * u.den ^ 2 := by rw [← hk, hnat]
    omega
  have hgcd : 2 ∣ Nat.gcd u.num.natAbs u.den :=
    Nat.dvd_gcd (hk ▸ dvd_mul_right 2 k) (two_dvd_of_sq_eq_two_mul hnat2)
  rw [u.reduced] at hgcd
  omega

/-- The rationals fail the repaired Dedekind continuity axiom `IsB9`. -/
theorem not_isB9_rat : ¬ IsB9 (betweenOfLt : ℚ → ℚ → ℚ → Prop) := by
  intro h9
  let X : Set ℚ := {x | 0 < x ∧ x ^ 2 < 2}
  let Y : Set ℚ := {y | 0 < y ∧ 2 < y ^ 2}
  obtain ⟨u, hu⟩ := h9 X Y
    ⟨0, fun x hx y hy ↦ Or.inl ⟨hx.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩⟩
  by_cases hu_pos : 0 < u
  · rcases lt_or_gt_of_ne (rat_sq_ne_two u) with hlt2 | hgt2
    · have hu_lt2 : u < 2 := by nlinarith
      let t : ℚ := (2 - u ^ 2) / 5
      have ht_pos : 0 < t := by dsimp [t]; linarith
      have ht_lt1 : t < 1 := by dsimp [t]; nlinarith
      let x : ℚ := u + t
      have hxX : x ∈ X := ⟨by linarith, by dsimp [x, t]; nlinarith⟩
      have hux : u < x := by dsimp [x]; linarith
      have hx2 : x < 2 := by nlinarith [hxX.1, hxX.2]
      rcases hu x hxX 2 ⟨by norm_num, by norm_num⟩ hux.ne' (hux.trans hx2).ne' with
        ⟨h1, _⟩ | ⟨h2, _⟩
      · exact lt_asymm hux h1
      · exact lt_asymm (hux.trans hx2) h2
    · let y : ℚ := (u + 2 / u) / 2
      have hy_pos : 0 < y := by dsimp [y]; positivity
      have hy_lt : y < u := by
        dsimp [y]
        rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 2)]
        have : 2 / u < u := (div_lt_iff₀ hu_pos).2 (by nlinarith)
        linarith
      have hy_sq : 2 < y ^ 2 := by
        have hpos : 0 < (u ^ 2 - 2) ^ 2 / (4 * u ^ 2) := by positivity
        have heq : y ^ 2 - 2 = (u ^ 2 - 2) ^ 2 / (4 * u ^ 2) := by
          dsimp [y]; field_simp [hu_pos.ne']; ring
        linarith
      have h1y : (1 : ℚ) < y := by nlinarith
      rcases hu 1 ⟨by norm_num, by norm_num⟩ y ⟨hy_pos, hy_sq⟩
          (h1y.trans hy_lt).ne hy_lt.ne with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact lt_asymm hy_lt h1
      · exact lt_asymm (h1y.trans hy_lt) h2
  · have hu1 : u < 1 := by linarith
    rcases hu 1 ⟨by norm_num, by norm_num⟩ 2 ⟨by norm_num, by norm_num⟩
        hu1.ne' (by linarith) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact lt_asymm hu1 h1
    · linarith

/-- Every nonempty `LBWE` frame refutes the unguarded literal `IsB9Literal` axiom. -/
theorem not_isB9Literal_of_isLBWE
    {W : Type*} [Nonempty W] {B : W → W → W → Prop} (h : IsLBWE B) : ¬ IsB9Literal B := by
  intro hlit
  obtain ⟨x₀⟩ := ‹Nonempty W›
  obtain ⟨w, z, hwz⟩ := h.unbounded x₀
  obtain ⟨u, hu⟩ := hlit {x₀} {y | B w x₀ y}
    ⟨w, fun x hx y hy ↦ (Set.mem_singleton_iff.1 hx) ▸ hy⟩
  have huY : B w x₀ u := h.innerTrans hwz (hu x₀ rfl z hwz)
  exact (h.distinct (hu x₀ rfl u huY)).2.2 rfl

/-- Every nonempty `DLBWE` frame refutes the unguarded literal `IsB9Literal` axiom. -/
theorem not_isB9Literal_of_isDLBWE
    {W : Type*} [Nonempty W] {B : W → W → W → Prop} (h : IsDLBWE B) : ¬ IsB9Literal B :=
  not_isB9Literal_of_isLBWE h.toIsLBWE

/-- The real line refutes the unguarded literal `IsB9Literal` axiom. -/
theorem not_isB9Literal_real : ¬ IsB9Literal (betweenOfLt : ℝ → ℝ → ℝ → Prop) :=
  not_isB9Literal_of_isDLBWE isSCDLBWE_real.toIsCDLBWE.toIsDLBWE

/-! ### Borsuk--Szmielew reverse bridge -/

section ReverseBridge

variable {W : Type*} {B : W → W → W → Prop}

private def bsLt (B : W → W → W → Prop) (o r x y : W) : Prop :=
  (B x o r ∧ B y o r ∧ B x y o) ∨
  (B x o r ∧ ¬ B y o r) ∨
  (x = o ∧ y ≠ o ∧ ¬ B y o r) ∨
  (x ≠ o ∧ ¬ B x o r ∧ y ≠ o ∧ ¬ B y o r ∧ B o x y)

private lemma bsPos_iff_cases (h : IsLBWE B) {o r x : W} (hor : o ≠ r) :
    (x ≠ o ∧ ¬ B x o r) ↔ x = r ∨ B o x r ∨ B o r x := by
  constructor
  · rintro ⟨hxo, hn⟩
    by_cases hxr : x = r
    · exact Or.inl hxr
    · rcases h.linear ⟨hxo, hxr, hor⟩ with h1 | h1 | h1
      · exact False.elim (hn h1)
      · exact Or.inr (Or.inr (h.symm h1))
      · exact Or.inr (Or.inl h1)
  · rintro (rfl | h1 | h1)
    · exact ⟨hor.symm, fun hrr ↦ (h.distinct hrr).2.1 rfl⟩
    · exact ⟨(h.distinct h1).1.symm, fun hn ↦ h.asym (h.symm h1) (h.symm hn)⟩
    · exact ⟨(h.distinct h1).2.1.symm, fun hn ↦ h.asym (h.symm h1) hn⟩

private lemma bs_neg_pos_between (h : IsLBWE B) {o r x y : W} (hor : o ≠ r)
    (hx : B x o r) (hy : y ≠ o ∧ ¬ B y o r) : B x o y := by
  rcases (bsPos_iff_cases h hor).1 hy with rfl | hyr | hry
  · exact hx
  · exact h.innerTrans hx hyr
  · exact h.outerTrans hx hry

private lemma bs_pos_trichotomy (h : IsLBWE B) {o r x y : W} (hor : o ≠ r)
    (hx : x ≠ o ∧ ¬ B x o r) (hy : y ≠ o ∧ ¬ B y o r) :
    x = y ∨ B o x y ∨ B o y x := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · rcases (bsPos_iff_cases h hor).1 hx with rfl | hxr | hrx <;>
      rcases (bsPos_iff_cases h hor).1 hy with rfl | hyr | hry
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hyr)
    · exact Or.inr (Or.inl hry)
    · exact Or.inr (Or.inl hxr)
    · exact h.proj_left hxr hyr
    · exact Or.inr (Or.inl (h.symm (h.b5_prime (h.symm hry) (h.symm hxr))))
    · exact Or.inr (Or.inr hrx)
    · exact Or.inr (Or.inr (h.symm (h.b5_prime (h.symm hrx) (h.symm hyr))))
    · rcases h.proj_right hrx hry with hxy' | hyx | hxy'
      · exact Or.inl hxy'
      · exact Or.inr (Or.inr (h.b5_prime hrx hyx))
      · exact Or.inr (Or.inl (h.b5_prime hry hxy'))

private lemma bs_neg_trichotomy (h : IsLBWE B) {o r x y : W}
    (hx : B x o r) (hy : B y o r) : x = y ∨ B x y o ∨ B y x o := by
  rcases h.proj_right (h.symm hx) (h.symm hy) with hxy | hyx | hxy
  · exact Or.inl hxy
  · exact Or.inr (Or.inl (h.symm hyx))
  · exact Or.inr (Or.inr (h.symm hxy))

private lemma bsLt_irrefl (h : IsLBWE B) {o r : W} (x : W) : ¬ bsLt B o r x x := by
  rintro (⟨_, _, hxx⟩ | ⟨hx, hnx⟩ | ⟨rfl, hne, _⟩ | ⟨_, _, _, _, hxx⟩)
  · exact (h.distinct hxx).1 rfl
  · exact hnx hx
  · exact hne rfl
  · exact (h.distinct hxx).2.2 rfl

private lemma bsLt_trans (h : IsLBWE B) {o r x y z : W}
    (hxy : bsLt B o r x y) (hyz : bsLt B o r y z) : bsLt B o r x z := by
  rcases hxy with ⟨hx, hy, hxy⟩ | ⟨hx, hny⟩ | ⟨rfl, hyne, hny⟩ | ⟨hxne, hnx, hyne, hny, hxy⟩
  · rcases hyz with ⟨_, hz, hyz⟩ | ⟨_, hnz⟩ | ⟨rfl, _, _⟩ | ⟨_, hny', _, _, _⟩
    · exact Or.inl ⟨hx, hz, h.b5_prime hxy hyz⟩
    · exact Or.inr (Or.inl ⟨hx, hnz⟩)
    · exact False.elim ((h.distinct hy).1 rfl)
    · exact False.elim (hny' hy)
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨rfl, _, hnz⟩ | ⟨_, _, _, hnz, _⟩
    · exact False.elim (hny hy')
    · exact False.elim (hny hy')
    · exact Or.inr (Or.inl ⟨hx, hnz⟩)
    · exact Or.inr (Or.inl ⟨hx, hnz⟩)
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _, hnz, _⟩
    · exact False.elim (hny hy')
    · exact False.elim (hny hy')
    · exact False.elim (hyne rfl)
    · rename_i hzne _
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hzne, hnz⟩))
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, hzne, hnz, hyz⟩
    · exact False.elim (hny hy')
    · exact False.elim (hny hy')
    · exact False.elim (hyne rfl)
    · exact Or.inr (Or.inr (Or.inr
        ⟨hxne, hnx, hzne, hnz, h.symm (h.b5_prime (h.symm hyz) (h.symm hxy))⟩))

private lemma bsLt_trichotomous (h : IsLBWE B) {o r : W} (hor : o ≠ r) (x y : W) :
    bsLt B o r x y ∨ x = y ∨ bsLt B o r y x := by
  by_cases hx : B x o r <;> by_cases hy : B y o r
  · rcases bs_neg_trichotomy h hx hy with hxy | hxy | hyx
    · exact Or.inr (Or.inl hxy)
    · exact Or.inl (Or.inl ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, hyx⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hx, hy⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hx⟩)))
  · by_cases hxo : x = o <;> by_cases hyo : y = o
    · exact Or.inr (Or.inl (hxo.trans hyo.symm))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hxo, hyo, hy⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hyo, hxo, hx⟩))))
    · rcases bs_pos_trichotomy h hor ⟨hxo, hx⟩ ⟨hyo, hy⟩ with hxy | hxy | hyx
      · exact Or.inr (Or.inl hxy)
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hxo, hx, hyo, hy, hxy⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyo, hy, hxo, hx, hyx⟩))))

private lemma bsLt_lt_between (h : IsLBWE B) {o r x y z : W} (hor : o ≠ r)
    (hxy : bsLt B o r x y) (hyz : bsLt B o r y z) : B x y z := by
  rcases hxy with ⟨hx, hy, hxy⟩ | ⟨hx, hny⟩ | ⟨rfl, hyne, hny⟩ | ⟨hxne, hnx, hyne, hny, hxy⟩
  · rcases hyz with ⟨_, _, hyz⟩ | ⟨_, hnz⟩ | ⟨rfl, _, _⟩ | ⟨_, hny', _, _, _⟩
    · exact h.innerTrans hxy hyz
    · by_cases hzo : z = o
      · subst hzo; exact hxy
      · exact h.outerTrans hxy (bs_neg_pos_between h hor hy ⟨hzo, hnz⟩)
    · exact False.elim ((h.distinct hy).1 rfl)
    · exact False.elim (hny' hy)
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨rfl, hzne, hnz⟩ | ⟨hyne', hny', _, _, hyz⟩
    · exact False.elim (hny hy')
    · exact False.elim (hny hy')
    · exact bs_neg_pos_between h hor hx ⟨hzne, hnz⟩
    · exact h.b4_prime (bs_neg_pos_between h hor hx ⟨hyne', hny'⟩) hyz
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _, _, hyz⟩
    · exact False.elim (hny hy')
    · exact False.elim (hny hy')
    · exact False.elim (hyne rfl)
    · exact hyz
  · rcases hyz with ⟨hy', _, _⟩ | ⟨hy', _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _, _, hyz⟩
    · exact False.elim (hny hy')
    · exact False.elim (hny hy')
    · exact False.elim (hyne rfl)
    · exact h.symm (h.innerTrans (h.symm hyz) (h.symm hxy))

/-- Borsuk--Szmielew representation theorem for `LBWE`: every nonempty `LBWE` arises from a
strict linear order without endpoints. -/
theorem exists_linearOrder_of_isLBWE {W : Type*} [Nonempty W]
    {B : W → W → W → Prop} (h : IsLBWE B) :
    ∃ (_ : LinearOrder W), NoMinOrder W ∧ NoMaxOrder W ∧
      ∀ x y z : W, betweenOfLt x y z ↔ B x y z := by
  classical
  obtain ⟨o⟩ := ‹Nonempty W›
  obtain ⟨a, _, hab⟩ := h.unbounded o
  have hoa : o ≠ a := (h.distinct hab).1.symm
  have _ : IsStrictTotalOrder W (bsLt B o a) :=
    { irrefl := bsLt_irrefl h
      trans := fun _ _ _ ↦ bsLt_trans h
      trichotomous := fun x y h1 h2 ↦
        ((bsLt_trichotomous h hoa x y).resolve_left h1).resolve_right h2 }
  let ord : LinearOrder W := linearOrderOfSTO (bsLt B o a)
  have hdirR : ∀ {x y z : W}, bsLt B o a x y → B x y z → bsLt B o a y z := by
    intro x y z hxy hB
    obtain ⟨_, hxz, hyz⟩ := h.distinct hB
    rcases bsLt_trichotomous h hoa y z with h1 | h1 | h1
    · exact h1
    · exact False.elim (hyz h1)
    · exfalso
      rcases bsLt_trichotomous h hoa x z with h2 | h2 | h2
      · exact h.asym hB (bsLt_lt_between h hoa h2 h1)
      · exact hxz h2
      · exact h.asym (h.symm hB) (bsLt_lt_between h hoa h2 hxy)
  have hdirL : ∀ {x y z : W}, bsLt B o a y x → B x y z → bsLt B o a z y := by
    intro x y z hyx hB
    obtain ⟨_, hxz, hyz⟩ := h.distinct hB
    rcases bsLt_trichotomous h hoa z y with h1 | h1 | h1
    · exact h1
    · exact False.elim (hyz h1.symm)
    · exfalso
      rcases bsLt_trichotomous h hoa z x with h2 | h2 | h2
      · exact h.asym hB (h.symm (bsLt_lt_between h hoa h1 h2))
      · exact hxz h2.symm
      · exact h.asym (h.symm hB) (h.symm (bsLt_lt_between h hoa hyx h2))
  have hbetween : ∀ x y z : W, @betweenOfLt W ord.toLT x y z ↔ B x y z := by
    intro x y z
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact bsLt_lt_between h hoa h1 h2
      · exact h.symm (bsLt_lt_between h hoa h1 h2)
    · intro hB
      obtain ⟨hxy_ne, _, _⟩ := h.distinct hB
      rcases bsLt_trichotomous h hoa x y with hxy | hxy | hyx
      · exact Or.inl ⟨hxy, hdirR hxy hB⟩
      · exact False.elim (hxy_ne hxy)
      · exact Or.inr ⟨hdirL hyx hB, hyx⟩
  have hmin : @NoMinOrder W ord.toLT := ⟨fun y ↦ by
    obtain ⟨x, z, hxz⟩ := h.unbounded y
    rcases (hbetween x y z).2 hxz with ⟨hxy, _⟩ | ⟨hzy, _⟩
    · exact ⟨x, hxy⟩
    · exact ⟨z, hzy⟩⟩
  have hmax : @NoMaxOrder W ord.toLT := ⟨fun y ↦ by
    obtain ⟨x, z, hxz⟩ := h.unbounded y
    rcases (hbetween x y z).2 hxz with ⟨_, hyz⟩ | ⟨_, hyx⟩
    · exact ⟨z, hyz⟩
    · exact ⟨x, hyx⟩⟩
  exact ⟨ord, hmin, hmax, hbetween⟩

/-- Borsuk--Szmielew representation theorem for `DLBWE`. -/
theorem exists_linearOrder_of_isDLBWE {W : Type*} [Nonempty W]
    {B : W → W → W → Prop} (h : IsDLBWE B) :
    ∃ (_ : LinearOrder W), DenselyOrdered W ∧ NoMinOrder W ∧ NoMaxOrder W ∧
      ∀ x y z : W, betweenOfLt x y z ↔ B x y z := by
  obtain ⟨ord, hmin, hmax, hB⟩ := exists_linearOrder_of_isLBWE h.toIsLBWE
  refine ⟨ord, ⟨fun a b hab ↦ ?_⟩, hmin, hmax, hB⟩
  obtain ⟨y, hy⟩ := h.b8 a b hab.ne
  rcases (hB a y b).2 hy with ⟨hay, hyb⟩ | ⟨hby, hya⟩
  · exact ⟨y, hay, hyb⟩
  · exact False.elim (lt_asymm hab (hby.trans hya))

/-- Borsuk--Szmielew representation theorem for `CDLBWE`. -/
theorem exists_linearOrder_of_isCDLBWE {W : Type*} [Nonempty W]
    {B : W → W → W → Prop} (h : IsCDLBWE B) :
    ∃ (_ : ConditionallyCompleteLinearOrder W), DenselyOrdered W ∧ NoMinOrder W ∧ NoMaxOrder W ∧
      ∀ x y z : W, betweenOfLt x y z ↔ B x y z := by
  classical
  obtain ⟨ord, hd, hmin, hmax, hB⟩ := exists_linearOrder_of_isDLBWE h.toIsDLBWE
  have hLUB : ∀ S : Set W, S.Nonempty → BddAbove S → ∃ u : W, IsLUB S u := by
    intro S ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
    obtain ⟨w, hwx₀⟩ := hmin.exists_lt x₀
    obtain ⟨y₁, hy₀y₁⟩ := hmax.exists_gt y₀
    let X : Set W := {x ∈ S | x₀ ≤ x}
    let Y : Set W := {y : W | ∀ x ∈ S, x < y}
    have hX₀ : x₀ ∈ X := ⟨hx₀, le_rfl⟩
    have hY₁ : y₁ ∈ Y := fun x hx ↦ lt_of_le_of_lt (hy₀ hx) hy₀y₁
    have hwXY : ∃ w₀ : W, ∀ x ∈ X, ∀ y ∈ Y, B w₀ x y :=
      ⟨w, fun x hx y hy ↦ (hB w x y).1 (Or.inl ⟨lt_of_lt_of_le hwx₀ hx.2, hy x hx.1⟩)⟩
    obtain ⟨u, hu⟩ := h.b9 X Y hwXY
    refine ⟨u, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · have hx₀u : x₀ ≤ u := by
        by_contra hlt
        have hux₀ : u < x₀ := lt_of_not_ge hlt
        have hy₁u : y₁ ≠ u := (lt_of_lt_of_le hux₀ (le_trans (hy₀ hx₀) hy₀y₁.le)).ne'
        rcases (hB x₀ u y₁).2 (hu x₀ hX₀ y₁ hY₁ hux₀.ne' hy₁u) with ⟨hx₀u, _⟩ | ⟨hy₁u', _⟩
        · exact lt_asymm hux₀ hx₀u
        · exact lt_asymm (lt_of_le_of_lt (hy₀ hx₀) hy₀y₁) (hy₁u'.trans hux₀)
      by_cases hxx₀ : x₀ ≤ x
      · by_contra hlt
        have hux : u < x := lt_of_not_ge hlt
        have hy₁u : y₁ ≠ u := (hux.trans (hY₁ x hx)).ne'
        rcases (hB x u y₁).2 (hu x ⟨hx, hxx₀⟩ y₁ hY₁ hux.ne' hy₁u) with ⟨hxu, _⟩ | ⟨hy₁u', _⟩
        · exact lt_asymm hux hxu
        · exact lt_asymm (hY₁ x hx) (hy₁u'.trans hux)
      · exact le_trans (le_of_not_ge hxx₀) hx₀u
    · by_contra hlt
      have hbu : b < u := lt_of_not_ge hlt
      obtain ⟨y, hby, hyu⟩ := exists_between hbu
      have hyY : y ∈ Y := fun x hx ↦ lt_of_le_of_lt (hb hx) hby
      have hx₀u : x₀ ≠ u := (lt_of_le_of_lt (hb hx₀) hbu).ne
      rcases (hB x₀ u y).2 (hu x₀ hX₀ y hyY hx₀u hyu.ne) with ⟨_, huy⟩ | ⟨_, hux₀⟩
      · exact lt_asymm hyu huy
      · exact lt_asymm (lt_of_le_of_lt (hb hx₀) hbu) hux₀
  let supInst : SupSet W :=
    ⟨fun S ↦ if hS : S.Nonempty ∧ BddAbove S then Classical.choose (hLUB S hS.1 hS.2)
      else Classical.arbitrary W⟩
  have hSup : ∀ s : Set W, BddAbove s → s.Nonempty → IsLUB s (sSup s) := by
    intro s hb hn
    change IsLUB s (if hS : s.Nonempty ∧ BddAbove s then Classical.choose (hLUB s hS.1 hS.2)
      else Classical.arbitrary W)
    split_ifs with hS
    · exact Classical.choose_spec (hLUB s hn hb)
    · exact False.elim (hS ⟨hn, hb⟩)
  let ccl : ConditionallyCompleteLattice W := conditionallyCompleteLatticeOfLatticeOfsSup W hSup
  let cclo : ConditionallyCompleteLinearOrder W :=
    { ccl with
      le_total := ord.le_total
      toDecidableLE := ord.toDecidableLE
      toDecidableEq := ord.toDecidableEq
      toDecidableLT := ord.toDecidableLT
      compare := ord.compare
      compare_eq_compareOfLessAndEq := ord.compare_eq_compareOfLessAndEq
      csSup_of_not_bddAbove := fun s hs ↦ by
        change (if hS : s.Nonempty ∧ BddAbove s then _ else Classical.arbitrary W) =
          (if hS : (∅ : Set W).Nonempty ∧ BddAbove (∅ : Set W) then _ else Classical.arbitrary W)
        split_ifs with h1 h2 h2
        · exact False.elim (hs h1.2)
        · exact False.elim (hs h1.2)
        · exact False.elim (h2.1.ne_empty rfl)
        · rfl
      csInf_of_not_bddBelow := fun s hs ↦ by
        have hlb : lowerBounds s = ∅ := by ext x; exact ⟨fun hx ↦ hs ⟨x, hx⟩, False.elim⟩
        have hnb : ¬ BddAbove (lowerBounds (∅ : Set W)) := by
          rintro ⟨u, hu⟩
          obtain ⟨v, huv⟩ := hmax.exists_gt u
          exact absurd huv (not_lt_of_ge (hu (show v ∈ lowerBounds (∅ : Set W) from
            fun _ hx ↦ False.elim hx)))
        change sSup (lowerBounds s) = sSup (lowerBounds (∅ : Set W))
        rw [hlb]
        change (if hS : (∅ : Set W).Nonempty ∧ BddAbove (∅ : Set W) then _
          else Classical.arbitrary W) =
          (if hS : (lowerBounds (∅ : Set W)).Nonempty ∧ BddAbove (lowerBounds (∅ : Set W)) then _
            else Classical.arbitrary W)
        split_ifs with h1 h2 h2
        · exact False.elim (h1.1.ne_empty rfl)
        · exact False.elim (h1.1.ne_empty rfl)
        · exact False.elim (hnb h2.2)
        · rfl }
  exact ⟨cclo, hd, hmin, hmax, hB⟩

end ReverseBridge

/-! ### Categoricity of countable `DLBWE` and separable `CDLBWE` -/

/-- Any countable nonempty `DLBWE` is isomorphic to `(ℚ, betweenOfLt)`. -/
theorem exists_equiv_rat_of_countable_isDLBWE {W : Type*} [Countable W] [Nonempty W]
    {B : W → W → W → Prop} (h : IsDLBWE B) :
    ∃ e : W ≃ ℚ, ∀ x y z : W, B x y z ↔ betweenOfLt (e x) (e y) (e z) := by
  obtain ⟨ord, hd, hmin, hmax, hB⟩ := exists_linearOrder_of_isDLBWE h
  obtain ⟨e⟩ := Order.iso_of_countable_dense W ℚ
  refine ⟨e.toEquiv, fun x y z ↦ ?_⟩
  rw [← hB x y z]
  change betweenOfLt x y z ↔ betweenOfLt (e x) (e y) (e z)
  simp only [betweenOfLt_iff, e.lt_iff_lt]

/-- Any nonempty separable `CDLBWE` is isomorphic to `(ℝ, betweenOfLt)`. -/
theorem exists_equiv_real_of_isSCDLBWE {W : Type*} [Nonempty W]
    {B : W → W → W → Prop} (h : IsSCDLBWE B) :
    ∃ e : W ≃ ℝ, ∀ x y z : W, B x y z ↔ betweenOfLt (e x) (e y) (e z) := by
  obtain ⟨cclo, hd, hmin, hmax, hB⟩ := exists_linearOrder_of_isCDLBWE h.toIsCDLBWE
  obtain ⟨D, hDc, hDd⟩ := h.separable
  have hD_lt : ∀ {a b : W}, a < b → ∃ d : D, a < (d : W) ∧ (d : W) < b := by
    intro a b hab
    obtain ⟨y, hyD, hy⟩ := hDd hab.ne
    rcases (hB a y b).2 hy with ⟨hay, hyb⟩ | ⟨hby, hya⟩
    · exact ⟨⟨y, hyD⟩, hay, hyb⟩
    · exact False.elim (lt_asymm hab (hby.trans hya))
  have _ : Countable D := hDc.to_subtype
  have _ : Nonempty D := by
    obtain ⟨x⟩ := ‹Nonempty W›
    obtain ⟨z, hxz⟩ := hmax.exists_gt x
    exact let ⟨d, _⟩ := hD_lt hxz; ⟨d⟩
  have _ : DenselyOrdered D := ⟨fun _ _ hab ↦ let ⟨d, h1, h2⟩ := hD_lt hab; ⟨d, h1, h2⟩⟩
  have _ : NoMinOrder D := ⟨fun a ↦
    let ⟨_, hwa⟩ := hmin.exists_lt (a : W); let ⟨d, _, hda⟩ := hD_lt hwa; ⟨d, hda⟩⟩
  have _ : NoMaxOrder D := ⟨fun a ↦
    let ⟨_, haz⟩ := hmax.exists_gt (a : W); let ⟨d, had, _⟩ := hD_lt haz; ⟨d, had⟩⟩
  obtain ⟨φ⟩ := Order.iso_of_countable_dense D ℚ
  let L : W → Set ℝ := fun w ↦ { r : ℝ | ∃ d : D, (d : W) < w ∧ (φ d : ℝ) = r }
  let f : W → ℝ := fun w ↦ sSup (L w)
  have hL_ne : ∀ w : W, (L w).Nonempty := fun w ↦
    let ⟨_, huw⟩ := hmin.exists_lt w; let ⟨d, _, hdw⟩ := hD_lt huw; ⟨φ d, d, hdw, rfl⟩
  have hL_bdd : ∀ w : W, BddAbove (L w) := by
    intro w
    obtain ⟨v, hwv⟩ := hmax.exists_gt w
    obtain ⟨d₁, hwd₁, _⟩ := hD_lt hwv
    refine ⟨φ d₁, ?_⟩
    rintro _ ⟨d, hdw, rfl⟩
    exact Rat.cast_le.mpr (φ.le_iff_le.mpr (Subtype.coe_le_coe.mp (hdw.trans hwd₁).le))
  have hf_strict : StrictMono f := by
    intro w₁ w₂ hw
    obtain ⟨d₁, hw₁d₁, hd₁w₂⟩ := hD_lt hw
    obtain ⟨d₂, hd₁d₂, hd₂w₂⟩ := hD_lt hd₁w₂
    have hle1 : f w₁ ≤ (φ d₁ : ℝ) := csSup_le (hL_ne w₁) <| by
      rintro _ ⟨d, hdw, rfl⟩
      exact Rat.cast_le.mpr (φ.le_iff_le.mpr (Subtype.coe_le_coe.mp (hdw.trans hw₁d₁).le))
    have hlt12 : (φ d₁ : ℝ) < (φ d₂ : ℝ) :=
      Rat.cast_lt.mpr (φ.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp hd₁d₂))
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt12 (le_csSup (hL_bdd w₂) ⟨d₂, hd₂w₂, rfl⟩))
  have hf_surj : Function.Surjective f := by
    intro r
    let A : Set W := { w : W | ∃ d : D, w = d ∧ (φ d : ℝ) < r }
    obtain ⟨q₁, _, hq₁r⟩ := exists_rat_btwn (sub_one_lt r)
    obtain ⟨q₂, hrq₂, _⟩ := exists_rat_btwn (lt_add_one r)
    have hAne : A.Nonempty := ⟨(φ.symm q₁ : W), φ.symm q₁, rfl, by simpa using hq₁r⟩
    have hAbdd : BddAbove A := ⟨(φ.symm q₂ : W), by
      rintro _ ⟨d, rfl, hdr⟩
      exact Subtype.coe_le_coe.mpr (φ.le_symm_apply.mpr (Rat.cast_lt.mp (hdr.trans hrq₂)).le)⟩
    let w₀ : W := sSup A
    refine ⟨w₀, ?_⟩
    rcases lt_trichotomy (f w₀) r with hlt | heq | hgt
    · obtain ⟨q, hfq, hqr⟩ := exists_rat_btwn hlt
      obtain ⟨q', hqq', hq'r⟩ := exists_rat_btwn hqr
      let d := φ.symm q; let d' := φ.symm q'
      have hd'w₀ : (d' : W) ≤ w₀ := le_csSup hAbdd ⟨d', rfl, by simpa [d'] using hq'r⟩
      have hdw₀ : (d : W) < w₀ :=
        lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (φ.symm.lt_iff_lt.mpr (Rat.cast_lt.mp hqq'))) hd'w₀
      have hqf : (q : ℝ) ≤ f w₀ := le_csSup (hL_bdd w₀) ⟨d, hdw₀, by simp [d]⟩
      exact False.elim (lt_irrefl _ (lt_of_lt_of_le hfq hqf))
    · exact heq
    · obtain ⟨_, ⟨d, hdw₀, rfl⟩, hrd⟩ := exists_lt_of_lt_csSup (hL_ne w₀) hgt
      have hdw₀_le : w₀ ≤ (d : W) := csSup_le hAne <| by
        rintro _ ⟨d', rfl, hd'r⟩
        exact Subtype.coe_le_coe.mpr (φ.le_iff_le.mp (Rat.cast_lt.mp (hd'r.trans hrd)).le)
      exact False.elim (lt_irrefl _ (lt_of_lt_of_le hdw₀ hdw₀_le))
  let Φ : W ≃o ℝ := hf_strict.orderIsoOfSurjective f hf_surj
  refine ⟨Φ.toEquiv, fun x y z ↦ ?_⟩
  rw [← hB x y z]
  change betweenOfLt x y z ↔ betweenOfLt (Φ x) (Φ y) (Φ z)
  simp only [betweenOfLt_iff, Φ.lt_iff_lt]

/-! ### Lexicographic product separating `CDLBWE` and `SCDLBWE` -/

/-- The lexicographic product `ℝ ×ₗ [0, 1]`, complete and dense without endpoints, yet
non-separable. -/
abbrev LexRealUnit : Type := ℝ ×ₗ Set.Icc (0 : ℝ) 1

theorem isCDLBWE_lexRealUnit :
    IsCDLBWE (betweenOfLt : LexRealUnit → LexRealUnit → LexRealUnit → Prop) := by
  have _ : NoMinOrder LexRealUnit := ⟨fun p ↦
    ⟨toLex ((ofLex p).1 - 1, (ofLex p).2), Prod.Lex.lt_iff.2 (Or.inl (sub_one_lt _))⟩⟩
  have _ : NoMaxOrder LexRealUnit := ⟨fun p ↦
    ⟨toLex ((ofLex p).1 + 1, (ofLex p).2), Prod.Lex.lt_iff.2 (Or.inl (lt_add_one _))⟩⟩
  have _ : DenselyOrdered LexRealUnit := ⟨fun a b hab ↦ by
    rcases Prod.Lex.lt_iff.1 hab with h1 | ⟨h1, h2⟩
    · obtain ⟨m, ham, hmb⟩ := exists_between h1
      exact ⟨toLex (m, ⟨0, le_rfl, zero_le_one⟩),
        Prod.Lex.lt_iff.2 (Or.inl ham), Prod.Lex.lt_iff.2 (Or.inl hmb)⟩
    · obtain ⟨m, ham, hmb⟩ := exists_between (Subtype.coe_lt_coe.mpr h2)
      have hm : m ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(ofLex a).2.2.1.trans ham.le, hmb.le.trans (ofLex b).2.2.2⟩
      exact ⟨toLex ((ofLex a).1, ⟨m, hm⟩),
        Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, Subtype.coe_lt_coe.mp ham⟩),
        Prod.Lex.lt_iff.2 (Or.inr ⟨h1, Subtype.coe_lt_coe.mp hmb⟩)⟩⟩
  refine ⟨isDLBWE_betweenOfLt, isB9_betweenOfLt_of_exists_isLUB fun S ⟨p₀, hp₀⟩ ⟨q₀, hq₀⟩ ↦ ?_⟩
  let X : Set ℝ := (fun p : LexRealUnit ↦ (ofLex p).1) '' S
  have hXlub : IsLUB X (sSup X) := Real.isLUB_sSup ⟨(ofLex p₀).1, p₀, hp₀, rfl⟩
    ⟨(ofLex q₀).1, by rintro _ ⟨p, hp, rfl⟩; exact Prod.Lex.monotone_fst _ _ (hq₀ hp)⟩
  let x₀ : ℝ := sSup X
  let Y : Set (Set.Icc (0 : ℝ) 1) := { y | toLex (x₀, y) ∈ S }
  by_cases hY : Y.Nonempty
  · let Y' : Set ℝ := Subtype.val '' Y
    have hY'ne : Y'.Nonempty := let ⟨y, hy⟩ := hY; ⟨y.1, y, hy, rfl⟩
    have hY'bdd : BddAbove Y' := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩
    have hy₀_mem : sSup Y' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hY.some.2.1.trans (le_csSup hY'bdd ⟨hY.some, hY.some_mem, rfl⟩),
       csSup_le hY'ne (by rintro _ ⟨y', _, rfl⟩; exact y'.2.2)⟩
    refine ⟨toLex (x₀, ⟨sSup Y', hy₀_mem⟩), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rcases (hXlub.1 ⟨p, hp, rfl⟩).lt_or_eq with hlt | heq
      · exact Prod.Lex.le_iff.2 (Or.inl hlt)
      · refine Prod.Lex.le_iff.2 (Or.inr ⟨heq, Subtype.coe_le_coe.mp (le_csSup hY'bdd ?_)⟩)
        refine ⟨(ofLex p).2, ?_, rfl⟩
        have heq' : (ofLex p).1 = x₀ := heq
        change toLex (x₀, (ofLex p).2) ∈ S
        rw [← heq']
        simpa using hp
    · obtain ⟨y, hy⟩ := hY
      rcases (Prod.Lex.monotone_fst _ _ (hq hy)).eq_or_lt with heq | hlt
      · refine Prod.Lex.le_iff.2 (Or.inr ⟨heq, Subtype.coe_le_coe.mp (csSup_le hY'ne ?_)⟩)
        rintro _ ⟨y', hy', rfl⟩
        rcases Prod.Lex.le_iff.1 (hq hy') with hlt' | ⟨_, hle'⟩
        · dsimp at hlt'; rw [← heq] at hlt'; exact False.elim (lt_irrefl x₀ hlt')
        · exact hle'
      · exact Prod.Lex.le_iff.2 (Or.inl hlt)
  · refine ⟨toLex (x₀, ⟨0, le_rfl, zero_le_one⟩), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rcases (hXlub.1 ⟨p, hp, rfl⟩).lt_or_eq with hlt | heq
      · exact Prod.Lex.le_iff.2 (Or.inl hlt)
      · exfalso; apply hY
        have heq' : (ofLex p).1 = x₀ := heq
        refine ⟨(ofLex p).2, ?_⟩
        change toLex (x₀, (ofLex p).2) ∈ S
        rw [← heq']
        simpa using hp
    · have hqx : x₀ ≤ (ofLex q).1 := hXlub.2 <| by
        rintro _ ⟨p, hp, rfl⟩; exact Prod.Lex.monotone_fst _ _ (hq hp)
      rcases hqx.eq_or_lt with heq | hlt
      · exact Prod.Lex.le_iff.2 (Or.inr ⟨heq, (ofLex q).2.2.1⟩)
      · exact Prod.Lex.le_iff.2 (Or.inl hlt)

/-- The lexicographic product `ℝ ×ₗ [0, 1]` is not separable in the betweenness sense. -/
theorem not_isSCDLBWE_lexRealUnit :
    ¬ IsSCDLBWE (betweenOfLt : LexRealUnit → LexRealUnit → LexRealUnit → Prop) := by
  intro hS
  obtain ⟨D, hDc, hDd⟩ := hS.separable
  have hfib : ∀ x : ℝ, ∃ d ∈ D, (ofLex d).1 = x := by
    intro x
    let p₀ : LexRealUnit := toLex (x, ⟨0, le_rfl, zero_le_one⟩)
    let p₁ : LexRealUnit := toLex (x, ⟨1, zero_le_one, le_rfl⟩)
    have hlt01 : p₀ < p₁ := Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, Subtype.coe_lt_coe.mp zero_lt_one⟩)
    obtain ⟨d, hdD, hd⟩ := hDd hlt01.ne
    have hbt : p₀ < d ∧ d < p₁ := by
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact False.elim (lt_asymm hlt01 (h1.trans h2))
    exact ⟨d, hdD, le_antisymm (Prod.Lex.monotone_fst _ _ hbt.2.le)
      (Prod.Lex.monotone_fst _ _ hbt.1.le)⟩
  choose f hfD hffst using hfib
  have hinj : Function.Injective f := fun x y hxy ↦
    calc x = (ofLex (f x)).1 := (hffst x).symm
      _ = (ofLex (f y)).1 := by rw [hxy]
      _ = y := hffst y
  have _ : Countable D := hDc.to_subtype
  have hcnt : Countable ℝ := Function.Injective.countable (f := fun x : ℝ ↦ (⟨f x, hfD x⟩ : D))
    (fun x y h ↦ hinj (congrArg Subtype.val h))
  exact @not_countable ℝ _ hcnt

/-! ### Additional Appendix A generality, uncountability of `CDLBWE`, and `ℤ` separation -/

/-- Appendix `(B4')` in its exact minimal generality (`IsB2` and `IsB4`). -/
theorem b4_prime_of_b2_b4 {W : Type*} {B : W → W → W → Prop} (h2 : IsB2 B) (h4 : IsB4 B)
    {x y z u : W} (hxyz : B x y z) (hyzu : B y z u) : B x z u :=
  h2 _ _ _ (h4 _ _ _ _ (h2 _ _ _ hyzu) (h2 _ _ _ hxyz))

/-- Appendix `(B5')` in its exact minimal generality (`IsB2`, `IsB4`, and `IsB5`). -/
theorem b5_prime_of_b2_b4_b5 {W : Type*} {B : W → W → W → Prop}
    (h2 : IsB2 B) (h4 : IsB4 B) (h5 : IsB5 B)
    {x y z u : W} (hxyz : B x y z) (hyuz : B y u z) : B x u z :=
  b4_prime_of_b2_b4 h2 h4 (h5 _ _ _ _ hxyz hyuz) hyuz

/-- Combined two-sided extension statement (`lem:exists-to-one-side`). -/
theorem IsLBWE.exists_to_one_side {W : Type*} {B : W → W → W → Prop} (h : IsLBWE B)
    {w x : W} (hwx : w ≠ x) : (∃ u : W, B x w u) ∧ (∃ v : W, B v x w) :=
  ⟨h.exists_to_one_side_right hwx, h.exists_to_one_side_left hwx⟩

/-- Every nonempty `CDLBWE` frame is uncountable. -/
theorem not_countable_of_isCDLBWE {W : Type*} [Nonempty W]
    {B : W → W → W → Prop} (h : IsCDLBWE B) : ¬ Countable W := by
  intro hcnt
  have hS : IsSCDLBWE B := ⟨h, Set.univ, Set.countable_univ, fun _ _ hxz ↦
    let ⟨y, hy⟩ := h.b8 _ _ hxz; ⟨y, trivial, hy⟩⟩
  obtain ⟨e, _⟩ := exists_equiv_real_of_isSCDLBWE hS
  exact @not_countable ℝ _ (e.symm.injective.countable)

/-- The integers with `betweenOfLt` form an `LBWE` frame. -/
theorem isLBWE_int : IsLBWE (betweenOfLt : ℤ → ℤ → ℤ → Prop) := isLBWE_betweenOfLt

/-- The integers fail the density axiom `IsB8`, separating `LBWE` from `DLBWE`. -/
theorem not_isB8_int : ¬ IsB8 (betweenOfLt : ℤ → ℤ → ℤ → Prop) := by
  intro h8
  obtain ⟨y, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h8 0 1 (by decide) <;> omega

private theorem iff_of_isLOWE_between_eq {W : Type*} {lt₁ lt₂ : W → W → Prop}
    (h₁ : IsLOWE lt₁) (h₂ : IsLOWE lt₂)
    (hB : ∀ x y z : W,
      ((lt₁ x y ∧ lt₁ y z) ∨ (lt₁ z y ∧ lt₁ y x)) ↔
        ((lt₂ x y ∧ lt₂ y z) ∨ (lt₂ z y ∧ lt₂ y x)))
    {a b : W} (hab₁ : lt₁ a b) (hab₂ : lt₂ a b) :
    ∀ x y : W, lt₁ x y ↔ lt₂ x y := by
  have stepR : ∀ {p q r : W}, lt₁ p q → lt₁ q r → lt₂ p q → lt₂ q r := by
    intro p q r hpq₁ hqr₁ hpq₂
    rcases (hB p q r).mp (Or.inl ⟨hpq₁, hqr₁⟩) with ⟨_, hqr₂⟩ | ⟨_, hqp₂⟩
    · exact hqr₂
    · exact False.elim (h₂.l1 p q hpq₂ hqp₂)
  have stepL : ∀ {p q r : W}, lt₁ p q → lt₁ q r → lt₂ q r → lt₂ p q := by
    intro p q r hpq₁ hqr₁ hqr₂
    rcases (hB p q r).mp (Or.inl ⟨hpq₁, hqr₁⟩) with ⟨hpq₂, _⟩ | ⟨hrq₂, _⟩
    · exact hpq₂
    · exact False.elim (h₂.l1 q r hqr₂ hrq₂)
  have haL : ∀ {z : W}, lt₁ z a → lt₂ z a := fun hza₁ ↦ stepL hza₁ hab₁ hab₂
  have haR : ∀ {z : W}, lt₁ a z → lt₂ a z := by
    intro z haz₁
    by_cases hzb : z = b
    · exact hzb ▸ hab₂
    · rcases h₁.l3 z b hzb with hzb₁ | hbz₁
      · rcases (hB a z b).mp (Or.inl ⟨haz₁, hzb₁⟩) with ⟨haz₂, _⟩ | ⟨hbz₂, hza₂⟩
        · exact haz₂
        · exact False.elim (h₂.l1 a b hab₂ (h₂.l2 b z a hbz₂ hza₂))
      · exact h₂.l2 a b z hab₂ (stepR hab₁ hbz₁ hab₂)
  have himp : ∀ x y : W, lt₁ x y → lt₂ x y := by
    intro x y hxy₁
    by_cases hxa : x = a
    · exact hxa ▸ haR (hxa ▸ hxy₁)
    · rcases h₁.l3 a x (Ne.symm hxa) with hax₁ | hxa₁
      · exact stepR hax₁ hxy₁ (haR hax₁)
      · by_cases hya : y = a
        · exact hya ▸ haL (hya ▸ hxy₁)
        · rcases h₁.l3 a y (Ne.symm hya) with hay₁ | hya₁
          · exact h₂.l2 x a y (haL hxa₁) (haR hay₁)
          · exact stepL hxy₁ hya₁ (haL hya₁)
  refine fun x y ↦ ⟨himp x y, fun hxy₂ ↦ ?_⟩
  have hne : x ≠ y := fun e ↦ h₂.l1 x x (e ▸ hxy₂) (e ▸ hxy₂)
  rcases h₁.l3 x y hne with hxy₁ | hyx₁
  · exact hxy₁
  · exact False.elim (h₂.l1 x y hxy₂ (himp y x hyx₁))

/-- Any two strict linear orders without endpoints on a nonempty carrier that induce the same
ternary strict betweenness relation are either equal or dual (`flip`) to one another
(`main.tex:324-325`). -/
theorem eq_or_eq_flip_of_isLOWE_betweenOfLt_eq {W : Type*} [Nonempty W]
    {lt₁ lt₂ : W → W → Prop} (h₁ : IsLOWE lt₁) (h₂ : IsLOWE lt₂)
    (hB : ∀ x y z : W,
      ((lt₁ x y ∧ lt₁ y z) ∨ (lt₁ z y ∧ lt₁ y x)) ↔
        ((lt₂ x y ∧ lt₂ y z) ∨ (lt₂ z y ∧ lt₂ y x))) :
    (∀ x y : W, lt₂ x y ↔ lt₁ x y) ∨ (∀ x y : W, lt₂ x y ↔ lt₁ y x) := by
  obtain ⟨o⟩ := ‹Nonempty W›
  obtain ⟨a, _, hao₁, _⟩ := h₁.l4 o
  have hne : a ≠ o := fun e ↦ h₁.l1 o o (e ▸ hao₁) (e ▸ hao₁)
  rcases h₂.l3 a o hne with hao₂ | hoa₂
  · exact Or.inl fun x y ↦ (iff_of_isLOWE_between_eq h₁ h₂ hB hao₁ hao₂ x y).symm
  · have h₂' : IsLOWE (fun x y ↦ lt₂ y x) :=
      ⟨fun x y h ↦ h₂.l1 y x h, fun x y z hxy hyz ↦ h₂.l2 z y x hyz hxy,
        fun x y hxy ↦ (h₂.l3 y x hxy.symm),
        fun x ↦ let ⟨y, z, hyx, hxz⟩ := h₂.l4 x; ⟨z, y, hxz, hyx⟩⟩
    have hB' : ∀ x y z : W,
        ((lt₁ x y ∧ lt₁ y z) ∨ (lt₁ z y ∧ lt₁ y x)) ↔
          (((lt₂ y x ∧ lt₂ z y) ∨ (lt₂ y z ∧ lt₂ x y))) := fun x y z ↦
      (hB x y z).trans ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
    exact Or.inr fun x y ↦ (iff_of_isLOWE_between_eq h₁ h₂' hB' hao₁ hoa₂ y x).symm

end Papers.arxiv_2410_20837
