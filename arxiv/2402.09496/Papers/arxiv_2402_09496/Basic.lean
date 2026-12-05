module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A
   characterization of permutability of 2-uniform tolerances on posets", arXiv:2402.09496,
   https://arxiv.org/abs/2402.09496. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09496.Tolerance
public import Mathlib.Order.Lattice
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Order.Bounds.Basic

/-!
# Basic Properties of 2-Uniform Tolerances and Amicability on Posets

This module formalizes the foundational Section 3 definitions and preliminary results from Ivan
Chajda and Helmut Länger, *"A characterization of permutability of 2-uniform tolerances on posets"*
(`arXiv:2402.09496`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Neighbor uniqueness and covering dichotomy**:
  `Papers.arxiv_2402_09496.lemma1_i`, `Papers.arxiv_2402_09496.lemma1_ii`,
  `Papers.arxiv_2402_09496.lemma1_ii_of_card_ne_two`,
  `Papers.arxiv_2402_09496.lemma1_ii_counterexample`.
- **Extremal neighbor predicates**:
  `Papers.arxiv_2402_09496.IsSplitTSBottom`, `Papers.arxiv_2402_09496.IsAdherentTSBottom`,
  `Papers.arxiv_2402_09496.IsTSBottom`, `Papers.arxiv_2402_09496.IsSplitTSTop`,
  `Papers.arxiv_2402_09496.IsAdherentTSTop`, `Papers.arxiv_2402_09496.IsTSTop`,
  `Papers.arxiv_2402_09496.IsTTop`, `Papers.arxiv_2402_09496.IsTBottom`, together with
  unfolding, commutativity, duality, and dichotomy lemmas (`isTSBottom_iff_exists`,
  `isTSTop_iff_exists`, `isTSBottom_comm`, `isTSTop_comm`, `dual_isTSTop_iff`,
  `dual_isTSBottom_iff`, `dual_isTTop_iff`, `dual_isTBottom_iff`, `isTTop_or_isTBottom`).
- **Amicability conditions**:
  `Papers.arxiv_2402_09496.AmicableCond5`, `Papers.arxiv_2402_09496.AmicableCond6`,
  `Papers.arxiv_2402_09496.AmicableCond7`, `Papers.arxiv_2402_09496.AmicableCond8`,
  `Papers.arxiv_2402_09496.Amicable`, and API lemmas (`amicable_def`, `amicable_iff`,
  `Amicable.cond5`, `Amicable.cond6`, `Amicable.cond7`, `Amicable.cond8`, `Amicable.symm`,
  `amicable_comm`, `Amicable.dual`, `dual_amicable_iff`).
- **Lattice specialization**:
  `Papers.arxiv_2402_09496.lattice_amicableCond5`,
  `Papers.arxiv_2402_09496.lattice_amicableCond6`,
  `Papers.arxiv_2402_09496.remark1_lattice_amicable_iff`.

## Source correspondence

- `arXiv:2402.09496`, Section 3, Lemma 1:
  - Part (i) -> `Papers.arxiv_2402_09496.lemma1_i`
  - Part (ii) -> `Papers.arxiv_2402_09496.lemma1_ii`,
    `Papers.arxiv_2402_09496.lemma1_ii_of_card_ne_two`
- `arXiv:2402.09496`, Section 3, definitions of split/adherent `(T, S)`-bottoms and
  `(T, S)`-tops, `T`-tops, and `T`-bottoms -> `IsSplitTSBottom`, `IsAdherentTSBottom`,
  `IsTSBottom`, `IsSplitTSTop`, `IsAdherentTSTop`, `IsTSTop`, `IsTTop`, `IsTBottom`.
- `arXiv:2402.09496`, Section 3, amicability conditions (5)–(8) -> `AmicableCond5`,
  `AmicableCond6`, `AmicableCond7`, `AmicableCond8`, `Amicable`.
- `arXiv:2402.09496`, Section 3, lattice observation and Remark 1 ->
  `lattice_amicableCond5`, `lattice_amicableCond6`, `remark1_lattice_amicable_iff`.

## Formalization notes

- In Section 3, Lemma 1(ii) of `arXiv:2402.09496`, the proof begins by assuming `|P| > 2` without
  loss of generality so that `T ≠ P^2`. When `P` is a two-element antichain, however, the total
  relation `T = P^2` is a `2`-uniform tolerance on `P` relating the two distinct incomparable
  elements, neither of which covers the other. Thus Lemma 1(ii) requires `T ≠ ⊤` (equivalently
  `Nat.card P ≠ 2`), as formalized in `lemma1_ii` and `lemma1_ii_of_card_ne_two`, and witnessed
  by `lemma1_ii_counterexample` on `Order.TwoAntichain`.
-/

@[expose] public section

namespace Papers.arxiv_2402_09496

open Order

/-! ### Neighbor Uniqueness and Covering Dichotomy for 2-Uniform Tolerances -/

section Lemma1

/-- In a `2`-uniform tolerance `T` on a poset `P`, every element `a : P` has at most one
`T`-lower neighbor and at most one `T`-upper neighbor. -/
theorem lemma1_i {P : Type*} [PartialOrder P] {T : Tolerance P}
    (hT : T.IsTwoUniform) (a : P) :
    (∀ c d : P, T.IsLowerNeighbor c a → T.IsLowerNeighbor d a → c = d) ∧
      (∀ c d : P, T.IsUpperNeighbor c a → T.IsUpperNeighbor d a → c = d) :=
  ⟨fun _ _ hc hd ↦ hT.lowerNeighbor_unique hc hd,
    fun _ _ hc hd ↦ hT.upperNeighbor_unique hc hd⟩

/-- For a non-total `2`-uniform tolerance `T` on a poset `P`, any two `T`-related elements are
either equal or one covers the other. -/
theorem lemma1_ii {P : Type*} [PartialOrder P] {T : Tolerance P}
    (hT : T.IsTwoUniform) (hne : T ≠ ⊤) {a b : P} (hab : T a b) :
    a = b ∨ a ⋖ b ∨ b ⋖ a :=
  hT.eq_or_covBy_of_ne_top hne hab

/-- For a `2`-uniform tolerance `T` on a poset `P` with `Nat.card P ≠ 2`, any two `T`-related
elements are either equal or one covers the other. -/
theorem lemma1_ii_of_card_ne_two {P : Type*} [PartialOrder P] {T : Tolerance P}
    (hT : T.IsTwoUniform) (hcard : Nat.card P ≠ 2) {a b : P} (hab : T a b) :
    a = b ∨ a ⋖ b ∨ b ⋖ a :=
  hT.eq_or_covBy_of_card_ne_two hcard hab

/-- The total tolerance `⊤` on the two-element antichain `Order.TwoAntichain` is `2`-uniform and
relates two distinct elements neither of which covers the other. -/
theorem lemma1_ii_counterexample :
    ∃ (P : Type) (_ : PartialOrder P) (T : Tolerance P) (a b : P),
      T.IsTwoUniform ∧ T a b ∧ ¬ (a = b ∨ a ⋖ b ∨ b ⋖ a) :=
  ⟨TwoAntichain, inferInstance, ⊤, ⟨0⟩, ⟨1⟩,
    top_isTwoUniform_twoAntichain, trivial, not_eq_or_covBy_twoAntichain⟩

end Lemma1

/-! ### `(T, S)`-Bottoms, `(T, S)`-Tops, `T`-Tops, and `T`-Bottoms -/

section ExtremalNeighbors

/-- `a` is a split `(T, S)`-bottom when `a` has distinct upper `T`- and `S`-neighbors. -/
def IsSplitTSBottom {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) : Prop :=
  ∃ b c : P, T.IsUpperNeighbor b a ∧ S.IsUpperNeighbor c a ∧ b ≠ c

/-- `a` is an adherent `(T, S)`-bottom when `a` has a common upper `T`- and `S`-neighbor. -/
def IsAdherentTSBottom {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) : Prop :=
  ∃ b : P, T.IsUpperNeighbor b a ∧ S.IsUpperNeighbor b a

/-- `a` is a `(T, S)`-bottom when `a` is either a split or an adherent `(T, S)`-bottom. -/
def IsTSBottom {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) : Prop :=
  IsSplitTSBottom T S a ∨ IsAdherentTSBottom T S a

/-- `a` is a split `(T, S)`-top when `a` has distinct lower `T`- and `S`-neighbors. -/
def IsSplitTSTop {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) : Prop :=
  ∃ b c : P, T.IsLowerNeighbor b a ∧ S.IsLowerNeighbor c a ∧ b ≠ c

/-- `a` is an adherent `(T, S)`-top when `a` has a common lower `T`- and `S`-neighbor. -/
def IsAdherentTSTop {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) : Prop :=
  ∃ b : P, T.IsLowerNeighbor b a ∧ S.IsLowerNeighbor b a

/-- `a` is a `(T, S)`-top when `a` is either a split or an adherent `(T, S)`-top. -/
def IsTSTop {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) : Prop :=
  IsSplitTSTop T S a ∨ IsAdherentTSTop T S a

/-- `a` is a `T`-top when `a` is an upper `T`-neighbor of some element of `P`. -/
def IsTTop {P : Type*} [PartialOrder P] (T : Tolerance P) (a : P) : Prop :=
  ∃ b : P, T.IsUpperNeighbor a b

/-- `a` is a `T`-bottom when `a` is a lower `T`-neighbor of some element of `P`. -/
def IsTBottom {P : Type*} [PartialOrder P] (T : Tolerance P) (a : P) : Prop :=
  ∃ b : P, T.IsLowerNeighbor a b

/-- `a` is a `(T, S)`-bottom iff `a` admits an upper `T`-neighbor and an upper `S`-neighbor. -/
theorem isTSBottom_iff_exists {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) :
    IsTSBottom T S a ↔ ∃ b c : P, T.IsUpperNeighbor b a ∧ S.IsUpperNeighbor c a := by
  constructor
  · rintro (⟨b, c, hb, hc, _⟩ | ⟨b, hb, hc⟩)
    · exact ⟨b, c, hb, hc⟩
    · exact ⟨b, b, hb, hc⟩
  · rintro ⟨b, c, hb, hc⟩
    by_cases hbc : b = c
    · subst hbc
      exact Or.inr ⟨b, hb, hc⟩
    · exact Or.inl ⟨b, c, hb, hc, hbc⟩

/-- `a` is a `(T, S)`-top iff `a` admits a lower `T`-neighbor and a lower `S`-neighbor. -/
theorem isTSTop_iff_exists {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) :
    IsTSTop T S a ↔ ∃ b c : P, T.IsLowerNeighbor b a ∧ S.IsLowerNeighbor c a := by
  constructor
  · rintro (⟨b, c, hb, hc, _⟩ | ⟨b, hb, hc⟩)
    · exact ⟨b, c, hb, hc⟩
    · exact ⟨b, b, hb, hc⟩
  · rintro ⟨b, c, hb, hc⟩
    by_cases hbc : b = c
    · subst hbc
      exact Or.inr ⟨b, hb, hc⟩
    · exact Or.inl ⟨b, c, hb, hc, hbc⟩

/-- Being a `(T, S)`-bottom is symmetric in `T` and `S`. -/
theorem isTSBottom_comm {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) :
    IsTSBottom T S a ↔ IsTSBottom S T a := by
  simp only [isTSBottom_iff_exists]
  exact ⟨fun ⟨b, c, hb, hc⟩ ↦ ⟨c, b, hc, hb⟩, fun ⟨b, c, hb, hc⟩ ↦ ⟨c, b, hc, hb⟩⟩

/-- Being a `(T, S)`-top is symmetric in `T` and `S`. -/
theorem isTSTop_comm {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : P) :
    IsTSTop T S a ↔ IsTSTop S T a := by
  simp only [isTSTop_iff_exists]
  exact ⟨fun ⟨b, c, hb, hc⟩ ↦ ⟨c, b, hc, hb⟩, fun ⟨b, c, hb, hc⟩ ↦ ⟨c, b, hc, hb⟩⟩

/-- `(T.dual, S.dual)`-tops in `Pᵒᵈ` correspond to `(T, S)`-bottoms in `P`. -/
@[simp high]
theorem dual_isTSTop_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : Pᵒᵈ) :
    IsTSTop T.dual S.dual a ↔ IsTSBottom T S (OrderDual.ofDual a) := by
  simp only [isTSTop_iff_exists, isTSBottom_iff_exists, Tolerance.dual_isLowerNeighbor_iff,
    OrderDual.exists, OrderDual.ofDual_toDual]

/-- `(T.dual, S.dual)`-bottoms in `Pᵒᵈ` correspond to `(T, S)`-tops in `P`. -/
@[simp high]
theorem dual_isTSBottom_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) (a : Pᵒᵈ) :
    IsTSBottom T.dual S.dual a ↔ IsTSTop T S (OrderDual.ofDual a) := by
  simp only [isTSBottom_iff_exists, isTSTop_iff_exists, Tolerance.dual_isUpperNeighbor_iff,
    OrderDual.exists, OrderDual.ofDual_toDual]

/-- `T.dual`-tops in `Pᵒᵈ` correspond to `T`-bottoms in `P`. -/
@[simp high]
theorem dual_isTTop_iff {P : Type*} [PartialOrder P] (T : Tolerance P) (a : Pᵒᵈ) :
    IsTTop T.dual a ↔ IsTBottom T (OrderDual.ofDual a) := by
  simp only [IsTTop, IsTBottom, Tolerance.dual_isUpperNeighbor_iff, OrderDual.exists,
    OrderDual.ofDual_toDual]

/-- `T.dual`-bottoms in `Pᵒᵈ` correspond to `T`-tops in `P`. -/
@[simp high]
theorem dual_isTBottom_iff {P : Type*} [PartialOrder P] (T : Tolerance P) (a : Pᵒᵈ) :
    IsTBottom T.dual a ↔ IsTTop T (OrderDual.ofDual a) := by
  simp only [IsTBottom, IsTTop, Tolerance.dual_isLowerNeighbor_iff, OrderDual.exists,
    OrderDual.ofDual_toDual]

/-- In a non-total `2`-uniform tolerance, every element is either a `T`-top or a `T`-bottom. -/
theorem isTTop_or_isTBottom {P : Type*} [PartialOrder P] {T : Tolerance P}
    (hT : T.IsTwoUniform) (hne : T ≠ ⊤) (a : P) :
    IsTTop T a ∨ IsTBottom T a :=
  hT.exists_lower_or_upper_neighbor hne a

end ExtremalNeighbors

/-! ### Amicable Tolerances -/

section Amicability

/-- Common lower-neighbor condition for amicability: whenever `a ≠ b` have a common lower
`T`-neighbor of `a` and lower `S`-neighbor of `b`, they admit a common upper `S`-neighbor of `a`
and upper `T`-neighbor of `b`. -/
def AmicableCond5 {P : Type*} [PartialOrder P] (T S : Tolerance P) : Prop :=
  ∀ a b : P, a ≠ b → (∃ c : P, T.IsLowerNeighbor c a ∧ S.IsLowerNeighbor c b) →
    ∃ d : P, S.IsUpperNeighbor d a ∧ T.IsUpperNeighbor d b

/-- Common upper-neighbor condition for amicability: whenever `a ≠ b` have a common upper
`T`-neighbor of `a` and upper `S`-neighbor of `b`, they admit a common lower `S`-neighbor of `a`
and lower `T`-neighbor of `b`. -/
def AmicableCond6 {P : Type*} [PartialOrder P] (T S : Tolerance P) : Prop :=
  ∀ a b : P, a ≠ b → (∃ c : P, T.IsUpperNeighbor c a ∧ S.IsUpperNeighbor c b) →
    ∃ d : P, S.IsLowerNeighbor d a ∧ T.IsLowerNeighbor d b

/-- Upward propagation of `(T, S)`-tops: every upper `T`- or `S`-neighbor of a `(T, S)`-top is
again a `(T, S)`-top. -/
def AmicableCond7 {P : Type*} [PartialOrder P] (T S : Tolerance P) : Prop :=
  ∀ a b : P, IsTSTop T S a → (T.IsUpperNeighbor b a ∨ S.IsUpperNeighbor b a) → IsTSTop T S b

/-- Downward propagation of `(T, S)`-bottoms: every lower `T`- or `S`-neighbor of a
`(T, S)`-bottom is again a `(T, S)`-bottom. -/
def AmicableCond8 {P : Type*} [PartialOrder P] (T S : Tolerance P) : Prop :=
  ∀ a b : P, IsTSBottom T S a → (T.IsLowerNeighbor b a ∨ S.IsLowerNeighbor b a) → IsTSBottom T S b

/-- Two tolerances `T` and `S` on a poset `P` are amicable when they satisfy all four amicability
conditions. -/
def Amicable {P : Type*} [PartialOrder P] (T S : Tolerance P) : Prop :=
  AmicableCond5 T S ∧ AmicableCond6 T S ∧ AmicableCond7 T S ∧ AmicableCond8 T S

/-- Definitional expansion of `Amicable`. -/
theorem amicable_def {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Amicable T S ↔
      AmicableCond5 T S ∧ AmicableCond6 T S ∧ AmicableCond7 T S ∧ AmicableCond8 T S :=
  Iff.rfl

/-- Explicit quantifier characterization of `Amicable`. -/
theorem amicable_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Amicable T S ↔
      (∀ a b : P, a ≠ b → (∃ c : P, T.IsLowerNeighbor c a ∧ S.IsLowerNeighbor c b) →
        ∃ d : P, S.IsUpperNeighbor d a ∧ T.IsUpperNeighbor d b) ∧
      (∀ a b : P, a ≠ b → (∃ c : P, T.IsUpperNeighbor c a ∧ S.IsUpperNeighbor c b) →
        ∃ d : P, S.IsLowerNeighbor d a ∧ T.IsLowerNeighbor d b) ∧
      (∀ a b : P, IsTSTop T S a → (T.IsUpperNeighbor b a ∨ S.IsUpperNeighbor b a) →
        IsTSTop T S b) ∧
      (∀ a b : P, IsTSBottom T S a → (T.IsLowerNeighbor b a ∨ S.IsLowerNeighbor b a) →
        IsTSBottom T S b) :=
  Iff.rfl

/-- First amicability condition extracted from `Amicable T S`. -/
theorem Amicable.cond5 {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Amicable T S) : AmicableCond5 T S :=
  h.1

/-- Second amicability condition extracted from `Amicable T S`. -/
theorem Amicable.cond6 {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Amicable T S) : AmicableCond6 T S :=
  h.2.1

/-- Third amicability condition extracted from `Amicable T S`. -/
theorem Amicable.cond7 {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Amicable T S) : AmicableCond7 T S :=
  h.2.2.1

/-- Fourth amicability condition extracted from `Amicable T S`. -/
theorem Amicable.cond8 {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Amicable T S) : AmicableCond8 T S :=
  h.2.2.2

/-- Amicability is symmetric in `T` and `S`. -/
theorem Amicable.symm {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Amicable T S) : Amicable S T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab ⟨c, hcS, hcT⟩
    obtain ⟨d, hdS, hdT⟩ := h.cond5 b a hab.symm ⟨c, hcT, hcS⟩
    exact ⟨d, hdT, hdS⟩
  · intro a b hab ⟨c, hcS, hcT⟩
    obtain ⟨d, hdS, hdT⟩ := h.cond6 b a hab.symm ⟨c, hcT, hcS⟩
    exact ⟨d, hdT, hdS⟩
  · intro a b ha hb
    rw [isTSTop_comm] at ha ⊢
    exact h.cond7 a b ha hb.symm
  · intro a b ha hb
    rw [isTSBottom_comm] at ha ⊢
    exact h.cond8 a b ha hb.symm

/-- Amicability of `T` and `S` is equivalent to amicability of `S` and `T`. -/
theorem amicable_comm {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Amicable T S ↔ Amicable S T :=
  ⟨Amicable.symm, Amicable.symm⟩

private theorem dual_amicableCond5_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    AmicableCond5 T.dual S.dual ↔ AmicableCond6 T S := by
  simp only [AmicableCond5, AmicableCond6, Tolerance.dual_isLowerNeighbor_iff,
    Tolerance.dual_isUpperNeighbor_iff, OrderDual.forall, OrderDual.exists,
    OrderDual.ofDual_toDual, ne_eq, OrderDual.toDual.injective.eq_iff]

private theorem dual_amicableCond6_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    AmicableCond6 T.dual S.dual ↔ AmicableCond5 T S := by
  simp only [AmicableCond5, AmicableCond6, Tolerance.dual_isLowerNeighbor_iff,
    Tolerance.dual_isUpperNeighbor_iff, OrderDual.forall, OrderDual.exists,
    OrderDual.ofDual_toDual, ne_eq, OrderDual.toDual.injective.eq_iff]

private theorem dual_amicableCond7_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    AmicableCond7 T.dual S.dual ↔ AmicableCond8 T S := by
  simp only [AmicableCond7, AmicableCond8, dual_isTSTop_iff,
    Tolerance.dual_isUpperNeighbor_iff, OrderDual.forall, OrderDual.ofDual_toDual]

private theorem dual_amicableCond8_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    AmicableCond8 T.dual S.dual ↔ AmicableCond7 T S := by
  simp only [AmicableCond7, AmicableCond8, dual_isTSBottom_iff,
    Tolerance.dual_isLowerNeighbor_iff, OrderDual.forall, OrderDual.ofDual_toDual]

/-- `T.dual` and `S.dual` are amicable on `Pᵒᵈ` iff `T` and `S` are amicable on `P`. -/
@[simp high]
theorem dual_amicable_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Amicable T.dual S.dual ↔ Amicable T S := by
  simp only [amicable_def, dual_amicableCond5_iff, dual_amicableCond6_iff,
    dual_amicableCond7_iff, dual_amicableCond8_iff]
  tauto

/-- Order-dual tolerances of amicable tolerances are amicable. -/
theorem Amicable.dual {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Amicable T S) : Amicable T.dual S.dual :=
  (dual_amicable_iff T S).mpr h

end Amicability

/-! ### Specialization of Amicability to Lattices -/

section LatticeAmicability

/-- Any two `2`-uniform tolerances on a lattice automatically satisfy the common lower-neighbor
amicability condition via `a ⊔ b`. -/
theorem lattice_amicableCond5 {L : Type*} [Lattice L] {T S : Tolerance L}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) : AmicableCond5 T S := by
  intro a b hab ⟨c, ⟨hca, hTca⟩, ⟨hcb, hScb⟩⟩
  have hac : a ≠ c := hca.ne.symm
  have hbc : b ≠ c := hcb.ne.symm
  have hTne : T ≠ ⊤ := hT.ne_top_of_three_distinct hab hbc hac
  have hSne : S ≠ ⊤ := hS.ne_top_of_three_distinct hab hbc hac
  have hLub_ac : IsLUB {a, c} a := by
    simpa only [sup_of_le_left hca.le] using (isLUB_pair : IsLUB {a, c} (a ⊔ c))
  have hLub_cb : IsLUB {c, b} b := by
    simpa only [sup_of_le_right hcb.le] using (isLUB_pair : IsLUB {c, b} (c ⊔ b))
  have hSa_sup : S a (a ⊔ b) := S.lub_compat (S.refl a) hScb hLub_ac isLUB_pair
  have hTb_sup : T b (a ⊔ b) := T.lub_compat hTca (T.refl b) hLub_cb isLUB_pair
  have hcov_a : a ⋖ a ⊔ b := by
    rcases lemma1_ii hS hSne hSa_sup with h1 | h2 | h3
    · have hba : b ≤ a := le_sup_right.trans_eq h1.symm
      exact False.elim (hca.2 hcb.lt (lt_of_le_of_ne hba hab.symm))
    · exact h2
    · exact False.elim (not_lt_of_ge le_sup_left h3.lt)
  have hcov_b : b ⋖ a ⊔ b := by
    rcases lemma1_ii hT hTne hTb_sup with h1 | h2 | h3
    · have hab_le : a ≤ b := le_sup_left.trans_eq h1.symm
      exact False.elim (hcb.2 hca.lt (lt_of_le_of_ne hab_le hab))
    · exact h2
    · exact False.elim (not_lt_of_ge le_sup_right h3.lt)
  exact ⟨a ⊔ b, ⟨hcov_a, hSa_sup⟩, ⟨hcov_b, hTb_sup⟩⟩

/-- Any two `2`-uniform tolerances on a lattice automatically satisfy the common upper-neighbor
amicability condition via `a ⊓ b`. -/
theorem lattice_amicableCond6 {L : Type*} [Lattice L] {T S : Tolerance L}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) : AmicableCond6 T S :=
  (dual_amicableCond5_iff T S).mp (lattice_amicableCond5 hT.dual hS.dual)

/-- On a lattice, two `2`-uniform tolerances are amicable iff they satisfy the `(T, S)`-top and
`(T, S)`-bottom propagation conditions. -/
theorem remark1_lattice_amicable_iff {L : Type*} [Lattice L] {T S : Tolerance L}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) :
    Amicable T S ↔ AmicableCond7 T S ∧ AmicableCond8 T S := by
  rw [amicable_def]
  exact ⟨fun ⟨_, _, h7, h8⟩ ↦ ⟨h7, h8⟩,
    fun ⟨h7, h8⟩ ↦ ⟨lattice_amicableCond5 hT hS, lattice_amicableCond6 hT hS, h7, h8⟩⟩

end LatticeAmicability

end Papers.arxiv_2402_09496
