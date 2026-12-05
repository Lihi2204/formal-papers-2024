module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain theory in univalent
   foundations I: Directed complete posets and Scott's $D_\infty$", arXiv:2407.06952 (v1),
   https://arxiv.org/abs/2407.06952v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2407_06952.Foundations

/-!
# Directed Complete Posets (dcpos)

Formalizes Section 3 (`sec:dcpos`) of Tom de Jong,
*Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
(`arXiv:2407.06952v1`).

## Main declarations

- `Papers.arxiv_2407_06952.PreorderU`, `Papers.arxiv_2407_06952.PosetU`: preorders and posets
  with carrier in `Type u` and proposition-valued order in `PropU.{t}` ($\Omega_{\mathcal{T}}$).
- `Papers.arxiv_2407_06952.posets_are_sets`: every poset is a set.
- `Papers.arxiv_2407_06952.IsSemidirected`, `Papers.arxiv_2407_06952.IsDirected`,
  `Papers.arxiv_2407_06952.IsUpperBound`, `Papers.arxiv_2407_06952.IsSupremum`:
  semidirected and directed families, upper bounds, and least upper bounds.
- `Papers.arxiv_2407_06952.DCPO`, `Papers.arxiv_2407_06952.PointedDCPO`,
  `Papers.arxiv_2407_06952.DCPO.IsLocallySmall`,
  `Papers.arxiv_2407_06952.DCPO.locallySmallEquiv`: $\mathcal{V}$-directed complete posets
  ($\mathcal{V}\text{-}\mathrm{DCPO}_{\mathcal{U},\mathcal{T}}$), pointed dcpos, and local
  smallness.
- `Papers.arxiv_2407_06952.omegaPointedDCPO`,
  `Papers.arxiv_2407_06952.powersetPointedDCPO`: $\Omega_{\mathcal{V}}$ and
  $\mathcal{P}_{\mathcal{V}}(X)$ as pointed $\mathcal{V}$-dcpos.
- `Papers.arxiv_2407_06952.IsChain`, `Papers.arxiv_2407_06952.DCPO.chainSup`,
  `Papers.arxiv_2407_06952.DCPO.isSupremum_chainSup`: $\omega$-completeness of every
  $\mathcal{V}$-dcpo.

## Source correspondence

- `part-1.tex`, Section 3:
  - Definition 3.1: `PreorderU`
  - Definition 3.2: `PosetU`
  - Lemma 3.3: `posets_are_sets`
  - Definition 3.4: `IsSemidirected`, `IsDirected`
  - Definition 3.6: `IsUpperBound`, `IsSupremum`
  - Definitions 3.7–3.8 & Remark 3.7:
    `DCPO`, `DCPO.DirectedCompleteWitness`, `DCPO.isProp_directedCompleteWitness`
  - Definition 3.9: `PointedDCPO`
  - Definition 3.10: `DCPO.IsLocallySmall`
  - Lemma 3.11: `DCPO.locallySmallEquiv`,
    `DCPO.isLocallySmall_iff`
  - Example 3.12: `omegaPointedDCPO`
  - Example 3.13: `powersetPointedDCPO`,
    `powersetPointedDCPO_isLocallySmall`
  - Proposition 3.14: `IsChain`, `DCPO.chainSup`,
    `DCPO.isSupremum_chainSup`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06952

universe v u t w

/-! ### Preorders and Posets -/

/-- A preorder with carrier in `Type u` and proposition-valued order in `PropU.{t}`. -/
structure PreorderU : Type (max (u + 1) (t + 1)) where
  /-- The underlying carrier type. -/
  Carrier : Type u
  /-- The proposition-valued partial order relation. -/
  le : Carrier → Carrier → PropU.{t}
  /-- Reflexivity of `le`. -/
  le_refl : ∀ x : Carrier, (le x x).holds
  /-- Transitivity of `le`. -/
  le_trans : ∀ {x y z : Carrier}, (le x y).holds → (le y z).holds → (le x z).holds

instance : CoeSort PreorderU.{u, t} (Type u) :=
  ⟨PreorderU.Carrier⟩

instance instPreorderPreorderU (P : PreorderU.{u, t}) : Preorder P where
  le x y := (P.le x y).holds
  le_refl := P.le_refl
  le_trans _ _ _ := P.le_trans

/-- A poset is an antisymmetric preorder. -/
structure PosetU extends PreorderU.{u, t} where
  /-- Antisymmetry of `le`. -/
  le_antisymm : ∀ {x y : Carrier}, (le x y).holds → (le y x).holds → x = y

instance : CoeSort PosetU.{u, t} (Type u) :=
  ⟨fun P ↦ P.Carrier⟩

instance instPartialOrderPosetU (P : PosetU.{u, t}) : PartialOrder P where
  toPreorder := instPreorderPreorderU P.toPreorderU
  le_antisymm _ _ := P.le_antisymm

/-- Every poset is a set (Kraus et al. Lemma 3.11 applied to
`(p = q) → (p ≤ q ∧ q ≤ p) → (p = q)`). -/
theorem posets_are_sets (P : PosetU.{u, t}) : IsSet P := by
  refine isSet_of_weaklyConstEndo
    (fun x y (p : x = y) ↦ P.le_antisymm (p ▸ P.le_refl x) (p ▸ P.le_refl x))
    (fun _ _ _ _ ↦ rfl)

/-! ### Directed Families and Suprema -/

/-- A family `α : I → P` is semidirected if any two elements have a common upper bound in `α`. -/
def IsSemidirected {I : Type v} {P : Type u} [Preorder P] (α : I → P) : Prop :=
  ∀ i j : I, ∃ k : I, α i ≤ α k ∧ α j ≤ α k

/-- A family `α : I → P` is directed if it is semidirected and its index type `I` is inhabited. -/
def IsDirected {I : Type v} {P : Type u} [Preorder P] (α : I → P) : Prop :=
  Nonempty I ∧ IsSemidirected α

theorem IsDirected.nonempty {I : Type v} {P : Type u} [Preorder P] {α : I → P}
    (h : IsDirected α) : Nonempty I :=
  h.1

theorem IsDirected.semidirected {I : Type v} {P : Type u} [Preorder P] {α : I → P}
    (h : IsDirected α) : IsSemidirected α :=
  h.2

/-- An element `x` is an upper bound of `α : I → P` if `α i ≤ x` for all `i : I`. -/
def IsUpperBound {I : Type v} {P : Type u} [Preorder P] (α : I → P) (x : P) : Prop :=
  ∀ i : I, α i ≤ x

/-- An element `x` is a least upper bound (supremum) of `α : I → P` if it is an upper bound
and below every upper bound. -/
def IsSupremum {I : Type v} {P : Type u} [Preorder P] (α : I → P) (x : P) : Prop :=
  IsUpperBound α x ∧ ∀ y : P, IsUpperBound α y → x ≤ y

/-- Least upper bounds in a partial order are unique. -/
theorem isSupremum_unique {I : Type v} {P : Type u} [PartialOrder P] {α : I → P}
    {x y : P} (hx : IsSupremum α x) (hy : IsSupremum α y) : x = y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Being a supremum is a proposition. -/
theorem isProp_isSupremum {I : Type v} {P : Type u} [Preorder P] (α : I → P) (x : P) :
    IsProp (IsSupremum α x) :=
  fun _ _ ↦ rfl

/-! ### Directed Complete Posets and Pointed dcpos -/

/-- A `v`-directed complete poset (`v`-dcpo) with carrier in `Type u` and order in `PropU.{t}`. -/
structure DCPO : Type (max (v + 1) (u + 1) (t + 1)) extends PosetU.{u, t} where
  /-- Least upper bound of a `Type v`-indexed directed family. -/
  sup : ∀ {I : Type v} (α : I → Carrier),
    (Nonempty I ∧ ∀ i j : I, ∃ k : I, (le (α i) (α k)).holds ∧ (le (α j) (α k)).holds) →
    Carrier
  /-- `sup α h` is an upper bound of `α`. -/
  le_sup : ∀ {I : Type v} (α : I → Carrier)
    (h : Nonempty I ∧ ∀ i j : I, ∃ k : I, (le (α i) (α k)).holds ∧ (le (α j) (α k)).holds)
    (i : I), (le (α i) (sup α h)).holds
  /-- `sup α h` is below every upper bound of `α`. -/
  sup_le : ∀ {I : Type v} (α : I → Carrier)
    (h : Nonempty I ∧ ∀ i j : I, ∃ k : I, (le (α i) (α k)).holds ∧ (le (α j) (α k)).holds)
    (y : Carrier), (∀ i : I, (le (α i) y).holds) → (le (sup α h) y).holds

instance : CoeSort DCPO.{v, u, t} (Type u) :=
  ⟨fun D ↦ D.Carrier⟩

instance instPartialOrderDCPO (D : DCPO.{v, u, t}) : PartialOrder D :=
  inferInstanceAs (PartialOrder D.toPosetU)

namespace DCPO

/-- The type of directed-completeness witnesses on a poset `P` is a proposition. -/
def DirectedCompleteWitness (P : PosetU.{u, t}) : Type (max (v + 1) u) :=
  ∀ {I : Type v} (α : I → P), IsDirected α → {x : P // IsSupremum α x}

/-- Directed completeness is a property (subsingleton) of a poset. -/
theorem isProp_directedCompleteWitness (P : PosetU.{u, t}) :
    IsProp (DirectedCompleteWitness.{v} P) := by
  intro w₁ w₂
  funext I α h
  exact Subtype.ext (isSupremum_unique (w₁ α h).2 (w₂ α h).2)

/-- `D.sup α h` is the supremum of `α`. -/
theorem isSupremum_sup (D : DCPO.{v, u, t}) {I : Type v} (α : I → D) (h : IsDirected α) :
    IsSupremum α (D.sup α h) :=
  ⟨D.le_sup α h, D.sup_le α h⟩

/-- Any supremum of `α` equals `D.sup α h`. -/
theorem sup_eq_of_isSupremum (D : DCPO.{v, u, t}) {I : Type v} (α : I → D) (h : IsDirected α)
    {x : D} (hx : IsSupremum α x) :
    D.sup α h = x :=
  isSupremum_unique (D.isSupremum_sup α h) hx

/-- Monotonicity of directed suprema. -/
theorem sup_mono (D : DCPO.{v, u, t}) {I : Type v} {α β : I → D}
    (hα : IsDirected α) (hβ : IsDirected β) (hab : ∀ i : I, α i ≤ β i) :
    D.sup α hα ≤ D.sup β hβ :=
  D.sup_le α hα (D.sup β hβ) fun i ↦ le_trans (hab i) (D.le_sup β hβ i)

/-- A `v`-dcpo `D` is locally small if `D.le x y` is `v`-small for all `x, y : D`. -/
def IsLocallySmall (D : DCPO.{v, u, t}) : Type (max u (v + 1) t) :=
  ∀ x y : D, IsSmall.{v} (D.le x y).Carrier

/-- Alternative characterization of local smallness via a `Type v`-valued relation. -/
def locallySmallEquiv (D : DCPO.{v, u, t}) :
    D.IsLocallySmall ≃
      Σ R : D → D → Type v, ∀ x y : D, R x y ≃ (D.le x y).Carrier where
  toFun h := ⟨fun x y ↦ (h x y).1, fun x y ↦ (h x y).2⟩
  invFun p x y := ⟨p.1 x y, p.2 x y⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Propositional equivalence for local smallness. -/
theorem isLocallySmall_iff (D : DCPO.{v, u, t}) :
    Nonempty D.IsLocallySmall ↔
      ∃ R : D → D → Type v, ∀ x y : D, Nonempty (R x y ≃ (D.le x y).Carrier) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨fun x y ↦ (h x y).1, fun x y ↦ ⟨(h x y).2⟩⟩
  · rintro ⟨R, hR⟩
    exact ⟨fun x y ↦ ⟨R x y, Classical.choice (hR x y)⟩⟩

end DCPO

/-- A pointed `v`-dcpo is a `v`-dcpo equipped with a least element `bot`. -/
structure PointedDCPO : Type (max (v + 1) (u + 1) (t + 1)) extends DCPO.{v, u, t} where
  /-- The least element of the dcpo. -/
  bot : Carrier
  /-- `bot` is below every element of the dcpo. -/
  bot_le : ∀ x : Carrier, (le bot x).holds

instance : CoeSort PointedDCPO.{v, u, t} (Type u) :=
  ⟨fun D ↦ D.Carrier⟩

instance instPartialOrderPointedDCPO (D : PointedDCPO.{v, u, t}) : PartialOrder D :=
  inferInstanceAs (PartialOrder D.toDCPO)

instance instOrderBotPointedDCPO (D : PointedDCPO.{v, u, t}) : OrderBot D where
  bot := D.bot
  bot_le := D.bot_le

/-! ### Fundamental Examples: Subsingletons and Powersets -/

/-- Example: the type `PropU.{v}` of subsingletons in universe `v`, ordered by implication,
forms a pointed `v`-dcpo in `PointedDCPO.{v, v + 1, v}`. -/
def omegaPointedDCPO : PointedDCPO.{v, v + 1, v} where
  Carrier := PropU.{v}
  le P Q := PropU.imp P Q
  le_refl _ h := h
  le_trans hpq hqr h := hqr (hpq h)
  le_antisymm hpq hqp := PropU.ext (propext ⟨hpq, hqp⟩)
  sup α _ := ⟨∃ i, (α i).holds⟩
  le_sup _ _ i hi := ⟨i, hi⟩
  sup_le _ _ _ hy := fun ⟨i, hi⟩ ↦ hy i hi
  bot := PropU.bot
  bot_le _ h := False.elim h

/-- `omegaPointedDCPO.{v}` is locally small. -/
def omegaPointedDCPO_isLocallySmall : omegaPointedDCPO.{v}.toDCPO.IsLocallySmall :=
  fun _ _ ↦ IsSmall.self _

/-- Example: for any type `X : Type u` and universe `v`, the powerset `Powerset.{u, v} X`
ordered by inclusion forms a pointed `v`-dcpo in
`PointedDCPO.{v, max (v + 1) u, max v u}`. -/
def powersetPointedDCPO (X : Type u) : PointedDCPO.{v, max (v + 1) u, max v u} where
  Carrier := Powerset.{u, v} X
  le A B := ⟨Powerset.Subset A B⟩
  le_refl _ _ h := h
  le_trans hAB hBC x h := hBC x (hAB x h)
  le_antisymm hAB hBA := (Powerset.ext_iff _ _).mpr ⟨hAB, hBA⟩
  sup α _ x := ⟨∃ i, (α i x).holds⟩
  le_sup _ _ i _ hx := ⟨i, hx⟩
  sup_le _ _ _ hy := fun _ ⟨i, hi⟩ ↦ hy i _ hi
  bot _ := PropU.bot
  bot_le _ _ h := False.elim h

/-- When `X : Type v`, `powersetPointedDCPO.{v, v} X` is locally small. -/
def powersetPointedDCPO_isLocallySmall (X : Type v) :
    (powersetPointedDCPO.{v, v} X).toDCPO.IsLocallySmall :=
  fun _ _ ↦ IsSmall.self _

/-! ### $\omega$-Completeness of dcpos -/

/-- A sequence `x : ℕ → P` in a preorder is an $\omega$-chain if `x n ≤ x (n + 1)` for all `n`. -/
def IsChain {P : Type u} [Preorder P] (x : ℕ → P) : Prop :=
  ∀ n : ℕ, x n ≤ x (n + 1)

theorem IsChain.monotone {P : Type u} [Preorder P] {x : ℕ → P} (hx : IsChain x) :
    Monotone x :=
  monotone_nat_of_le_succ hx

/-- Lifting an $\omega$-chain to `ULift.{v} ℕ` produces a directed family in `Type v`. -/
theorem IsChain.directed {P : Type u} [Preorder P] {x : ℕ → P} (hx : IsChain x) :
    IsDirected (fun n : ULift.{v} ℕ ↦ x n.down) := by
  refine ⟨⟨⟨0⟩⟩, fun i j ↦ ⟨⟨max i.down j.down⟩, ?_, ?_⟩⟩
  · exact hx.monotone (le_max_left i.down j.down)
  · exact hx.monotone (le_max_right i.down j.down)

namespace DCPO

/-- Every `v`-dcpo is $\omega$-complete: every $\omega$-chain `x : ℕ → D` has a supremum. -/
def chainSup (D : DCPO.{v, u, t}) (x : ℕ → D) (hx : IsChain x) : D :=
  D.sup (fun n : ULift.{v} ℕ ↦ x n.down) hx.directed

/-- Every term `x n` of an $\omega$-chain is below `D.chainSup x hx`. -/
theorem le_chainSup (D : DCPO.{v, u, t}) (x : ℕ → D) (hx : IsChain x) (n : ℕ) :
    x n ≤ D.chainSup x hx :=
  D.le_sup (fun m : ULift.{v} ℕ ↦ x m.down) hx.directed ⟨n⟩

/-- `D.chainSup x hx` is below any upper bound of the $\omega$-chain `x`. -/
theorem chainSup_le (D : DCPO.{v, u, t}) (x : ℕ → D) (hx : IsChain x) (y : D)
    (hy : ∀ n : ℕ, x n ≤ y) :
    D.chainSup x hx ≤ y :=
  D.sup_le (fun m : ULift.{v} ℕ ↦ x m.down) hx.directed y fun m ↦ hy m.down

/-- `D.chainSup x hx` is the least upper bound of the $\omega$-chain `x`. -/
theorem isSupremum_chainSup (D : DCPO.{v, u, t}) (x : ℕ → D) (hx : IsChain x) :
    IsSupremum x (D.chainSup x hx) :=
  ⟨D.le_chainSup x hx, D.chainSup_le x hx⟩

/-- Monotonicity of `chainSup` for pointwise ordered $\omega$-chains. -/
theorem chainSup_mono (D : DCPO.{v, u, t}) {x y : ℕ → D} (hx : IsChain x) (hy : IsChain y)
    (hxy : ∀ n : ℕ, x n ≤ y n) :
    D.chainSup x hx ≤ D.chainSup y hy :=
  D.chainSup_le x hx (D.chainSup y hy) fun n ↦ le_trans (hxy n) (D.le_chainSup y hy n)

end DCPO

end Papers.arxiv_2407_06952
