module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Quasimodules over bounded lattices", arXiv:2411.00730,
https://arxiv.org/abs/2411.00730. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.Pentagon
public import Papers.arxiv_2411_00730.ProductClosed

/-!
# Splitting Subquasimodules

This module formalizes splitting subsets and splitting subquasimodules of quasimodules over
bounded lattices, their unconditional inclusion into closed subquasimodules, closure under
orthogonal companions when every factor is $0$-distributive, their Cartesian product
characterization, and the concrete examples $\mathbf{N}_5 \times [0, a]$ (where every closed
subquasimodule is splitting) and $\mathbf{L}_6 \times \mathbf{L}_6$ over the six-element
$0$-distributive non-modular lattice $\mathbf{L}_6 = \mathrm{WithTop}\;\mathbf{N}_5$ (where
splitting subquasimodules form a proper subset of closed subquasimodules).

## Main declarations

- `Quasimodule.IsSplitting`, `Quasimodule.isSplitting_def`, `Quasimodule.isSplitting_iff`,
  `Quasimodule.isSplitting_orthComp`,
  `Subquasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero`,
  `CanonicalQuasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero`,
  `IdealQuasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero`: splitting subsets and the
  equivalence with trivial intersection when `0 = ⊥`.
- `SplittingSubquasimodule`, `SplittingSubquasimodule.toSubquasimodule_injective`,
  `SplittingSubquasimodule.setLike`, `SplittingSubquasimodule.partialOrder`,
  `SplittingSubquasimodule.ext`, `SplittingSubquasimodule.isSplitting`,
  `SplittingSubquasimodule.instBoundedOrderCanonical`,
  `SplittingSubquasimodule.instBoundedOrderIdeal`: bundled splitting subquasimodules with
  `SetLike`, `PartialOrder`, and `BoundedOrder` on `CanonicalQuasimodule K` and
  `IdealQuasimodule K`.
- `CanonicalQuasimodule.isClosed_of_isSplitting`, `IdealQuasimodule.isClosed_of_isSplitting`,
  `SplittingSubquasimodule.toClosed`, `IdealQuasimodule.splittingToClosed`: every splitting
  subquasimodule is closed, unconditionally without assuming $0$-distributivity, inducing order
  embeddings into `ClosedSubquasimodule`.
- `SplittingSubquasimodule.orth`, `SplittingSubquasimodule.orth_orth`,
  `SplittingSubquasimodule.orth_anti`, `SplittingSubquasimodule.orthOrderIso`,
  `SplittingSubquasimodule.toClosedOrth`, `SplittingSubquasimodule.antitone_toClosedOrth`,
  `IdealQuasimodule.splittingOrth`, `IdealQuasimodule.splittingOrthOrderIso`,
  `IdealQuasimodule.splittingToClosedOrth`, `IdealQuasimodule.antitone_splittingToClosedOrth`:
  stability of splitting subquasimodules under orthogonal companion when factors are
  $0$-distributive, antitone involution, and antitone map to closed subquasimodules.
- `SplittingSubquasimodule.pi`, `SplittingSubquasimodule.projSplitting`,
  `CanonicalQuasimodule.univ_pi_isSplittingSubquasimodule_iff`,
  `CanonicalQuasimodule.splittingSubquasimoduleOrderIsoPi`: product characterization and order
  isomorphism for splitting subquasimodules of canonical quasimodules.
- `CanonicalQuasimodule.n5CrossIicA`, `CanonicalQuasimodule.n5_all_closed_isSplitting`,
  `CanonicalQuasimodule.iicA_all_isSplitting`,
  `CanonicalQuasimodule.n5CrossIicA_isClosed_iff_isSplitting`,
  `CanonicalQuasimodule.n5CrossIicA_splitting_eq_closed`,
  `CanonicalQuasimodule.n5CrossIicASplittingOrderIsoClosed`: equality $L_S(\mathbf{Q}) =
  L_C(\mathbf{Q})$ on $\mathbf{N}_5 \times [0, a]$.
- `CanonicalQuasimodule.L6ProdL6`, `CanonicalQuasimodule.l6IicC`, `CanonicalQuasimodule.l6IicB`,
  `CanonicalQuasimodule.l6NonSplittingClosed`, `CanonicalQuasimodule.l6NonSplittingClosed_orth`,
  `CanonicalQuasimodule.not_isSplitting_l6NonSplittingClosed`,
  `CanonicalQuasimodule.l6ProdL6_splitting_ssubset_closed`,
  `CanonicalQuasimodule.l6ProdL6_splitting_ne_closed`,
  `CanonicalQuasimodule.not_surjective_toClosed_l6ProdL6`: strict inclusion
  $L_S(\mathbf{Q}) \subsetneq L_C(\mathbf{Q})$ on $\mathbf{L}_6 \times \mathbf{L}_6$.

## Source correspondence

From `main.tex` (lines 658–753):

- Splitting subsets and subquasimodules (lines 660–664): `Quasimodule.IsSplitting`,
  `SplittingSubquasimodule`, `Subquasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero`,
  `CanonicalQuasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero`,
  `IdealQuasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero`.
- Example $\mathbf{N}_5 \times [0, a]$ (lines 666–668): `CanonicalQuasimodule.n5CrossIicA`,
  `CanonicalQuasimodule.n5_all_closed_isSplitting`,
  `CanonicalQuasimodule.iicA_all_isSplitting`,
  `CanonicalQuasimodule.n5CrossIicA_splitting_eq_closed`.
- Inclusion $L_S(\mathbf{Q}) \subseteq L_C(\mathbf{Q})$ (lines 672–678):
  `CanonicalQuasimodule.isClosed_of_isSplitting`, `IdealQuasimodule.isClosed_of_isSplitting`,
  `SplittingSubquasimodule.toClosed`, `IdealQuasimodule.splittingToClosed`.
- Example $\mathbf{L}_6 \times \mathbf{L}_6$ (lines 682–716): `CanonicalQuasimodule.L6ProdL6`,
  `CanonicalQuasimodule.l6NonSplittingClosed`,
  `CanonicalQuasimodule.not_isSplitting_l6NonSplittingClosed`,
  `CanonicalQuasimodule.l6ProdL6_splitting_ssubset_closed`,
  `CanonicalQuasimodule.l6ProdL6_splitting_ne_closed`.
- Orthogonal companion of a splitting subquasimodule (lines 720–734):
  `SplittingSubquasimodule.orth`, `SplittingSubquasimodule.toClosedOrth`,
  `SplittingSubquasimodule.antitone_toClosedOrth`, `IdealQuasimodule.splittingOrth`,
  `IdealQuasimodule.splittingToClosedOrth`, `IdealQuasimodule.antitone_splittingToClosedOrth`.
- Product characterization of splitting subquasimodules (lines 738–752):
  `SplittingSubquasimodule.pi`, `CanonicalQuasimodule.univ_pi_isSplittingSubquasimodule_iff`.

-/

@[expose] public section

namespace Papers.arxiv_2411_00730

section SplittingDefinitions

namespace Quasimodule

variable {Q : Type*} [Lattice Q] [OrderBot Q] [AddCommMonoid Q]

/-- A subset `A : Set Q` is splitting if every element of `Q` can be written as `a + b` with
`a ∈ A` and `b ∈ orthComp A`. -/
def IsSplitting (A : Set Q) : Prop :=
  Set.image2 (· + ·) A (orthComp A) = Set.univ

/-- Definitional characterization of `Quasimodule.IsSplitting`. -/
theorem isSplitting_def (A : Set Q) :
    IsSplitting A ↔ Set.image2 (· + ·) A (orthComp A) = Set.univ :=
  Iff.rfl

@[simp, grind =]
theorem isSplitting_iff {A : Set Q} :
    IsSplitting A ↔ ∀ x : Q, ∃ a ∈ A, ∃ b ∈ orthComp A, a + b = x := by
  rw [isSplitting_def, Set.eq_univ_iff_forall]
  simp only [Set.mem_image2]

/-- If `A : Set Q` is splitting, then its orthogonal companion `orthComp A` is also splitting. -/
theorem isSplitting_orthComp {A : Set Q} (hA : IsSplitting A) : IsSplitting (orthComp A) := by
  rw [isSplitting_iff] at hA ⊢
  intro x
  obtain ⟨a, haA, b, hbP, hab⟩ := hA x
  exact ⟨b, hbP, a, subset_orthComp_orthComp A haA, (add_comm b a).trans hab⟩

end Quasimodule

namespace Subquasimodule

/-- For a subquasimodule `P` of `Q` with `0 = ⊥`, `P ∩ P^\perp = {0}`. -/
theorem inter_orthComp_eq_singleton_zero {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q] (hbot : (0 : Q) = ⊥)
    (P : Subquasimodule L Q) :
    (P : Set Q) ∩ Quasimodule.orthComp (P : Set Q) = {(0 : Q)} := by
  rw [hbot]
  exact Quasimodule.inter_orthComp_eq_singleton_bot_of_bot_mem (hbot ▸ P.zero_mem)

/-- Equivalence characterization for a subquasimodule `P` with `0 = ⊥`: `P` is splitting if and
only if `P + P^\perp = Set.univ` and `P ∩ P^\perp = {0}`. -/
theorem isSplitting_iff_add_eq_univ_and_inter_eq_zero {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q] (hbot : (0 : Q) = ⊥)
    (P : Subquasimodule L Q) :
    Quasimodule.IsSplitting (P : Set Q) ↔
      Set.image2 (· + ·) (P : Set Q) (Quasimodule.orthComp (P : Set Q)) = Set.univ ∧
        (P : Set Q) ∩ Quasimodule.orthComp (P : Set Q) = {(0 : Q)} := by
  rw [Quasimodule.isSplitting_def]
  exact ⟨fun h ↦ ⟨h, inter_orthComp_eq_singleton_zero hbot P⟩, fun h ↦ h.1⟩

/-- When `0 = ⊥`, the trivial subquasimodule `⊥` is splitting. -/
theorem isSplitting_bot_of_zero_eq_bot {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q] [IsQuasimodule L Q]
    (hbot : (0 : Q) = ⊥) :
    Quasimodule.IsSplitting ((⊥ : Subquasimodule L Q) : Set Q) := by
  rw [Quasimodule.isSplitting_iff]
  intro x
  refine ⟨0, (⊥ : Subquasimodule L Q).zero_mem, x, ?_, zero_add x⟩
  rw [Subquasimodule.coe_bot, hbot, Quasimodule.singleton_bot_orthComp]
  trivial

/-- When `0 = ⊥`, the whole subquasimodule `⊤` is splitting. -/
theorem isSplitting_top_of_zero_eq_bot {L Q : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid Q] [SMul L Q] [Lattice Q] [OrderBot Q] (hbot : (0 : Q) = ⊥) :
    Quasimodule.IsSplitting ((⊤ : Subquasimodule L Q) : Set Q) := by
  rw [Quasimodule.isSplitting_iff]
  intro x
  refine ⟨x, Subquasimodule.mem_top, 0, ?_, add_zero x⟩
  rw [Subquasimodule.coe_top, Quasimodule.univ_orthComp, Set.mem_singleton_iff]
  exact hbot

end Subquasimodule

namespace CanonicalQuasimodule

/-- A subquasimodule `P` of `CanonicalQuasimodule K` is splitting if and only if
`P + P^\perp = Set.univ` and `P ∩ P^\perp = {0}`. -/
theorem isSplitting_iff_add_eq_univ_and_inter_eq_zero {L I : Type*} [Lattice L] [BoundedOrder L]
    {K : I → Order.Ideal L} (P : Subquasimodule L (CanonicalQuasimodule K)) :
    Quasimodule.IsSplitting (P : Set (CanonicalQuasimodule K)) ↔
      Set.image2 (· + ·) (P : Set (CanonicalQuasimodule K))
          (Quasimodule.orthComp (P : Set (CanonicalQuasimodule K))) = Set.univ ∧
        (P : Set (CanonicalQuasimodule K)) ∩
          Quasimodule.orthComp (P : Set (CanonicalQuasimodule K)) =
          {(0 : CanonicalQuasimodule K)} :=
  Subquasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero zero_eq_bot P

end CanonicalQuasimodule

namespace IdealQuasimodule

/-- A subquasimodule `P` of `IdealQuasimodule K` is splitting if and only if
`P + P^\perp = Set.univ` and `P ∩ P^\perp = {0}`. -/
theorem isSplitting_iff_add_eq_univ_and_inter_eq_zero {L : Type*} [Lattice L] [BoundedOrder L]
    {K : Order.Ideal L} (P : Subquasimodule L (IdealQuasimodule K)) :
    Quasimodule.IsSplitting (P : Set (IdealQuasimodule K)) ↔
      Set.image2 (· + ·) (P : Set (IdealQuasimodule K))
          (Quasimodule.orthComp (P : Set (IdealQuasimodule K))) = Set.univ ∧
        (P : Set (IdealQuasimodule K)) ∩
          Quasimodule.orthComp (P : Set (IdealQuasimodule K)) = {(0 : IdealQuasimodule K)} :=
  Subquasimodule.isSplitting_iff_add_eq_univ_and_inter_eq_zero zero_eq_bot P

end IdealQuasimodule

/-- A splitting subquasimodule of `Q` over a bounded lattice `L` is a subquasimodule `P` whose
carrier satisfies `P + P^\perp = Set.univ`. -/
structure SplittingSubquasimodule (L Q : Type*) [Lattice L] [BoundedOrder L] [AddCommMonoid Q]
    [SMul L Q] [Lattice Q] [OrderBot Q] extends Subquasimodule L Q where
  /-- Splitting property: `carrier + orthComp carrier = Set.univ`. -/
  isSplitting' : Quasimodule.IsSplitting carrier

namespace SplittingSubquasimodule

section Basic

variable {L Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]
  [Lattice Q] [OrderBot Q]

/-- Coercion from `SplittingSubquasimodule L Q` to `Subquasimodule L Q` is injective. -/
theorem toSubquasimodule_injective :
    Function.Injective
      (toSubquasimodule : SplittingSubquasimodule L Q → Subquasimodule L Q) := by
  intro P₁ P₂ h
  cases P₁
  cases P₂
  cases h
  rfl

/-- `SetLike` instance on `SplittingSubquasimodule L Q`, identifying it with its carrier. -/
instance setLike : SetLike (SplittingSubquasimodule L Q) Q where
  coe P := (P.toSubquasimodule : Set Q)
  coe_injective _ _ h := toSubquasimodule_injective (SetLike.coe_injective h)

/-- Inclusion partial order on `SplittingSubquasimodule L Q`. -/
instance partialOrder : PartialOrder (SplittingSubquasimodule L Q) :=
  .ofSetLike (SplittingSubquasimodule L Q)

/-- `AddSubmonoidClass` instance for `SplittingSubquasimodule L Q`. -/
instance addSubmonoidClass : AddSubmonoidClass (SplittingSubquasimodule L Q) Q where
  zero_mem P := P.toSubquasimodule.zero_mem
  add_mem {P} := P.toSubquasimodule.add_mem

/-- `SMulMemClass` instance for `SplittingSubquasimodule L Q`. -/
instance smulMemClass : SMulMemClass (SplittingSubquasimodule L Q) L Q where
  smul_mem {P} := P.toSubquasimodule.smul_mem

@[ext]
theorem ext {P₁ P₂ : SplittingSubquasimodule L Q} (h : ∀ x, x ∈ P₁ ↔ x ∈ P₂) : P₁ = P₂ :=
  SetLike.ext h

@[simp, grind =]
theorem coe_toSubquasimodule (P : SplittingSubquasimodule L Q) :
    ((P.toSubquasimodule : Subquasimodule L Q) : Set Q) = P :=
  rfl

@[simp, grind =]
theorem mem_toSubquasimodule {P : SplittingSubquasimodule L Q} {x : Q} :
    x ∈ P.toSubquasimodule ↔ x ∈ P :=
  Iff.rfl

theorem le_def {P₁ P₂ : SplittingSubquasimodule L Q} :
    P₁ ≤ P₂ ↔ P₁.toSubquasimodule ≤ P₂.toSubquasimodule :=
  Iff.rfl

/-- Every `SplittingSubquasimodule L Q` has splitting underlying set. -/
theorem isSplitting (P : SplittingSubquasimodule L Q) : Quasimodule.IsSplitting (P : Set Q) :=
  P.isSplitting'

end Basic

section BoundedOrderCanonical

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- The trivial splitting subquasimodule `{0}` of `CanonicalQuasimodule K`. -/
instance instBotCanonical : Bot (SplittingSubquasimodule L (CanonicalQuasimodule K)) where
  bot :=
    { toSubquasimodule := ⊥
      isSplitting' :=
        Subquasimodule.isSplitting_bot_of_zero_eq_bot CanonicalQuasimodule.zero_eq_bot }

/-- Default inhabited instance on `SplittingSubquasimodule L (CanonicalQuasimodule K)` given by
`⊥`. -/
instance instInhabitedCanonical :
    Inhabited (SplittingSubquasimodule L (CanonicalQuasimodule K)) :=
  ⟨⊥⟩

/-- The whole quasimodule as a splitting subquasimodule of `CanonicalQuasimodule K`. -/
instance instTopCanonical : Top (SplittingSubquasimodule L (CanonicalQuasimodule K)) where
  top :=
    { toSubquasimodule := ⊤
      isSplitting' :=
        Subquasimodule.isSplitting_top_of_zero_eq_bot CanonicalQuasimodule.zero_eq_bot }

/-- Order-bottom instance on `SplittingSubquasimodule L (CanonicalQuasimodule K)`. -/
instance instOrderBotCanonical : OrderBot (SplittingSubquasimodule L (CanonicalQuasimodule K)) where
  bot_le P x hx := by
    change x ∈ (⊥ : Subquasimodule L (CanonicalQuasimodule K)) at hx
    rw [Subquasimodule.mem_bot] at hx
    exact hx ▸ P.toSubquasimodule.zero_mem

/-- Order-top instance on `SplittingSubquasimodule L (CanonicalQuasimodule K)`. -/
instance instOrderTopCanonical : OrderTop (SplittingSubquasimodule L (CanonicalQuasimodule K)) where
  le_top _ _ _ := trivial

/-- `BoundedOrder` instance on `SplittingSubquasimodule L (CanonicalQuasimodule K)`. -/
instance instBoundedOrderCanonical :
    BoundedOrder (SplittingSubquasimodule L (CanonicalQuasimodule K)) where

@[simp]
theorem coe_bot_canonical :
    ((⊥ : SplittingSubquasimodule L (CanonicalQuasimodule K)) : Set (CanonicalQuasimodule K)) =
      {(0 : CanonicalQuasimodule K)} :=
  rfl

@[simp, grind =]
theorem mem_bot_canonical {x : CanonicalQuasimodule K} :
    x ∈ (⊥ : SplittingSubquasimodule L (CanonicalQuasimodule K)) ↔ x = 0 :=
  Set.mem_singleton_iff

@[simp]
theorem toSubquasimodule_bot_canonical :
    (⊥ : SplittingSubquasimodule L (CanonicalQuasimodule K)).toSubquasimodule = ⊥ :=
  rfl

@[simp]
theorem coe_top_canonical :
    ((⊤ : SplittingSubquasimodule L (CanonicalQuasimodule K)) : Set (CanonicalQuasimodule K)) =
      Set.univ :=
  rfl

@[simp]
theorem mem_top_canonical {x : CanonicalQuasimodule K} :
    x ∈ (⊤ : SplittingSubquasimodule L (CanonicalQuasimodule K)) :=
  trivial

@[simp]
theorem toSubquasimodule_top_canonical :
    (⊤ : SplittingSubquasimodule L (CanonicalQuasimodule K)).toSubquasimodule = ⊤ :=
  rfl

end BoundedOrderCanonical

section BoundedOrderIdeal

variable {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}

/-- The trivial splitting subquasimodule `{0}` of `IdealQuasimodule K`. -/
instance instBotIdeal : Bot (SplittingSubquasimodule L (IdealQuasimodule K)) where
  bot :=
    { toSubquasimodule := ⊥
      isSplitting' :=
        Subquasimodule.isSplitting_bot_of_zero_eq_bot IdealQuasimodule.zero_eq_bot }

/-- Default inhabited instance on `SplittingSubquasimodule L (IdealQuasimodule K)` given by `⊥`. -/
instance instInhabitedIdeal :
    Inhabited (SplittingSubquasimodule L (IdealQuasimodule K)) :=
  ⟨⊥⟩

/-- The whole quasimodule as a splitting subquasimodule of `IdealQuasimodule K`. -/
instance instTopIdeal : Top (SplittingSubquasimodule L (IdealQuasimodule K)) where
  top :=
    { toSubquasimodule := ⊤
      isSplitting' :=
        Subquasimodule.isSplitting_top_of_zero_eq_bot IdealQuasimodule.zero_eq_bot }

/-- Order-bottom instance on `SplittingSubquasimodule L (IdealQuasimodule K)`. -/
instance instOrderBotIdeal : OrderBot (SplittingSubquasimodule L (IdealQuasimodule K)) where
  bot_le P x hx := by
    change x ∈ (⊥ : Subquasimodule L (IdealQuasimodule K)) at hx
    rw [Subquasimodule.mem_bot] at hx
    exact hx ▸ P.toSubquasimodule.zero_mem

/-- Order-top instance on `SplittingSubquasimodule L (IdealQuasimodule K)`. -/
instance instOrderTopIdeal : OrderTop (SplittingSubquasimodule L (IdealQuasimodule K)) where
  le_top _ _ _ := trivial

/-- `BoundedOrder` instance on `SplittingSubquasimodule L (IdealQuasimodule K)`. -/
instance instBoundedOrderIdeal :
    BoundedOrder (SplittingSubquasimodule L (IdealQuasimodule K)) where

@[simp]
theorem coe_bot_ideal :
    ((⊥ : SplittingSubquasimodule L (IdealQuasimodule K)) : Set (IdealQuasimodule K)) =
      {(0 : IdealQuasimodule K)} :=
  rfl

@[simp, grind =]
theorem mem_bot_ideal {x : IdealQuasimodule K} :
    x ∈ (⊥ : SplittingSubquasimodule L (IdealQuasimodule K)) ↔ x = 0 :=
  Set.mem_singleton_iff

@[simp]
theorem toSubquasimodule_bot_ideal :
    (⊥ : SplittingSubquasimodule L (IdealQuasimodule K)).toSubquasimodule = ⊥ :=
  rfl

@[simp]
theorem coe_top_ideal :
    ((⊤ : SplittingSubquasimodule L (IdealQuasimodule K)) : Set (IdealQuasimodule K)) =
      Set.univ :=
  rfl

@[simp]
theorem mem_top_ideal {x : IdealQuasimodule K} :
    x ∈ (⊤ : SplittingSubquasimodule L (IdealQuasimodule K)) :=
  trivial

@[simp]
theorem toSubquasimodule_top_ideal :
    (⊤ : SplittingSubquasimodule L (IdealQuasimodule K)).toSubquasimodule = ⊤ :=
  rfl

end BoundedOrderIdeal

end SplittingSubquasimodule

end SplittingDefinitions

section SplittingImpliesClosed

private theorem isClosed_of_isSplitting_aux {Q : Type*} [Lattice Q] [OrderBot Q]
    [AddCommMonoid Q] (hzero : (0 : Q) = ⊥) (hadd : ∀ x y : Q, x + y = x ⊔ y)
    {A : Set Q} (hA : Quasimodule.IsSplitting A) : Quasimodule.IsClosed A := by
  rw [Quasimodule.isClosed_iff]
  refine Set.Subset.antisymm ?_ (Quasimodule.subset_orthComp_orthComp A)
  intro x hx
  obtain ⟨y, hyA, z, hzP, hyz⟩ := Quasimodule.isSplitting_iff.1 hA x
  have hdisj : Disjoint x z := hx z hzP
  have hzx : z ≤ x := by
    rw [← hyz, hadd]
    exact le_sup_right
  have hzbot : z = ⊥ := disjoint_self.1 (hdisj.mono_left hzx)
  have hz0 : z = 0 := hzbot.trans hzero.symm
  rw [hz0, add_zero] at hyz
  exact hyz ▸ hyA

namespace CanonicalQuasimodule

/-- Every splitting subset of `CanonicalQuasimodule K` is closed, without assuming
$0$-distributivity. -/
theorem isClosed_of_isSplitting {L I : Type*} [Lattice L] [OrderBot L] {K : I → Order.Ideal L}
    {A : Set (CanonicalQuasimodule K)} (hA : Quasimodule.IsSplitting A) :
    Quasimodule.IsClosed A :=
  isClosed_of_isSplitting_aux zero_eq_bot add_eq_sup hA

end CanonicalQuasimodule

namespace IdealQuasimodule

/-- Every splitting subset of `IdealQuasimodule K` is closed, without assuming
$0$-distributivity. -/
theorem isClosed_of_isSplitting {L : Type*} [Lattice L] [OrderBot L] {K : Order.Ideal L}
    {A : Set (IdealQuasimodule K)} (hA : Quasimodule.IsSplitting A) :
    Quasimodule.IsClosed A :=
  isClosed_of_isSplitting_aux zero_eq_bot add_eq_sup hA

end IdealQuasimodule

namespace SplittingSubquasimodule

section CanonicalToClosed

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- Order embedding sending every splitting subquasimodule of `CanonicalQuasimodule K` to the
corresponding closed subquasimodule, without assuming $0$-distributivity. -/
def toClosed :
    SplittingSubquasimodule L (CanonicalQuasimodule K) ↪o
      ClosedSubquasimodule L (CanonicalQuasimodule K) where
  toFun P := ⟨P.toSubquasimodule, CanonicalQuasimodule.isClosed_of_isSplitting P.isSplitting⟩
  inj' _ _ h :=
    toSubquasimodule_injective (congrArg ClosedSubquasimodule.toSubquasimodule h)
  map_rel_iff' := Iff.rfl

/-- Coercion of `SplittingSubquasimodule.toClosed` is injective. -/
theorem toClosed_injective :
    Function.Injective (toClosed (L := L) (K := K)) :=
  toClosed.injective

@[simp, grind =]
theorem coe_toClosed (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    (P.toClosed : Set (CanonicalQuasimodule K)) = P :=
  rfl

@[simp, grind =]
theorem toSubquasimodule_toClosed (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    P.toClosed.toSubquasimodule = P.toSubquasimodule :=
  rfl

@[simp]
theorem toClosed_bot :
    (⊥ : SplittingSubquasimodule L (CanonicalQuasimodule K)).toClosed = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_toClosed, coe_bot_canonical, CanonicalQuasimodule.coe_bot_closedSubquasimodule]

@[simp]
theorem toClosed_top :
    (⊤ : SplittingSubquasimodule L (CanonicalQuasimodule K)).toClosed = ⊤ := by
  apply SetLike.coe_injective
  rw [coe_toClosed, coe_top_canonical, ClosedSubquasimodule.coe_top]

end CanonicalToClosed

end SplittingSubquasimodule

namespace IdealQuasimodule

section IdealToClosed

variable {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}

/-- Order embedding sending every splitting subquasimodule of `IdealQuasimodule K` to the
corresponding closed subquasimodule, without assuming $0$-distributivity. -/
def splittingToClosed :
    SplittingSubquasimodule L (IdealQuasimodule K) ↪o
      ClosedSubquasimodule L (IdealQuasimodule K) where
  toFun P := ⟨P.toSubquasimodule, isClosed_of_isSplitting P.isSplitting⟩
  inj' _ _ h :=
    SplittingSubquasimodule.toSubquasimodule_injective
      (congrArg ClosedSubquasimodule.toSubquasimodule h)
  map_rel_iff' := Iff.rfl

/-- Coercion of `IdealQuasimodule.splittingToClosed` is injective. -/
theorem splittingToClosed_injective :
    Function.Injective (splittingToClosed (L := L) (K := K)) :=
  splittingToClosed.injective

@[simp, grind =]
theorem coe_splittingToClosed (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    (splittingToClosed P : Set (IdealQuasimodule K)) = P :=
  rfl

@[simp, grind =]
theorem toSubquasimodule_splittingToClosed (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    (splittingToClosed P).toSubquasimodule = P.toSubquasimodule :=
  rfl

@[simp]
theorem splittingToClosed_bot :
    splittingToClosed (⊥ : SplittingSubquasimodule L (IdealQuasimodule K)) = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_splittingToClosed, SplittingSubquasimodule.coe_bot_ideal, coe_bot_closedSubquasimodule]

@[simp]
theorem splittingToClosed_top :
    splittingToClosed (⊤ : SplittingSubquasimodule L (IdealQuasimodule K)) = ⊤ := by
  apply SetLike.coe_injective
  rw [coe_splittingToClosed, SplittingSubquasimodule.coe_top_ideal, ClosedSubquasimodule.coe_top]

end IdealToClosed

end IdealQuasimodule

end SplittingImpliesClosed

section SplittingOrthogonality

namespace SplittingSubquasimodule

section CanonicalOrth

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}
  [∀ i, IsZeroDistributive (IdealQuasimodule (K i))]

/-- Under $0$-distributivity of every factor, the orthogonal companion `P^\perp` of a splitting
subquasimodule `P` of `CanonicalQuasimodule K` is again a splitting subquasimodule. -/
def orth (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    SplittingSubquasimodule L (CanonicalQuasimodule K) where
  toSubquasimodule := CanonicalQuasimodule.orthCompSub (P : Set (CanonicalQuasimodule K))
  isSplitting' := Quasimodule.isSplitting_orthComp P.isSplitting

@[simp, grind =]
theorem coe_orth (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    (P.orth : Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem orth_orth (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    P.orth.orth = P :=
  SetLike.coe_injective (CanonicalQuasimodule.isClosed_of_isSplitting P.isSplitting)

/-- Taking the orthogonal companion reverses inclusion on `SplittingSubquasimodule`. -/
theorem orth_anti :
    Antitone (orth : SplittingSubquasimodule L (CanonicalQuasimodule K) →
      SplittingSubquasimodule L (CanonicalQuasimodule K)) :=
  fun _ _ h ↦ Quasimodule.orthComp_anti h

variable (L K) in
/-- Orthogonality defines an order-reversing involution on the poset of splitting subquasimodules
of `CanonicalQuasimodule K`. -/
def orthOrderIso :
    SplittingSubquasimodule L (CanonicalQuasimodule K) ≃o
      (SplittingSubquasimodule L (CanonicalQuasimodule K))ᵒᵈ where
  toFun P := OrderDual.toDual P.orth
  invFun P := (OrderDual.ofDual P).orth
  left_inv P := P.orth_orth
  right_inv P := OrderDual.ext (OrderDual.ofDual P).orth_orth
  map_rel_iff' {P₁ P₂} := by
    change P₂.orth ≤ P₁.orth ↔ P₁ ≤ P₂
    refine ⟨fun h ↦ ?_, fun h ↦ orth_anti h⟩
    have h' := orth_anti h
    rwa [orth_orth, orth_orth] at h'

@[simp, grind =]
theorem orthOrderIso_apply (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    orthOrderIso L K P = OrderDual.toDual P.orth :=
  rfl

@[simp, grind =]
theorem orthOrderIso_symm_apply
    (P : (SplittingSubquasimodule L (CanonicalQuasimodule K))ᵒᵈ) :
    (orthOrderIso L K).symm P = (OrderDual.ofDual P).orth :=
  rfl

/-- Orthogonal companion map from splitting subquasimodules to closed subquasimodules of
`CanonicalQuasimodule K`. -/
def toClosedOrth (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    ClosedSubquasimodule L (CanonicalQuasimodule K) :=
  P.orth.toClosed

theorem toClosedOrth_def (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    toClosedOrth P = P.orth.toClosed :=
  rfl

@[simp, grind =]
theorem coe_toClosedOrth (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    (toClosedOrth P : Set (CanonicalQuasimodule K)) =
      Quasimodule.orthComp (P : Set (CanonicalQuasimodule K)) :=
  rfl

/-- `SplittingSubquasimodule.toClosedOrth` is antitone from `SplittingSubquasimodule` to
`ClosedSubquasimodule`. -/
theorem antitone_toClosedOrth :
    Antitone (toClosedOrth : SplittingSubquasimodule L (CanonicalQuasimodule K) →
      ClosedSubquasimodule L (CanonicalQuasimodule K)) :=
  fun _ _ h ↦ Quasimodule.orthComp_anti h

/-- `toClosedOrth P` agrees with the orthogonal companion of `P.toClosed`. -/
theorem toClosedOrth_eq_toClosed_orth (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    toClosedOrth P = P.toClosed.orth :=
  rfl

end CanonicalOrth

end SplittingSubquasimodule

namespace IdealQuasimodule

section IdealOrth

variable {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}
  [IsZeroDistributive (IdealQuasimodule K)]

/-- Under $0$-distributivity of `IdealQuasimodule K`, the orthogonal companion `P^\perp` of a
splitting subquasimodule `P` is again a splitting subquasimodule. -/
def splittingOrth (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    SplittingSubquasimodule L (IdealQuasimodule K) where
  toSubquasimodule := orthCompSub (P : Set (IdealQuasimodule K))
  isSplitting' := Quasimodule.isSplitting_orthComp P.isSplitting

@[simp, grind =]
theorem coe_splittingOrth (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    (splittingOrth P : Set (IdealQuasimodule K)) =
      Quasimodule.orthComp (P : Set (IdealQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem splittingOrth_splittingOrth (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    splittingOrth (splittingOrth P) = P :=
  SetLike.coe_injective (isClosed_of_isSplitting P.isSplitting)

/-- Taking the orthogonal companion reverses inclusion on splitting subquasimodules of
`IdealQuasimodule K`. -/
theorem antitone_splittingOrth :
    Antitone (splittingOrth : SplittingSubquasimodule L (IdealQuasimodule K) →
      SplittingSubquasimodule L (IdealQuasimodule K)) :=
  fun _ _ h ↦ Quasimodule.orthComp_anti h

variable (L K) in
/-- Orthogonality defines an order-reversing involution on the poset of splitting subquasimodules
of `IdealQuasimodule K`. -/
def splittingOrthOrderIso :
    SplittingSubquasimodule L (IdealQuasimodule K) ≃o
      (SplittingSubquasimodule L (IdealQuasimodule K))ᵒᵈ where
  toFun P := OrderDual.toDual (splittingOrth P)
  invFun P := splittingOrth (OrderDual.ofDual P)
  left_inv P := splittingOrth_splittingOrth P
  right_inv P := OrderDual.ext (splittingOrth_splittingOrth (OrderDual.ofDual P))
  map_rel_iff' {P₁ P₂} := by
    change splittingOrth P₂ ≤ splittingOrth P₁ ↔ P₁ ≤ P₂
    refine ⟨fun h ↦ ?_, fun h ↦ antitone_splittingOrth h⟩
    have h' := antitone_splittingOrth h
    rwa [splittingOrth_splittingOrth, splittingOrth_splittingOrth] at h'

@[simp, grind =]
theorem splittingOrthOrderIso_apply (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    splittingOrthOrderIso L K P = OrderDual.toDual (splittingOrth P) :=
  rfl

@[simp, grind =]
theorem splittingOrthOrderIso_symm_apply
    (P : (SplittingSubquasimodule L (IdealQuasimodule K))ᵒᵈ) :
    (splittingOrthOrderIso L K).symm P = splittingOrth (OrderDual.ofDual P) :=
  rfl

/-- Orthogonal companion map from splitting subquasimodules to closed subquasimodules of
`IdealQuasimodule K`. -/
def splittingToClosedOrth (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    ClosedSubquasimodule L (IdealQuasimodule K) :=
  splittingToClosed (splittingOrth P)

theorem splittingToClosedOrth_def (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    splittingToClosedOrth P = splittingToClosed (splittingOrth P) :=
  rfl

@[simp, grind =]
theorem coe_splittingToClosedOrth (P : SplittingSubquasimodule L (IdealQuasimodule K)) :
    (splittingToClosedOrth P : Set (IdealQuasimodule K)) =
      Quasimodule.orthComp (P : Set (IdealQuasimodule K)) :=
  rfl

/-- `IdealQuasimodule.splittingToClosedOrth` is antitone from `SplittingSubquasimodule` to
`ClosedSubquasimodule`. -/
theorem antitone_splittingToClosedOrth :
    Antitone (splittingToClosedOrth : SplittingSubquasimodule L (IdealQuasimodule K) →
      ClosedSubquasimodule L (IdealQuasimodule K)) :=
  fun _ _ h ↦ Quasimodule.orthComp_anti h

end IdealOrth

end IdealQuasimodule

end SplittingOrthogonality

section SplittingProduct

namespace SplittingSubquasimodule

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- The Cartesian product of a family of splitting subquasimodules `M i` of `IdealQuasimodule (K i)`
forms a splitting subquasimodule of `CanonicalQuasimodule K`, without assuming
$0$-distributivity. -/
def pi (M : ∀ i : I, SplittingSubquasimodule L (IdealQuasimodule (K i))) :
    SplittingSubquasimodule L (CanonicalQuasimodule K) where
  toSubquasimodule := Subquasimodule.pi fun i ↦ (M i).toSubquasimodule
  isSplitting' := by
    rw [Quasimodule.isSplitting_iff]
    intro x
    have hsplit : ∀ i : I, ∃ a ∈ (M i : Set (IdealQuasimodule (K i))),
        ∃ b ∈ Quasimodule.orthComp (M i : Set (IdealQuasimodule (K i))), a + b = x i :=
      fun i ↦ Quasimodule.isSplitting_iff.1 (M i).isSplitting (x i)
    choose a ha b hb hab using hsplit
    refine ⟨a, fun i _ ↦ ha i, b, fun y hy ↦ ?_, funext hab⟩
    rw [CanonicalQuasimodule.orth_iff_forall]
    intro i
    have hdisj : Disjoint (b i) (y i) := hb i (y i) (hy i trivial)
    exact (IdealQuasimodule.orth_iff).1 hdisj

@[simp, grind =]
theorem coe_pi (M : ∀ i : I, SplittingSubquasimodule L (IdealQuasimodule (K i))) :
    (SplittingSubquasimodule.pi M : Set (CanonicalQuasimodule K)) =
      Set.pi Set.univ fun i ↦ (M i : Set (IdealQuasimodule (K i))) :=
  rfl

@[simp, grind =]
theorem mem_pi_iff {M : ∀ i : I, SplittingSubquasimodule L (IdealQuasimodule (K i))}
    {x : CanonicalQuasimodule K} :
    x ∈ SplittingSubquasimodule.pi M ↔ ∀ i : I, x i ∈ M i :=
  ⟨fun h i ↦ h i trivial, fun h i _ ↦ h i⟩

/-- The `i`-th coordinate projection of a splitting subquasimodule `P` of `CanonicalQuasimodule K`,
forming a splitting subquasimodule of `IdealQuasimodule (K i)`. -/
def projSplitting (i : I) (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    SplittingSubquasimodule L (IdealQuasimodule (K i)) where
  toSubquasimodule := CanonicalQuasimodule.projSub i P.toSubquasimodule
  isSplitting' := by
    classical
    rw [Quasimodule.isSplitting_iff]
    intro a
    let x : CanonicalQuasimodule K := fun j ↦ if h : j = i then h ▸ a else 0
    obtain ⟨y, hyP, z, hzP, hyz⟩ := Quasimodule.isSplitting_iff.1 P.isSplitting x
    refine ⟨CanonicalQuasimodule.proj i y, ⟨y, hyP, rfl⟩, CanonicalQuasimodule.proj i z, ?_, ?_⟩
    · rintro w ⟨u, huP, rfl⟩
      have hclosed := ClosedSubquasimodule.pi_projClosed_eq P.toClosed
      have hmem_pi : (fun j ↦ if h : j = i then h ▸ CanonicalQuasimodule.proj i u else 0) ∈
          ClosedSubquasimodule.pi (fun j ↦ ClosedSubquasimodule.projClosed j P.toClosed) := by
        intro j _
        dsimp only
        split_ifs with hji
        · subst hji; exact ⟨u, huP, rfl⟩
        · exact ⟨0, P.toSubquasimodule.zero_mem, CanonicalQuasimodule.proj_zero j⟩
      rw [hclosed] at hmem_pi
      have hdisj := hzP _ hmem_pi
      rw [CanonicalQuasimodule.orth_iff_forall] at hdisj
      have hi := hdisj i
      simp only [dite_true, CanonicalQuasimodule.proj_apply] at hi
      exact (IdealQuasimodule.orth_iff).2 hi
    · rw [CanonicalQuasimodule.proj_apply, CanonicalQuasimodule.proj_apply, ← Pi.add_apply, hyz]
      simp [x]

@[simp, grind =]
theorem coe_projSplitting (i : I) (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    (projSplitting i P : Set (IdealQuasimodule (K i))) =
      CanonicalQuasimodule.proj i '' (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem mem_projSplitting_iff {i : I} {P : SplittingSubquasimodule L (CanonicalQuasimodule K)}
    {a : IdealQuasimodule (K i)} :
    a ∈ projSplitting i P ↔ ∃ x ∈ P, CanonicalQuasimodule.proj i x = a :=
  Iff.rfl

/-- Taking coordinate projections followed by the product recovers any splitting subquasimodule of
`CanonicalQuasimodule K`. -/
theorem pi_projSplitting_eq (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) :
    SplittingSubquasimodule.pi (fun i ↦ projSplitting i P) = P := by
  apply SetLike.coe_injective
  have hclosed := congrArg (SetLike.coe : ClosedSubquasimodule L (CanonicalQuasimodule K) → _)
    (ClosedSubquasimodule.pi_projClosed_eq P.toClosed)
  exact hclosed

/-- Projecting a product of splitting subquasimodules onto the `i`-th coordinate recovers the
`i`-th factor. -/
theorem projSplitting_pi_eq (M : ∀ i : I, SplittingSubquasimodule L (IdealQuasimodule (K i)))
    (i : I) :
    projSplitting i (SplittingSubquasimodule.pi M) = M i := by
  classical
  apply SetLike.coe_injective
  ext a
  simp only [coe_projSplitting, coe_pi, Set.mem_image, Set.mem_pi, Set.mem_univ,
    forall_true_left, CanonicalQuasimodule.proj_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx i
  · intro ha
    refine ⟨fun j ↦ if h : j = i then h ▸ a else 0, fun j ↦ ?_, by simp⟩
    dsimp only
    split_ifs with hji
    · subst hji; exact ha
    · exact (M j).toSubquasimodule.zero_mem

end SplittingSubquasimodule

namespace CanonicalQuasimodule

variable {L I : Type*} [Lattice L] [BoundedOrder L] {K : I → Order.Ideal L}

/-- A product `Set.pi Set.univ M` is the carrier of a splitting subquasimodule of
`CanonicalQuasimodule K` if and only if each `M i` is the carrier of a splitting subquasimodule of
`IdealQuasimodule (K i)`. -/
theorem univ_pi_isSplittingSubquasimodule_iff (M : ∀ i : I, Set (IdealQuasimodule (K i))) :
    (∃ P : SplittingSubquasimodule L (CanonicalQuasimodule K),
        (P : Set (CanonicalQuasimodule K)) = Set.pi Set.univ M) ↔
      ∀ i : I, ∃ Pᵢ : SplittingSubquasimodule L (IdealQuasimodule (K i)),
        (Pᵢ : Set (IdealQuasimodule (K i))) = M i := by
  classical
  constructor
  · rintro ⟨P, hP⟩ i
    refine ⟨SplittingSubquasimodule.projSplitting i P, ?_⟩
    rw [SplittingSubquasimodule.coe_projSplitting, hP]
    ext a
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, proj_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx i
    · intro ha
      have hzero : (0 : CanonicalQuasimodule K) ∈ Set.pi Set.univ M := by
        rw [← hP]
        exact P.toSubquasimodule.zero_mem
      refine ⟨fun j ↦ if h : j = i then h ▸ a else 0, fun j ↦ ?_, by simp⟩
      dsimp only
      split_ifs with hji
      · subst hji; exact ha
      · exact hzero j trivial
  · intro h
    choose Pᵢ hPᵢ using h
    refine ⟨SplittingSubquasimodule.pi Pᵢ, ?_⟩
    rw [SplittingSubquasimodule.coe_pi]
    simp only [hPᵢ]

variable (L K) in
/-- Order isomorphism between the poset of splitting subquasimodules of `CanonicalQuasimodule K`
and the dependent product of the posets of splitting subquasimodules of the ideal factors
`IdealQuasimodule (K i)`. -/
def splittingSubquasimoduleOrderIsoPi :
    SplittingSubquasimodule L (CanonicalQuasimodule K) ≃o
      ∀ i : I, SplittingSubquasimodule L (IdealQuasimodule (K i)) where
  toFun P i := SplittingSubquasimodule.projSplitting i P
  invFun Pᵢ := SplittingSubquasimodule.pi Pᵢ
  left_inv P := SplittingSubquasimodule.pi_projSplitting_eq P
  right_inv Pᵢ := funext fun i ↦ SplittingSubquasimodule.projSplitting_pi_eq Pᵢ i
  map_rel_iff' {P₁ P₂} := by
    constructor
    · intro h x hx
      have h' : SplittingSubquasimodule.pi
            (fun i ↦ SplittingSubquasimodule.projSplitting i P₁) ≤
          SplittingSubquasimodule.pi
            (fun i ↦ SplittingSubquasimodule.projSplitting i P₂) := by
        intro w hw i hi
        exact h i (hw i hi)
      rw [SplittingSubquasimodule.pi_projSplitting_eq,
        SplittingSubquasimodule.pi_projSplitting_eq] at h'
      exact h' hx
    · rintro h i _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

@[simp, grind =]
theorem coe_splittingSubquasimoduleOrderIsoPi_apply
    (P : SplittingSubquasimodule L (CanonicalQuasimodule K)) (i : I) :
    (splittingSubquasimoduleOrderIsoPi L K P i : Set (IdealQuasimodule (K i))) =
      proj i '' (P : Set (CanonicalQuasimodule K)) :=
  rfl

@[simp, grind =]
theorem coe_splittingSubquasimoduleOrderIsoPi_symm_apply
    (Pᵢ : ∀ i : I, SplittingSubquasimodule L (IdealQuasimodule (K i))) :
    ((splittingSubquasimoduleOrderIsoPi L K).symm Pᵢ : Set (CanonicalQuasimodule K)) =
      Set.pi Set.univ fun i ↦ (Pᵢ i : Set (IdealQuasimodule (K i))) :=
  rfl

end CanonicalQuasimodule

end SplittingProduct

section N5CrossIicAExample

namespace CanonicalQuasimodule

/-- The ideal family `[⊤, [0, a]]` on `Fin 2` over the pentagon lattice `PentagonN5`. -/
def n5CrossIicAFamily : Fin 2 → Order.Ideal PentagonN5 :=
  fun i ↦ if i = 0 then ⊤ else Order.Ideal.principal .a

@[simp, grind =]
theorem n5CrossIicAFamily_zero : n5CrossIicAFamily 0 = ⊤ :=
  rfl

@[simp, grind =]
theorem n5CrossIicAFamily_one : n5CrossIicAFamily 1 = Order.Ideal.principal .a := by
  simp [n5CrossIicAFamily]

/-- The canonical quasimodule $\mathbf{N}_5 \times [0, a]$ over `PentagonN5`. -/
abbrev n5CrossIicA := CanonicalQuasimodule n5CrossIicAFamily

private theorem pentagonN5_disjoint_a_cases {v : PentagonN5} (hv : v ⊓ .a = .bot) :
    v = .bot ∨ v = .c := by
  cases v with
  | bot => exact Or.inl rfl
  | a => simp at hv
  | b => simp at hv
  | c => exact Or.inr rfl
  | top => simp at hv

private theorem pentagonN5_le_a_cases {v : PentagonN5} (hv : v ≤ .a) :
    v = .bot ∨ v = .a := by
  rw [PentagonN5.le_def] at hv
  cases v with
  | bot => exact Or.inl rfl
  | a => exact Or.inr rfl
  | b => simp at hv
  | c => simp at hv
  | top => simp at hv

/-- Every closed subquasimodule of `IdealQuasimodule (⊤ : Order.Ideal PentagonN5)` is
splitting. -/
theorem n5_all_closed_isSplitting
    (P : Subquasimodule PentagonN5 (IdealQuasimodule (⊤ : Order.Ideal PentagonN5)))
    (hP : Quasimodule.IsClosed (P : Set (IdealQuasimodule (⊤ : Order.Ideal PentagonN5)))) :
    Quasimodule.IsSplitting (P : Set (IdealQuasimodule (⊤ : Order.Ideal PentagonN5))) := by
  let e : PentagonN5 → IdealQuasimodule (⊤ : Order.Ideal PentagonN5) := fun v ↦ ⟨v, trivial⟩
  rw [Quasimodule.isSplitting_iff]
  by_cases htop : e .top ∈ P
  · intro x
    have hxP : x ∈ P := by
      have hsmul : x.val • e .top = x := by
        ext
        simp [e]
      exact hsmul ▸ P.smul_mem x.val htop
    exact ⟨x, hxP, 0, fun _ _ ↦ disjoint_bot_left, add_zero x⟩
  · by_cases hc : e .c ∈ P
    · have ha_not : e .a ∉ P := fun ha ↦ by
        have hsum : e .a + e .c = e .top := by
          ext
          simp [e]
        exact htop (hsum ▸ P.add_mem ha hc)
      have hb_not : e .b ∉ P := fun hb ↦ by
        have hsum : e .b + e .c = e .top := by
          ext
          simp [e]
        exact htop (hsum ▸ P.add_mem hb hc)
      have hy_cases : ∀ y ∈ P, y.val = .bot ∨ y.val = .c := by
        intro y hyP
        cases hy : y.val with
        | bot => exact Or.inl rfl
        | a =>
          exfalso
          have hyeq : y = e .a := IdealQuasimodule.ext hy
          exact ha_not (hyeq ▸ hyP)
        | b =>
          exfalso
          have hyeq : y = e .b := IdealQuasimodule.ext hy
          exact hb_not (hyeq ▸ hyP)
        | c => exact Or.inr rfl
        | top =>
          exfalso
          have hyeq : y = e .top := IdealQuasimodule.ext hy
          exact htop (hyeq ▸ hyP)
      have ha_orth : e .a ∈ Quasimodule.orthComp (P : Set _) := by
        intro y hyP
        rw [IdealQuasimodule.orth_iff]
        rcases hy_cases y hyP with h | h <;> simp [e, h]
      have hb_orth : e .b ∈ Quasimodule.orthComp (P : Set _) := by
        intro y hyP
        rw [IdealQuasimodule.orth_iff]
        rcases hy_cases y hyP with h | h <;> simp [e, h]
      intro x
      cases hx : x.val with
      | bot =>
        exact ⟨0, P.zero_mem, 0, fun _ _ ↦ disjoint_bot_left,
          IdealQuasimodule.ext (by simp [hx])⟩
      | a =>
        exact ⟨0, P.zero_mem, e .a, ha_orth, IdealQuasimodule.ext (by simp [e, hx])⟩
      | b =>
        exact ⟨0, P.zero_mem, e .b, hb_orth, IdealQuasimodule.ext (by simp [e, hx])⟩
      | c =>
        exact ⟨e .c, hc, 0, fun _ _ ↦ disjoint_bot_left, IdealQuasimodule.ext (by simp [e, hx])⟩
      | top =>
        exact ⟨e .c, hc, e .a, ha_orth, IdealQuasimodule.ext (by simp [e, hx])⟩
    · have ha_imp_b : e .a ∈ P → e .b ∈ P := by
        intro ha
        have hb_cc : e .b ∈ Quasimodule.orthComp (Quasimodule.orthComp (P : Set _)) := by
          intro z hz
          have hdisj := hz (e .a) ha
          rw [IdealQuasimodule.orth_iff] at hdisj ⊢
          rcases pentagonN5_disjoint_a_cases hdisj with h | h <;> simp [e, h]
        rw [Quasimodule.isClosed_iff.1 hP] at hb_cc
        exact hb_cc
      by_cases hb : e .b ∈ P
      · have ha : e .a ∈ P := by
          have hsmul : PentagonN5.a • e .b = e .a := by ext; simp [e]
          exact hsmul ▸ P.smul_mem .a hb
        have hc_orth : e .c ∈ Quasimodule.orthComp (P : Set _) := by
          intro y hyP
          rw [IdealQuasimodule.orth_iff]
          cases hy : y.val with
          | bot | a | b => simp [e]
          | c => exact absurd ((IdealQuasimodule.ext hy : y = e .c) ▸ hyP) hc
          | top => exact absurd ((IdealQuasimodule.ext hy : y = e .top) ▸ hyP) htop
        intro x
        cases hx : x.val with
        | bot =>
          exact ⟨0, P.zero_mem, 0, fun _ _ ↦ disjoint_bot_left,
            IdealQuasimodule.ext (by simp [hx])⟩
        | a =>
          exact ⟨e .a, ha, 0, fun _ _ ↦ disjoint_bot_left,
            IdealQuasimodule.ext (by simp [e, hx])⟩
        | b =>
          exact ⟨e .b, hb, 0, fun _ _ ↦ disjoint_bot_left,
            IdealQuasimodule.ext (by simp [e, hx])⟩
        | c =>
          exact ⟨0, P.zero_mem, e .c, hc_orth, IdealQuasimodule.ext (by simp [e, hx])⟩
        | top =>
          exact ⟨e .b, hb, e .c, hc_orth, IdealQuasimodule.ext (by simp [e, hx])⟩
      · have ha_not : e .a ∉ P := fun ha ↦ hb (ha_imp_b ha)
        have hy_zero : ∀ y ∈ P, y = 0 := by
          intro y hyP
          apply IdealQuasimodule.ext
          rw [IdealQuasimodule.val_zero, PentagonN5.bot_eq]
          cases hy : y.val with
          | bot => rfl
          | a => exact absurd ((IdealQuasimodule.ext hy : y = e .a) ▸ hyP) ha_not
          | b => exact absurd ((IdealQuasimodule.ext hy : y = e .b) ▸ hyP) hb
          | c => exact absurd ((IdealQuasimodule.ext hy : y = e .c) ▸ hyP) hc
          | top => exact absurd ((IdealQuasimodule.ext hy : y = e .top) ▸ hyP) htop
        intro x
        refine ⟨0, P.zero_mem, x, ?_, zero_add x⟩
        intro y hyP
        rw [hy_zero y hyP, IdealQuasimodule.zero_eq_bot]
        exact disjoint_bot_right

/-- Every subquasimodule of `IdealQuasimodule (Order.Ideal.principal (.a : PentagonN5))` is
splitting. -/
theorem iicA_all_isSplitting
    (P : Subquasimodule PentagonN5
      (IdealQuasimodule (Order.Ideal.principal (.a : PentagonN5)))) :
    Quasimodule.IsSplitting
      (P : Set (IdealQuasimodule (Order.Ideal.principal (.a : PentagonN5)))) := by
  let elemA : IdealQuasimodule (Order.Ideal.principal (.a : PentagonN5)) :=
    ⟨.a, Order.Ideal.mem_principal_self⟩
  rw [Quasimodule.isSplitting_iff]
  by_cases ha : elemA ∈ P
  · intro x
    have hxP : x ∈ P := by
      rcases pentagonN5_le_a_cases (Order.Ideal.mem_principal.1 x.mem) with hbot | hxa
      · exact (IdealQuasimodule.ext hbot : x = 0) ▸ P.zero_mem
      · exact (IdealQuasimodule.ext hxa : x = elemA) ▸ ha
    exact ⟨x, hxP, 0, fun _ _ ↦ disjoint_bot_left, add_zero x⟩
  · have hy_zero : ∀ y ∈ P, y = 0 := by
      intro y hyP
      rcases pentagonN5_le_a_cases (Order.Ideal.mem_principal.1 y.mem) with hbot | hya
      · exact IdealQuasimodule.ext hbot
      · exact absurd ((IdealQuasimodule.ext hya : y = elemA) ▸ hyP) ha
    intro x
    refine ⟨0, P.zero_mem, x, ?_, zero_add x⟩
    intro y hyP
    rw [hy_zero y hyP, IdealQuasimodule.zero_eq_bot]
    exact disjoint_bot_right

/-- A subquasimodule of `n5CrossIicA` is closed if and only if it is splitting. -/
theorem n5CrossIicA_isClosed_iff_isSplitting (P : Subquasimodule PentagonN5 n5CrossIicA) :
    Quasimodule.IsClosed (P : Set n5CrossIicA) ↔ Quasimodule.IsSplitting (P : Set n5CrossIicA) := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ isClosed_of_isSplitting hP⟩
  let C : ClosedSubquasimodule PentagonN5 n5CrossIicA := ⟨P, hP⟩
  have hpi : (P : Set n5CrossIicA) =
      Set.pi Set.univ fun i : Fin 2 ↦
        (ClosedSubquasimodule.projClosed i C : Set (IdealQuasimodule (n5CrossIicAFamily i))) := by
    have heq := congrArg (SetLike.coe : ClosedSubquasimodule PentagonN5 n5CrossIicA → _)
      (ClosedSubquasimodule.pi_projClosed_eq C)
    exact heq.symm
  have hfac : ∀ i : Fin 2, ∃ Pᵢ : SplittingSubquasimodule PentagonN5
      (IdealQuasimodule (n5CrossIicAFamily i)),
      (Pᵢ : Set (IdealQuasimodule (n5CrossIicAFamily i))) =
        (ClosedSubquasimodule.projClosed i C : Set (IdealQuasimodule (n5CrossIicAFamily i))) := by
    intro i
    rcases i with ⟨_ | k, hk⟩
    · have h0 : Quasimodule.IsSplitting
          ((ClosedSubquasimodule.projClosed 0 C).toSubquasimodule :
            Set (IdealQuasimodule (n5CrossIicAFamily 0))) :=
        n5_all_closed_isSplitting (ClosedSubquasimodule.projClosed 0 C).toSubquasimodule
          (ClosedSubquasimodule.projClosed 0 C).isClosed
      exact ⟨⟨(ClosedSubquasimodule.projClosed 0 C).toSubquasimodule, h0⟩, rfl⟩
    · obtain rfl : k = 0 := by omega
      have h1 : Quasimodule.IsSplitting
          ((ClosedSubquasimodule.projClosed 1 C).toSubquasimodule :
            Set (IdealQuasimodule (n5CrossIicAFamily 1))) :=
        iicA_all_isSplitting (ClosedSubquasimodule.projClosed 1 C).toSubquasimodule
      exact ⟨⟨(ClosedSubquasimodule.projClosed 1 C).toSubquasimodule, h1⟩, rfl⟩
  obtain ⟨S, hS⟩ := (univ_pi_isSplittingSubquasimodule_iff (L := PentagonN5)
    (fun i ↦ (ClosedSubquasimodule.projClosed i C :
      Set (IdealQuasimodule (n5CrossIicAFamily i))))).2 hfac
  rw [hpi, ← hS]
  exact S.isSplitting

/-- Equality $L_S(\mathbf{N}_5 \times [0, a]) = L_C(\mathbf{N}_5 \times [0, a])$. -/
theorem n5CrossIicA_splitting_eq_closed :
    {P : Subquasimodule PentagonN5 n5CrossIicA | Quasimodule.IsSplitting (P : Set n5CrossIicA)} =
      {P : Subquasimodule PentagonN5 n5CrossIicA | Quasimodule.IsClosed (P : Set n5CrossIicA)} := by
  ext P
  exact (n5CrossIicA_isClosed_iff_isSplitting P).symm

/-- On `n5CrossIicA`, `SplittingSubquasimodule.toClosed` is bijective. -/
theorem n5CrossIicA_toClosed_bijective :
    Function.Bijective
      (SplittingSubquasimodule.toClosed (L := PentagonN5) (K := n5CrossIicAFamily)) := by
  refine ⟨SplittingSubquasimodule.toClosed_injective, fun C ↦ ?_⟩
  have hsplit := (n5CrossIicA_isClosed_iff_isSplitting C.toSubquasimodule).1 C.isClosed
  exact ⟨⟨C.toSubquasimodule, hsplit⟩, rfl⟩

/-- Order isomorphism between splitting and closed subquasimodules of `n5CrossIicA`. -/
def n5CrossIicASplittingOrderIsoClosed :
    SplittingSubquasimodule PentagonN5 n5CrossIicA ≃o
      ClosedSubquasimodule PentagonN5 n5CrossIicA where
  toFun := SplittingSubquasimodule.toClosed
  invFun C :=
    ⟨C.toSubquasimodule,
      (n5CrossIicA_isClosed_iff_isSplitting C.toSubquasimodule).1 C.isClosed⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem n5CrossIicASplittingOrderIsoClosed_apply
    (P : SplittingSubquasimodule PentagonN5 n5CrossIicA) :
    n5CrossIicASplittingOrderIsoClosed P = P.toClosed :=
  rfl

@[simp, grind =]
theorem coe_n5CrossIicASplittingOrderIsoClosed_symm_apply
    (C : ClosedSubquasimodule PentagonN5 n5CrossIicA) :
    (n5CrossIicASplittingOrderIsoClosed.symm C : Set n5CrossIicA) = C :=
  rfl

end CanonicalQuasimodule

end N5CrossIicAExample

section L6ProdL6Counterexample

namespace CanonicalQuasimodule

/-- The canonical quasimodule $\mathbf{L}_6 \times \mathbf{L}_6$ over the six-element
non-modular $0$-distributive lattice $\mathbf{L}_6 = \mathrm{WithTop}\;\mathbf{N}_5$. -/
abbrev L6ProdL6 :=
  CanonicalQuasimodule (fun _ : Fin 2 ↦ (⊤ : Order.Ideal (WithTop PentagonN5)))

/-- `WithTop PentagonN5` and all factors of `L6ProdL6` are $0$-distributive while
`WithTop PentagonN5` is non-modular. -/
theorem l6ProdL6_zeroDistributive_and_nonModular :
    IsZeroDistributive (WithTop PentagonN5) ∧
      ¬ IsModularLattice (WithTop PentagonN5) ∧
      IsZeroDistributive L6ProdL6 :=
  ⟨PentagonN5.isZeroDistributive_withTop, PentagonN5.not_isModularLattice_withTop,
    instIsZeroDistributive⟩

private theorem withTop_pentagonN5_inf_c_eq_bot {u : WithTop PentagonN5}
    (hu : u ⊓ (PentagonN5.c : WithTop PentagonN5) = ⊥) :
    u ≤ (PentagonN5.b : WithTop PentagonN5) := by
  cases u with
  | top =>
    rw [top_inf_eq, ← WithTop.coe_bot, WithTop.coe_inj] at hu
    cases hu
  | coe v =>
    rw [← WithTop.coe_inf, ← WithTop.coe_bot, WithTop.coe_inj, PentagonN5.inf_eq_infFun,
      PentagonN5.bot_eq] at hu
    rw [WithTop.coe_le_coe, PentagonN5.le_def]
    cases v <;> simp at hu ⊢

private theorem withTop_pentagonN5_inf_b_eq_bot {u : WithTop PentagonN5}
    (hu : u ⊓ (PentagonN5.b : WithTop PentagonN5) = ⊥) :
    u ≤ (PentagonN5.c : WithTop PentagonN5) := by
  cases u with
  | top =>
    rw [top_inf_eq, ← WithTop.coe_bot, WithTop.coe_inj] at hu
    cases hu
  | coe v =>
    rw [← WithTop.coe_inf, ← WithTop.coe_bot, WithTop.coe_inj, PentagonN5.inf_eq_infFun,
      PentagonN5.bot_eq] at hu
    rw [WithTop.coe_le_coe, PentagonN5.le_def]
    cases v <;> simp at hu ⊢

/-- The closed subquasimodule `[0, PentagonN5.c]` of
`IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))`. -/
def l6IicC :
    ClosedSubquasimodule (WithTop PentagonN5)
      (IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))) where
  toSubquasimodule :=
    { carrier := {x | x.val ≤ (PentagonN5.c : WithTop PentagonN5)}
      zero_mem' := by
        change (0 : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))).val ≤ _
        exact bot_le
      add_mem' := fun hx hy ↦ by
        change (_ + _ : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))).val ≤ _
        rw [IdealQuasimodule.val_add]
        exact sup_le hx hy
      smul_mem' := fun a _ hx ↦ by
        change (a • _ : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))).val ≤ _
        rw [IdealQuasimodule.val_smul]
        exact inf_le_right.trans hx }
  isClosed' := by
    rw [Quasimodule.isClosed_iff]
    refine Set.Subset.antisymm ?_ (Quasimodule.subset_orthComp_orthComp _)
    intro x hx
    change x.val ≤ (PentagonN5.c : WithTop PentagonN5)
    have hb_orth : (⟨(PentagonN5.b : WithTop PentagonN5), trivial⟩ :
        IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))) ∈
        Quasimodule.orthComp (({x : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5)) |
          x.val ≤ (PentagonN5.c : WithTop PentagonN5)} : Set _)) := by
      intro y hy
      rw [IdealQuasimodule.orth_iff]
      change y.val ≤ (PentagonN5.c : WithTop PentagonN5) at hy
      have hle : (PentagonN5.b : WithTop PentagonN5) ⊓ y.val ≤
          (PentagonN5.b : WithTop PentagonN5) ⊓ (PentagonN5.c : WithTop PentagonN5) :=
        inf_le_inf_left _ hy
      have hbc : (PentagonN5.b : WithTop PentagonN5) ⊓ (PentagonN5.c : WithTop PentagonN5) = ⊥ := by
        rw [← WithTop.coe_inf, ← WithTop.coe_bot, WithTop.coe_inj]
        simp
      exact le_antisymm (hle.trans hbc.le) bot_le
    have hdisj := hx _ hb_orth
    rw [IdealQuasimodule.orth_iff] at hdisj
    exact withTop_pentagonN5_inf_b_eq_bot hdisj

@[simp, grind =]
theorem mem_l6IicC_iff {x : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))} :
    x ∈ l6IicC ↔ x.val ≤ (PentagonN5.c : WithTop PentagonN5) :=
  Iff.rfl

/-- The closed subquasimodule `[0, PentagonN5.b]` of
`IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))`. -/
def l6IicB :
    ClosedSubquasimodule (WithTop PentagonN5)
      (IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))) where
  toSubquasimodule :=
    { carrier := {x | x.val ≤ (PentagonN5.b : WithTop PentagonN5)}
      zero_mem' := by
        change (0 : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))).val ≤ _
        exact bot_le
      add_mem' := fun hx hy ↦ by
        change (_ + _ : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))).val ≤ _
        rw [IdealQuasimodule.val_add]
        exact sup_le hx hy
      smul_mem' := fun a _ hx ↦ by
        change (a • _ : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))).val ≤ _
        rw [IdealQuasimodule.val_smul]
        exact inf_le_right.trans hx }
  isClosed' := by
    rw [Quasimodule.isClosed_iff]
    refine Set.Subset.antisymm ?_ (Quasimodule.subset_orthComp_orthComp _)
    intro x hx
    change x.val ≤ (PentagonN5.b : WithTop PentagonN5)
    have hc_orth : (⟨(PentagonN5.c : WithTop PentagonN5), trivial⟩ :
        IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))) ∈
        Quasimodule.orthComp (({x : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5)) |
          x.val ≤ (PentagonN5.b : WithTop PentagonN5)} : Set _)) := by
      intro y hy
      rw [IdealQuasimodule.orth_iff]
      change y.val ≤ (PentagonN5.b : WithTop PentagonN5) at hy
      have hle : (PentagonN5.c : WithTop PentagonN5) ⊓ y.val ≤
          (PentagonN5.c : WithTop PentagonN5) ⊓ (PentagonN5.b : WithTop PentagonN5) :=
        inf_le_inf_left _ hy
      have hcb : (PentagonN5.c : WithTop PentagonN5) ⊓ (PentagonN5.b : WithTop PentagonN5) = ⊥ := by
        rw [← WithTop.coe_inf, ← WithTop.coe_bot, WithTop.coe_inj]
        simp
      exact le_antisymm (hle.trans hcb.le) bot_le
    have hdisj := hx _ hc_orth
    rw [IdealQuasimodule.orth_iff] at hdisj
    exact withTop_pentagonN5_inf_c_eq_bot hdisj

@[simp, grind =]
theorem mem_l6IicB_iff {x : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5))} :
    x ∈ l6IicB ↔ x.val ≤ (PentagonN5.b : WithTop PentagonN5) :=
  Iff.rfl

/-- The closed subquasimodule `[0, PentagonN5.c] × [0, PentagonN5.b]` of `L6ProdL6`. -/
def l6NonSplittingClosed : ClosedSubquasimodule (WithTop PentagonN5) L6ProdL6 :=
  ClosedSubquasimodule.pi fun i ↦ if i = 0 then l6IicC else l6IicB

@[simp, grind =]
theorem mem_l6NonSplittingClosed_iff {x : L6ProdL6} :
    x ∈ l6NonSplittingClosed ↔
      (x 0).val ≤ (PentagonN5.c : WithTop PentagonN5) ∧
        (x 1).val ≤ (PentagonN5.b : WithTop PentagonN5) := by
  rw [l6NonSplittingClosed, ClosedSubquasimodule.mem_pi_iff, Fin.forall_fin_two]
  simp

/-- The orthogonal companion of `l6NonSplittingClosed` is `[0, PentagonN5.b] × [0, PentagonN5.c]`.
-/
theorem l6NonSplittingClosed_orth :
    l6NonSplittingClosed.orth =
      ClosedSubquasimodule.pi fun i ↦ if i = 0 then l6IicB else l6IicC := by
  apply SetLike.coe_injective
  rw [ClosedSubquasimodule.coe_orth, ClosedSubquasimodule.coe_pi]
  ext x
  simp only [Quasimodule.mem_orthComp_iff, SetLike.mem_coe, mem_l6NonSplittingClosed_iff,
    orth_iff_forall, Fin.forall_fin_two, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have h0 :=
        (hx (fun i ↦ if i = 0 then ⟨(PentagonN5.c : WithTop PentagonN5), trivial⟩ else 0)
          ⟨le_rfl, bot_le⟩).1
      simpa using withTop_pentagonN5_inf_c_eq_bot h0
    · have h1 :=
        (hx (fun i ↦ if i = 0 then 0 else ⟨(PentagonN5.b : WithTop PentagonN5), trivial⟩)
          ⟨bot_le, le_rfl⟩).2
      simpa using withTop_pentagonN5_inf_b_eq_bot h1
  · rintro ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩
    simp only [↓reduceIte, mem_l6IicB_iff] at hx0
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mem_l6IicC_iff] at hx1
    refine ⟨le_antisymm ((inf_le_inf hx0 hy0).trans ?_) bot_le,
      le_antisymm ((inf_le_inf hx1 hy1).trans ?_) bot_le⟩
    · rw [← WithTop.coe_inf, ← WithTop.coe_bot, WithTop.coe_le_coe]
      simp
    · rw [← WithTop.coe_inf, ← WithTop.coe_bot, WithTop.coe_le_coe]
      simp

/-- `(⊤, ⊤)` does not lie in `l6NonSplittingClosed + (l6NonSplittingClosed)^\perp`. -/
theorem l6ProdL6_topVec_notMem_add_orthComp :
    (fun _ : Fin 2 ↦ (⟨⊤, trivial⟩ : IdealQuasimodule (⊤ : Order.Ideal (WithTop PentagonN5)))) ∉
      Set.image2 (· + ·) (l6NonSplittingClosed : Set L6ProdL6)
        (Quasimodule.orthComp (l6NonSplittingClosed : Set L6ProdL6)) := by
  rintro ⟨a, ha, b, hb, hab⟩
  dsimp only at hab
  rw [SetLike.mem_coe, mem_l6NonSplittingClosed_iff] at ha
  let v0 : L6ProdL6 :=
    fun i ↦ if i = 0 then ⟨(PentagonN5.c : WithTop PentagonN5), trivial⟩ else 0
  have hv0 : v0 ∈ l6NonSplittingClosed := by
    rw [mem_l6NonSplittingClosed_iff]
    exact ⟨le_rfl, bot_le⟩
  have hdisj := hb v0 hv0
  rw [orth_iff_forall] at hdisj
  have hb0 : (b 0).val ≤ (PentagonN5.b : WithTop PentagonN5) := by
    have h0 := hdisj 0
    simp only [v0, ↓reduceIte] at h0
    exact withTop_pentagonN5_inf_c_eq_bot h0
  have h0eq := congrArg (fun f : L6ProdL6 ↦ (f 0).val) hab
  rw [Pi.add_apply, IdealQuasimodule.val_add] at h0eq
  have hle : (a 0).val ⊔ (b 0).val ≤ (PentagonN5.top : WithTop PentagonN5) := by
    refine (sup_le_sup ha.1 hb0).trans ?_
    rw [← WithTop.coe_sup, WithTop.coe_le_coe]
    simp
  rw [h0eq] at hle
  exact not_le_of_gt (WithTop.coe_lt_top (PentagonN5.top : PentagonN5)) hle

/-- The closed subquasimodule `l6NonSplittingClosed` of `L6ProdL6` is not splitting. -/
theorem not_isSplitting_l6NonSplittingClosed :
    ¬ Quasimodule.IsSplitting (l6NonSplittingClosed : Set L6ProdL6) := by
  intro h
  rw [Quasimodule.isSplitting_def, Set.eq_univ_iff_forall] at h
  exact l6ProdL6_topVec_notMem_add_orthComp
    (h fun _ ↦ ⟨⊤, trivial⟩)

/-- Strict inclusion $L_S(\mathbf{L}_6 \times \mathbf{L}_6) \subsetneq
L_C(\mathbf{L}_6 \times \mathbf{L}_6)$. -/
theorem l6ProdL6_splitting_ssubset_closed :
    {P : Subquasimodule (WithTop PentagonN5) L6ProdL6 |
        Quasimodule.IsSplitting (P : Set L6ProdL6)} ⊂
      {P : Subquasimodule (WithTop PentagonN5) L6ProdL6 |
        Quasimodule.IsClosed (P : Set L6ProdL6)} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun P hP ↦ isClosed_of_isSplitting hP, fun heq ↦ ?_⟩
  have hmem : l6NonSplittingClosed.toSubquasimodule ∈
      {P : Subquasimodule (WithTop PentagonN5) L6ProdL6 |
        Quasimodule.IsClosed (P : Set L6ProdL6)} :=
    l6NonSplittingClosed.isClosed
  rw [← heq] at hmem
  exact not_isSplitting_l6NonSplittingClosed hmem

/-- `L_S(L6ProdL6) ≠ L_C(L6ProdL6)`. -/
theorem l6ProdL6_splitting_ne_closed :
    {P : Subquasimodule (WithTop PentagonN5) L6ProdL6 |
        Quasimodule.IsSplitting (P : Set L6ProdL6)} ≠
      {P : Subquasimodule (WithTop PentagonN5) L6ProdL6 |
        Quasimodule.IsClosed (P : Set L6ProdL6)} :=
  l6ProdL6_splitting_ssubset_closed.ne

/-- On `L6ProdL6`, `SplittingSubquasimodule.toClosed` is not surjective. -/
theorem not_surjective_toClosed_l6ProdL6 :
    ¬ Function.Surjective (SplittingSubquasimodule.toClosed (L := WithTop PentagonN5)
      (K := fun _ : Fin 2 ↦ (⊤ : Order.Ideal (WithTop PentagonN5)))) := by
  rintro hsurj
  obtain ⟨P, hP⟩ := hsurj l6NonSplittingClosed
  apply not_isSplitting_l6NonSplittingClosed
  rw [← hP, SplittingSubquasimodule.coe_toClosed]
  exact P.isSplitting

end CanonicalQuasimodule

end L6ProdL6Counterexample

end Papers.arxiv_2411_00730
