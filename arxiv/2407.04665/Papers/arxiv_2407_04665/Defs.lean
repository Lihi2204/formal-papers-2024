module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Lower spaces of
   multiplicative lattices", arXiv:2407.04665v1, https://arxiv.org/abs/2407.04665v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import PaperLib.Order.MultiplicativeLattice.Basic
public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Topology.Order.LowerUpperTopology

import Mathlib.Order.Irreducible

/-!
# Multiplicative Lattices, Distinguished Element Classes, and Lower Spaces

This module sets up the algebraic and order-theoretic foundations for Amartya Goswami's
*Lower spaces of multiplicative lattices* (`arXiv:2407.04665v1`):

- **Multiplicative lattices (`IsQuantale` + `MultiplicativeLattice.IsIntegral`)**: commutative
  unital quantales `[CompleteLattice L] [CommMonoid L] [IsQuantale L]` satisfying
  `MultiplicativeLattice.IsIntegral L` (`(1 : L) = ⊤`), instantiated on ideals `Ideal R` of any
  commutative semiring `R` and on power sets `Set α`.
- **Integral quantale identities**: `one_eq_top` (`(1 : L) = ⊤`), `mul_top` (`x * ⊤ = x`), and
  `top_mul` (`⊤ * x = x`), exposing the unital-integral laws from
  `MultiplicativeLattice.IsIntegral L` for rewriting across the formalization.
- **Elementary arithmetic (Lemma 0.1)**: `MulLattice.mul_le_inf`,
  `MulLattice.mul_bot`, `MulLattice.mul_le_mul_left'`, `MulLattice.mul_le_mul_of_le`,
  `MulLattice.bip_bundle`.
- **Distinguished element classes & radicals**: `properSet` (`\mathrm{Prop}(L)`), `primeSet`
  (`\mathrm{Spec}(L)`), `minimalPrimeSet`, `maximalSet` (`\mathrm{Max}(L)`), `IsMaxBounded`,
  `IsIdempotent`, `jacRadical` (`\mathrm{Jac}(L)`), `elemRadical` (`\sqrt{x}`), `compactRadical`,
  `radSet` (`\mathrm{Rad}(L)`), `nilSet` (`\mathrm{Nil}(L)`), `primarySet` (`\mathrm{Prim}(L)`),
  `stronglyIrredSet` (`\mathrm{Irr}^+(L)`), `irredSet` (`\mathrm{Irr}(L)`), `completeIrredSet`
  (`\mathrm{Irr}^{++}(L)`), `pRadical`, and `sRadical`.
- **Existence and primality of maximal elements**: when `1` is compact in a multiplicative lattice
  `L`, every proper element lies below a maximal element (`IsMaxBounded L`), and every maximal
  element is prime (`maximalSet_subset_primeSet`).
- **Lower spaces**: `LowerSpace L Σ` as the subtype `{x : WithLower L // WithLower.ofLower x ∈ Σ}`
  carrying the canonical induced lower topology, together with the subbasic closed hulls
  `LowerSpace.hull Σ x` (`v(x)`).

## Main declarations

- `MulLattice.instIsIntegralIdeal`, `MulLattice.isQuantale_set`, `MulLattice.isIntegral_set`,
  `one_eq_top`, `mul_top`, `top_mul`
- `MulLattice.mul_le_inf`, `MulLattice.bip_bundle`
- `MulLattice.properSet`, `MulLattice.primeSet`, `MulLattice.minimalPrimeSet`,
  `MulLattice.maximalSet`, `MulLattice.IsMaxBounded`, `MulLattice.jacRadical`,
  `MulLattice.elemRadical`, `MulLattice.compactRadical`, `MulLattice.radSet`,
  `MulLattice.nilSet`, `MulLattice.primarySet`, `MulLattice.stronglyIrredSet`,
  `MulLattice.irredSet`, `MulLattice.completeIrredSet`, `MulLattice.pRadical`,
  `MulLattice.sRadical`
- `MulLattice.isMaxBounded_of_isCompactElement_top`, `MulLattice.maximalSet_subset_primeSet`
- `MulLattice.LowerSpace`, `MulLattice.LowerSpace.hull`, `MulLattice.LowerSpace.isClosed_hull`

## Source correspondence

- `arXiv:2407.04665v1`, Section 1 (Introduction and preliminaries):
  - Axioms (1)--(4): `[CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L]`
  - Lemma 0.1: `MulLattice.mul_le_inf`, `MulLattice.bip_bundle`
  - Distinguished classes & radicals: `MulLattice.properSet` through `MulLattice.completeIrredSet`
  - Section 2 setup: `MulLattice.LowerSpace`, `MulLattice.LowerSpace.hull`
-/

public section

namespace Papers.arxiv_2407_04665

open Set Topology TopologicalSpace

namespace MulLattice

section Core

section BasicLaws

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L]

omit [IsQuantale L] in
/-- The multiplicative identity equals `⊤`. -/
theorem one_eq_top : (1 : L) = ⊤ :=
  MultiplicativeLattice.IsIntegral.one_eq_top

omit [IsQuantale L] in
/-- Multiplying by `⊤` on the right is the identity. -/
theorem mul_top (x : L) : x * ⊤ = x := by
  rw [← one_eq_top, mul_one]

omit [IsQuantale L] in
/-- Multiplying by `⊤` on the left is the identity. -/
theorem top_mul (x : L) : ⊤ * x = x := by
  rw [← one_eq_top, one_mul]

omit [IsQuantale L] in
/-- Every element of a multiplicative lattice is bounded above by `1`. -/
theorem le_one (x : L) : x ≤ 1 := by
  rw [one_eq_top]
  exact le_top

/-- Lemma 0.1(1): `x * y ≤ x ⊓ y` for all `x, y : L`. -/
theorem mul_le_inf (x y : L) : x * y ≤ x ⊓ y := by
  have hx : x * y ≤ x := by
    calc x * y ≤ x * 1 := mul_le_mul_right (le_one y) x
      _ = x := mul_one x
  have hy : x * y ≤ y := by
    calc x * y ≤ 1 * y := mul_le_mul_left (le_one x) y
      _ = y := one_mul y
  exact le_inf hx hy

omit [MultiplicativeLattice.IsIntegral L] in
/-- Lemma 0.1(2): `x * ⊥ = ⊥` for all `x : L`. -/
theorem mul_bot (x : L) : x * ⊥ = ⊥ :=
  Quantale.mul_bot

omit [MultiplicativeLattice.IsIntegral L] in
/-- Lemma 0.1(3): `x ≤ y → x * z ≤ y * z`. -/
theorem mul_le_mul_right' {x y : L} (z : L) (h : x ≤ y) : x * z ≤ y * z :=
  mul_le_mul_left h z

omit [MultiplicativeLattice.IsIntegral L] in
/-- Lemma 0.1(4): `x ≤ y → u ≤ v → x * u ≤ y * v`. -/
theorem mul_le_mul_of_le {x y u v : L} (hxy : x ≤ y) (huv : u ≤ v) : x * u ≤ y * v :=
  mul_le_mul' hxy huv

/-- Bundled statement of Lemma 0.1 (1)--(4) for a multiplicative lattice `L`. -/
theorem bip_bundle :
    (∀ x y : L, x * y ≤ x ⊓ y) ∧
    (∀ x : L, x * ⊥ = ⊥) ∧
    (∀ x y z : L, x ≤ y → x * z ≤ y * z) ∧
    (∀ x y u v : L, x ≤ y → u ≤ v → x * u ≤ y * v) :=
  ⟨mul_le_inf, mul_bot, fun _ _ z h ↦ mul_le_mul_right' z h, fun _ _ _ _ h1 h2 ↦
    mul_le_mul_of_le h1 h2⟩

end BasicLaws

section CanonicalInstances

/-- The lattice of ideals `Ideal R` of any commutative semiring `R` is integral (hence a
multiplicative lattice together with `Ideal.instIsQuantale`). -/
scoped instance instIsIntegralIdeal (R : Type*) [CommSemiring R] :
    MultiplicativeLattice.IsIntegral (Ideal R) where
  one_eq_top := Ideal.one_eq_top

/-- Any power set `Set α` with intersection as multiplication is a multiplicative lattice. -/
@[expose, instance_reducible]
def setCommMonoid (α : Type*) : CommMonoid (Set α) where
  mul := (· ∩ ·)
  mul_assoc := inter_assoc
  one := univ
  one_mul := univ_inter
  mul_one := inter_univ
  mul_comm := inter_comm

/-- Any power set `Set α` equipped with `MulLattice.setCommMonoid α` is a quantale. -/
theorem isQuantale_set (α : Type*) :
    @IsQuantale (Set α) (setCommMonoid α).toSemigroup inferInstance := by
  let _ : CommMonoid (Set α) := setCommMonoid α
  exact {
    mul_sSup_distrib := fun x s ↦ by
      ext y
      change y ∈ x ∩ ⋃₀ s ↔ y ∈ ⨆ i ∈ s, x ∩ i
      simp only [mem_inter_iff, mem_sUnion, iSup_eq_iUnion, mem_iUnion, exists_prop]
      exact ⟨fun ⟨hx, i, his, hyi⟩ ↦ ⟨i, his, hx, hyi⟩,
        fun ⟨i, his, hx, hyi⟩ ↦ ⟨hx, i, his, hyi⟩⟩
    sSup_mul_distrib := fun s y ↦ by
      ext x
      change x ∈ (⋃₀ s) ∩ y ↔ x ∈ ⨆ i ∈ s, i ∩ y
      simp only [mem_inter_iff, mem_sUnion, iSup_eq_iUnion, mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨i, his, hxi⟩, hy⟩ ↦ ⟨i, his, hxi, hy⟩,
        fun ⟨i, his, hxi, hy⟩ ↦ ⟨⟨i, his, hxi⟩, hy⟩⟩
  }

/-- Any power set `Set α` equipped with `MulLattice.setCommMonoid α` is integral. -/
theorem isIntegral_set (α : Type*) :
    @MultiplicativeLattice.IsIntegral (Set α) (setCommMonoid α).toOne inferInstance := by
  let _ : One (Set α) := (setCommMonoid α).toOne
  exact ⟨rfl⟩

end CanonicalInstances

end Core

section DistinguishedClasses

section OrderOnly

variable (L : Type*) [CompleteLattice L]

/-- The set of proper elements `\mathrm{Prop}(L) = {x ∈ L | x ≠ ⊤}`. -/
@[expose] def properSet : Set L := {x : L | x ≠ ⊤}

/-- The set of maximal (proper) elements `\mathrm{Max}(L)`. -/
@[expose] def maximalSet : Set L := {m : L | m ≠ ⊤ ∧ ∀ n : L, m ≤ n → n ≠ ⊤ → m = n}

/-- A multiplicative lattice `L` satisfies the *max-bounded* property if every proper element is
bounded above by a maximal element. -/
@[expose] def IsMaxBounded : Prop := ∀ x : L, x ≠ ⊤ → ∃ m ∈ maximalSet L, x ≤ m

/-- The Jacobson radical `\mathrm{Jac}(L)` is the infimum of all maximal elements of `L`. -/
noncomputable def jacRadical : L := sInf (maximalSet L)

/-- The set of strongly irreducible elements `\mathrm{Irr}^+(L)`. -/
@[expose] def stronglyIrredSet : Set L := {s : L | InfPrime s}

/-- The set of irreducible elements `\mathrm{Irr}(L)`. -/
@[expose] def irredSet : Set L := {s : L | InfIrred s}

/-- The set of completely irreducible elements `\mathrm{Irr}^{++}(L)`. -/
@[expose] def completeIrredSet : Set L := {s : L | CompleteInfIrred s}

/-- The `s`-radical `\sqrt[s]{L}` is the infimum of all strongly irreducible elements of `L`. -/
noncomputable def sRadical : L := sInf (stronglyIrredSet L)

variable {L}

@[simp, grind =] theorem mem_properSet_iff {x : L} : x ∈ properSet L ↔ x ≠ ⊤ := Iff.rfl

@[grind =] theorem mem_maximalSet_iff {m : L} :
    m ∈ maximalSet L ↔ m ≠ ⊤ ∧ ∀ n : L, m ≤ n → n ≠ ⊤ → m = n := Iff.rfl

theorem mem_maximalSet_iff_isCoatom {m : L} : m ∈ maximalSet L ↔ IsCoatom m := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun b hb ↦ ?_⟩, fun h ↦ ⟨h.1, fun n hmn hn ↦ ?_⟩⟩
  · by_contra htop
    exact hb.ne (h b hb.le htop)
  · rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · exact absurd (h.2 n hlt) hn

theorem isMaxBounded_iff :
    IsMaxBounded L ↔ ∀ x : L, x ≠ ⊤ → ∃ m ∈ maximalSet L, x ≤ m := Iff.rfl

theorem jacRadical_def : jacRadical L = sInf (maximalSet L) := by
  unfold jacRadical
  rfl

@[simp, grind =] theorem mem_stronglyIrredSet_iff {s : L} :
    s ∈ stronglyIrredSet L ↔ InfPrime s := Iff.rfl

@[simp, grind =] theorem mem_irredSet_iff {s : L} :
    s ∈ irredSet L ↔ InfIrred s := Iff.rfl

@[simp, grind =] theorem mem_completeIrredSet_iff {s : L} :
    s ∈ completeIrredSet L ↔ CompleteInfIrred s := Iff.rfl

theorem sRadical_def : sRadical L = sInf (stronglyIrredSet L) := by
  unfold sRadical
  rfl

/-- Every strongly irreducible element is irreducible (`Irr^+(L) ⊆ Irr(L)`). -/
theorem stronglyIrredSet_subset_irredSet : stronglyIrredSet L ⊆ irredSet L :=
  fun _ hs ↦ hs.infIrred

/-- Every completely irreducible element is irreducible (`Irr^{++}(L) ⊆ Irr(L)`). -/
theorem completeIrredSet_subset_irredSet : completeIrredSet L ⊆ irredSet L :=
  fun _ hs ↦ hs.infIrred

/-- If `⊤` is compact in `L`, then `L` satisfies the max-bounded property (`IsMaxBounded L`). -/
theorem isMaxBounded_of_isCompactElement_top (htop : IsCompactElement (⊤ : L)) :
    IsMaxBounded L := by
  have : IsCoatomic L := CompleteLattice.coatomic_of_top_compact htop
  intro x hx
  obtain rfl | ⟨m, hm, hxm⟩ := eq_top_or_exists_le_coatom x
  · exact absurd rfl hx
  · exact ⟨m, mem_maximalSet_iff_isCoatom.mpr hm, hxm⟩

end OrderOnly

section MonoidOnly

variable (L : Type*) [Monoid L]

/-- An element `x : L` is *idempotent* if `x * x = x`. -/
@[expose] def IsIdempotent (x : L) : Prop := x * x = x

@[simp, grind =] theorem isIdempotent_iff {x : L} : IsIdempotent L x ↔ x * x = x := Iff.rfl

end MonoidOnly

section OrderAndMonoid

variable (L : Type*) [CompleteLattice L] [CommMonoid L]

/-- The prime spectrum `\mathrm{Spec}(L)` of proper elements `p` satisfying
`x * y ≤ p → x ≤ p ∨ y ≤ p`. -/
@[expose] def primeSet : Set L := {p : L | p ≠ ⊤ ∧ ∀ x y : L, x * y ≤ p → x ≤ p ∨ y ≤ p}

/-- The set of minimal prime elements of `L`. -/
@[expose] def minimalPrimeSet : Set L := {p : L | p ∈ primeSet L ∧ ∀ q ∈ primeSet L, q ≤ p → q = p}

variable {L} in
/-- The radical `\sqrt{x}` of an element `x : L`, defined as the infimum of all prime elements
above `x`. -/
noncomputable def elemRadical (x : L) : L :=
  sInf {p : L | p ∈ primeSet L ∧ x ≤ p}

variable {L} in
/-- The compact-power radical `\bigvee {y | IsCompactElement y ∧ ∃ n ≥ 1, y^n ≤ x}`. -/
noncomputable def compactRadical (x : L) : L :=
  sSup {y : L | IsCompactElement y ∧ ∃ n : ℕ, 1 ≤ n ∧ y ^ n ≤ x}

/-- The set of radical elements `\mathrm{Rad}(L) = {r ∈ L | elemRadical r = r}`. -/
@[expose] def radSet : Set L := {r : L | elemRadical r = r}

/-- The set of nilpotent elements `\mathrm{Nil}(L) = {x ∈ L | ∃ n ≥ 1, x^n = ⊥}`. -/
@[expose] def nilSet : Set L := {x : L | ∃ n : ℕ, 1 ≤ n ∧ x ^ n = ⊥}

/-- The set of primary elements `\mathrm{Prim}(L)`. -/
@[expose] def primarySet : Set L :=
  {q : L | ∀ x y : L, x * y ≤ q → x ≤ q ∨ y ≤ elemRadical q}

/-- The `p`-radical `\sqrt[p]{L}` is the infimum of all prime elements of `L`. -/
noncomputable def pRadical : L := sInf (primeSet L)

variable {L}

@[grind =] theorem mem_primeSet_iff {p : L} :
    p ∈ primeSet L ↔ p ≠ ⊤ ∧ ∀ x y : L, x * y ≤ p → x ≤ p ∨ y ≤ p := Iff.rfl

@[grind =] theorem mem_minimalPrimeSet_iff {p : L} :
    p ∈ minimalPrimeSet L ↔ p ∈ primeSet L ∧ ∀ q ∈ primeSet L, q ≤ p → q = p := Iff.rfl

theorem elemRadical_def (x : L) :
    elemRadical x = sInf {p : L | p ∈ primeSet L ∧ x ≤ p} := by
  unfold elemRadical
  rfl

theorem compactRadical_def (x : L) :
    compactRadical x = sSup {y : L | IsCompactElement y ∧ ∃ n : ℕ, 1 ≤ n ∧ y ^ n ≤ x} := by
  unfold compactRadical
  rfl

@[simp, grind =] theorem mem_radSet_iff {r : L} : r ∈ radSet L ↔ elemRadical r = r := Iff.rfl

@[grind =] theorem mem_nilSet_iff {x : L} :
    x ∈ nilSet L ↔ ∃ n : ℕ, 1 ≤ n ∧ x ^ n = ⊥ := Iff.rfl

@[grind =] theorem mem_primarySet_iff {q : L} :
    q ∈ primarySet L ↔ ∀ x y : L, x * y ≤ q → x ≤ q ∨ y ≤ elemRadical q := Iff.rfl

theorem pRadical_def : pRadical L = sInf (primeSet L) := by
  unfold pRadical
  rfl

/-- Every element `x` satisfies `x ≤ elemRadical x`. -/
theorem le_elemRadical (x : L) : x ≤ elemRadical x :=
  le_sInf fun _ hp ↦ hp.2

/-- `elemRadical` is monotone. -/
theorem elemRadical_mono {x y : L} (h : x ≤ y) : elemRadical x ≤ elemRadical y :=
  sInf_le_sInf fun _ hp ↦ ⟨hp.1, h.trans hp.2⟩

/-- `elemRadical` of a prime element equals itself. -/
theorem elemRadical_of_mem_primeSet {p : L} (hp : p ∈ primeSet L) : elemRadical p = p :=
  le_antisymm (sInf_le ⟨hp, le_rfl⟩) (le_elemRadical p)

/-- Every prime element belongs to `radSet L`. -/
theorem primeSet_subset_radSet : primeSet L ⊆ radSet L :=
  fun _ hp ↦ elemRadical_of_mem_primeSet hp

/-- Every prime element belongs to `primarySet L`. -/
theorem primeSet_subset_primarySet : primeSet L ⊆ primarySet L :=
  fun _ hp x y hxy ↦ (hp.2 x y hxy).imp_right fun hy ↦ hy.trans (le_elemRadical _)

/-- Every minimal prime element is prime (`MinPrime(L) ⊆ Spec(L)`). -/
theorem minimalPrimeSet_subset_primeSet : minimalPrimeSet L ⊆ primeSet L :=
  fun _ hp ↦ hp.1

/-- `compactRadical x ≤ elemRadical x` holds in any complete lattice with a commutative
monoid structure. -/
theorem compactRadical_le_elemRadical (x : L) : compactRadical x ≤ elemRadical x := by
  refine sSup_le ?_
  rintro y ⟨_, n, hn, hyn⟩
  refine le_sInf ?_
  rintro p ⟨hp, hxp⟩
  have hpow : y ^ n ≤ p := hyn.trans hxp
  clear hyn hxp
  induction n with
  | zero => exact absurd hn (by omega)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hpow
    · rw [pow_succ] at hpow
      rcases hp.2 (y ^ k) y hpow with h1 | h2
      · exact ih hk h1
      · exact h2

end OrderAndMonoid

end DistinguishedClasses

section DistinguishedClassRelations

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L]

/-- Every prime element is strongly irreducible (`Spec(L) ⊆ Irr^+(L)`). -/
theorem primeSet_subset_stronglyIrredSet : primeSet L ⊆ stronglyIrredSet L := by
  intro p hp
  refine ⟨fun hmax ↦ hp.1 (top_unique (hmax le_top)), fun x y hxy ↦ ?_⟩
  exact hp.2 x y ((mul_le_inf x y).trans hxy)

/-- Every maximal element of a multiplicative lattice is prime (`Max(L) ⊆ Spec(L)`). -/
theorem maximalSet_subset_primeSet : maximalSet L ⊆ primeSet L := by
  intro m hm
  refine ⟨hm.1, fun x y hxy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hxm, hym⟩
  have hmx : m ⊔ x = ⊤ := by
    by_contra htop
    have := hm.2 (m ⊔ x) le_sup_left htop
    exact hxm (this.symm ▸ le_sup_right)
  have hmy : m ⊔ y = ⊤ := by
    by_contra htop
    have := hm.2 (m ⊔ y) le_sup_left htop
    exact hym (this.symm ▸ le_sup_right)
  have htop : (⊤ : L) ≤ m := by
    calc (⊤ : L) = ⊤ * ⊤ := (mul_top ⊤).symm
      _ = (m ⊔ x) * (m ⊔ y) := by rw [hmx, hmy]
      _ = (m * m ⊔ m * y) ⊔ (x * m ⊔ x * y) := by
          rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
      _ ≤ m := sup_le (sup_le ((mul_le_inf m m).trans inf_le_left)
          ((mul_le_inf m y).trans inf_le_left))
          (sup_le ((mul_le_inf x m).trans inf_le_right) hxy)
  exact hm.1 (top_unique htop)

/-- Every maximal element belongs to `stronglyIrredSet L`, `irredSet L`, `radSet L`, and
`primarySet L`. -/
theorem maximalSet_subset_stronglyIrredSet : maximalSet L ⊆ stronglyIrredSet L :=
  maximalSet_subset_primeSet.trans primeSet_subset_stronglyIrredSet

theorem maximalSet_subset_irredSet : maximalSet L ⊆ irredSet L :=
  maximalSet_subset_stronglyIrredSet.trans stronglyIrredSet_subset_irredSet

theorem maximalSet_subset_radSet : maximalSet L ⊆ radSet L :=
  maximalSet_subset_primeSet.trans primeSet_subset_radSet

theorem maximalSet_subset_primarySet : maximalSet L ⊆ primarySet L :=
  maximalSet_subset_primeSet.trans primeSet_subset_primarySet

/-- Under closure of `IsCompactElement` under multiplication (together with `IsCompactlyGenerated L`
and `IsCompactElement (⊤ : L)`), `compactRadical x = elemRadical x`. -/
theorem compactRadical_eq_elemRadical [IsCompactlyGenerated L]
    (htop : IsCompactElement (⊤ : L))
    (hmul : ∀ a b : L, IsCompactElement a → IsCompactElement b → IsCompactElement (a * b))
    (x : L) : compactRadical x = elemRadical x := by
  refine le_antisymm (compactRadical_le_elemRadical x) ?_
  rw [le_iff_forall_isCompactElement]
  intro c hc hce
  by_contra hnot
  have hpow : ∀ n : ℕ, 1 ≤ n → ¬ c ^ n ≤ x := fun n hn hle ↦
    hnot (le_sSup ⟨hc, n, hn, hle⟩)
  have hcpow : ∀ n : ℕ, IsCompactElement (c ^ n) := by
    intro n
    induction n with
    | zero => simpa using htop
    | succ k ih => rw [pow_succ]; exact hmul (c ^ k) c ih hc
  let S : Set L := {a : L | x ≤ a ∧ ∀ n : ℕ, 1 ≤ n → ¬ c ^ n ≤ a}
  obtain ⟨m, hxm, hmS, hmax⟩ := zorn_le_nonempty₀ S (fun K hKS hKchain a haK ↦ by
    refine ⟨sSup K, ⟨?_, ?_⟩, fun z hzK ↦ le_sSup hzK⟩
    · exact le_trans (hKS haK).1 (le_sSup haK)
    · intro n hn hle
      obtain ⟨z, hzK, hcz⟩ := (hcpow n) K (sSup K) ⟨a, haK⟩ hKchain.directedOn
        (isLUB_sSup K) hle
      exact (hKS hzK).2 n hn hcz) x ⟨le_rfl, hpow⟩
  have hm_top : m ≠ ⊤ := fun hmt ↦ hmS.2 1 le_rfl (hmt ▸ le_top)
  have hm_prime : m ∈ primeSet L := by
    refine ⟨hm_top, fun a b hab ↦ ?_⟩
    by_contra hnotab
    push Not at hnotab
    rcases hnotab with ⟨ham, hbm⟩
    have hm_lt_a : m < m ⊔ a := lt_of_le_of_ne le_sup_left fun h ↦ ham (h.symm ▸ le_sup_right)
    have hm_lt_b : m < m ⊔ b := lt_of_le_of_ne le_sup_left fun h ↦ hbm (h.symm ▸ le_sup_right)
    have ha_out : m ⊔ a ∉ S := fun haS ↦ hm_lt_a.ne (le_antisymm le_sup_left (hmax haS le_sup_left))
    have hb_out : m ⊔ b ∉ S := fun hbS ↦ hm_lt_b.ne (le_antisymm le_sup_left (hmax hbS le_sup_left))
    simp only [S, mem_ofPred_eq, not_and, not_forall, not_not] at ha_out hb_out
    obtain ⟨n₁, hn₁, hcn₁⟩ := ha_out (hmS.1.trans le_sup_left)
    obtain ⟨n₂, hn₂, hcn₂⟩ := hb_out (hmS.1.trans le_sup_left)
    have hprod : c ^ (n₁ + n₂) ≤ (m ⊔ a) * (m ⊔ b) := by
      rw [pow_add]
      exact mul_le_mul' hcn₁ hcn₂
    have hle_m : (m ⊔ a) * (m ⊔ b) ≤ m := by
      rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
      exact sup_le (sup_le ((mul_le_inf m m).trans inf_le_left)
        ((mul_le_inf m b).trans inf_le_left))
        (sup_le ((mul_le_inf a m).trans inf_le_right) hab)
    exact hmS.2 (n₁ + n₂) (by omega) (hprod.trans hle_m)
  have hcm : c ≤ m := hce.trans (sInf_le ⟨hm_prime, hmS.1⟩)
  exact hmS.2 1 le_rfl (by simpa using hcm)

end DistinguishedClassRelations

section LowerSpaceDef

/-- The lower space `\Sigma_L` associated with a distinguished subset `S : Set L` of a preorder `L`,
carrying the induced subspace topology from `WithLower L`. -/
abbrev LowerSpace (L : Type*) (S : Set L) : Type _ :=
  {x : WithLower L // WithLower.ofLower x ∈ S}

namespace LowerSpace

variable {L : Type*} [CompleteLattice L]

/-- The subbasic closed hull `v(x) = {l ∈ S | x ≤ l}` in `LowerSpace L S`. -/
@[expose] def hull (S : Set L) (x : L) : Set (LowerSpace L S) :=
  Subtype.val ⁻¹' Ici (WithLower.toLower x)

theorem hull_def (S : Set L) (x : L) :
    hull S x = Subtype.val ⁻¹' Ici (WithLower.toLower x) := rfl

@[simp, grind =]
theorem mem_hull_iff {S : Set L} {x : L} {s : LowerSpace L S} :
    s ∈ hull S x ↔ x ≤ WithLower.ofLower s.1 := Iff.rfl

/-- Every hull `v(x)` is closed in `LowerSpace L S`. -/
theorem isClosed_hull (S : Set L) (x : L) : IsClosed (hull S x) :=
  (@_root_.isClosed_Ici (WithLower L) _ _ _ (WithLower.toLower x)).preimage
    continuous_subtype_val

/-- The topology on `LowerSpace L S` is generated by the complements of hulls `v(x)`. -/
theorem topology_eq_generateFrom_compl_hull (S : Set L) :
    (inferInstance : TopologicalSpace (LowerSpace L S)) =
      generateFrom {U : Set (LowerSpace L S) | ∃ x : L, (hull S x)ᶜ = U} := by
  refine le_antisymm (le_generateFrom ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact (isClosed_hull S x).isOpen_compl
  · change generateFrom {U : Set (LowerSpace L S) | ∃ x : L, (hull S x)ᶜ = U} ≤
        induced Subtype.val (generateFrom {s : Set (WithLower L) | ∃ a, (Ici a)ᶜ = s})
    rw [induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact GenerateOpen.basic _ ⟨WithLower.ofLower a, rfl⟩

end LowerSpace

end LowerSpaceDef

end MulLattice

end Papers.arxiv_2407_04665
