module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Nana Kumbhar, B. N. Waphare,
   "Strong zero-divisor graph of p.q.-Baer $*$-rings", arXiv:2408.05949,
   https://arxiv.org/abs/2408.05949. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Strong Zero-Divisor Graphs of p.q.-Baer $*$-Rings

This module formalizes under standard Lean axioms the foundational algebraic and graph-theoretic
structures for `arXiv:2408.05949` (*Strong zero-divisor graph of p.q.-Baer $*$-rings*, by Anil
Khairnar, Nana Kumbhar, and B. N. Waphare).

## Main declarations

* `Papers.«arxiv-2408.05949».instStarRingZMod`, `Papers.«arxiv-2408.05949».instTrivialStarZMod`,
  `Papers.«arxiv-2408.05949».star_eq_self_zmod`, `Papers.«arxiv-2408.05949».starRing_zmod_unique`:
  Scoped trivial involution on `ZMod n` and uniqueness of `StarRing` on `ZMod n`.
* `Papers.«arxiv-2408.05949».rightAnnihilator`, `Papers.«arxiv-2408.05949».leftAnnihilator`,
  `Papers.«arxiv-2408.05949».principalRightIdealSet`,
  `Papers.«arxiv-2408.05949».rightAnnihilatorTwoSidedIdeal`: Right/left annihilators, principal
  right ideals $aR$, and the two-sided ideal structure on $r_R(aR)$.
* `Papers.«arxiv-2408.05949».IsBaerStarRing`, `Papers.«arxiv-2408.05949».IsRickartStarRing`,
  `Papers.«arxiv-2408.05949».IsQuasiBaerStarRing`, `Papers.«arxiv-2408.05949».IsPQBaerStarRing`,
  `Papers.«arxiv-2408.05949».IsSemiproperStar`: The $*$-ring hierarchy, semiproper involutions,
  right projections $RP(a)$, automatic centrality and uniqueness of generating projections of
  $r_R(aR)$, and product / Pi / simple-ring / `ZMod` / matrix instances.
* `Papers.«arxiv-2408.05949».IsCentralProjection`, `Papers.«arxiv-2408.05949».centralProjections`,
  `Papers.«arxiv-2408.05949».instBooleanAlgebraCentralProjections`: Boolean algebra of central
  projections $CP(R)$ with the paper's exact order and operations, plus parity and four-minterm
  cardinality lemmas.
* `Papers.«arxiv-2408.05949».HasCentralCover`, `Papers.«arxiv-2408.05949».centralCover`,
  `Papers.«arxiv-2408.05949».centralCoverClass`: Central covers $C(a)$, the adjacency bridge
  $(\forall r,\; a r b^* = 0) \leftrightarrow C(a) C(b) = 0$, and central cover classes $C_e$.
* `Papers.«arxiv-2408.05949».strongZeroDivisorSet`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorGraph`,
  `Papers.«arxiv-2408.05949».patilWaphareSet`, `Papers.«arxiv-2408.05949».patilWaphareGraph`,
  `Papers.«arxiv-2408.05949».akbariMohammadianSet`,
  `Papers.«arxiv-2408.05949».akbariMohammadianGraph`,
  `Papers.«arxiv-2408.05949».IsProperlyMaximalAnnihilator`,
  `Papers.«arxiv-2408.05949».IsGraphSplit`, `Papers.«arxiv-2408.05949».IsPendantVertex`,
  `Papers.«arxiv-2408.05949».IsOrthogonalVerts`,
  `Papers.«arxiv-2408.05949».IsComplementedGraph`: Strong zero-divisor graph $\Gamma_s^*(R)$,
  comparison graphs $\Gamma^*(R)$ and $\bar{\Gamma}(R)$, and graph-theoretic predicates.

## Source correspondence

* Section 1 (`main.tex`, lines 44–77): $*$-rings, projections, annihilators, Baer / Rickart /
  quasi-Baer / p.q.-Baer $*$-rings, $RP(a)$, $C(a)$, graph splittings, $\bar{\Gamma}(R)$,
  $\Gamma^*(R)$, and $\Gamma_s^*(R)$.
* Section 2 (`def1`, lines 84–85; lines 204–206): $\Gamma_s^*(R)$ and properly maximal $r_R(aR)$.
* Section 3 (lines 223, 251, 289): Semiproper star, $CP(R)$ lattice, atoms, pendant vertices.
* Section 4 (lines 423, 512–517): Classes $C_e$, orthogonal vertices $a \perp b$, complemented.
-/

@[expose] public section

namespace Papers.arxiv_2408_05949

/-! ### 1. Scoped `ZMod` Involution and Uniqueness -/

section ZModStar

/-- Trivial `StarRing` instance on `ZMod n` scoped to `Papers.«arxiv-2408.05949»`. -/
scoped instance instStarRingZMod (n : ℕ) : StarRing (ZMod n) := starRingOfComm

/-- `ZMod n` carries the identity involution under `instStarRingZMod`. -/
scoped instance instTrivialStarZMod (n : ℕ) : TrivialStar (ZMod n) := ⟨fun _ ↦ rfl⟩

/-- Every `StarRing` structure on `ZMod n` has `star x = x` for all `x`, because `1` generates
`ZMod n` additively and any ring involution fixes integer casts. -/
theorem star_eq_self_zmod (n : ℕ) (s : StarRing (ZMod n)) (x : ZMod n) :
    @star (ZMod n) s.toStar x = x := by
  let _ : StarRing (ZMod n) := s
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact star_intCast k

/-- Any `StarRing` instance on `ZMod n` equals the canonical trivial `StarRing` instance. -/
theorem starRing_zmod_unique (n : ℕ) (s : StarRing (ZMod n)) : s = instStarRingZMod n := by
  have hfun : (@star (ZMod n) s.toStar) = id := funext (star_eq_self_zmod n s)
  rcases s with @⟨@⟨@⟨⟨starFn⟩, _⟩, _⟩, _⟩
  change starFn = id at hfun
  subst hfun
  rfl

/-- Any $*$-ring equivalence to `ZMod m × ZMod n` under arbitrary `StarRing` instances on the
factors upgrades to a `StarRingEquiv` with respect to the canonical trivial involutions. -/
def starRingEquivZModProdOfStarRingEquiv {R : Type*} [Ring R] [StarRing R] {m n : ℕ}
    (s₁ : StarRing (ZMod m)) (s₂ : StarRing (ZMod n))
    (e : @StarRingEquiv R (ZMod m × ZMod n) _ _ _ _ _ (@Prod.instStar _ _ s₁.toStar s₂.toStar)) :
    R ≃⋆+* ZMod m × ZMod n where
  toRingEquiv := e.toRingEquiv
  map_star' a := by
    have h := e.map_star' a
    ext
    · simpa [star_eq_self_zmod m s₁] using congrArg Prod.fst h
    · simpa [star_eq_self_zmod n s₂] using congrArg Prod.snd h

end ZModStar

/-! ### 2. Annihilators and Principal Right Ideals -/

section Annihilators

variable {R : Type*} [Ring R]

/-- The right annihilator $r_R(B) = \{x \in R \mid \forall b \in B,\; b x = 0\}$. -/
def rightAnnihilator (B : Set R) : Set R := {x : R | ∀ b ∈ B, b * x = 0}

theorem rightAnnihilator_def (B : Set R) :
    rightAnnihilator B = {x : R | ∀ b ∈ B, b * x = 0} := rfl

@[simp, grind =] theorem mem_rightAnnihilator {B : Set R} {x : R} :
    x ∈ rightAnnihilator B ↔ ∀ b ∈ B, b * x = 0 := Iff.rfl

/-- The left annihilator $l_R(B) = \{x \in R \mid \forall b \in B,\; x b = 0\}$. -/
def leftAnnihilator (B : Set R) : Set R := {x : R | ∀ b ∈ B, x * b = 0}

theorem leftAnnihilator_def (B : Set R) :
    leftAnnihilator B = {x : R | ∀ b ∈ B, x * b = 0} := rfl

@[simp, grind =] theorem mem_leftAnnihilator {B : Set R} {x : R} :
    x ∈ leftAnnihilator B ↔ ∀ b ∈ B, x * b = 0 := Iff.rfl

/-- The principal right ideal $aR = \{x \in R \mid \exists r : R,\; x = a r\}$ as a subset. -/
def principalRightIdealSet (a : R) : Set R := {x : R | ∃ r : R, x = a * r}

theorem principalRightIdealSet_def (a : R) :
    principalRightIdealSet a = {x : R | ∃ r : R, x = a * r} := rfl

@[simp, grind =] theorem mem_principalRightIdealSet {a x : R} :
    x ∈ principalRightIdealSet a ↔ ∃ r : R, x = a * r := Iff.rfl

theorem zero_mem_rightAnnihilator (B : Set R) : (0 : R) ∈ rightAnnihilator B := by simp
theorem zero_mem_leftAnnihilator (B : Set R) : (0 : R) ∈ leftAnnihilator B := by simp
theorem zero_mem_principalRightIdealSet (a : R) : (0 : R) ∈ principalRightIdealSet a :=
  ⟨0, (mul_zero a).symm⟩

theorem self_mem_principalRightIdealSet (a : R) : a ∈ principalRightIdealSet a :=
  ⟨1, (mul_one a).symm⟩

@[simp] theorem principalRightIdealSet_zero : principalRightIdealSet (0 : R) = {0} := by ext; simp
@[simp] theorem principalRightIdealSet_one : principalRightIdealSet (1 : R) = Set.univ := by
  ext; simp
@[simp] theorem rightAnnihilator_singleton (a : R) :
    rightAnnihilator ({a} : Set R) = {x : R | a * x = 0} := by ext; simp
@[simp] theorem leftAnnihilator_singleton (a : R) :
    leftAnnihilator ({a} : Set R) = {x : R | x * a = 0} := by ext; simp

theorem rightAnnihilator_antitone {A B : Set R} (h : A ⊆ B) :
    rightAnnihilator B ⊆ rightAnnihilator A := fun _ hx b hb ↦ hx b (h hb)

@[grind =] theorem mem_rightAnnihilator_principalRightIdealSet_iff {a x : R} :
    x ∈ rightAnnihilator (principalRightIdealSet a) ↔ ∀ r : R, a * r * x = 0 :=
  ⟨fun hx r ↦ hx (a * r) ⟨r, rfl⟩, by rintro hx _ ⟨r, rfl⟩; exact hx r⟩

theorem rightAnnihilator_principalRightIdealSet_zero :
    rightAnnihilator (principalRightIdealSet (0 : R)) = Set.univ := by ext; simp

theorem rightAnnihilator_principalRightIdealSet_one :
    rightAnnihilator (principalRightIdealSet (1 : R)) = {0} := by
  ext x
  simp only [mem_rightAnnihilator_principalRightIdealSet_iff, one_mul, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by simpa using h 1, fun hx r ↦ by simp [hx]⟩

/-- For any `a : R`, $r_R(aR)$ is a two-sided ideal of `R`. -/
def rightAnnihilatorTwoSidedIdeal (a : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (rightAnnihilator (principalRightIdealSet a)) (zero_mem_rightAnnihilator _)
    (fun hx hy ↦ mem_rightAnnihilator_principalRightIdealSet_iff.mpr fun r ↦ by
      rw [mul_add, mem_rightAnnihilator_principalRightIdealSet_iff.mp hx r,
        mem_rightAnnihilator_principalRightIdealSet_iff.mp hy r, add_zero])
    (fun hx ↦ mem_rightAnnihilator_principalRightIdealSet_iff.mpr fun r ↦ by
      rw [mul_neg, mem_rightAnnihilator_principalRightIdealSet_iff.mp hx r, neg_zero])
    (fun {x _} hy ↦ mem_rightAnnihilator_principalRightIdealSet_iff.mpr fun r ↦ by
      rw [← mul_assoc, mul_assoc a r x,
        mem_rightAnnihilator_principalRightIdealSet_iff.mp hy (r * x)])
    (fun hx ↦ mem_rightAnnihilator_principalRightIdealSet_iff.mpr fun r ↦ by
      rw [← mul_assoc, mem_rightAnnihilator_principalRightIdealSet_iff.mp hx r, zero_mul])

theorem rightAnnihilatorTwoSidedIdeal_def (a : R) :
    (rightAnnihilatorTwoSidedIdeal a : Set R) = rightAnnihilator (principalRightIdealSet a) :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

@[simp] theorem coe_rightAnnihilatorTwoSidedIdeal (a : R) :
    (rightAnnihilatorTwoSidedIdeal a : Set R) = rightAnnihilator (principalRightIdealSet a) :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

@[simp, grind =] theorem mem_rightAnnihilatorTwoSidedIdeal {a x : R} :
    x ∈ rightAnnihilatorTwoSidedIdeal a ↔ ∀ r : R, a * r * x = 0 := by
  rw [← SetLike.mem_coe, coe_rightAnnihilatorTwoSidedIdeal,
    mem_rightAnnihilator_principalRightIdealSet_iff]

theorem mem_principalRightIdealSet_of_isIdempotentElem {e x : R} (he : IsIdempotentElem e) :
    x ∈ principalRightIdealSet e ↔ e * x = x :=
  ⟨fun ⟨r, hr⟩ ↦ by rw [hr, ← mul_assoc, he.eq], fun hx ↦ ⟨x, hx.symm⟩⟩

private lemma one_sub_mul_eq_self_iff {g x : R} : (1 - g) * x = x ↔ g * x = 0 := by
  rw [sub_mul, one_mul]; exact ⟨sub_eq_self.mp, fun h ↦ by rw [h, sub_zero]⟩

end Annihilators

/-! ### 3. $*$-Ring Hierarchy, Centrality, and Concrete Instances -/

section StarRingHierarchy

/-- A $*$-ring $R$ is a Baer $*$-ring if the right annihilator of every subset of $R$ is generated
as a principal right ideal by a star projection. -/
class IsBaerStarRing (R : Type*) [Ring R] [StarRing R] : Prop where
  /-- Every subset has right annihilator $eR$ for some projection $e$. -/
  exists_isStarProjection_rightAnnihilator :
    ∀ B : Set R, ∃ e : R, IsStarProjection e ∧ rightAnnihilator B = principalRightIdealSet e

/-- A $*$-ring $R$ is a Rickart $*$-ring if the right annihilator of every singleton $\{x\}$ is
generated as a principal right ideal by a star projection. -/
class IsRickartStarRing (R : Type*) [Ring R] [StarRing R] : Prop where
  /-- Every element has right annihilator $eR$ for some projection $e$. -/
  exists_isStarProjection_rightAnnihilator_singleton :
    ∀ x : R, ∃ e : R, IsStarProjection e ∧ rightAnnihilator {x} = principalRightIdealSet e

/-- A $*$-ring $R$ is a quasi-Baer $*$-ring if the right annihilator of every two-sided ideal of
$R$ is generated as a principal right ideal by a star projection. -/
class IsQuasiBaerStarRing (R : Type*) [Ring R] [StarRing R] : Prop where
  /-- Every two-sided ideal has right annihilator $eR$ for some projection $e$. -/
  exists_isStarProjection_rightAnnihilator_ideal :
    ∀ I : TwoSidedIdeal R, ∃ e : R, IsStarProjection e ∧
      rightAnnihilator (I : Set R) = principalRightIdealSet e

/-- A $*$-ring $R$ is a principally quasi-Baer (p.q.-Baer) $*$-ring if for every $a \in R$ the
right annihilator $r_R(aR)$ of $aR$ is generated by a star projection. -/
class IsPQBaerStarRing (R : Type*) [Ring R] [StarRing R] : Prop where
  /-- Every principal right ideal $aR$ has right annihilator $eR$ for some projection $e$. -/
  exists_isStarProjection_rightAnnihilator_principal :
    ∀ a : R, ∃ e : R, IsStarProjection e ∧
      rightAnnihilator (principalRightIdealSet a) = principalRightIdealSet e

/-- The involution $*$ on a $*$-ring $R$ is semiproper if $a R a^* = \{0\}$ implies $a = 0$. -/
class IsSemiproperStar (R : Type*) [Ring R] [StarRing R] : Prop where
  /-- If $a r a^* = 0$ for all $r \in R$, then $a = 0$. -/
  eq_zero_of_mul_star_eq_zero : ∀ a : R, (∀ r : R, a * r * star a = 0) → a = 0

section BasicImplications

variable {R : Type*} [Ring R] [StarRing R]

theorem isBaerStarRing_iff : IsBaerStarRing R ↔
    ∀ B : Set R, ∃ e : R, IsStarProjection e ∧ rightAnnihilator B = principalRightIdealSet e :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

theorem isRickartStarRing_iff : IsRickartStarRing R ↔
    ∀ x : R, ∃ e : R, IsStarProjection e ∧ rightAnnihilator {x} = principalRightIdealSet e :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

theorem isQuasiBaerStarRing_iff : IsQuasiBaerStarRing R ↔
    ∀ I : TwoSidedIdeal R, ∃ e : R, IsStarProjection e ∧
      rightAnnihilator (I : Set R) = principalRightIdealSet e :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

theorem isPQBaerStarRing_iff : IsPQBaerStarRing R ↔
    ∀ a : R, ∃ e : R, IsStarProjection e ∧
      rightAnnihilator (principalRightIdealSet a) = principalRightIdealSet e :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

theorem isSemiproperStar_iff :
    IsSemiproperStar R ↔ ∀ a : R, (∀ r : R, a * r * star a = 0) → a = 0 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every Baer $*$-ring is a Rickart $*$-ring. -/
scoped instance instIsRickartStarRingOfIsBaerStarRing [IsBaerStarRing R] : IsRickartStarRing R :=
  ⟨fun x ↦ IsBaerStarRing.exists_isStarProjection_rightAnnihilator {x}⟩

/-- Every Baer $*$-ring is a quasi-Baer $*$-ring. -/
scoped instance instIsQuasiBaerStarRingOfIsBaerStarRing [IsBaerStarRing R] :
    IsQuasiBaerStarRing R :=
  ⟨fun I ↦ IsBaerStarRing.exists_isStarProjection_rightAnnihilator (I : Set R)⟩

/-- Every quasi-Baer $*$-ring is a p.q.-Baer $*$-ring, since $r_R(aR) = r_R(RaR)$. -/
scoped instance instIsPQBaerStarRingOfIsQuasiBaerStarRing [IsQuasiBaerStarRing R] :
    IsPQBaerStarRing R where
  exists_isStarProjection_rightAnnihilator_principal a := by
    let S : Set R := {z : R | ∀ x ∈ rightAnnihilator (principalRightIdealSet a), z * x = 0}
    let Ia : TwoSidedIdeal R := TwoSidedIdeal.mk' S (fun _ _ ↦ zero_mul _)
      (fun hx hy w hw ↦ by rw [add_mul, hx w hw, hy w hw, add_zero])
      (fun hx w hw ↦ by rw [neg_mul, hx w hw, neg_zero])
      (fun hy w hw ↦ by rw [mul_assoc, hy w hw, mul_zero])
      (fun {z t} hz w hw ↦ by
        have htw : t * w ∈ rightAnnihilator (principalRightIdealSet a) :=
          mem_rightAnnihilator_principalRightIdealSet_iff.mpr fun r ↦ by
            rw [← mul_assoc, mul_assoc a r t,
              mem_rightAnnihilator_principalRightIdealSet_iff.mp hw (r * t)]
        rw [mul_assoc]; exact hz (t * w) htw)
    obtain ⟨e, he, hIa⟩ := IsQuasiBaerStarRing.exists_isStarProjection_rightAnnihilator_ideal Ia
    refine ⟨e, he, (?_ : _ = rightAnnihilator (Ia : Set R)).trans hIa⟩
    rw [TwoSidedIdeal.coe_mk']; ext x
    refine ⟨fun hx b hb ↦ hb x hx, fun hx ↦ ?_⟩
    rw [mem_rightAnnihilator_principalRightIdealSet_iff]
    exact fun r ↦ hx (a * r) fun w hw ↦ mem_rightAnnihilator_principalRightIdealSet_iff.mp hw r

/-- If two star projections generate the same principal right ideal $eR = fR$, then $e = f$. -/
theorem eq_of_isStarProjection_of_principalRightIdealSet_eq {e f : R}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : principalRightIdealSet e = principalRightIdealSet f) : e = f := by
  have h1 : f * e = e := (mem_principalRightIdealSet_of_isIdempotentElem hf.isIdempotentElem).mp
    (h ▸ self_mem_principalRightIdealSet e)
  have h2 : e * f = f := (mem_principalRightIdealSet_of_isIdempotentElem he.isIdempotentElem).mp
    (h.symm ▸ self_mem_principalRightIdealSet f)
  calc
    e = star (f * e) := by rw [h1, he.isSelfAdjoint]
    _ = f := by rw [star_mul, he.isSelfAdjoint, hf.isSelfAdjoint, h2]

/-- In a Rickart $*$-ring, every element $a$ possesses a unique right projection $e = RP(a)$
satisfying $a e = a$ and $\forall x,\; a x = 0 \leftrightarrow e x = 0$. -/
theorem existsUnique_rightProjection [IsRickartStarRing R] (a : R) :
    ∃! e : R, IsStarProjection e ∧ a * e = a ∧ ∀ x : R, a * x = 0 ↔ e * x = 0 := by
  obtain ⟨f, hf, hrf⟩ := IsRickartStarRing.exists_isStarProjection_rightAnnihilator_singleton a
  refine ⟨1 - f, ⟨hf.one_sub, ?_, ?_⟩, ?_⟩
  · have hmem : f ∈ rightAnnihilator ({a} : Set R) := hrf ▸ self_mem_principalRightIdealSet f
    have haf : a * f = 0 := by simpa using hmem
    rw [mul_sub, mul_one, haf, sub_zero]
  · intro x
    have hmem : a * x = 0 ↔ f * x = x := by
      simpa [mem_principalRightIdealSet_of_isIdempotentElem hf.isIdempotentElem] using
        congrArg (x ∈ ·) hrf
    rw [hmem, ← one_sub_mul_eq_self_iff, sub_sub_cancel]
  · rintro g ⟨hg, -, hgx⟩
    have h1mg : rightAnnihilator ({a} : Set R) = principalRightIdealSet (1 - g) := by
      ext x
      rw [rightAnnihilator_singleton, Set.mem_ofPred_eq, hgx x,
        mem_principalRightIdealSet_of_isIdempotentElem hg.one_sub.isIdempotentElem,
        one_sub_mul_eq_self_iff]
    rw [eq_of_isStarProjection_of_principalRightIdealSet_eq hf hg.one_sub (hrf.symm.trans h1mg),
      sub_sub_cancel]

/-- The right projection $RP(a)$ of an element $a$ in a Rickart $*$-ring. -/
noncomputable def rightProjection [IsRickartStarRing R] (a : R) : R :=
  (existsUnique_rightProjection a).choose

theorem rightProjection_spec [IsRickartStarRing R] (a : R) :
    IsStarProjection (rightProjection a) ∧ a * rightProjection a = a ∧
      ∀ x : R, a * x = 0 ↔ rightProjection a * x = 0 :=
  (existsUnique_rightProjection a).choose_spec.1

theorem isStarProjection_rightProjection [IsRickartStarRing R] (a : R) :
    IsStarProjection (rightProjection a) := (rightProjection_spec a).1

@[simp] theorem mul_rightProjection [IsRickartStarRing R] (a : R) : a * rightProjection a = a :=
  (rightProjection_spec a).2.1

theorem mul_eq_zero_iff_rightProjection_mul_eq_zero [IsRickartStarRing R] (a x : R) :
    a * x = 0 ↔ rightProjection a * x = 0 := (rightProjection_spec a).2.2 x

theorem rightAnnihilator_singleton_eq_one_sub_rightProjection [IsRickartStarRing R] (a : R) :
    rightAnnihilator ({a} : Set R) = principalRightIdealSet (1 - rightProjection a) := by
  have hp := isStarProjection_rightProjection a
  ext x
  rw [rightAnnihilator_singleton, Set.mem_ofPred_eq,
    mul_eq_zero_iff_rightProjection_mul_eq_zero,
    mem_principalRightIdealSet_of_isIdempotentElem hp.one_sub.isIdempotentElem,
    one_sub_mul_eq_self_iff]

/-- Key centrality lemma: if $e$ is a star projection whose principal right ideal $eR$ is closed
under left multiplication by $R$, then $e$ belongs to the center of $R$. -/
theorem mem_center_of_isStarProjection_of_left_mul_closed {e : R} (he : IsStarProjection e)
    (hclosed : ∀ r x : R, x ∈ principalRightIdealSet e → r * x ∈ principalRightIdealSet e) :
    e ∈ Subring.center R := by
  have hcomm : ∀ r : R, e * (r * e) = r * e := fun r ↦
    (mem_principalRightIdealSet_of_isIdempotentElem he.isIdempotentElem).mp
      (hclosed r e (self_mem_principalRightIdealSet e))
  have hcomm' : ∀ s : R, e * s * e = e * s := fun s ↦ by
    simpa [star_mul, he.isSelfAdjoint.star_eq, mul_assoc] using congrArg star (hcomm (star s))
  exact Subring.mem_center_iff.mpr fun r ↦
    (hcomm r).symm.trans ((mul_assoc e r e).symm.trans (hcomm' r))

/-- If $r_R(aR) = eR$ for a star projection $e$, then $e$ is automatically central in $R$. -/
theorem mem_center_of_rightAnnihilator_principal_eq {a e : R} (he : IsStarProjection e)
    (h : rightAnnihilator (principalRightIdealSet a) = principalRightIdealSet e) :
    e ∈ Subring.center R := by
  refine mem_center_of_isStarProjection_of_left_mul_closed he fun r x hx ↦ ?_
  rw [← h] at hx ⊢
  have hx' : x ∈ rightAnnihilatorTwoSidedIdeal a := by
    rwa [← SetLike.mem_coe, coe_rightAnnihilatorTwoSidedIdeal]
  simpa [← SetLike.mem_coe] using TwoSidedIdeal.mul_mem_left _ r x hx'

/-- In a p.q.-Baer $*$-ring, for each $a \in R$ there is a unique star projection $e$ such that
$r_R(aR) = eR$, and this projection is automatically central. -/
theorem existsUnique_annihilatorProjection [IsPQBaerStarRing R] (a : R) :
    ∃! e : R, IsStarProjection e ∧
      rightAnnihilator (principalRightIdealSet a) = principalRightIdealSet e := by
  obtain ⟨e, he, h⟩ := IsPQBaerStarRing.exists_isStarProjection_rightAnnihilator_principal a
  exact ⟨e, ⟨he, h⟩, fun f ⟨hf, hf'⟩ ↦
    eq_of_isStarProjection_of_principalRightIdealSet_eq hf he (hf'.symm.trans h)⟩

/-- Every p.q.-Baer $*$-ring has a semiproper involution. -/
scoped instance instIsSemiproperStarOfIsPQBaerStarRing [IsPQBaerStarRing R] :
    IsSemiproperStar R where
  eq_zero_of_mul_star_eq_zero a ha := by
    obtain ⟨e, he, h⟩ := IsPQBaerStarRing.exists_isStarProjection_rightAnnihilator_principal a
    have he_mem : e ∈ rightAnnihilator (principalRightIdealSet a) :=
      h ▸ self_mem_principalRightIdealSet e
    have hae : a * e = 0 := by
      simpa using mem_rightAnnihilator_principalRightIdealSet_iff.mp he_mem 1
    have he_stara : e * star a = star a :=
      (mem_principalRightIdealSet_of_isIdempotentElem he.isIdempotentElem).mp
        (h ▸ mem_rightAnnihilator_principalRightIdealSet_iff.mpr ha)
    have ha_eq : a * e = a := by
      simpa [star_mul, he.isSelfAdjoint.star_eq] using congrArg star he_stara
    exact ha_eq.symm.trans hae

theorem eq_zero_of_mul_star_eq_zero [IsSemiproperStar R] {a : R}
    (h : ∀ r : R, a * r * star a = 0) : a = 0 :=
  IsSemiproperStar.eq_zero_of_mul_star_eq_zero a h

end BasicImplications

section ConstructionsAndExamples

/-- Transfer `IsPQBaerStarRing` across a `StarRingEquiv`. -/
theorem isPQBaerStarRing_of_starRingEquiv {R S : Type*} [Ring R] [StarRing R]
    [Ring S] [StarRing S] [IsPQBaerStarRing R] (f : R ≃⋆+* S) : IsPQBaerStarRing S where
  exists_isStarProjection_rightAnnihilator_principal b := by
    obtain ⟨e, he, h⟩ :=
      IsPQBaerStarRing.exists_isStarProjection_rightAnnihilator_principal (f.symm b)
    refine ⟨f e, he.map f, ?_⟩
    ext y
    rw [mem_rightAnnihilator_principalRightIdealSet_iff, mem_principalRightIdealSet]
    constructor
    · intro hy
      have hsymm : f.symm y ∈ rightAnnihilator (principalRightIdealSet (f.symm b)) := by
        rw [mem_rightAnnihilator_principalRightIdealSet_iff]
        intro r; apply f.injective
        calc
          f (f.symm b * r * f.symm y) = f (f.symm b) * f r * f (f.symm y) := by simp [map_mul]
          _ = b * f r * y := by rw [f.apply_symm_apply, f.apply_symm_apply]
          _ = f 0 := by rw [hy (f r), map_zero]
      rw [h, mem_principalRightIdealSet] at hsymm
      obtain ⟨r, hr⟩ := hsymm
      exact ⟨f r, (f.apply_symm_apply y).symm.trans ((congrArg f hr).trans (map_mul f e r))⟩
    · rintro ⟨s, rfl⟩ r
      have hes : e * f.symm s ∈ rightAnnihilator (principalRightIdealSet (f.symm b)) :=
        h ▸ ⟨f.symm s, rfl⟩
      have hmul := mem_rightAnnihilator_principalRightIdealSet_iff.mp hes (f.symm r)
      calc
        b * r * (f e * s) = f (f.symm b * f.symm r * (e * f.symm s)) := by simp [map_mul]
        _ = 0 := by rw [hmul, map_zero]

/-- The direct product of two p.q.-Baer $*$-rings is a p.q.-Baer $*$-ring. -/
scoped instance instIsPQBaerStarRingProd {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁]
    [Ring R₂] [StarRing R₂] [IsPQBaerStarRing R₁] [IsPQBaerStarRing R₂] :
    IsPQBaerStarRing (R₁ × R₂) where
  exists_isStarProjection_rightAnnihilator_principal a := by
    obtain ⟨e₁, he₁, h₁⟩ :=
      IsPQBaerStarRing.exists_isStarProjection_rightAnnihilator_principal a.1
    obtain ⟨e₂, he₂, h₂⟩ :=
      IsPQBaerStarRing.exists_isStarProjection_rightAnnihilator_principal a.2
    have hidem : IsIdempotentElem (e₁, e₂) :=
      Prod.ext he₁.isIdempotentElem.eq he₂.isIdempotentElem.eq
    have hsa : IsSelfAdjoint (e₁, e₂) :=
      Prod.ext he₁.isSelfAdjoint.star_eq he₂.isSelfAdjoint.star_eq
    refine ⟨(e₁, e₂), ⟨hidem, hsa⟩, ?_⟩
    ext ⟨x₁, x₂⟩
    rw [mem_rightAnnihilator_principalRightIdealSet_iff, mem_principalRightIdealSet]
    constructor
    · intro hx
      obtain ⟨s₁, rfl⟩ : x₁ ∈ principalRightIdealSet e₁ :=
        h₁ ▸ mem_rightAnnihilator_principalRightIdealSet_iff.mpr
          fun r₁ ↦ congrArg Prod.fst (hx (r₁, 0))
      obtain ⟨s₂, rfl⟩ : x₂ ∈ principalRightIdealSet e₂ :=
        h₂ ▸ mem_rightAnnihilator_principalRightIdealSet_iff.mpr
          fun r₂ ↦ congrArg Prod.snd (hx (0, r₂))
      exact ⟨(s₁, s₂), rfl⟩
    · rintro ⟨⟨s₁, s₂⟩, hxs⟩ ⟨r₁, r₂⟩
      cases hxs
      exact Prod.ext (mem_rightAnnihilator_principalRightIdealSet_iff.mp (h₁ ▸ ⟨s₁, rfl⟩) r₁)
        (mem_rightAnnihilator_principalRightIdealSet_iff.mp (h₂ ▸ ⟨s₂, rfl⟩) r₂)

/-- Any indexed product of p.q.-Baer $*$-rings is a p.q.-Baer $*$-ring. -/
scoped instance instIsPQBaerStarRingPi {ι : Type*} {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, StarRing (A i)] [∀ i, IsPQBaerStarRing (A i)] :
    IsPQBaerStarRing (∀ i : ι, A i) where
  exists_isStarProjection_rightAnnihilator_principal a := by
    classical
    choose e he h using fun i ↦
      IsPQBaerStarRing.exists_isStarProjection_rightAnnihilator_principal (a i)
    have hidem : IsIdempotentElem e := funext fun i ↦ (he i).isIdempotentElem.eq
    have hsa : IsSelfAdjoint e := funext fun i ↦ (he i).isSelfAdjoint.star_eq
    refine ⟨e, ⟨hidem, hsa⟩, ?_⟩
    ext x
    rw [mem_rightAnnihilator_principalRightIdealSet_iff, mem_principalRightIdealSet]
    constructor
    · intro hx
      have hxi : ∀ i, ∃ s : A i, x i = e i * s := fun i ↦ by
        rw [← mem_principalRightIdealSet, ← h i, mem_rightAnnihilator_principalRightIdealSet_iff]
        intro rᵢ; simpa [Pi.single_eq_same] using congrFun (hx (Pi.single i rᵢ)) i
      choose s hs using hxi
      exact ⟨s, funext hs⟩
    · rintro ⟨s, rfl⟩ r
      ext i
      exact mem_rightAnnihilator_principalRightIdealSet_iff.mp (h i ▸ ⟨s i, rfl⟩) (r i)

/-- Every simple $*$-ring is a quasi-Baer $*$-ring. -/
theorem isQuasiBaerStarRing_of_isSimpleRing {R : Type*} [Ring R] [StarRing R]
    [IsSimpleRing R] : IsQuasiBaerStarRing R where
  exists_isStarProjection_rightAnnihilator_ideal I := by
    rcases eq_bot_or_eq_top I with rfl | rfl
    · exact ⟨1, .one R, by ext; simp⟩
    · refine ⟨0, .zero R, ?_⟩
      ext x
      simp only [TwoSidedIdeal.coe_top, mem_rightAnnihilator, Set.mem_univ, forall_true_left,
        principalRightIdealSet_zero, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ by simpa using hx 1, fun hx b ↦ by simp [hx]⟩

/-- Every simple $*$-ring is a p.q.-Baer $*$-ring. -/
theorem isPQBaerStarRing_of_isSimpleRing {R : Type*} [Ring R] [StarRing R]
    [IsSimpleRing R] : IsPQBaerStarRing R := by
  have _ : IsQuasiBaerStarRing R := isQuasiBaerStarRing_of_isSimpleRing
  infer_instance

/-- Any commutative $*$-ring with trivial involution and no zero divisors has semiproper star. -/
theorem isSemiproperStar_of_noZeroDivisors_trivialStar {R : Type*} [CommRing R] [NoZeroDivisors R]
    [StarRing R] [TrivialStar R] : IsSemiproperStar R :=
  ⟨fun _ ha ↦ mul_self_eq_zero.mp (by simpa using ha 1)⟩

/-- For a prime `p`, `ZMod p` with the trivial involution is a Baer $*$-ring. -/
scoped instance instIsBaerStarRingZModPrime (p : ℕ) [Fact p.Prime] : IsBaerStarRing (ZMod p) where
  exists_isStarProjection_rightAnnihilator B := by
    classical
    by_cases hB : ∃ b ∈ B, b ≠ (0 : ZMod p)
    · obtain ⟨b, hbB, hb0⟩ := hB
      refine ⟨0, .zero _, ?_⟩; ext x
      simp only [mem_rightAnnihilator, principalRightIdealSet_zero, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ (mul_eq_zero.mp (hx b hbB)).resolve_left hb0, fun hx c _ ↦ by simp [hx]⟩
    · push Not at hB
      exact ⟨1, .one _, by
        ext x; simp only [mem_rightAnnihilator, principalRightIdealSet_one, Set.mem_univ, iff_true]
        intro b hb; rw [hB b hb, zero_mul]⟩

/-- For a prime `p`, `ZMod p` is a p.q.-Baer $*$-ring. -/
scoped instance instIsPQBaerStarRingZModPrime (p : ℕ) [Fact p.Prime] :
    IsPQBaerStarRing (ZMod p) := inferInstance

/-- `ZMod 2` is a p.q.-Baer $*$-ring. -/
theorem isPQBaerStarRing_zmod_two : IsPQBaerStarRing (ZMod 2) := inferInstance

/-- `ZMod 3` is a p.q.-Baer $*$-ring. -/
theorem isPQBaerStarRing_zmod_three : IsPQBaerStarRing (ZMod 3) := inferInstance

/-- Chinese Remainder `StarRingEquiv` between `ZMod (m * n)` and `ZMod m × ZMod n`. -/
def zmodChineseRemainderStarRingEquiv {m n : ℕ} (h : m.Coprime n) :
    ZMod (m * n) ≃⋆+* ZMod m × ZMod n where
  toRingEquiv := ZMod.chineseRemainder h
  map_star' a := by obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a; simp

/-- `ZMod 6` with trivial involution is a p.q.-Baer $*$-ring. -/
scoped instance instIsPQBaerStarRingZModSix : IsPQBaerStarRing (ZMod 6) :=
  isPQBaerStarRing_of_starRingEquiv
    (zmodChineseRemainderStarRingEquiv (m := 2) (n := 3) (by decide)).symm

/-- Matrix transpose involution on $M_n(R)$ over a commutative domain $R$ with trivial star is
semiproper. -/
theorem isSemiproperStar_matrix_of_noZeroDivisors {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [NoZeroDivisors R] [StarRing R] [TrivialStar R] :
    IsSemiproperStar (Matrix n n R) where
  eq_zero_of_mul_star_eq_zero A hA := by
    ext i j
    have hij := congrFun (congrFun (hA (Matrix.single j j 1)) i) i
    simp only [Matrix.mul_apply, Matrix.single, star, Matrix.conjTranspose_apply, star_trivial,
      Matrix.of_apply, Matrix.zero_apply] at hij
    have hsum1 :
        ∑ x : n, (∑ y : n, A i y * (if j = y ∧ j = x then (1 : R) else 0)) * A i x =
          A i j * A i j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro y _ hyj; simp [hyj.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro x _ hxj; rw [Finset.sum_eq_zero fun y _ ↦ by simp [hxj.symm], zero_mul]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    exact mul_self_eq_zero.mp (hsum1 ▸ hij)

/-- For prime `p` and nonempty finite decidable `n`, `Matrix n n (ZMod p)` is quasi-Baer. -/
scoped instance instIsQuasiBaerStarRingMatrixZModPrime (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (p : ℕ) [Fact p.Prime] : IsQuasiBaerStarRing (Matrix n n (ZMod p)) :=
  isQuasiBaerStarRing_of_isSimpleRing

/-- For prime `p` and nonempty finite decidable `n`, `Matrix n n (ZMod p)` is p.q.-Baer. -/
scoped instance instIsPQBaerStarRingMatrixZModPrime (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] (p : ℕ) [Fact p.Prime] : IsPQBaerStarRing (Matrix n n (ZMod p)) := inferInstance

/-- `Matrix n n (R₁ × R₂)` is `StarRingEquiv` to `Matrix n n R₁ × Matrix n n R₂`. -/
def matrixProdStarRingEquiv (n R₁ R₂ : Type*) [Fintype n]
    [Ring R₁] [StarRing R₁] [Ring R₂] [StarRing R₂] :
    Matrix n n (R₁ × R₂) ≃⋆+* Matrix n n R₁ × Matrix n n R₂ where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun P i j := (P.1 i j, P.2 i j)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_mul' _ _ := by ext <;> [simp [Matrix.mul_apply, Prod.fst_sum];
    simp [Matrix.mul_apply, Prod.snd_sum]]
  map_add' _ _ := by ext <;> rfl
  map_star' _ := by ext <;> rfl

/-- Map a `StarRingEquiv` entrywise onto square matrix $*$-rings. -/
def starRingEquivMapMatrix {n R S : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] [Ring S] [StarRing S] (f : R ≃⋆+* S) :
    Matrix n n R ≃⋆+* Matrix n n S where
  toRingEquiv := f.toRingEquiv.mapMatrix
  map_star' M := by ext i j; exact map_star f (M j i)

/-- `Matrix (Fin 2) (Fin 2) (ZMod 6)` with transpose involution is a p.q.-Baer $*$-ring. -/
scoped instance instIsPQBaerStarRingMatrixFinTwoZModSix :
    IsPQBaerStarRing (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  isPQBaerStarRing_of_starRingEquiv
    ((starRingEquivMapMatrix
      (zmodChineseRemainderStarRingEquiv (m := 2) (n := 3) (by decide))).trans
      (matrixProdStarRingEquiv (Fin 2) (ZMod 2) (ZMod 3))).symm

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a p.q.-Baer $*$-ring. -/
theorem isPQBaerStarRing_matrix_fin_two_zmod_two :
    IsPQBaerStarRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := inferInstance

/-- `Matrix (Fin 2) (Fin 2) (ZMod 3)` is a p.q.-Baer $*$-ring. -/
theorem isPQBaerStarRing_matrix_fin_two_zmod_three :
    IsPQBaerStarRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) := inferInstance

/-- `Matrix (Fin 2) (Fin 2) (ZMod 6)` is a p.q.-Baer $*$-ring. -/
theorem isPQBaerStarRing_matrix_fin_two_zmod_six :
    IsPQBaerStarRing (Matrix (Fin 2) (Fin 2) (ZMod 6)) := inferInstance

end ConstructionsAndExamples

end StarRingHierarchy

/-! ### 4. Central Projections Lattice and Central Cover -/

section CentralProjectionsAndCover

section CentralProjections

variable {R : Type*} [Ring R] [StarRing R]

/-- An element $e \in R$ is a central projection if $e^2 = e = e^*$ and $e \in Z(R)$. -/
def IsCentralProjection (e : R) : Prop := IsStarProjection e ∧ e ∈ Subring.center R

theorem isCentralProjection_def (e : R) :
    IsCentralProjection e ↔ IsStarProjection e ∧ e ∈ Subring.center R := Iff.rfl
@[simp, grind =] theorem isCentralProjection_iff {e : R} :
    IsCentralProjection e ↔ IsStarProjection e ∧ e ∈ Subring.center R := Iff.rfl

theorem IsCentralProjection.isStarProjection {e : R} (he : IsCentralProjection e) :
    IsStarProjection e := he.1
theorem IsCentralProjection.mem_center {e : R} (he : IsCentralProjection e) :
    e ∈ Subring.center R := he.2
theorem IsCentralProjection.isIdempotentElem {e : R} (he : IsCentralProjection e) :
    IsIdempotentElem e := he.1.isIdempotentElem
theorem IsCentralProjection.mul_self {e : R} (he : IsCentralProjection e) : e * e = e :=
  he.isIdempotentElem.eq
theorem IsCentralProjection.star_eq {e : R} (he : IsCentralProjection e) : star e = e :=
  he.1.isSelfAdjoint.star_eq
theorem IsCentralProjection.comm {e : R} (he : IsCentralProjection e) (r : R) : r * e = e * r :=
  Subring.mem_center_iff.mp he.2 r
theorem IsCentralProjection.commute {e : R} (he : IsCentralProjection e) (r : R) : Commute e r :=
  (he.comm r).symm

theorem IsCentralProjection.zero : IsCentralProjection (0 : R) :=
  ⟨.zero R, Subring.zero_mem _⟩
theorem IsCentralProjection.one : IsCentralProjection (1 : R) :=
  ⟨.one R, Subring.one_mem _⟩
theorem IsCentralProjection.one_sub {e : R} (he : IsCentralProjection e) :
    IsCentralProjection (1 - e) :=
  ⟨he.1.one_sub, Subring.sub_mem _ (Subring.one_mem _) he.2⟩
theorem isCentralProjection_one_sub_iff {e : R} :
    IsCentralProjection (1 - e) ↔ IsCentralProjection e :=
  ⟨fun h ↦ sub_sub_cancel 1 e ▸ h.one_sub, IsCentralProjection.one_sub⟩
theorem IsCentralProjection.mul {e f : R} (he : IsCentralProjection e)
    (hf : IsCentralProjection f) : IsCentralProjection (e * f) :=
  ⟨he.1.mul hf.1 (he.commute f), Subring.mul_mem _ he.2 hf.2⟩
theorem IsCentralProjection.add_sub_mul {e f : R} (he : IsCentralProjection e)
    (hf : IsCentralProjection f) : IsCentralProjection (e + f - e * f) :=
  ⟨he.1.add_sub_mul_of_commute (he.commute f) hf.1,
    Subring.sub_mem _ (Subring.add_mem _ he.2 hf.2) (Subring.mul_mem _ he.2 hf.2)⟩
theorem IsCentralProjection.add_of_mul_eq_zero {e f : R} (he : IsCentralProjection e)
    (hf : IsCentralProjection f) (hef : e * f = 0) : IsCentralProjection (e + f) := by
  simpa [hef] using he.add_sub_mul hf
theorem IsCentralProjection.sdiff {e f : R} (he : IsCentralProjection e)
    (hf : IsCentralProjection f) : IsCentralProjection (e * (1 - f)) := he.mul hf.one_sub

variable (R) in
/-- The set $CP(R)$ of all central projections in a $*$-ring $R$. -/
def centralProjections : Set R := {e : R | IsCentralProjection e}
variable (R) in
theorem centralProjections_def : centralProjections R = {e : R | IsCentralProjection e} := rfl
@[simp, grind =] theorem mem_centralProjections {e : R} :
    e ∈ centralProjections R ↔ IsCentralProjection e := Iff.rfl

private lemma centralProj_sup_inf_distrib {e f g : R} (he : IsCentralProjection e) :
    (e + f - e * f) * (e + g - e * g) = e + f * g - e * (f * g) := by
  have h1 : e + f - e * f = e * (1 - f) + f := by rw [mul_sub, mul_one]; abel
  have h2 : e + g - e * g = e * (1 - g) + g := by rw [mul_sub, mul_one]; abel
  have t1 : e * (1 - f) * (e * (1 - g)) = e * ((1 - f) * (1 - g)) := by
    calc
      e * (1 - f) * (e * (1 - g)) = e * ((1 - f) * e) * (1 - g) := by simp only [mul_assoc]
      _ = (e * e) * (1 - f) * (1 - g) := by rw [he.comm (1 - f), mul_assoc e e]
      _ = e * ((1 - f) * (1 - g)) := by rw [he.mul_self, mul_assoc]
  have t2 : f * (e * (1 - g)) = e * (f * (1 - g)) := by rw [← mul_assoc, he.comm f, mul_assoc]
  have hinner : ((1 - f) * (1 - g) + (1 - f) * g) + f * (1 - g) = 1 - f * g := by
    rw [← mul_add (1 - f), sub_add_cancel, mul_one, mul_sub, mul_one]; abel
  calc
    (e + f - e * f) * (e + g - e * g)
      = (e * (1 - f) + f) * (e * (1 - g) + g) := by rw [h1, h2]
    _ = ((e * (1 - f) * (e * (1 - g)) + e * (1 - f) * g) + f * (e * (1 - g))) + f * g := by
          rw [add_mul, mul_add, mul_add, ← add_assoc]
    _ = e * (((1 - f) * (1 - g) + (1 - f) * g) + f * (1 - g)) + f * g := by
          rw [t1, mul_assoc e (1 - f) g, t2, ← mul_add, ← mul_add]
    _ = e + f * g - e * (f * g) := by rw [hinner, mul_sub, mul_one]; abel

/-- Boolean algebra structure on $CP(R)$ (`centralProjections R`) matching the paper's exact order
`e ≤ f ↔ e = e * f ∧ e = f * e` and operations `e ⊓ f = e * f`, `e ⊔ f = e + f - e * f`,
`⊥ = 0`, `⊤ = 1`, `eᶜ = 1 - e`, and `e \ f = e * (1 - f)`. -/
scoped instance instBooleanAlgebraCentralProjections :
    BooleanAlgebra (centralProjections R) where
  le e f := (e : R) = (e : R) * (f : R) ∧ (e : R) = (f : R) * (e : R)
  lt e f := ((e : R) = (e : R) * (f : R) ∧ (e : R) = (f : R) * (e : R)) ∧
    ¬((f : R) = (f : R) * (e : R) ∧ (f : R) = (e : R) * (f : R))
  sup e f := ⟨(e : R) + (f : R) - (e : R) * (f : R), e.2.add_sub_mul f.2⟩
  inf e f := ⟨(e : R) * (f : R), e.2.mul f.2⟩
  top := ⟨1, IsCentralProjection.one⟩
  bot := ⟨0, IsCentralProjection.zero⟩
  compl e := ⟨1 - (e : R), e.2.one_sub⟩
  sdiff e f := ⟨(e : R) * (1 - (f : R)), e.2.sdiff f.2⟩
  himp e f := ⟨(f : R) + (1 - (e : R)) - (f : R) * (1 - (e : R)), f.2.add_sub_mul e.2.one_sub⟩
  le_refl e := ⟨e.2.mul_self.symm, e.2.mul_self.symm⟩
  le_trans e f g hef hfg := by
    have h1 : (e : R) = (e : R) * (g : R) := by rw [hef.1, mul_assoc, ← hfg.1, ← hef.1]
    exact ⟨h1, h1.trans (e.2.comm g.1).symm⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hef hfe := Subtype.ext (hef.1.trans hfe.2.symm)
  le_sup_left e f := by
    have h1 : (e : R) = (e : R) * ((e : R) + (f : R) - (e : R) * (f : R)) := by
      rw [mul_sub, mul_add, ← mul_assoc, e.2.mul_self, add_sub_cancel_right]
    exact ⟨h1, h1.trans (e.2.comm _).symm⟩
  le_sup_right e f := by
    have h1 : (f : R) = ((e : R) + (f : R) - (e : R) * (f : R)) * (f : R) := by
      rw [sub_mul, add_mul, mul_assoc, f.2.mul_self]; abel
    exact ⟨h1.trans (f.2.comm _), h1⟩
  sup_le e f g heg hfg := by
    have h1 : (e : R) + (f : R) - (e : R) * (f : R) =
        ((e : R) + (f : R) - (e : R) * (f : R)) * (g : R) := by
      rw [sub_mul, add_mul, mul_assoc, ← hfg.1, ← heg.1]
    exact ⟨h1, h1.trans ((e.2.add_sub_mul f.2).comm g.1).symm⟩
  inf_le_left e f := by
    have h1 : (e : R) * (f : R) = ((e : R) * (f : R)) * (e : R) := by
      rw [mul_assoc, e.2.comm f.1, ← mul_assoc, e.2.mul_self]
    exact ⟨h1, h1.trans ((e.2.mul f.2).comm e.1).symm⟩
  inf_le_right e f := by
    have h1 : (e : R) * (f : R) = ((e : R) * (f : R)) * (f : R) := by rw [mul_assoc, f.2.mul_self]
    exact ⟨h1, h1.trans ((e.2.mul f.2).comm f.1).symm⟩
  le_inf e f g hef heg := by
    have h1 : (e : R) = (e : R) * ((f : R) * (g : R)) := by rw [← mul_assoc, ← hef.1, ← heg.1]
    exact ⟨h1, h1.trans (e.2.comm _).symm⟩
  le_sup_inf e f g := by
    have hprod := centralProj_sup_inf_distrib (f := f.1) (g := g.1) e.2
    have hself := (e.2.add_sub_mul (f.2.mul g.2)).mul_self.symm
    let p : R := ((e : R) + (f : R) - (e : R) * (f : R)) * ((e : R) + (g : R) - (e : R) * (g : R))
    let q : R := (e : R) + (f : R) * (g : R) - (e : R) * ((f : R) * (g : R))
    exact ⟨by change p = p * q; dsimp [p, q]; rw [hprod]; exact hself,
      by change p = q * p; dsimp [p, q]; rw [hprod]; exact hself⟩
  inf_compl_le_bot e := by
    have h0 : (e : R) * (1 - (e : R)) = 0 := e.2.1.mul_one_sub_self
    exact ⟨by change (e : R) * (1 - (e : R)) = (e : R) * (1 - (e : R)) * 0; rw [h0, mul_zero],
      by change (e : R) * (1 - (e : R)) = 0 * ((e : R) * (1 - (e : R))); rw [h0, zero_mul]⟩
  top_le_sup_compl e := by
    have h1 : (e : R) + (1 - (e : R)) - (e : R) * (1 - (e : R)) = 1 := by
      rw [e.2.1.mul_one_sub_self, sub_zero, add_sub_cancel]
    let s : R := (e : R) + (1 - (e : R)) - (e : R) * (1 - (e : R))
    exact ⟨by change (1 : R) = 1 * s; dsimp [s]; rw [h1, mul_one],
      by change (1 : R) = s * 1; dsimp [s]; rw [h1, one_mul]⟩
  le_top e := ⟨(mul_one (e : R)).symm, (one_mul (e : R)).symm⟩
  bot_le e := ⟨(zero_mul (e : R)).symm, (mul_zero (e : R)).symm⟩
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

@[simp] theorem centralProjections_coe_bot : ((⊥ : centralProjections R) : R) = 0 := rfl
@[simp] theorem centralProjections_coe_top : ((⊤ : centralProjections R) : R) = 1 := rfl
@[simp] theorem centralProjections_coe_inf (e f : centralProjections R) :
    ((e ⊓ f : centralProjections R) : R) = (e : R) * (f : R) := rfl
@[simp] theorem centralProjections_coe_sup (e f : centralProjections R) :
    ((e ⊔ f : centralProjections R) : R) = (e : R) + (f : R) - (e : R) * (f : R) := rfl
@[simp] theorem centralProjections_coe_compl (e : centralProjections R) :
    ((eᶜ : centralProjections R) : R) = 1 - (e : R) := rfl
@[simp] theorem centralProjections_coe_sdiff (e f : centralProjections R) :
    ((e \ f : centralProjections R) : R) = (e : R) * (1 - (f : R)) := rfl
theorem centralProjections_le_def (e f : centralProjections R) :
    e ≤ f ↔ (e : R) = (e : R) * (f : R) ∧ (e : R) = (f : R) * (e : R) := Iff.rfl
@[simp] theorem centralProjections_le_iff (e f : centralProjections R) :
    e ≤ f ↔ (e : R) * (f : R) = (e : R) :=
  ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, ((e.2.comm f.1).trans h).symm⟩⟩

theorem isAtom_centralProjections_iff (e : centralProjections R) :
    IsAtom e ↔ (e : R) ≠ 0 ∧ ∀ f : R, IsCentralProjection f → f * (e : R) = f →
      f = 0 ∨ f = (e : R) := by
  rw [IsAtom]
  refine ⟨fun ⟨hne, hmin⟩ ↦ ⟨fun h0 ↦ hne (Subtype.ext h0), fun f hf hfe ↦ ?_⟩,
    fun ⟨hne, hmin⟩ ↦ ⟨fun h0 ↦ hne (congrArg Subtype.val h0), fun f hlt ↦ ?_⟩⟩
  · rcases lt_or_eq_of_le ((centralProjections_le_iff ⟨f, hf⟩ e).mpr hfe) with hlt | heq
    · exact Or.inl (congrArg Subtype.val (hmin ⟨f, hf⟩ hlt))
    · exact Or.inr (congrArg Subtype.val heq)
  · rcases hmin f.1 f.2 ((centralProjections_le_iff f e).mp hlt.le) with hf0 | hfeq
    · exact Subtype.ext hf0
    · exact (hlt.ne (Subtype.ext hfeq)).elim

/-! #### Cardinality and Minterm Structure of $CP(R)$ -/

/-- In any nontrivial $*$-ring $R$, $1 - e \neq e$ for every central projection $e$. -/
theorem centralProjection_one_sub_ne_self [Nontrivial R] {e : R} (he : IsCentralProjection e) :
    1 - e ≠ e := fun h ↦ by
  have he0 : e = 0 := he.mul_self.symm.trans ((congrArg (e * ·) h.symm).trans he.1.mul_one_sub_self)
  rw [he0, sub_zero] at h; exact one_ne_zero h

private lemma even_fintype_card_of_involutive_no_fixed {α : Type*} [Fintype α]
    (f : α → α) (hinv : Function.Involutive f) (hfix : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  suffices ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → Even s.card by
    simpa using this Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Even.zero
    · let t := (s.erase x).erase (f x)
      have ht_sub : t ⊂ s := Finset.ssubset_iff_of_subset
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) |>.mpr
        ⟨x, hx, fun hxt ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hxt).2).1 rfl⟩
      have ht_closed : ∀ y ∈ t, f y ∈ t := fun y hy ↦ by
        have hy1 := Finset.mem_erase.mp hy; have hy2 := Finset.mem_erase.mp hy1.2
        exact Finset.mem_erase.mpr ⟨fun hfy ↦ hy2.1 (by rw [← hinv y, hfy, hinv x]),
          Finset.mem_erase.mpr ⟨fun hfy ↦ hy1.1 (by rw [← hinv y, hfy]), hs y hy2.2⟩⟩
      have hcard1 : t.card + 1 = (s.erase x).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hfix x, hs x hx⟩)
      have hcard2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      have hcard : s.card = t.card + 2 := by omega
      rw [hcard]; exact (ih t ht_sub ht_closed).add (by decide)

/-- In any nontrivial $*$-ring $R$, if $CP(R)$ is finite then its cardinality is even. -/
theorem even_card_centralProjections [Nontrivial R] [Fintype (centralProjections R)] :
    Even (Fintype.card (centralProjections R)) :=
  even_fintype_card_of_involutive_no_fixed (·ᶜ) compl_involutive fun e h ↦
    centralProjection_one_sub_ne_self e.2 (congrArg Subtype.val h)

/-- In any nontrivial $*$-ring $R$, $2 \le |CP(R)|$. -/
theorem two_le_card_centralProjections [Nontrivial R] :
    2 ≤ ENat.card (centralProjections R) := by
  have hne : (⊥ : centralProjections R) ≠ ⊤ := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  exact Order.succ_le_of_lt ((ENat.one_lt_card_iff_nontrivial _).mpr ⟨⟨⊥, ⊤, hne⟩⟩)

/-- Parity / Boolean cardinality dichotomy: in a nontrivial $*$-ring $R$, if
$|CP(R)| < 6$, then $|CP(R)| = 2$ or $|CP(R)| = 4$. -/
theorem card_centralProjections_eq_two_or_four_of_lt_six [Nontrivial R]
    (h : ENat.card (centralProjections R) < 6) :
    ENat.card (centralProjections R) = 2 ∨ ENat.card (centralProjections R) = 4 := by
  have hfin : Finite (centralProjections R) := ENat.card_lt_top.mp (lt_trans h (by decide))
  let _ := Fintype.ofFinite (centralProjections R)
  have h2 : 2 ≤ ENat.card (centralProjections R) := two_le_card_centralProjections
  have heven : Even (Fintype.card (centralProjections R)) := even_card_centralProjections
  rw [ENat.card_eq_coe_fintype_card] at h h2 ⊢; norm_cast at h h2 ⊢
  obtain ⟨k, hk⟩ := heven; omega

/-- Atom-free four-minterm lemma: in a nontrivial $*$-ring $R$, if $4 < |CP(R)|$, then there exist
two nontrivial orthogonal central projections $e, f \in CP(R)$ with $e f = 0$ and $e + f \neq 1$,
and moreover $6 \le |CP(R)|$. -/
theorem exists_orthogonal_nontrivial_centralProjections_of_four_lt_card [Nontrivial R]
    (h4 : 4 < ENat.card (centralProjections R)) :
    (∃ e f : R, IsCentralProjection e ∧ IsCentralProjection f ∧
      e ≠ 0 ∧ e ≠ 1 ∧ f ≠ 0 ∧ f ≠ 1 ∧ e * f = 0 ∧ e + f ≠ 1) ∧
      6 ≤ ENat.card (centralProjections R) := by
  have h6 : 6 ≤ ENat.card (centralProjections R) := by
    by_contra hlt; push Not at hlt
    rcases card_centralProjections_eq_two_or_four_of_lt_six hlt with h2 | h4'
    · rw [h2] at h4; exact absurd h4 (by decide)
    · rw [h4'] at h4; exact absurd h4 (by decide)
  refine ⟨?_, h6⟩
  classical
  have hbt : (⊥ : centralProjections R) ≠ ⊤ := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have hex_e : ∃ e : centralProjections R, e ≠ ⊥ ∧ e ≠ ⊤ := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun x : centralProjections R ↦ decide (x = ⊤)) := by
      intro x y hxy
      rcases or_iff_not_imp_left.mpr (hall x) with rfl | rfl <;>
        rcases or_iff_not_imp_left.mpr (hall y) with rfl | rfl
      · rfl
      · exact absurd hxy (by simp [hbt])
      · exact absurd hxy (by simp [hbt])
      · rfl
    have hle2 := ENat.card_le_card_of_injective hinj
    rw [show ENat.card Bool = 2 by simp] at hle2
    exact absurd (lt_of_lt_of_le h4 hle2) (by decide)
  obtain ⟨e, he0, he1⟩ := hex_e
  have hex_g : ∃ g : centralProjections R, g ≠ ⊥ ∧ g ≠ ⊤ ∧ g ≠ e ∧ g ≠ eᶜ := by
    by_contra hall; push Not at hall
    let four : Fin 4 → centralProjections R := ![⊥, ⊤, e, eᶜ]
    have hsurj : ∀ x : centralProjections R, ∃ i : Fin 4, four i = x := fun x ↦ by
      if hx0 : x = ⊥ then exact ⟨0, hx0.symm⟩
      else if hx1 : x = ⊤ then exact ⟨1, hx1.symm⟩
      else if hxe : x = e then exact ⟨2, hxe.symm⟩
      else exact ⟨3, (hall x hx0 hx1 hxe).symm⟩
    choose idx hidx using hsurj
    have hle4 := ENat.card_le_card_of_injective (f := idx) fun x y hxy ↦ by
      rw [← hidx x, ← hidx y, hxy]
    rw [show ENat.card (Fin 4) = 4 by simp] at hle4
    exact lt_irrefl _ (lt_of_lt_of_le h4 hle4)
  obtain ⟨g, hg0, hg1, hge, hgec⟩ := hex_g
  by_cases hm1 : e ⊓ g = ⊥
  · have hm4 : eᶜ ⊓ gᶜ ≠ ⊥ := fun hm40 ↦ hgec (IsCompl.eq_compl ⟨(disjoint_iff.mpr hm1).symm,
      (codisjoint_iff.mpr (compl_injective (by rw [compl_top, compl_sup]; exact hm40))).symm⟩)
    refine ⟨e.1, g.1, e.2, g.2, fun h ↦ he0 (Subtype.ext h), fun h ↦ he1 (Subtype.ext h),
      fun h ↦ hg0 (Subtype.ext h), fun h ↦ hg1 (Subtype.ext h), congrArg Subtype.val hm1,
      fun hsum1 ↦ hm4 (Subtype.ext ?_)⟩
    change (1 - (e : R)) * (1 - (g : R)) = 0
    have heg0 : (e : R) * (g : R) = 0 := congrArg Subtype.val hm1
    calc
      (1 - (e : R)) * (1 - (g : R)) = 1 - ((e : R) + (g : R)) + (e : R) * (g : R) := by
        rw [sub_mul, one_mul, mul_sub, mul_one]; abel
      _ = 0 := by rw [hsum1, heg0]; simp
  · by_cases hm2 : e ⊓ gᶜ = ⊥
    · have hm3 : eᶜ ⊓ g ≠ ⊥ := fun hm30 ↦ hge <| by
        calc
          g = (e ⊓ g) ⊔ (eᶜ ⊓ g) := by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
          _ = (e ⊓ g) ⊔ (e ⊓ gᶜ) := by rw [hm30, hm2]
          _ = e := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      have hm1_ne1 : ((e ⊓ g : centralProjections R) : R) ≠ 1 := fun h1 ↦
        hg1 (top_unique ((Subtype.ext h1 : e ⊓ g = ⊤) ▸ inf_le_right))
      have hm3_ne1 : ((eᶜ ⊓ g : centralProjections R) : R) ≠ 1 := fun h1 ↦
        he0 (compl_injective
          ((top_unique ((Subtype.ext h1 : eᶜ ⊓ g = ⊤) ▸ inf_le_left)).trans compl_bot.symm))
      have hm13_mul : ((e ⊓ g : centralProjections R) : R) *
          ((eᶜ ⊓ g : centralProjections R) : R) = 0 := congrArg Subtype.val
        (show (e ⊓ g) ⊓ (eᶜ ⊓ g) = ⊥ by
          rw [inf_assoc, ← inf_assoc g eᶜ g, inf_comm g eᶜ, inf_assoc eᶜ g g, inf_idem,
            ← inf_assoc, inf_compl_eq_bot, bot_inf_eq])
      have hm13_sum : ((e ⊓ g : centralProjections R) : R) +
          ((eᶜ ⊓ g : centralProjections R) : R) = (g : R) := by
        have hval := congrArg Subtype.val
          (show (e ⊓ g) ⊔ (eᶜ ⊓ g) = g by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq])
        rw [centralProjections_coe_sup, hm13_mul, sub_zero] at hval; exact hval
      exact ⟨(e ⊓ g : centralProjections R).1, (eᶜ ⊓ g : centralProjections R).1,
        (e ⊓ g).2, (eᶜ ⊓ g).2, fun h ↦ hm1 (Subtype.ext h), hm1_ne1,
        fun h ↦ hm3 (Subtype.ext h), hm3_ne1, hm13_mul,
        fun hsum ↦ hg1 (Subtype.ext (hm13_sum.symm.trans hsum))⟩
    · have hm1_ne1 : ((e ⊓ g : centralProjections R) : R) ≠ 1 := fun h1 ↦
        he1 (top_unique ((Subtype.ext h1 : e ⊓ g = ⊤) ▸ inf_le_left))
      have hm2_ne1 : ((e ⊓ gᶜ : centralProjections R) : R) ≠ 1 := fun h1 ↦
        he1 (top_unique ((Subtype.ext h1 : e ⊓ gᶜ = ⊤) ▸ inf_le_left))
      have hm12_mul : ((e ⊓ g : centralProjections R) : R) *
          ((e ⊓ gᶜ : centralProjections R) : R) = 0 := congrArg Subtype.val
        (show (e ⊓ g) ⊓ (e ⊓ gᶜ) = ⊥ by
          rw [inf_assoc, ← inf_assoc g e gᶜ, inf_comm g e, inf_assoc e g gᶜ,
            inf_compl_eq_bot, inf_bot_eq, inf_bot_eq])
      have hm12_sum : ((e ⊓ g : centralProjections R) : R) +
          ((e ⊓ gᶜ : centralProjections R) : R) = (e : R) := by
        have hval := congrArg Subtype.val
          (show (e ⊓ g) ⊔ (e ⊓ gᶜ) = e by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq])
        rw [centralProjections_coe_sup, hm12_mul, sub_zero] at hval; exact hval
      exact ⟨(e ⊓ g : centralProjections R).1, (e ⊓ gᶜ : centralProjections R).1,
        (e ⊓ g).2, (e ⊓ gᶜ).2, fun h ↦ hm1 (Subtype.ext h), hm1_ne1,
        fun h ↦ hm2 (Subtype.ext h), hm2_ne1, hm12_mul,
        fun hsum ↦ he1 (Subtype.ext (hm12_sum.symm.trans hsum))⟩

end CentralProjections

section CentralCover

variable {R : Type*} [Ring R] [StarRing R]

/-- An element $h \in R$ is the central cover of $a \in R$ if $h$ is the smallest central
projection in $R$ satisfying $h a = a$. -/
def HasCentralCover (a h : R) : Prop :=
  IsCentralProjection h ∧ h * a = a ∧ ∀ g : R, IsCentralProjection g → g * a = a → h * g = h

theorem hasCentralCover_def (a h : R) : HasCentralCover a h ↔
    IsCentralProjection h ∧ h * a = a ∧ ∀ g : R, IsCentralProjection g → g * a = a → h * g = h :=
  Iff.rfl

@[simp, grind =] theorem hasCentralCover_iff {a h : R} : HasCentralCover a h ↔
    IsCentralProjection h ∧ h * a = a ∧ ∀ g : R, IsCentralProjection g → g * a = a → h * g = h :=
  Iff.rfl

theorem HasCentralCover.unique {a h₁ h₂ : R} (hh₁ : HasCentralCover a h₁)
    (hh₂ : HasCentralCover a h₂) : h₁ = h₂ :=
  (hh₁.2.2 h₂ hh₂.1 hh₂.2.1).symm.trans
    ((hh₁.1.comm h₂).symm.trans (hh₂.2.2 h₁ hh₁.1 hh₁.2.1))

section PQBaerCentralCover

variable [IsPQBaerStarRing R]

/-- The central cover $C(a) = 1 - e$ of an element $a$ in a p.q.-Baer $*$-ring $R$, where $e$ is
the unique star projection generating $r_R(aR) = eR$. -/
noncomputable def centralCover (a : R) : R :=
  1 - (existsUnique_annihilatorProjection a).choose

theorem centralCover_def (a : R) :
    centralCover a = 1 - (existsUnique_annihilatorProjection a).choose := rfl

/-- `1 - centralCover a` generates $r_R(aR)$ as a principal right ideal. -/
theorem rightAnnihilator_principalRightIdealSet_eq_one_sub_centralCover (a : R) :
    rightAnnihilator (principalRightIdealSet a) =
      principalRightIdealSet (1 - centralCover a) := by
  rw [centralCover_def, sub_sub_cancel]
  exact (existsUnique_annihilatorProjection a).choose_spec.1.2

/-- The central cover $C(a)$ is a central projection in $R$. -/
theorem isCentralProjection_centralCover (a : R) : IsCentralProjection (centralCover a) := by
  have hspec := (existsUnique_annihilatorProjection a).choose_spec.1
  exact IsCentralProjection.one_sub
    ⟨hspec.1, mem_center_of_rightAnnihilator_principal_eq hspec.1 hspec.2⟩

theorem centralCover_mem_centralProjections (a : R) :
    centralCover a ∈ centralProjections R := isCentralProjection_centralCover a

theorem isStarProjection_centralCover (a : R) : IsStarProjection (centralCover a) :=
  (isCentralProjection_centralCover a).isStarProjection

@[simp] theorem mul_centralCover_self (a : R) : a * centralCover a = a := by
  let e := (existsUnique_annihilatorProjection a).choose
  have hspec := (existsUnique_annihilatorProjection a).choose_spec.1
  have he_mem : e ∈ rightAnnihilator (principalRightIdealSet a) :=
    hspec.2 ▸ self_mem_principalRightIdealSet e
  have hae : a * e = 0 := by
    simpa using mem_rightAnnihilator_principalRightIdealSet_iff.mp he_mem 1
  change a * (1 - e) = a
  rw [mul_sub, mul_one, hae, sub_zero]

@[simp] theorem centralCover_mul_self (a : R) : centralCover a * a = a :=
  ((isCentralProjection_centralCover a).comm a).symm.trans (mul_centralCover_self a)

/-- Characterization of central projections dominating $C(a)$: for any central projection $g$,
$C(a) g = C(a)$ if and only if $g a = a$. -/
theorem centralCover_le_iff {a g : R} (hg : IsCentralProjection g) :
    centralCover a * g = centralCover a ↔ g * a = a := by
  constructor
  · intro hcg
    calc
      g * a = g * (centralCover a * a) := by rw [centralCover_mul_self]
      _ = (centralCover a * g) * a := by rw [← mul_assoc, hg.comm]
      _ = a := by rw [hcg, centralCover_mul_self]
  · intro hga
    have h1mg : 1 - g ∈ rightAnnihilator (principalRightIdealSet a) :=
      mem_rightAnnihilator_principalRightIdealSet_iff.mpr fun r ↦ by
        rw [mul_assoc, hg.one_sub.comm r, ← mul_assoc, mul_sub, mul_one, hg.comm a, hga, sub_self,
          zero_mul]
    rw [rightAnnihilator_principalRightIdealSet_eq_one_sub_centralCover] at h1mg
    have hmul : (1 - centralCover a) * (1 - g) = 1 - g :=
      (mem_principalRightIdealSet_of_isIdempotentElem
        (isCentralProjection_centralCover a).one_sub.isIdempotentElem).mp h1mg
    have hprod0 : centralCover a * (1 - g) = 0 := by
      calc
        centralCover a * (1 - g) = 1 * (1 - g) - (1 - centralCover a) * (1 - g) := by
          rw [sub_mul, one_mul, sub_sub_cancel]
        _ = 0 := by rw [one_mul, hmul, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at hprod0; exact hprod0.symm

/-- Every element $a$ in a p.q.-Baer $*$-ring has `centralCover a` as its central cover. -/
theorem hasCentralCover_centralCover (a : R) : HasCentralCover a (centralCover a) :=
  ⟨isCentralProjection_centralCover a, centralCover_mul_self a,
    fun _ hg hga ↦ (centralCover_le_iff hg).mpr hga⟩

/-- Uniqueness of central cover in a p.q.-Baer $*$-ring. -/
theorem HasCentralCover.eq_centralCover {a h : R} (hh : HasCentralCover a h) :
    h = centralCover a := hh.unique (hasCentralCover_centralCover a)

@[simp] theorem centralCover_zero : centralCover (0 : R) = 0 :=
  (HasCentralCover.eq_centralCover
    ⟨IsCentralProjection.zero, zero_mul 0, fun g _ _ ↦ zero_mul g⟩).symm

@[simp] theorem centralCover_one : centralCover (1 : R) = 1 :=
  (HasCentralCover.eq_centralCover
    ⟨IsCentralProjection.one, one_mul 1, fun g _ hg1 ↦ by simpa using hg1⟩).symm

theorem centralCover_of_isCentralProjection {e : R} (he : IsCentralProjection e) :
    centralCover e = e :=
  (HasCentralCover.eq_centralCover
    ⟨he, he.mul_self, fun g _ hge ↦ (he.comm g).symm.trans hge⟩).symm

@[simp] theorem centralCover_idem (a : R) : centralCover (centralCover a) = centralCover a :=
  centralCover_of_isCentralProjection (isCentralProjection_centralCover a)

@[simp] theorem centralCover_eq_zero_iff {a : R} : centralCover a = 0 ↔ a = 0 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have h := centralCover_mul_self a; rw [hc, zero_mul] at h; exact h.symm
  · rintro rfl; exact centralCover_zero

@[simp] theorem centralCover_star (a : R) : centralCover (star a) = centralCover a := by
  symm
  refine HasCentralCover.eq_centralCover ⟨isCentralProjection_centralCover a, ?_, ?_⟩
  · have h := congrArg star (mul_centralCover_self a)
    rw [star_mul, (isCentralProjection_centralCover a).star_eq] at h; exact h
  · intro g hg hg_stara; apply (centralCover_le_iff hg).mpr
    have h := congrArg star hg_stara
    rw [star_mul, star_star, hg.star_eq, hg.comm a] at h; exact h

theorem rightAnnihilator_principalRightIdealSet_centralCover (a : R) :
    rightAnnihilator (principalRightIdealSet (centralCover a)) =
      rightAnnihilator (principalRightIdealSet a) := by
  rw [rightAnnihilator_principalRightIdealSet_eq_one_sub_centralCover (centralCover a),
    centralCover_idem, rightAnnihilator_principalRightIdealSet_eq_one_sub_centralCover a]

/-- Fundamental adjacency bridge in a p.q.-Baer $*$-ring:
$(\forall r : R,\; a r b^* = 0) \leftrightarrow C(a) C(b) = 0$. -/
theorem forall_mul_star_eq_zero_iff_centralCover_mul_eq_zero {a b : R} :
    (∀ r : R, a * r * star b = 0) ↔ centralCover a * centralCover b = 0 := by
  constructor
  · intro hab
    have hmem : star b ∈ principalRightIdealSet (1 - centralCover a) :=
      rightAnnihilator_principalRightIdealSet_eq_one_sub_centralCover a ▸
        mem_rightAnnihilator_principalRightIdealSet_iff.mpr hab
    have hmul : (1 - centralCover a) * star b = star b :=
      (mem_principalRightIdealSet_of_isIdempotentElem
        (isCentralProjection_centralCover a).one_sub.isIdempotentElem).mp hmem
    have hle : centralCover (star b) * (1 - centralCover a) = centralCover (star b) :=
      (centralCover_le_iff (isCentralProjection_centralCover a).one_sub).mpr hmul
    rw [centralCover_star] at hle
    calc
      centralCover a * centralCover b
        = centralCover a * (centralCover b * (1 - centralCover a)) := by nth_rw 1 [← hle]
      _ = centralCover b * (centralCover a * (1 - centralCover a)) := by
          rw [← mul_assoc, ← (isCentralProjection_centralCover a).comm (centralCover b), mul_assoc]
      _ = 0 := by rw [(isCentralProjection_centralCover a).1.mul_one_sub_self, mul_zero]
  · intro hcc r
    calc
      a * r * star b
        = (a * centralCover a) * r * (centralCover (star b) * star b) := by
          nth_rw 1 [← mul_centralCover_self a, ← centralCover_mul_self (star b)]
      _ = a * r * (centralCover a * centralCover b) * star b := by
          rw [centralCover_star, mul_assoc a (centralCover a) r,
            ← (isCentralProjection_centralCover a).comm r]
          simp only [mul_assoc]
      _ = 0 := by rw [hcc, mul_zero, zero_mul]

/-- The central cover equivalence class $C_e = \{a \in R \mid C(a) = e\}$. -/
def centralCoverClass (e : R) : Set R := {a : R | centralCover a = e}

theorem centralCoverClass_def (e : R) : centralCoverClass e = {a : R | centralCover a = e} := rfl

@[simp, grind =] theorem mem_centralCoverClass {e a : R} :
    a ∈ centralCoverClass e ↔ centralCover a = e := Iff.rfl

theorem self_mem_centralCoverClass {e : R} (he : IsCentralProjection e) :
    e ∈ centralCoverClass e := centralCover_of_isCentralProjection he

end PQBaerCentralCover

end CentralCover

end CentralProjectionsAndCover

/-! ### 5. Strong Zero-Divisor Graph and Graph Predicates -/

section ZeroDivisorGraphs

section RingVertices

variable {R : Type*} [Ring R]

variable (R) in
/-- The vertex set $V(\Gamma_s^*(R)) = \{a \in R \mid a \neq 0 \wedge r_R(aR) \neq \{0\}\}$ of the
strong zero-divisor graph of $R$. -/
def strongZeroDivisorSet : Set R :=
  {a : R | a ≠ 0 ∧ rightAnnihilator (principalRightIdealSet a) ≠ {0}}

variable (R) in
theorem strongZeroDivisorSet_def : strongZeroDivisorSet R =
    {a : R | a ≠ 0 ∧ rightAnnihilator (principalRightIdealSet a) ≠ {0}} := rfl

@[simp, grind =] theorem mem_strongZeroDivisorSet {a : R} : a ∈ strongZeroDivisorSet R ↔
    a ≠ 0 ∧ rightAnnihilator (principalRightIdealSet a) ≠ {0} := Iff.rfl

theorem mem_strongZeroDivisorSet_iff_exists {a : R} :
    a ∈ strongZeroDivisorSet R ↔ a ≠ 0 ∧ ∃ c : R, c ≠ 0 ∧ ∀ r : R, a * r * c = 0 := by
  rw [mem_strongZeroDivisorSet]
  refine and_congr_right fun _ ↦ ⟨fun hne ↦ ?_, fun ⟨c, hc0, hc⟩ h0 ↦ hc0 ?_⟩
  · by_contra hall; push Not at hall
    refine hne (Set.ext fun x ↦ ?_)
    simp only [mem_rightAnnihilator_principalRightIdealSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx r ↦ by simp [hx]⟩
    by_contra hx0; obtain ⟨r, hr⟩ := hall x hx0; exact hr (hx r)
  · have hcmem : c ∈ rightAnnihilator (principalRightIdealSet a) :=
      mem_rightAnnihilator_principalRightIdealSet_iff.mpr hc
    rwa [h0, Set.mem_singleton_iff] at hcmem

variable (R) in
/-- The vertex set $\{a \in R \mid a \neq 0 \wedge \exists b \neq 0,\; a b = 0\}$ of
$\Gamma^*(R)$. -/
def patilWaphareSet : Set R := {a : R | a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a * b = 0}

variable (R) in
theorem patilWaphareSet_def :
    patilWaphareSet R = {a : R | a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a * b = 0} := rfl

@[simp, grind =] theorem mem_patilWaphareSet {a : R} :
    a ∈ patilWaphareSet R ↔ a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a * b = 0 := Iff.rfl

variable (R) in
/-- The vertex set $\{a \in R \mid a \neq 0 \wedge \exists b \neq 0,\; a b = 0 \vee b a = 0\}$
of $\bar{\Gamma}(R)$. -/
def akbariMohammadianSet : Set R :=
  {a : R | a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0)}

variable (R) in
theorem akbariMohammadianSet_def : akbariMohammadianSet R =
    {a : R | a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0)} := rfl

@[simp, grind =] theorem mem_akbariMohammadianSet {a : R} :
    a ∈ akbariMohammadianSet R ↔ a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0) := Iff.rfl

/-- An element $a \neq 0$ has properly maximal right annihilator $r_R(aR)$ if for every
$b \in R \setminus \{0, a\}$, $r_R(aR) \not\subseteq r_R(bR)$. -/
def IsProperlyMaximalAnnihilator (a : R) : Prop :=
  a ≠ 0 ∧ ∀ b : R, b ≠ 0 → b ≠ a →
    ¬(rightAnnihilator (principalRightIdealSet a) ⊆ rightAnnihilator (principalRightIdealSet b))

theorem isProperlyMaximalAnnihilator_def (a : R) : IsProperlyMaximalAnnihilator a ↔
    a ≠ 0 ∧ ∀ b : R, b ≠ 0 → b ≠ a →
      ¬(rightAnnihilator (principalRightIdealSet a) ⊆
        rightAnnihilator (principalRightIdealSet b)) := Iff.rfl
@[simp, grind =] theorem isProperlyMaximalAnnihilator_iff {a : R} :
    IsProperlyMaximalAnnihilator a ↔
      a ≠ 0 ∧ ∀ b : R, b ≠ 0 → b ≠ a →
        ¬(rightAnnihilator (principalRightIdealSet a) ⊆
          rightAnnihilator (principalRightIdealSet b)) := Iff.rfl

variable (R) in
/-- The undirected Akbari–Mohammadian zero-divisor graph $\bar{\Gamma}(R)$ on nonzero two-sided
zero-divisors of $R$, with distinct $a, b$ adjacent iff $a b = 0$ or $b a = 0$. -/
def akbariMohammadianGraph : SimpleGraph (akbariMohammadianSet R) where
  Adj a b := a ≠ b ∧ ((a : R) * (b : R) = 0 ∨ (b : R) * (a : R) = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem akbariMohammadianGraph_adj_def {a b : akbariMohammadianSet R} :
    (akbariMohammadianGraph R).Adj a b ↔
      a ≠ b ∧ ((a : R) * (b : R) = 0 ∨ (b : R) * (a : R) = 0) := Iff.rfl
@[simp, grind =] theorem akbariMohammadianGraph_adj {a b : akbariMohammadianSet R} :
    (akbariMohammadianGraph R).Adj a b ↔
      a ≠ b ∧ ((a : R) * (b : R) = 0 ∨ (b : R) * (a : R) = 0) := Iff.rfl

end RingVertices

section StarRingGraphs
variable {R : Type*} [Ring R] [StarRing R]

variable (R) in
/-- The strong zero-divisor graph $\Gamma_s^*(R)$ of a $*$-ring $R$: its vertex set is
`strongZeroDivisorSet R`, and distinct vertices $a, b$ are adjacent iff $a R b^* = \{0\}$. -/
def strongZeroDivisorGraph : SimpleGraph (strongZeroDivisorSet R) where
  Adj a b := a ≠ b ∧ ∀ r : R, (a : R) * r * star (b : R) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun r ↦ by
    simpa [star_mul, mul_assoc] using congrArg star (h.2 (star r))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem strongZeroDivisorGraph_adj_def {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R).Adj a b ↔ a ≠ b ∧ ∀ r : R, (a : R) * r * star (b : R) = 0 := Iff.rfl
@[simp, grind =] theorem strongZeroDivisorGraph_adj {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R).Adj a b ↔ a ≠ b ∧ ∀ r : R, (a : R) * r * star (b : R) = 0 := Iff.rfl

variable (R) in
/-- The Patil–Waphare zero-divisor graph $\Gamma^*(R)$ of a $*$-ring $R$: its vertex set is
`patilWaphareSet R`, and distinct vertices $a, b$ are adjacent iff $a b^* = 0$. -/
def patilWaphareGraph : SimpleGraph (patilWaphareSet R) where
  Adj a b := a ≠ b ∧ (a : R) * star (b : R) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [star_mul] using congrArg star h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem patilWaphareGraph_adj_def {a b : patilWaphareSet R} :
    (patilWaphareGraph R).Adj a b ↔ a ≠ b ∧ (a : R) * star (b : R) = 0 := Iff.rfl
@[simp, grind =] theorem patilWaphareGraph_adj {a b : patilWaphareSet R} :
    (patilWaphareGraph R).Adj a b ↔ a ≠ b ∧ (a : R) * star (b : R) = 0 := Iff.rfl

section PQBaerStrongZeroDivisor
variable [IsPQBaerStarRing R]

/-- In a p.q.-Baer $*$-ring $R$, an element $a$ belongs to $V(\Gamma_s^*(R))$ if and only if
its central cover $C(a)$ is nontrivial ($C(a) \neq 0$ and $C(a) \neq 1$). -/
theorem mem_strongZeroDivisorSet_iff_centralCover {a : R} :
    a ∈ strongZeroDivisorSet R ↔ centralCover a ≠ 0 ∧ centralCover a ≠ 1 := by
  rw [mem_strongZeroDivisorSet, ne_eq, ← centralCover_eq_zero_iff,
    rightAnnihilator_principalRightIdealSet_eq_one_sub_centralCover]
  refine and_congr_right fun _ ↦ ⟨fun hne hc1 ↦ hne ?_, fun hc1 hzero ↦ hc1 ?_⟩
  · rw [hc1, sub_self, principalRightIdealSet_zero]
  · have hmem : 1 - centralCover a ∈ ({0} : Set R) :=
      hzero ▸ self_mem_principalRightIdealSet (1 - centralCover a)
    exact (sub_eq_zero.mp (Set.mem_singleton_iff.mp hmem)).symm

/-- A nontrivial central projection $e$ in a p.q.-Baer $*$-ring belongs to $V(\Gamma_s^*(R))$. -/
theorem IsCentralProjection.mem_strongZeroDivisorSet {e : R} (he : IsCentralProjection e)
    (he0 : e ≠ 0) (he1 : e ≠ 1) : e ∈ strongZeroDivisorSet R := by
  rw [mem_strongZeroDivisorSet_iff_centralCover, centralCover_of_isCentralProjection he]
  exact ⟨he0, he1⟩

/-- Adjacency in $\Gamma_s^*(R)$ for a p.q.-Baer $*$-ring in terms of central covers. -/
theorem strongZeroDivisorGraph_adj_iff_centralCover {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R).Adj a b ↔
      a ≠ b ∧ centralCover (a : R) * centralCover (b : R) = 0 := by
  rw [strongZeroDivisorGraph_adj, forall_mul_star_eq_zero_iff_centralCover_mul_eq_zero]

/-- In a p.q.-Baer $*$-ring, $a \sim b \leftrightarrow C(a) C(b) = 0$ on $V(\Gamma_s^*(R))$. -/
theorem strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R).Adj a b ↔ centralCover (a : R) * centralCover (b : R) = 0 := by
  rw [strongZeroDivisorGraph_adj_iff_centralCover]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rw [(isCentralProjection_centralCover (a : R)).mul_self] at h
  exact (mem_strongZeroDivisorSet_iff_centralCover.mp a.2).1 h

/-- In any p.q.-Baer $*$-ring $R$, $V(\Gamma_s^*(R))$ is empty iff $CP(R) = \{0, 1\}$. -/
theorem isEmpty_strongZeroDivisorSet_iff_centralProjections_eq :
    IsEmpty (strongZeroDivisorSet R) ↔ centralProjections R = {0, 1} := by
  constructor
  · intro hemp; ext e
    simp only [mem_centralProjections, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun he ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot
      exact hemp.false ⟨e, he.mem_strongZeroDivisorSet hnot.1 hnot.2⟩
    · rintro (rfl | rfl) <;> [exact IsCentralProjection.zero; exact IsCentralProjection.one]
  · intro hcp; refine ⟨fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp ha
    rcases (hcp ▸ centralCover_mem_centralProjections a : centralCover a ∈ ({0, 1} : Set R)) with
      h0 | h1 <;> [exact hc0 h0; exact hc1 h1]

/-- In a nontrivial p.q.-Baer $*$-ring $R$, $V(\Gamma_s^*(R))$ is nonempty iff
$4 \le |CP(R)|$. -/
theorem nonempty_strongZeroDivisorSet_iff_four_le_card_centralProjections [Nontrivial R] :
    Nonempty (strongZeroDivisorSet R) ↔ 4 ≤ ENat.card (centralProjections R) := by
  rw [← not_isEmpty_iff, isEmpty_strongZeroDivisorSet_iff_centralProjections_eq]
  constructor
  · intro hne
    by_contra hlt; push Not at hlt
    rcases card_centralProjections_eq_two_or_four_of_lt_six (lt_trans hlt (by decide)) with h2 | h4
    · apply hne
      have hfin : Finite (centralProjections R) := ENat.card_lt_top.mp (by rw [h2]; decide)
      let _ := Fintype.ofFinite (centralProjections R)
      rw [ENat.card_eq_coe_fintype_card] at h2
      have h2' : Fintype.card (centralProjections R) = 2 := Nat.cast_injective h2
      classical
      have hpair : ({⊥, ⊤} : Finset (centralProjections R)).card = 2 :=
        Finset.card_pair fun hbt ↦ zero_ne_one (congrArg Subtype.val hbt)
      have huniv : ({⊥, ⊤} : Finset (centralProjections R)) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, h2', hpair])
      ext x
      simp only [mem_centralProjections, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · have hmem : (⟨x, hx⟩ : centralProjections R) ∈
            ({⊥, ⊤} : Finset (centralProjections R)) := by rw [huniv]; exact Finset.mem_univ _
        rcases Finset.mem_insert.mp hmem with h0 | h1
        · exact Or.inl (congrArg Subtype.val h0)
        · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h1))
      · rintro (rfl | rfl) <;> [exact IsCentralProjection.zero; exact IsCentralProjection.one]
    · rw [h4] at hlt; exact absurd hlt (by decide)
  · intro h4 hcp
    classical
    have hcard : ENat.card (centralProjections R) = 2 := by
      rw [hcp]
      let f : Bool ≃ ({0, 1} : Set R) :=
        { toFun := fun b ↦ if b then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
          invFun := fun x ↦ decide ((x : R) = 1)
          left_inv := fun b ↦ by cases b <;> simp
          right_inv := by rintro ⟨x, rfl | rfl⟩ <;> simp }
      rw [ENat.card_congr f.symm]; simp
    rw [hcard] at h4; exact absurd h4 (by decide)

end PQBaerStrongZeroDivisor
end StarRingGraphs

section GraphPredicates
variable {V : Type*}

/-- A simple graph `G` splits into two subgraphs `X` and `Y` via a vertex `a` if:
(i) `2 ≤ ENat.card X.verts` and `2 ≤ ENat.card Y.verts`, (ii) `X ⊔ Y = ⊤`,
(iii) `X.verts ∩ Y.verts = {a}`, (iv) `G.IsCutVertex a`, and
(v) no vertex of `X.verts \ {a}` is adjacent in `G` to any vertex of `Y.verts \ {a}`. -/
def IsGraphSplit (G : SimpleGraph V) (X Y : G.Subgraph) (a : V) : Prop :=
  (2 ≤ ENat.card X.verts ∧ 2 ≤ ENat.card Y.verts) ∧
    X ⊔ Y = ⊤ ∧ X.verts ∩ Y.verts = {a} ∧ G.IsCutVertex a ∧
    ∀ x ∈ X.verts \ {a}, ∀ y ∈ Y.verts \ {a}, ¬G.Adj x y

theorem isGraphSplit_def (G : SimpleGraph V) (X Y : G.Subgraph) (a : V) :
    IsGraphSplit G X Y a ↔
      (2 ≤ ENat.card X.verts ∧ 2 ≤ ENat.card Y.verts) ∧
        X ⊔ Y = ⊤ ∧ X.verts ∩ Y.verts = {a} ∧ G.IsCutVertex a ∧
        ∀ x ∈ X.verts \ {a}, ∀ y ∈ Y.verts \ {a}, ¬G.Adj x y := Iff.rfl
@[simp, grind =] theorem isGraphSplit_iff {G : SimpleGraph V} {X Y : G.Subgraph} {a : V} :
    IsGraphSplit G X Y a ↔
      (2 ≤ ENat.card X.verts ∧ 2 ≤ ENat.card Y.verts) ∧
        X ⊔ Y = ⊤ ∧ X.verts ∩ Y.verts = {a} ∧ G.IsCutVertex a ∧
        ∀ x ∈ X.verts \ {a}, ∀ y ∈ Y.verts \ {a}, ¬G.Adj x y := Iff.rfl

/-- A vertex `a` of a simple graph `G` is a pendant vertex if it has a unique neighbor in `G`. -/
def IsPendantVertex (G : SimpleGraph V) (a : V) : Prop := ∃! b : V, G.Adj a b
theorem isPendantVertex_def (G : SimpleGraph V) (a : V) :
    IsPendantVertex G a ↔ ∃! b : V, G.Adj a b := Iff.rfl
@[simp, grind =] theorem isPendantVertex_iff {G : SimpleGraph V} {a : V} :
    IsPendantVertex G a ↔ ∃! b : V, G.Adj a b := Iff.rfl

/-- Equivalence between `IsPendantVertex G a` and `ENat.card (G.neighborSet a) = 1`. -/
theorem isPendantVertex_iff_enatCard_neighborSet_eq_one {G : SimpleGraph V} {a : V} :
    IsPendantVertex G a ↔ ENat.card (G.neighborSet a) = 1 := by
  rw [isPendantVertex_iff, ENat.card_eq_one_iff_unique]
  exact ⟨fun ⟨b, hab, huniq⟩ ↦
      ⟨{ default := ⟨b, hab⟩, uniq := fun ⟨c, hac⟩ ↦ Subtype.ext (huniq c hac) }⟩,
    fun ⟨u⟩ ↦ ⟨u.default.1, u.default.2, fun c hac ↦ congrArg Subtype.val (u.uniq ⟨c, hac⟩)⟩⟩

/-- Equivalence between `IsPendantVertex G a` and `G.degree a = 1` when `G.neighborSet a` is
finite. -/
theorem isPendantVertex_iff_degree_eq_one {G : SimpleGraph V} {a : V}
    [Fintype (G.neighborSet a)] :
    IsPendantVertex G a ↔ G.degree a = 1 :=
  G.degree_eq_one_iff_existsUnique_adj.symm

/-- Two vertices `a` and `b` of a simple graph `G` are orthogonal ($a \perp b$) if they are
adjacent in `G` and have no common neighbor in `G`. -/
def IsOrthogonalVerts (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ ∀ c : V, ¬(G.Adj a c ∧ G.Adj b c)

theorem isOrthogonalVerts_def (G : SimpleGraph V) (a b : V) :
    IsOrthogonalVerts G a b ↔ G.Adj a b ∧ ∀ c : V, ¬(G.Adj a c ∧ G.Adj b c) := Iff.rfl
@[simp, grind =] theorem isOrthogonalVerts_iff {G : SimpleGraph V} {a b : V} :
    IsOrthogonalVerts G a b ↔ G.Adj a b ∧ ∀ c : V, ¬(G.Adj a c ∧ G.Adj b c) := Iff.rfl
theorem IsOrthogonalVerts.ne {G : SimpleGraph V} {a b : V} (h : IsOrthogonalVerts G a b) :
    a ≠ b := h.1.ne
theorem IsOrthogonalVerts.symm {G : SimpleGraph V} {a b : V} (h : IsOrthogonalVerts G a b) :
    IsOrthogonalVerts G b a := ⟨h.1.symm, fun c hc ↦ h.2 c ⟨hc.2, hc.1⟩⟩

/-- A simple graph `G` is complemented if every vertex `a` admits an orthogonal vertex `b`. -/
def IsComplementedGraph (G : SimpleGraph V) : Prop := ∀ a : V, ∃ b : V, IsOrthogonalVerts G a b
theorem isComplementedGraph_def (G : SimpleGraph V) :
    IsComplementedGraph G ↔ ∀ a : V, ∃ b : V, IsOrthogonalVerts G a b := Iff.rfl
@[simp, grind =] theorem isComplementedGraph_iff {G : SimpleGraph V} :
    IsComplementedGraph G ↔ ∀ a : V, ∃ b : V, IsOrthogonalVerts G a b := Iff.rfl

end GraphPredicates
end ZeroDivisorGraphs
end Papers.arxiv_2408_05949
