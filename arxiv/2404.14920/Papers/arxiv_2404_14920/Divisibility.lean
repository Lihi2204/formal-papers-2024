module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thaynara Arielly de Lima, Andréia Borges
   Avelar, André Luiz Galdino, Mauricio Ayala-Rincón, "Formalizing Factorization on Euclidean
   Domains and Abstract Euclidean Algorithms", arXiv:2404.14920 (v1),
   https://arxiv.org/abs/2404.14920v1, DOI: https://doi.org/10.4204/EPTCS.402.5. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Divisibility, Associates, and Prime and Irreducible Elements in Rings

This module formalizes abstract divisibility, associated elements, irreducible elements, and prime
elements in rings together with their principal-ideal characterizations, separation over
$\mathbb{Z}/6\mathbb{Z}$, and equivalence over principal ideal domains, in Lean with standard
axioms.

## Main declarations

* Divisibility and associates over not-necessarily-commutative or unital rings:
  `RingDivides`, `ringDivides_def`, `ringDivides_iff`, `RingDivides.ne_zero`,
  `ringDivides_iff_ne_zero_and_dvd`, `RingDivides.dvd`, `RingDivides.trans`,
  `ringDivides_zero_right`, `ringDivides_self`, `ringDivides_add`, `ringDivides_sub`,
  `ringDivides_neg`, `ringDivides_mul_right`, `RingAssociates`, `ringAssociates_def`,
  `ringAssociates_iff`, `RingAssociates.left_ne_zero`, `RingAssociates.right_ne_zero`,
  `RingAssociates.symm`, `ringAssociates_comm`, `RingAssociates.trans`, `ringAssociates_refl`.
* Principal-ideal and unit characterizations over commutative rings:
  `ringDivides_iff_span_le`, `ringAssociates_iff_span_eq`, `isUnit_iff_forall_ringDivides`,
  `isUnit_iff_forall_ringDivides_of_nontrivial`, `isUnit_iff_span_eq_top`,
  `equivalence_ringAssociates`, `ringAssociatesSetoid`, `ringAssociatesSetoid_rel`,
  `ringAssociates_of_eq_mul_isUnit`, `exists_isUnit_of_ringAssociates`,
  `ringAssociates_iff_associated`.
* Irreducible and prime elements over rings with identity and the $\mathbb{Z}/6\mathbb{Z}$ witness:
  `RingIrreducible`, `ringIrreducible_def`, `ringIrreducible_iff`, `RingIrreducible.ne_zero`,
  `RingIrreducible.not_isUnit`, `RingIrreducible.isUnit_or_isUnit`,
  `ringIrreducible_iff_irreducible`, `RingPrime`, `ringPrime_def`, `ringPrime_iff`,
  `RingPrime.ne_zero`, `RingPrime.not_isUnit`, `RingPrime.ringDivides_or_ringDivides`,
  `ringPrime_iff_prime`, `ringPrime_two_zmod_six`, `not_ringIrreducible_two_zmod_six`,
  `exists_ringPrime_and_not_ringIrreducible_zmod_six`.
* Prime and maximal principal ideals and principal ideal domains:
  `ringPrime_iff_span_ne_bot_and_isPrime`, `IsProperPrincipalIdeal`, `isProperPrincipalIdeal_def`,
  `isProperPrincipalIdeal_iff`, `ringIrreducible_iff_maximal_properPrincipalIdeal`,
  `maximal_properPrincipalIdeal_iff_isMaximal`, `ringIrreducible_of_ringPrime`,
  `ringPrime_iff_ringIrreducible_of_isPrincipalIdealRing`, `ringIrreducible_of_ringAssociates`,
  `ringPrime_of_ringAssociates`, `ringAssociates_or_isUnit_of_ringDivides_ringIrreducible`.

## Source correspondence

* `PostProc_LSFA2023Eucl_Domains.tex`, Section 2.1 ("Prime and irreducible elements on rings"):
  - Specification 1 (`code:divides_def`, lines 178–189): `RingDivides`, `RingAssociates`.
  - Theorem 2.1 (`theo:divides`, lines 192–203, with nonzero parameters per lines 187–188):
    (i) `ringDivides_iff_span_le`, (ii) `ringAssociates_iff_span_eq`,
    (iii) `isUnit_iff_forall_ringDivides` and `isUnit_iff_forall_ringDivides_of_nontrivial`,
    (iv) `isUnit_iff_span_eq_top`, (v) `equivalence_ringAssociates` and `ringAssociatesSetoid`,
    (vi) `ringAssociates_of_eq_mul_isUnit` and `exists_isUnit_of_ringAssociates`.
  - Specification 2 (`code:prime_irreducible_def`, lines 213–221) and $\mathbb{Z}_6$ separation
    (line 224): `RingIrreducible`, `RingPrime`, `ringPrime_two_zmod_six`,
    `not_ringIrreducible_two_zmod_six`, `exists_ringPrime_and_not_ringIrreducible_zmod_six`.
  - Theorem 2.2 (`theo:prime_irreducible_prop`, lines 226–248, including minimal commutative-ring
    hypotheses on line 237 and auxiliary maximal-ideal lemma `el_max_iff_one_gen_maximal` on
    line 246): (i) `ringPrime_iff_span_ne_bot_and_isPrime`,
    (ii) `IsProperPrincipalIdeal` and `ringIrreducible_iff_maximal_properPrincipalIdeal`,
    auxiliary `maximal_properPrincipalIdeal_iff_isMaximal`, (iii) `ringIrreducible_of_ringPrime`,
    (iv) `ringPrime_iff_ringIrreducible_of_isPrincipalIdealRing`,
    (v) `ringIrreducible_of_ringAssociates` and `ringPrime_of_ringAssociates`,
    (vi) `ringAssociates_or_isUnit_of_ringDivides_ringIrreducible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14920

/-! ### Divisibility and Associated Elements in General Rings -/

/-- Nonzero right-multiple divisibility in a not-necessarily-commutative or unital ring: `a`
divides `b` when `a ≠ 0` and `a * x = b` for some `x : R`. -/
def RingDivides {R : Type*} [NonUnitalRing R] (a b : R) : Prop :=
  a ≠ 0 ∧ ∃ x : R, a * x = b

/-- Definitional unfolding of `RingDivides`. -/
lemma ringDivides_def {R : Type*} [NonUnitalRing R] (a b : R) :
    RingDivides a b = (a ≠ 0 ∧ ∃ x : R, a * x = b) := by
  rfl

/-- Logical characterization of `RingDivides`. -/
@[simp, grind =]
theorem ringDivides_iff {R : Type*} [NonUnitalRing R] {a b : R} :
    RingDivides a b ↔ a ≠ 0 ∧ ∃ x : R, a * x = b := by
  rfl

/-- Any divisor in the sense of `RingDivides` is nonzero. -/
theorem RingDivides.ne_zero {R : Type*} [NonUnitalRing R] {a b : R} (h : RingDivides a b) :
    a ≠ 0 :=
  h.1

/-- `RingDivides a b` is equivalent to `a ≠ 0` together with standard divisibility `a ∣ b`. -/
theorem ringDivides_iff_ne_zero_and_dvd {R : Type*} [NonUnitalRing R] {a b : R} :
    RingDivides a b ↔ a ≠ 0 ∧ a ∣ b :=
  ⟨fun ⟨ha, x, hx⟩ ↦ ⟨ha, x, hx.symm⟩, fun ⟨ha, x, hx⟩ ↦ ⟨ha, x, hx.symm⟩⟩

/-- `RingDivides a b` implies standard divisibility `a ∣ b`. -/
theorem RingDivides.dvd {R : Type*} [NonUnitalRing R] {a b : R} (h : RingDivides a b) :
    a ∣ b :=
  (ringDivides_iff_ne_zero_and_dvd.mp h).2

/-- Transitivity of `RingDivides`. -/
theorem RingDivides.trans {R : Type*} [NonUnitalRing R] {a b c : R}
    (hab : RingDivides a b) (hbc : RingDivides b c) : RingDivides a c := by
  obtain ⟨ha, x, rfl⟩ := hab
  obtain ⟨_, y, rfl⟩ := hbc
  exact ⟨ha, x * y, (mul_assoc a x y).symm⟩

/-- Every nonzero ring element divides `0`. -/
theorem ringDivides_zero_right {R : Type*} [NonUnitalRing R] {a : R} (ha : a ≠ 0) :
    RingDivides a 0 :=
  ⟨ha, 0, mul_zero a⟩

/-- Every nonzero element of a unital ring divides itself. -/
theorem ringDivides_self {R : Type*} [Ring R] {a : R} (ha : a ≠ 0) :
    RingDivides a a :=
  ⟨ha, 1, mul_one a⟩

/-- `RingDivides` is closed under addition in the right argument. -/
theorem ringDivides_add {R : Type*} [NonUnitalRing R] {a b c : R}
    (hab : RingDivides a b) (hac : RingDivides a c) : RingDivides a (b + c) := by
  obtain ⟨ha, x, rfl⟩ := hab
  obtain ⟨_, y, rfl⟩ := hac
  exact ⟨ha, x + y, mul_add a x y⟩

/-- `RingDivides` is closed under subtraction in the right argument. -/
theorem ringDivides_sub {R : Type*} [NonUnitalRing R] {a b c : R}
    (hab : RingDivides a b) (hac : RingDivides a c) : RingDivides a (b - c) := by
  obtain ⟨ha, x, rfl⟩ := hab
  obtain ⟨_, y, rfl⟩ := hac
  exact ⟨ha, x - y, mul_sub a x y⟩

/-- `RingDivides` is closed under negation in the right argument. -/
theorem ringDivides_neg {R : Type*} [NonUnitalRing R] {a b : R} (hab : RingDivides a b) :
    RingDivides a (-b) := by
  obtain ⟨ha, x, rfl⟩ := hab
  exact ⟨ha, -x, mul_neg a x⟩

/-- `RingDivides` is preserved under right multiplication of the dividend. -/
theorem ringDivides_mul_right {R : Type*} [NonUnitalRing R] {a b : R}
    (hab : RingDivides a b) (c : R) : RingDivides a (b * c) := by
  obtain ⟨ha, x, rfl⟩ := hab
  exact ⟨ha, x * c, (mul_assoc a x c).symm⟩

/-- Mutual nonzero divisibility in a not-necessarily-commutative or unital ring: `a` and `b` are
associates when each divides the other in the sense of `RingDivides`. -/
def RingAssociates {R : Type*} [NonUnitalRing R] (a b : R) : Prop :=
  RingDivides a b ∧ RingDivides b a

/-- Definitional unfolding of `RingAssociates`. -/
lemma ringAssociates_def {R : Type*} [NonUnitalRing R] (a b : R) :
    RingAssociates a b = (RingDivides a b ∧ RingDivides b a) := by
  rfl

/-- Logical characterization of `RingAssociates`. -/
@[simp, grind =]
theorem ringAssociates_iff {R : Type*} [NonUnitalRing R] {a b : R} :
    RingAssociates a b ↔ RingDivides a b ∧ RingDivides b a := by
  rfl

/-- The left element of a `RingAssociates` pair is nonzero. -/
theorem RingAssociates.left_ne_zero {R : Type*} [NonUnitalRing R] {a b : R}
    (h : RingAssociates a b) : a ≠ 0 :=
  h.1.ne_zero

/-- The right element of a `RingAssociates` pair is nonzero. -/
theorem RingAssociates.right_ne_zero {R : Type*} [NonUnitalRing R] {a b : R}
    (h : RingAssociates a b) : b ≠ 0 :=
  h.2.ne_zero

/-- Symmetry of `RingAssociates`. -/
theorem RingAssociates.symm {R : Type*} [NonUnitalRing R] {a b : R}
    (h : RingAssociates a b) : RingAssociates b a :=
  ⟨h.2, h.1⟩

/-- Commutativity of `RingAssociates`. -/
theorem ringAssociates_comm {R : Type*} [NonUnitalRing R] {a b : R} :
    RingAssociates a b ↔ RingAssociates b a :=
  ⟨RingAssociates.symm, RingAssociates.symm⟩

/-- Transitivity of `RingAssociates`. -/
theorem RingAssociates.trans {R : Type*} [NonUnitalRing R] {a b c : R}
    (hab : RingAssociates a b) (hbc : RingAssociates b c) : RingAssociates a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Reflexivity of `RingAssociates` on nonzero elements of a unital ring. -/
theorem ringAssociates_refl {R : Type*} [Ring R] {a : R} (ha : a ≠ 0) :
    RingAssociates a a :=
  ⟨ringDivides_self ha, ringDivides_self ha⟩

/-! ### Principal Ideals, Units, and Associates in Commutative Rings -/

/-- For a nonzero element `a` of a commutative ring, `a` divides `b` if and only if the principal
ideal `(b)` is contained in `(a)`. -/
theorem ringDivides_iff_span_le {R : Type*} [CommRing R] {a : R} (ha : a ≠ 0) (b : R) :
    RingDivides a b ↔ Ideal.span {b} ≤ Ideal.span {a} :=
  ⟨fun h ↦ Ideal.span_singleton_le_span_singleton.mpr h.dvd,
    fun h ↦ ringDivides_iff_ne_zero_and_dvd.mpr ⟨ha, Ideal.span_singleton_le_span_singleton.mp h⟩⟩

/-- Two nonzero elements `a` and `b` of a commutative ring are associates if and only if they
generate the same principal ideal `(a) = (b)`. -/
theorem ringAssociates_iff_span_eq {R : Type*} [CommRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    RingAssociates a b ↔ Ideal.span {a} = Ideal.span {b} := by
  rw [ringAssociates_iff, ringDivides_iff_span_le ha b, ringDivides_iff_span_le hb a,
    le_antisymm_iff, and_comm]

/-- A nonzero element `u` of a commutative ring is a unit if and only if it divides every element
of the ring in the sense of `RingDivides`. -/
theorem isUnit_iff_forall_ringDivides {R : Type*} [CommRing R] {u : R} (hu : u ≠ 0) :
    IsUnit u ↔ ∀ r : R, RingDivides u r :=
  ⟨fun h r ↦ ringDivides_iff_ne_zero_and_dvd.mpr ⟨hu, (h.dvd : u ∣ r)⟩,
    fun h ↦ isUnit_of_dvd_one (h 1).dvd⟩

/-- In a nontrivial commutative ring, an element `u` is a unit if and only if it divides every
element of the ring in the sense of `RingDivides`. -/
theorem isUnit_iff_forall_ringDivides_of_nontrivial {R : Type*} [CommRing R] [Nontrivial R]
    (u : R) : IsUnit u ↔ ∀ r : R, RingDivides u r :=
  ⟨fun h r ↦ ringDivides_iff_ne_zero_and_dvd.mpr ⟨h.ne_zero, (h.dvd : u ∣ r)⟩,
    fun h ↦ isUnit_of_dvd_one (h 1).dvd⟩

/-- An element `u` of a commutative ring is a unit if and only if the principal ideal `(u)` is the
whole ring. -/
theorem isUnit_iff_span_eq_top {R : Type*} [CommRing R] (u : R) :
    IsUnit u ↔ Ideal.span {u} = ⊤ :=
  Ideal.span_singleton_eq_top.symm

/-- `RingAssociates` restricts to an equivalence relation on the nonzero elements of a commutative
ring. -/
theorem equivalence_ringAssociates (R : Type*) [CommRing R] :
    Equivalence (fun a b : {x : R // x ≠ 0} ↦ RingAssociates a.1 b.1) where
  refl a := ringAssociates_refl a.2
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The setoid on nonzero elements of a commutative ring induced by `RingAssociates`. -/
def ringAssociatesSetoid (R : Type*) [CommRing R] : Setoid {x : R // x ≠ 0} where
  r a b := RingAssociates a.1 b.1
  iseqv := equivalence_ringAssociates R

/-- Characterization of the relation underlying `ringAssociatesSetoid`. -/
@[simp, grind =]
theorem ringAssociatesSetoid_rel {R : Type*} [CommRing R] (a b : {x : R // x ≠ 0}) :
    ringAssociatesSetoid R a b ↔ RingAssociates a.1 b.1 := by
  rfl

/-- If `a = b * r` in a commutative ring with `b ≠ 0` and `r` a unit, then `a` and `b` are
associates. -/
theorem ringAssociates_of_eq_mul_isUnit {R : Type*} [CommRing R] {a b r : R}
    (hb : b ≠ 0) (hr : IsUnit r) (hab : a = b * r) : RingAssociates a b := by
  obtain ⟨u, rfl⟩ := hr
  have ha : a ≠ 0 := by
    intro ha0
    apply hb
    calc
      b = b * (↑u * ↑u⁻¹) := by simp
      _ = a * ↑u⁻¹ := by rw [← mul_assoc, ← hab]
      _ = 0 := by simp [ha0]
  refine ⟨⟨ha, ↑u⁻¹, ?_⟩, ⟨hb, ↑u, hab.symm⟩⟩
  calc
    a * ↑u⁻¹ = b * (↑u * ↑u⁻¹) := by rw [hab, mul_assoc]
    _ = b := by simp

/-- In an integral domain, if `a` and `b` are associates in the sense of `RingAssociates`, then
`a = b * r` for some unit `r`. -/
theorem exists_isUnit_of_ringAssociates {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (hab : RingAssociates a b) : ∃ r : R, IsUnit r ∧ a = b * r := by
  have ha : a ≠ 0 := hab.left_ne_zero
  obtain ⟨_, x, hax⟩ := hab.1
  obtain ⟨_, y, hby⟩ := hab.2
  have hxy : x * y = 1 := by
    apply mul_left_cancel₀ ha
    calc
      a * (x * y) = b * y := by rw [← mul_assoc, hax]
      _ = a * 1 := by rw [hby, mul_one]
  exact ⟨y, isUnit_iff_exists_inv.mpr ⟨x, mul_comm x y ▸ hxy⟩, hby.symm⟩

/-- In an integral domain, `RingAssociates a b` holds if and only if `a ≠ 0` and `Associated a b`.
-/
theorem ringAssociates_iff_associated {R : Type*} [CommRing R] [IsDomain R] {a b : R} :
    RingAssociates a b ↔ a ≠ 0 ∧ Associated a b := by
  constructor
  · intro hab
    obtain ⟨r, hr, hba⟩ := exists_isUnit_of_ringAssociates hab.symm
    obtain ⟨u, rfl⟩ := hr
    exact ⟨hab.left_ne_zero, ⟨u, hba.symm⟩⟩
  · rintro ⟨ha, u, rfl⟩
    exact (ringAssociates_of_eq_mul_isUnit ha u.isUnit rfl).symm

/-! ### Irreducible and Prime Elements and Separation in `ZMod 6` -/

/-- An element `x` of a ring with identity is irreducible if it is nonzero, not a unit, and in
every factorization `x = a * b` at least one factor is a unit. -/
def RingIrreducible {R : Type*} [Ring R] (x : R) : Prop :=
  x ≠ 0 ∧ ¬IsUnit x ∧ ∀ a b : R, x = a * b → IsUnit a ∨ IsUnit b

/-- Definitional unfolding of `RingIrreducible`. -/
lemma ringIrreducible_def {R : Type*} [Ring R] (x : R) :
    RingIrreducible x = (x ≠ 0 ∧ ¬IsUnit x ∧ ∀ a b : R, x = a * b → IsUnit a ∨ IsUnit b) := by
  rfl

/-- Logical characterization of `RingIrreducible`. -/
@[simp, grind =]
theorem ringIrreducible_iff {R : Type*} [Ring R] {x : R} :
    RingIrreducible x ↔ x ≠ 0 ∧ ¬IsUnit x ∧ ∀ a b : R, x = a * b → IsUnit a ∨ IsUnit b := by
  rfl

/-- Every `RingIrreducible` element is nonzero. -/
theorem RingIrreducible.ne_zero {R : Type*} [Ring R] {x : R} (h : RingIrreducible x) :
    x ≠ 0 :=
  h.1

/-- No `RingIrreducible` element is a unit. -/
theorem RingIrreducible.not_isUnit {R : Type*} [Ring R] {x : R} (h : RingIrreducible x) :
    ¬IsUnit x :=
  h.2.1

/-- Any factorization of a `RingIrreducible` element has at least one unit factor. -/
theorem RingIrreducible.isUnit_or_isUnit {R : Type*} [Ring R] {x a b : R}
    (h : RingIrreducible x) (hab : x = a * b) : IsUnit a ∨ IsUnit b :=
  h.2.2 a b hab

/-- Over any ring with identity, `RingIrreducible x` agrees with Mathlib's `Irreducible x`. -/
theorem ringIrreducible_iff_irreducible {R : Type*} [Ring R] {x : R} :
    RingIrreducible x ↔ Irreducible x :=
  ⟨fun ⟨_, hnu, hfac⟩ ↦ irreducible_iff.mpr ⟨hnu, fun a b hab ↦ hfac a b hab⟩,
    fun h ↦ ⟨h.ne_zero, h.not_isUnit, fun _ _ hab ↦ h.isUnit_or_isUnit hab⟩⟩

/-- An element `x` of a ring with identity is prime if it is nonzero, not a unit, and whenever `x`
divides a product `a * b` in the sense of `RingDivides`, `x` divides `a` or `x` divides `b`. -/
def RingPrime {R : Type*} [Ring R] (x : R) : Prop :=
  x ≠ 0 ∧ ¬IsUnit x ∧ ∀ a b : R, RingDivides x (a * b) → RingDivides x a ∨ RingDivides x b

/-- Definitional unfolding of `RingPrime`. -/
lemma ringPrime_def {R : Type*} [Ring R] (x : R) :
    RingPrime x =
      (x ≠ 0 ∧ ¬IsUnit x ∧ ∀ a b : R, RingDivides x (a * b) → RingDivides x a ∨ RingDivides x b) :=
  by rfl

/-- Logical characterization of `RingPrime`. -/
@[simp, grind =]
theorem ringPrime_iff {R : Type*} [Ring R] {x : R} :
    RingPrime x ↔
      x ≠ 0 ∧ ¬IsUnit x ∧ ∀ a b : R, RingDivides x (a * b) → RingDivides x a ∨ RingDivides x b :=
  by rfl

/-- Every `RingPrime` element is nonzero. -/
theorem RingPrime.ne_zero {R : Type*} [Ring R] {x : R} (h : RingPrime x) :
    x ≠ 0 :=
  h.1

/-- No `RingPrime` element is a unit. -/
theorem RingPrime.not_isUnit {R : Type*} [Ring R] {x : R} (h : RingPrime x) :
    ¬IsUnit x :=
  h.2.1

/-- If a `RingPrime` element divides a product, it divides one of the factors. -/
theorem RingPrime.ringDivides_or_ringDivides {R : Type*} [Ring R] {x a b : R}
    (h : RingPrime x) (hab : RingDivides x (a * b)) : RingDivides x a ∨ RingDivides x b :=
  h.2.2 a b hab

/-- Over any commutative ring, `RingPrime x` agrees with Mathlib's `Prime x`. -/
theorem ringPrime_iff_prime {R : Type*} [CommRing R] {x : R} :
    RingPrime x ↔ Prime x := by
  constructor
  · rintro ⟨hx, hnu, hdvd⟩
    exact ⟨hx, hnu, fun a b hab ↦
      (hdvd a b (ringDivides_iff_ne_zero_and_dvd.mpr ⟨hx, hab⟩)).imp
        RingDivides.dvd RingDivides.dvd⟩
  · rintro ⟨hx, hnu, hdvd⟩
    exact ⟨hx, hnu, fun a b hab ↦
      (hdvd a b hab.dvd).imp
        (fun ha ↦ ringDivides_iff_ne_zero_and_dvd.mpr ⟨hx, ha⟩)
        (fun hb ↦ ringDivides_iff_ne_zero_and_dvd.mpr ⟨hx, hb⟩)⟩

/-- The residue class `2` in `ZMod 6` is a prime element. -/
theorem ringPrime_two_zmod_six : RingPrime (2 : ZMod 6) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    revert y hy
    decide
  · simp only [ringDivides_iff]
    decide

/-- The residue class `2` in `ZMod 6` is not irreducible, because `2 = 2 * 4` and neither `2` nor
`4` is a unit in `ZMod 6`. -/
theorem not_ringIrreducible_two_zmod_six : ¬RingIrreducible (2 : ZMod 6) := by
  intro h
  rcases h.isUnit_or_isUnit (by decide : (2 : ZMod 6) = 2 * 4) with hu | hu
  · obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    revert y hy
    decide
  · obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    revert y hy
    decide

/-- Prime and irreducible elements do not coincide over arbitrary commutative rings: `ZMod 6`
contains a prime element that is not irreducible. -/
theorem exists_ringPrime_and_not_ringIrreducible_zmod_six :
    ∃ x : ZMod 6, RingPrime x ∧ ¬RingIrreducible x :=
  ⟨2, ringPrime_two_zmod_six, not_ringIrreducible_two_zmod_six⟩

/-! ### Prime and Maximal Principal Ideals and Principal Ideal Domains -/

/-- Over any commutative ring, `p` is prime if and only if `(p)` is a nonzero prime ideal. -/
theorem ringPrime_iff_span_ne_bot_and_isPrime {R : Type*} [CommRing R] {p : R} :
    RingPrime p ↔ Ideal.span {p} ≠ ⊥ ∧ (Ideal.span {p}).IsPrime := by
  rw [ringPrime_iff_prime]
  constructor
  · intro hp
    exact ⟨Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero,
      (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩
  · rintro ⟨hne, hprime⟩
    have hp0 : p ≠ 0 := Ideal.span_singleton_eq_bot.not.mp hne
    exact (Ideal.span_singleton_prime hp0).mp hprime

/-- Predicate characterizing proper principal ideals of a commutative ring. -/
def IsProperPrincipalIdeal {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  I.IsPrincipal ∧ I ≠ ⊤

/-- Definitional unfolding of `IsProperPrincipalIdeal`. -/
lemma isProperPrincipalIdeal_def {R : Type*} [CommRing R] (I : Ideal R) :
    IsProperPrincipalIdeal I = (I.IsPrincipal ∧ I ≠ ⊤) := by
  rfl

/-- Logical characterization of `IsProperPrincipalIdeal`. -/
@[simp, grind =]
theorem isProperPrincipalIdeal_iff {R : Type*} [CommRing R] {I : Ideal R} :
    IsProperPrincipalIdeal I ↔ I.IsPrincipal ∧ I ≠ ⊤ := by
  rfl

/-- A nonzero element `c` of an integral domain is irreducible if and only if `(c)` is maximal in
the collection of proper principal ideals. -/
theorem ringIrreducible_iff_maximal_properPrincipalIdeal {R : Type*} [CommRing R] [IsDomain R]
    {c : R} (hc : c ≠ 0) :
    RingIrreducible c ↔ Maximal IsProperPrincipalIdeal (Ideal.span {c}) := by
  constructor
  · intro hc_irr
    refine ⟨⟨⟨⟨c, rfl⟩⟩, mt Ideal.span_singleton_eq_top.mp hc_irr.not_isUnit⟩, ?_⟩
    rintro J ⟨⟨a, rfl⟩, hJ_ne_top⟩ hle
    rw [Ideal.submodule_span_eq] at hJ_ne_top hle ⊢
    obtain ⟨b, hcab⟩ := Ideal.span_singleton_le_span_singleton.mp hle
    rcases hc_irr.isUnit_or_isUnit hcab with hua | hub
    · exact absurd (Ideal.span_singleton_eq_top.mpr hua) hJ_ne_top
    · obtain ⟨u, rfl⟩ := hub
      refine Ideal.span_singleton_le_span_singleton.mpr ⟨↑u⁻¹, ?_⟩
      calc
        a = a * (↑u * ↑u⁻¹) := by simp
        _ = c * ↑u⁻¹ := by rw [← mul_assoc, ← hcab]
  · intro hmax
    refine ⟨hc, fun huc ↦ hmax.1.2 (Ideal.span_singleton_eq_top.mpr huc), fun a b hab ↦ ?_⟩
    rw [or_iff_not_imp_left]
    intro hna
    have hJa : IsProperPrincipalIdeal (Ideal.span {a}) :=
      ⟨⟨⟨a, rfl⟩⟩, mt Ideal.span_singleton_eq_top.mp hna⟩
    have hle : Ideal.span {c} ≤ Ideal.span {a} :=
      Ideal.span_singleton_le_span_singleton.mpr ⟨b, hab⟩
    obtain ⟨d, had⟩ := Ideal.span_singleton_le_span_singleton.mp (hmax.2 hJa hle)
    have hdb : d * b = 1 := by
      apply mul_left_cancel₀ hc
      calc
        c * (d * b) = a * b := by rw [← mul_assoc, ← had]
        _ = c * 1 := by rw [← hab, mul_one]
    exact isUnit_iff_exists_inv.mpr ⟨d, mul_comm d b ▸ hdb⟩

/-- In a principal ideal ring, `(c)` is maximal among proper principal ideals if and only if `(c)`
is a maximal ideal. -/
theorem maximal_properPrincipalIdeal_iff_isMaximal {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] (c : R) :
    Maximal IsProperPrincipalIdeal (Ideal.span {c}) ↔ (Ideal.span {c}).IsMaximal := by
  constructor
  · intro hmax
    rw [Ideal.isMaximal_def]
    refine ⟨hmax.1.2, fun J hlt ↦ by_contra fun hJ ↦ ?_⟩
    exact not_le_of_gt hlt (hmax.2 ⟨IsPrincipalIdealRing.principal J, hJ⟩ hlt.le)
  · intro hmax
    exact ⟨⟨IsPrincipalIdealRing.principal _, hmax.ne_top⟩,
      fun J hJ hle ↦ (hmax.eq_of_le hJ.2 hle).ge⟩

/-- Every prime element of an integral domain is irreducible. -/
theorem ringIrreducible_of_ringPrime {R : Type*} [CommRing R] [IsDomain R] {p : R}
    (hp : RingPrime p) : RingIrreducible p :=
  ringIrreducible_iff_irreducible.mpr (ringPrime_iff_prime.mp hp).irreducible

/-- In a principal ideal domain, an element is prime if and only if it is irreducible. -/
theorem ringPrime_iff_ringIrreducible_of_isPrincipalIdealRing {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {p : R} :
    RingPrime p ↔ RingIrreducible p := by
  refine ⟨ringIrreducible_of_ringPrime, fun hp ↦ ?_⟩
  have hmax : (Ideal.span {p}).IsMaximal :=
    (maximal_properPrincipalIdeal_iff_isMaximal p).mp
      ((ringIrreducible_iff_maximal_properPrincipalIdeal hp.ne_zero).mp hp)
  exact ringPrime_iff_span_ne_bot_and_isPrime.mpr
    ⟨Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero, hmax.isPrime⟩

/-- Every associate of an irreducible element in an integral domain is irreducible. -/
theorem ringIrreducible_of_ringAssociates {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (ha : RingIrreducible a) (hab : RingAssociates a b) : RingIrreducible b := by
  obtain ⟨_, u, rfl⟩ := ringAssociates_iff_associated.mp hab
  exact ringIrreducible_iff_irreducible.mpr
    ((irreducible_mul_isUnit u.isUnit).mpr (ringIrreducible_iff_irreducible.mp ha))

/-- Every associate of a prime element in an integral domain is prime. -/
theorem ringPrime_of_ringAssociates {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (ha : RingPrime a) (hab : RingAssociates a b) : RingPrime b := by
  obtain ⟨_, u, rfl⟩ := ringAssociates_iff_associated.mp hab
  exact ringPrime_iff_prime.mpr ((prime_mul_units u).mpr (ringPrime_iff_prime.mp ha))

/-- In a commutative ring, every divisor of an irreducible element is either an associate of that
element or a unit. -/
theorem ringAssociates_or_isUnit_of_ringDivides_ringIrreducible {R : Type*} [CommRing R]
    {c d : R} (hc : RingIrreducible c) (hd : RingDivides d c) :
    RingAssociates d c ∨ IsUnit d := by
  obtain ⟨hd0, x, hdx⟩ := hd
  rcases hc.isUnit_or_isUnit hdx.symm with hud | hux
  · exact Or.inr hud
  · exact Or.inl (ringAssociates_of_eq_mul_isUnit hd0 hux hdx.symm).symm

end Papers.arxiv_2404_14920
