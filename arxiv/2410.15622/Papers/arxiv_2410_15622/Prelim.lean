module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro García-Sánchez, Salvatore Tringali,
   "Semigroups of ideals and isomorphism problems", arXiv:2410.15622,
   https://arxiv.org/abs/2410.15622, DOI: https://doi.org/10.1090/proc/17122. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15622.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Operations

import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Section 2 Preliminaries: Duo Semigroups, Reduced Quotients, and Divisor-Closed Subsemigroups

This module formalizes Section 2 (`\label{rem:morphisms}` through `\label{lem:pi-dc-general}`)
of García-Sánchez and Tringali, *Semigroups of ideals and isomorphism problems*
(`arXiv:2410.15622`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Units, Dedekind-finiteness, and Remark 8:
  `isUnit_iff_exists_mul_one_and_one`, `isDedekindFiniteMonoid_iff_isUnit_mul`,
  `mulHom_map_one_of_bijective`.
- Remarks 9(1)--(6): ideal characterizations in monoids and
  duo semigroups, `IsDuo.unitization`, `idealSpan_mul_idealSpan_of_duo`,
  `mem_fgIdealSubsemigroup_iff_isFG_of_duo`,
  `mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo`,
  `isDedekindFiniteMonoid_of_duo`, `nonUnitsIdeal`, and Remarks 9(5) errata disproofs/repairs.
- Proposition 10: `reducedCon_iff_isAssociated_of_duo`,
  `IsDuo.reducedQuotient`, `isCancelMul_reducedQuotient_of_duo`,
  `isReducedMonoid_reducedQuotient_of_monoid`, `isReducedMonoid_reducedQuotient_unitization`,
  `reducedQuotientMulEquivPrincipal`.
- Remark 11 and Example 12: unit-associatedness, `reducedQuotientMulEquivOfReduced`,
  `nonUnitsSubsemigroup` and its `Unitization` properties, and Example 12 errata disproof/repairs.
- Lemmas 13--15 (`\label{lem:dc-under-isomorphism}` through `\label{lem:pi-dc-general}`):
  `IsDivisorClosed.map_mulEquiv`, `divisorClosedClosure_map_mulEquiv`, `divClosedStep`,
  `coe_divisorClosedClosure_eq_iUnion`, `isDivisorClosed_principalIdealSubsemigroup`.

## Formalization Notes

- Remarks 9(5): the first sentence fails for monoids with
  `I = Set.univ` (`rem_duo_makes_it_easier_5_first_sentence_false`), and the converse of the
  second sentence fails for non-unit-cancellative non-unital semigroups
  (`rem_duo_makes_it_easier_5_second_sentence_false`). Sharp repairs are given in
  `isTwoSidedIdeal_iff_proper_unitization_of_no_id`,
  `isTwoSidedIdeal_iff_unitization_of_exists_id`, `isDuo_iff_isDuo_unitization_of_exists_id`, and
  `isDuo_iff_isDuo_unitization_of_isUnitCancellative`.
- Example 12: the final "if and only if" for cancellativity of
  `K = H \ Hˣ` versus `H` fails when `Hˣ` does not act faithfully on `K`
  (`exa_more_examples_last_sentence_false`); sharp repairs are given in
  `isCancelMul_nonUnitsSubsemigroup_iff_of_isReducedMonoid` and
  `isCancelMul_nonUnitsSubsemigroup_iff_of_unitAction`.
-/

public section

namespace Papers.arxiv_2410_15622

open scoped Pointwise

/-! ### Units, Dedekind-finiteness, and Remark 8 -/

section UnitsAndMorphisms

/-- An element `u` of a monoid `H` is a unit iff it has both a right and a left inverse. -/
theorem isUnit_iff_exists_mul_one_and_one {H : Type*} [Monoid H] {u : H} :
    IsUnit u ↔ (∃ x : H, u * x = 1) ∧ (∃ y : H, y * u = 1) := by
  refine ⟨fun hu ↦ ⟨hu.exists_right_inv, hu.exists_left_inv⟩, fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_⟩
  have hyx : y = x := by
    calc y = y * (u * x) := by rw [hx, mul_one]
      _ = (y * u) * x := (mul_assoc y u x).symm
      _ = x := by rw [hy, one_mul]
  exact ⟨⟨u, x, hx, hyx ▸ hy⟩, rfl⟩

/-- A monoid `H` is Dedekind-finite iff `IsUnit (u * v)` implies `IsUnit u` and `IsUnit v`. -/
theorem isDedekindFiniteMonoid_iff_isUnit_mul {H : Type*} [Monoid H] :
    IsDedekindFiniteMonoid H ↔ ∀ u v : H, IsUnit (u * v) → IsUnit u ∧ IsUnit v :=
  ⟨fun _ _ _ huv ↦ IsUnit.mul_iff.mp huv, fun h ↦
    IsDedekindFiniteMonoid.of_exists_mul_self_eq_one H fun u v huv ↦
      (h u v (huv ▸ isUnit_one)).1.exists_left_inv⟩

/-- Every bijective semigroup homomorphism between monoids maps `1` to `1`. -/
theorem mulHom_map_one_of_bijective {H K : Type*} [Monoid H] [Monoid K]
    (f : H →ₙ* K) (hf : Function.Bijective f) : f 1 = 1 := by
  obtain ⟨x, hx⟩ := hf.surjective 1
  have h1 : f (1 * x) = f 1 * f x := map_mul f 1 x
  rw [one_mul, hx, mul_one] at h1; exact h1.symm

end UnitsAndMorphisms

/-! ### Remarks 9(1)--(6) -/

section DuoRemarks

/-- In a monoid `H`, `I` is a two-sided ideal iff `I * Set.univ = I` and `Set.univ * I = I`. -/
theorem isTwoSidedIdeal_monoid_iff_mul_univ {H : Type*} [Monoid H] (I : Set H) :
    Semigroup.IsTwoSidedIdeal I ↔ I * Set.univ = I ∧ Set.univ * I = I := by
  rw [Semigroup.isTwoSidedIdeal_iff]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩, fun ⟨hR, hL⟩ ↦ ?_⟩
  · rintro _ ⟨x, hx, s, -, rfl⟩; exact hr x s hx
  · exact fun x hx ↦ ⟨x, hx, 1, Set.mem_univ 1, mul_one x⟩
  · rintro _ ⟨s, -, x, hx, rfl⟩; exact hl s x hx
  · exact fun x hx ↦ ⟨1, Set.mem_univ 1, x, hx, one_mul x⟩
  · exact ⟨fun s x hx ↦ hL ▸ ⟨s, Set.mem_univ s, x, hx, rfl⟩,
      fun x s hx ↦ hR ▸ ⟨x, hx, s, Set.mem_univ s, rfl⟩⟩

/-- `(1 : IdealSemigroup H).val = (1 : PowerSemigroup H)` iff `H` is trivial
(`Subsingleton H`). -/
theorem idealSemigroup_one_val_eq_one_iff {H : Type*} [Monoid H] :
    (1 : IdealSemigroup H).val = (1 : PowerSemigroup H) ↔ Subsingleton H := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 1 fun x ↦ PowerSemigroup.mem_one_iff.mp ?_, fun _ ↦ ?_⟩
  · rw [← h, IdealSemigroup.mem_val]; exact IdealSemigroup.mem_one x
  · apply SetLike.coe_injective
    rw [IdealSemigroup.coe_val, IdealSemigroup.coe_one, PowerSemigroup.coe_one]
    ext x; simp [Subsingleton.elim x 1]

/-- Any ideal of a monoid `H` containing a unit equals `1 : IdealSemigroup H`. -/
theorem idealSemigroup_eq_one_of_mem_isUnit {H : Type*} [Monoid H]
    {I : IdealSemigroup H} {u : H} (huI : u ∈ I) (hu : IsUnit u) : I = 1 := by
  ext x; refine ⟨fun _ ↦ IdealSemigroup.mem_one x, fun _ ↦ ?_⟩
  obtain ⟨u', rfl⟩ := hu
  have h1 : (1 : H) ∈ I := by simpa only [Units.inv_mul] using I.mul_mem_left (u'⁻¹ : Hˣ) huI
  simpa only [mul_one] using I.mul_mem_left x h1

/-- An ideal `I` of a monoid `H` is proper (`I ≠ 1`) iff it is disjoint from the units
`{x : H | IsUnit x}`. -/
theorem idealSemigroup_ne_one_iff_disjoint_units {H : Type*} [Monoid H] (I : IdealSemigroup H) :
    I ≠ 1 ↔ Disjoint (I : Set H) {x : H | IsUnit x} := by
  rw [Set.disjoint_left]
  refine ⟨fun hne x hxI hxu ↦ hne (idealSemigroup_eq_one_of_mem_isUnit hxI hxu), fun hdj h1 ↦ ?_⟩
  rw [h1] at hdj; exact hdj (IdealSemigroup.mem_one 1) isUnit_one

/-- The ideal semigroup of any group is trivial (`Subsingleton`). -/
theorem subsingleton_idealSemigroup_of_group (G : Type*) [Group G] :
    Subsingleton (IdealSemigroup G) :=
  subsingleton_of_forall_eq 1 fun I ↦
    let ⟨x, hx⟩ := I.coe_nonempty; idealSemigroup_eq_one_of_mem_isUnit hx (Group.isUnit x)

/-- In a duo magma `H`, `X * Set.univ = Set.univ * X` for every `X : Set H`. -/
theorem duo_mul_univ_eq_univ_mul {H : Type*} [Mul H] (hH : IsDuo H) (X : Set H) :
    X * Set.univ = Set.univ * X := by
  ext z; constructor
  · rintro ⟨x, hx, y, -, rfl⟩
    obtain ⟨c, hc⟩ := hH.exists_mul_left x y; exact ⟨c, Set.mem_univ c, x, hx, hc.symm⟩
  · rintro ⟨y, -, x, hx, rfl⟩
    obtain ⟨d, hd⟩ := hH.exists_mul_right x y; exact ⟨x, hx, d, Set.mem_univ d, hd.symm⟩

/-- In a duo monoid `H`, `I` is a two-sided ideal iff `I * Set.univ = I`. -/
theorem isTwoSidedIdeal_iff_mul_univ_of_duo {H : Type*} [Monoid H] (hH : IsDuo H) (I : Set H) :
    Semigroup.IsTwoSidedIdeal I ↔ I * Set.univ = I := by
  rw [isTwoSidedIdeal_monoid_iff_mul_univ, ← duo_mul_univ_eq_univ_mul hH I, and_self]

/-- Every non-empty two-sided ideal of a duo monoid `H` has the form `X * Set.univ` for some
non-empty `X : Set H`. -/
theorem exists_eq_mul_univ_of_isTwoSidedIdeal_of_duo {H : Type*} [Monoid H] (hH : IsDuo H)
    {I : Set H} (hIne : I.Nonempty) (hI : Semigroup.IsTwoSidedIdeal I) :
    ∃ X : Set H, X.Nonempty ∧ I = X * Set.univ :=
  ⟨I, hIne, ((isTwoSidedIdeal_iff_mul_univ_of_duo hH I).mp hI).symm⟩

/-- In a duo monoid `H`, `(idealSpan H X hX : Set H) = X * Set.univ`. -/
theorem coe_idealSpan_of_duo {H : Type*} [Monoid H] (hH : IsDuo H) (X : Set H)
    (hX : X.Nonempty) : (idealSpan H X hX : Set H) = X * Set.univ := by
  ext z; change z ∈ idealSpan H X hX ↔ z ∈ X * Set.univ
  rw [mem_idealSpan_monoid_iff, Set.mem_mul]; constructor
  · rintro ⟨x, hx, u, v, rfl⟩; obtain ⟨d, hd⟩ := hH.exists_mul_right x u
    exact ⟨x, hx, d * v, Set.mem_univ _, by rw [← mul_assoc, hd]⟩
  · rintro ⟨x, hx, v, -, rfl⟩; exact ⟨x, hx, 1, v, by rw [one_mul]⟩

/-- In a duo monoid `H`, `I` is finitely generated iff `(I : Set H) = (X : Set H) * Set.univ`
for some non-empty `X : Finset H`. -/
theorem isFGTwoSidedIdeal_iff_of_duo {H : Type*} [Monoid H] (hH : IsDuo H)
    {I : IdealSemigroup H} :
    IsFGTwoSidedIdeal H I ↔
      ∃ X : Finset H, (X : Set H).Nonempty ∧ (I : Set H) = (X : Set H) * Set.univ := by
  rw [isFGTwoSidedIdeal_iff]
  refine ⟨fun ⟨X, hX, h⟩ ↦ ⟨X, hX, h ▸ coe_idealSpan_of_duo hH (X : Set H) hX⟩,
    fun ⟨X, hX, h⟩ ↦ ⟨X, hX, SetLike.coe_injective (by rw [h, coe_idealSpan_of_duo hH _ hX])⟩⟩

/-- In a duo monoid `H`, the principal ideal generated by `a : H` has underlying set
`Set.range (a * ·)`. -/
theorem coe_idealSpan_singleton_of_duo {H : Type*} [Monoid H] (hH : IsDuo H) (a : H) :
    (idealSpan H {a} (Set.singleton_nonempty a) : Set H) = Set.range (a * ·) := by
  rw [coe_idealSpan_of_duo hH {a} (Set.singleton_nonempty a)]
  ext z; simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_univ, true_and, exists_eq_left,
    Set.mem_range]

/-- In a duo monoid `H`, `I` is principal iff `(I : Set H) = Set.range (a * ·)` for some
`a : H`. -/
theorem isPrincipalTwoSidedIdeal_iff_of_duo {H : Type*} [Monoid H] (hH : IsDuo H)
    {I : IdealSemigroup H} :
    IsPrincipalTwoSidedIdeal H I ↔ ∃ a : H, (I : Set H) = Set.range (a * ·) := by
  rw [isPrincipalTwoSidedIdeal_iff]
  refine ⟨fun ⟨a, h⟩ ↦ ⟨a, h ▸ coe_idealSpan_singleton_of_duo hH a⟩,
    fun ⟨a, h⟩ ↦ ⟨a, SetLike.coe_injective (by rw [h, coe_idealSpan_singleton_of_duo hH a])⟩⟩

/-- Any unitization of a duo semigroup is a duo monoid. -/
theorem IsDuo.unitization {S : Type*} [Semigroup S] (hS : IsDuo S) : IsDuo (Unitization S) := by
  rw [isDuo_iff]; intro a b
  rcases Unitization.eq_one_or_exists_coe a with rfl | ⟨s, rfl⟩
  · exact ⟨⟨b, by rw [one_mul, mul_one]⟩, ⟨b, by rw [mul_one, one_mul]⟩⟩
  · rcases Unitization.eq_one_or_exists_coe b with rfl | ⟨t, rfl⟩
    · exact ⟨⟨1, by rw [mul_one, one_mul]⟩, ⟨1, by rw [one_mul, mul_one]⟩⟩
    · obtain ⟨c, hc⟩ := hS.exists_mul_left s t; obtain ⟨d, hd⟩ := hS.exists_mul_right s t
      exact ⟨⟨Unitization.coe c, by rw [← Unitization.coe_mul, hc, Unitization.coe_mul]⟩,
        ⟨Unitization.coe d, by rw [← Unitization.coe_mul, hd, Unitization.coe_mul]⟩⟩

/-- In a duo semigroup `S`,
`idealSpan S X hX * idealSpan S Y hY = idealSpan S (X * Y) (hX.mul hY)`. -/
theorem idealSpan_mul_idealSpan_of_duo {S : Type*} [Semigroup S] (hS : IsDuo S)
    {X Y : Set S} (hX : X.Nonempty) (hY : Y.Nonempty) :
    idealSpan S X hX * idealSpan S Y hY = idealSpan S (X * Y) (hX.mul hY) := by
  ext z; rw [IdealSemigroup.mem_mul, mem_idealSpan_iff]; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; rw [mem_idealSpan_iff] at ha hb
    rcases ha with ⟨u₁, v₁, x, hx, ha⟩; rcases hb with ⟨u₂, v₂, y, hy, hb⟩
    obtain ⟨w, hw⟩ := hS.unitization.exists_mul_left (Unitization.coe x) (v₁ * u₂)
    refine ⟨u₁ * w, v₂, x * y, Set.mul_mem_mul hx hy, ?_⟩
    calc Unitization.coe (a * b)
        = u₁ * (Unitization.coe x * (v₁ * u₂)) * Unitization.coe y * v₂ := by
            rw [Unitization.coe_mul, ha, hb]; simp only [mul_assoc]
      _ = (u₁ * w) * Unitization.coe (x * y) * v₂ := by
            rw [hw, Unitization.coe_mul]; simp only [mul_assoc]
  · rintro ⟨u, v, xy, hxy, hz⟩; rcases Set.mem_mul.mp hxy with ⟨x, hx, y, hy, rfl⟩
    have ha : ∃ a ∈ idealSpan S X hX, Unitization.coe a = u * Unitization.coe x := by
      rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩
      · exact ⟨x, subset_idealSpan hX hx, by rw [one_mul]⟩
      · exact ⟨s * x, (idealSpan S X hX).mul_mem_left s (subset_idealSpan hX hx),
          Unitization.coe_mul s x⟩
    have hb : ∃ b ∈ idealSpan S Y hY, Unitization.coe b = Unitization.coe y * v := by
      rcases Unitization.eq_one_or_exists_coe v with rfl | ⟨t, rfl⟩
      · exact ⟨y, subset_idealSpan hY hy, by rw [mul_one]⟩
      · exact ⟨y * t, (idealSpan S Y hY).mul_mem_right (subset_idealSpan hY hy) t,
          Unitization.coe_mul y t⟩
    rcases ha with ⟨a, haI, hae⟩; rcases hb with ⟨b, hbJ, hbe⟩
    refine ⟨a, haI, b, hbJ, Unitization.coe_injective ?_⟩
    rw [Unitization.coe_mul, hae, hbe, hz, Unitization.coe_mul]; simp only [mul_assoc]

/-- In a duo semigroup `S`, `I ∈ fgIdealSubsemigroup S` iff `I` is finitely generated. -/
theorem mem_fgIdealSubsemigroup_iff_isFG_of_duo {S : Type*} [Semigroup S] (hS : IsDuo S)
    {I : IdealSemigroup S} : I ∈ fgIdealSubsemigroup S ↔ IsFGTwoSidedIdeal S I := by
  classical
  refine ⟨fun hI ↦ ?_, fun hI ↦ fgIdealSubsemigroup_def S ▸ Subsemigroup.subset_closure hI⟩
  rw [fgIdealSubsemigroup_def] at hI
  induction hI using Subsemigroup.closure_induction with
  | mem _ hK => exact hK
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨X, hX, rfl⟩ := isFGTwoSidedIdeal_iff.mp h1
    obtain ⟨Y, hY, rfl⟩ := isFGTwoSidedIdeal_iff.mp h2
    refine isFGTwoSidedIdeal_iff.mpr ⟨X * Y, by simpa only [Finset.coe_mul] using hX.mul hY, ?_⟩
    rw [idealSpan_mul_idealSpan_of_duo hS hX hY]; simp only [Finset.coe_mul]

/-- In a duo semigroup `S`, `I ∈ principalIdealSubsemigroup S` iff `I` is principal. -/
theorem mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo {S : Type*} [Semigroup S]
    (hS : IsDuo S) {I : IdealSemigroup S} :
    I ∈ principalIdealSubsemigroup S ↔ IsPrincipalTwoSidedIdeal S I := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ principalIdealSubsemigroup_def S ▸ Subsemigroup.subset_closure hI⟩
  rw [principalIdealSubsemigroup_def] at hI
  induction hI using Subsemigroup.closure_induction with
  | mem _ hK => exact hK
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨x, rfl⟩ := isPrincipalTwoSidedIdeal_iff.mp h1
    obtain ⟨y, rfl⟩ := isPrincipalTwoSidedIdeal_iff.mp h2
    refine isPrincipalTwoSidedIdeal_iff.mpr ⟨x * y, ?_⟩
    rw [idealSpan_mul_idealSpan_of_duo hS]; simp only [Set.singleton_mul_singleton]

/-- Disproof for the monoid case: for `S = Multiplicative ℕ` and `I = Set.univ`,
`Unitization.coe '' I = Set.univ`, refuting the claim that every non-empty ideal of `S` maps to
a proper ideal of `Unitization S`. -/
theorem rem_duo_makes_it_easier_5_first_sentence_false :
    ¬ ∀ (S : Type) [Semigroup S] [Nonempty S], ∀ I : Set S, I.Nonempty →
      (Semigroup.IsTwoSidedIdeal I ↔
        Semigroup.IsTwoSidedIdeal (Unitization.coe '' I) ∧
          (Unitization.coe '' I) ≠ Set.univ) := by
  intro h
  have hspec := (h (Multiplicative ℕ) Set.univ Set.univ_nonempty).mp Semigroup.isTwoSidedIdeal_univ
  apply hspec.2; ext u; refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
  obtain ⟨m, hm⟩ := (Unitization.monoidMulEquiv (Multiplicative ℕ)).surjective u
  rw [Unitization.monoidMulEquiv_apply] at hm; exact ⟨m, Set.mem_univ m, hm⟩

/-- When `S` has no two-sided identity, `I` is a two-sided ideal of `S` iff
`Unitization.coe '' I` is a proper ideal of `Unitization S`. -/
theorem isTwoSidedIdeal_iff_proper_unitization_of_no_id {S : Type*} [Semigroup S]
    (hno : ¬ ∃ e : S, IsTwoSidedId e) (I : Set S) :
    Semigroup.IsTwoSidedIdeal I ↔
      Semigroup.IsTwoSidedIdeal (Unitization.coe '' I) ∧ (Unitization.coe '' I) ≠ Set.univ := by
  rw [Semigroup.isTwoSidedIdeal_iff, Semigroup.isTwoSidedIdeal_iff]; constructor
  · rintro ⟨hl, hr⟩; refine ⟨⟨?_, ?_⟩, fun htop ↦ ?_⟩
    · rintro u _ ⟨x, hx, rfl⟩; rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩
      · exact ⟨x, hx, by rw [one_mul]⟩
      · exact ⟨s * x, hl s x hx, Unitization.coe_mul s x⟩
    · rintro _ u ⟨x, hx, rfl⟩; rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩
      · exact ⟨x, hx, by rw [mul_one]⟩
      · exact ⟨x * s, hr x s hx, Unitization.coe_mul x s⟩
    · obtain ⟨e, _, he⟩ := htop ▸ Set.mem_univ (1 : Unitization S)
      exact hno ⟨e, Unitization.one_eq_coe_iff.mp he.symm⟩
  · rintro ⟨⟨hl, hr⟩, _⟩; refine ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
    · obtain ⟨y, hy, hyEq⟩ := hl (Unitization.coe s) (Unitization.coe x) ⟨x, hx, rfl⟩
      rw [← Unitization.coe_mul, Unitization.coe_inj] at hyEq; exact hyEq ▸ hy
    · obtain ⟨y, hy, hyEq⟩ := hr (Unitization.coe x) (Unitization.coe s) ⟨x, hx, rfl⟩
      rw [← Unitization.coe_mul, Unitization.coe_inj] at hyEq; exact hyEq ▸ hy

/-- When `S` has no two-sided identity, `J` is a proper two-sided ideal of `Unitization S` iff
`J = Unitization.coe '' I` for a two-sided ideal `I` of `S`. -/
theorem proper_isTwoSidedIdeal_unitization_iff_of_no_id {S : Type*} [Semigroup S]
    (hno : ¬ ∃ e : S, IsTwoSidedId e) (J : Set (Unitization S)) :
    (Semigroup.IsTwoSidedIdeal J ∧ J ≠ Set.univ) ↔
      ∃ I : Set S, Semigroup.IsTwoSidedIdeal I ∧ Unitization.coe '' I = J := by
  constructor
  · rintro ⟨hJ, hJne⟩
    refine ⟨Unitization.coe ⁻¹' J, hJ.preimage Unitization.coe, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hx
    · intro u hu; rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨x, rfl⟩
      · exfalso; apply hJne; ext v
        exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ by simpa only [mul_one] using hJ.mul_left v hu⟩
      · exact ⟨x, hu, rfl⟩
  · rintro ⟨I, hI, rfl⟩; exact (isTwoSidedIdeal_iff_proper_unitization_of_no_id hno I).mp hI

/-- When `S` has a two-sided identity, `I` is a two-sided ideal of `S` iff
`Unitization.coe '' I` is a two-sided ideal of `Unitization S`. -/
theorem isTwoSidedIdeal_iff_unitization_of_exists_id {S : Type*} [Semigroup S]
    (hex : ∃ e : S, IsTwoSidedId e) (I : Set S) :
    Semigroup.IsTwoSidedIdeal I ↔ Semigroup.IsTwoSidedIdeal (Unitization.coe '' I) := by
  obtain ⟨e, he⟩ := hex
  let m : Monoid S :=
    { one := e, one_mul := fun x ↦ (isTwoSidedId_iff.mp he x).1,
      mul_one := fun x ↦ (isTwoSidedId_iff.mp he x).2 }
  let φ := @Unitization.monoidMulEquiv S m
  constructor
  · intro hI; rw [Semigroup.isTwoSidedIdeal_iff]
    refine ⟨fun u _ ⟨x, hx, hxu⟩ ↦ ?_, fun _ u ⟨x, hx, hxu⟩ ↦ ?_⟩
    · obtain ⟨s, hs⟩ := φ.surjective u
      have hsu : Unitization.coe s = u := by
        simpa only [φ, Unitization.monoidMulEquiv_apply] using hs
      exact ⟨s * x, hI.mul_left s hx, by rw [Unitization.coe_mul, hsu, hxu]⟩
    · obtain ⟨s, hs⟩ := φ.surjective u
      have hsu : Unitization.coe s = u := by
        simpa only [φ, Unitization.monoidMulEquiv_apply] using hs
      exact ⟨x * s, hI.mul_right hx s, by rw [Unitization.coe_mul, hsu, hxu]⟩
  · intro hJ; rw [Semigroup.isTwoSidedIdeal_iff]; refine ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
    · obtain ⟨y, hy, hyEq⟩ := hJ.mul_left (Unitization.coe s) ⟨x, hx, rfl⟩
      rw [← Unitization.coe_mul, Unitization.coe_inj] at hyEq; exact hyEq ▸ hy
    · obtain ⟨y, hy, hyEq⟩ := hJ.mul_right ⟨x, hx, rfl⟩ (Unitization.coe s)
      rw [← Unitization.coe_mul, Unitization.coe_inj] at hyEq; exact hyEq ▸ hy

/-- When `S` has a two-sided identity, every two-sided ideal `J` of `Unitization S` equals
`Unitization.coe '' I` for a two-sided ideal `I` of `S`. -/
theorem isTwoSidedIdeal_unitization_iff_of_exists_id {S : Type*} [Semigroup S]
    (hex : ∃ e : S, IsTwoSidedId e) (J : Set (Unitization S)) :
    Semigroup.IsTwoSidedIdeal J ↔
      ∃ I : Set S, Semigroup.IsTwoSidedIdeal I ∧ Unitization.coe '' I = J := by
  constructor
  · intro hJ
    refine ⟨Unitization.coe ⁻¹' J, hJ.preimage Unitization.coe, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hx
    · intro u hu; obtain ⟨e, he⟩ := hex
      rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨x, rfl⟩
      · refine ⟨e, ?_, (Unitization.one_eq_coe_iff.mpr he).symm⟩
        simpa only [Set.mem_preimage, ← Unitization.one_eq_coe_iff.mpr he] using hu
      · exact ⟨x, hu, rfl⟩
  · rintro ⟨I, hI, rfl⟩; exact (isTwoSidedIdeal_iff_unitization_of_exists_id hex I).mp hI

private inductive RightAbsorbSemigroup : Type
  | xpow : ℕ × ℕ → RightAbsorbSemigroup
  | ideal : ℤ → RightAbsorbSemigroup
  | zero : RightAbsorbSemigroup

private def rightAbsorbMul : RightAbsorbSemigroup → RightAbsorbSemigroup → RightAbsorbSemigroup
  | RightAbsorbSemigroup.xpow p, RightAbsorbSemigroup.xpow q =>
      RightAbsorbSemigroup.xpow (p.1 + q.1 + 1, p.2 + q.2)
  | RightAbsorbSemigroup.xpow p, RightAbsorbSemigroup.ideal i =>
      RightAbsorbSemigroup.ideal (i + (p.1 + 1 : ℕ) + (p.2 : ℕ))
  | RightAbsorbSemigroup.ideal i, RightAbsorbSemigroup.xpow p =>
      RightAbsorbSemigroup.ideal (i + (p.2 : ℕ))
  | _, _ => RightAbsorbSemigroup.zero

private lemma rightAbsorbMul_assoc (a b c : RightAbsorbSemigroup) :
    rightAbsorbMul (rightAbsorbMul a b) c = rightAbsorbMul a (rightAbsorbMul b c) := by
  cases a <;> cases b <;> cases c <;> simp only [rightAbsorbMul]
  · simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  · simp only [RightAbsorbSemigroup.ideal.injEq]; omega
  · simp only [RightAbsorbSemigroup.ideal.injEq]; omega
  · simp only [RightAbsorbSemigroup.ideal.injEq]; omega

private local instance instSemigroupRightAbsorbSemigroup : Semigroup RightAbsorbSemigroup where
  mul := rightAbsorbMul; mul_assoc := rightAbsorbMul_assoc

private lemma rightAbsorb_duo_step (s t : RightAbsorbSemigroup) :
    (s * t = s ∨ ∃ w : RightAbsorbSemigroup, s * t = w * s) ∧
      (t * s = s ∨ ∃ w : RightAbsorbSemigroup, t * s = s * w) := by
  cases s with
  | xpow p => cases t with
    | xpow q =>
      have hcomm : RightAbsorbSemigroup.xpow p * RightAbsorbSemigroup.xpow q =
          RightAbsorbSemigroup.xpow q * RightAbsorbSemigroup.xpow p := by
        change rightAbsorbMul _ _ = rightAbsorbMul _ _
        simp only [rightAbsorbMul, RightAbsorbSemigroup.xpow.injEq]; ext <;> omega
      exact ⟨Or.inr ⟨RightAbsorbSemigroup.xpow q, hcomm⟩,
        Or.inr ⟨RightAbsorbSemigroup.xpow q, hcomm.symm⟩⟩
    | ideal i =>
      refine ⟨Or.inr ⟨RightAbsorbSemigroup.ideal (i + (p.1 + 1 : ℕ)), rfl⟩,
        Or.inr ⟨RightAbsorbSemigroup.ideal (i - (p.1 + 1 : ℕ)), ?_⟩⟩
      change rightAbsorbMul _ _ = rightAbsorbMul _ _
      simp only [rightAbsorbMul, RightAbsorbSemigroup.ideal.injEq]; omega
    | zero =>
      exact ⟨Or.inr ⟨RightAbsorbSemigroup.zero, rfl⟩, Or.inr ⟨RightAbsorbSemigroup.zero, rfl⟩⟩
  | ideal i => cases t with
    | xpow q =>
      refine ⟨?_, Or.inr ⟨RightAbsorbSemigroup.xpow (0, q.1 + 1 + q.2), ?_⟩⟩
      · by_cases hq : q.2 = 0
        · exact Or.inl (by
            change rightAbsorbMul _ _ = _; simp only [rightAbsorbMul, hq, Nat.cast_zero, add_zero])
        · refine Or.inr ⟨RightAbsorbSemigroup.xpow (q.2 - 1, 0), ?_⟩
          change rightAbsorbMul _ _ = rightAbsorbMul _ _
          simp only [rightAbsorbMul, RightAbsorbSemigroup.ideal.injEq]; omega
      · change rightAbsorbMul _ _ = rightAbsorbMul _ _
        simp only [rightAbsorbMul, RightAbsorbSemigroup.ideal.injEq]; omega
    | ideal _ =>
      exact ⟨Or.inr ⟨RightAbsorbSemigroup.zero, rfl⟩, Or.inr ⟨RightAbsorbSemigroup.zero, rfl⟩⟩
    | zero =>
      exact ⟨Or.inr ⟨RightAbsorbSemigroup.zero, rfl⟩, Or.inr ⟨RightAbsorbSemigroup.zero, rfl⟩⟩
  | zero =>
    exact ⟨Or.inr ⟨RightAbsorbSemigroup.zero, by cases t <;> rfl⟩,
      Or.inr ⟨RightAbsorbSemigroup.zero, by cases t <;> rfl⟩⟩

/-- Disproof for unitization duoness: there exists a non-empty semigroup `S` whose unitization
`Unitization S` is duo while `S` itself is not duo. -/
theorem rem_duo_makes_it_easier_5_second_sentence_false :
    ¬ ∀ (S : Type) [Semigroup S] [Nonempty S], (IsDuo S ↔ IsDuo (Unitization S)) := by
  intro h; have : Nonempty RightAbsorbSemigroup := ⟨RightAbsorbSemigroup.zero⟩
  have hduoU : IsDuo (Unitization RightAbsorbSemigroup) := by
    rw [isDuo_iff]; intro a b
    rcases Unitization.eq_one_or_exists_coe a with rfl | ⟨s, rfl⟩
    · exact ⟨⟨b, by rw [one_mul, mul_one]⟩, ⟨b, by rw [mul_one, one_mul]⟩⟩
    · rcases Unitization.eq_one_or_exists_coe b with rfl | ⟨t, rfl⟩
      · exact ⟨⟨1, by rw [mul_one, one_mul]⟩, ⟨1, by rw [one_mul, mul_one]⟩⟩
      · rcases rightAbsorb_duo_step s t with ⟨hL, hR⟩; refine ⟨?_, ?_⟩
        · rcases hL with hL | ⟨w, hL⟩
          · exact ⟨1, by rw [← Unitization.coe_mul, hL, one_mul]⟩
          · exact ⟨Unitization.coe w, by rw [← Unitization.coe_mul, ← Unitization.coe_mul, hL]⟩
        · rcases hR with hR | ⟨w, hR⟩
          · exact ⟨1, by rw [← Unitization.coe_mul, hR, mul_one]⟩
          · exact ⟨Unitization.coe w, by rw [← Unitization.coe_mul, ← Unitization.coe_mul, hR]⟩
  obtain ⟨w, hw⟩ := ((h RightAbsorbSemigroup).mpr hduoU).exists_mul_left
    (RightAbsorbSemigroup.ideal 0) (RightAbsorbSemigroup.xpow (0, 0))
  cases w with
  | xpow p =>
    change rightAbsorbMul _ _ = rightAbsorbMul _ _ at hw
    simp only [rightAbsorbMul, RightAbsorbSemigroup.ideal.injEq] at hw; omega
  | ideal _ => cases hw
  | zero => cases hw

/-- When `S` has a two-sided identity, `S` is duo iff `Unitization S` is duo. -/
theorem isDuo_iff_isDuo_unitization_of_exists_id {S : Type*} [Semigroup S]
    (hex : ∃ e : S, IsTwoSidedId e) : IsDuo S ↔ IsDuo (Unitization S) := by
  refine ⟨fun h ↦ h.unitization, fun hU ↦ ?_⟩
  obtain ⟨e, he⟩ := hex
  let m : Monoid S :=
    { one := e, one_mul := fun x ↦ (isTwoSidedId_iff.mp he x).1,
      mul_one := fun x ↦ (isTwoSidedId_iff.mp he x).2 }
  exact hU.of_mulEquiv (@Unitization.monoidMulEquiv S m).symm

/-- When `Unitization S` is unit-cancellative, `S` is duo iff `Unitization S` is duo. -/
theorem isDuo_iff_isDuo_unitization_of_isUnitCancellative {S : Type*} [Semigroup S]
    (huc : Monoid.IsUnitCancellativeMonoid (Unitization S)) :
    IsDuo S ↔ IsDuo (Unitization S) := by
  refine ⟨fun h ↦ h.unitization, fun hU ↦ ?_⟩; rw [isDuo_iff]; intro a b
  have hex_id : IsUnit (Unitization.coe b) → ∃ e : S, IsTwoSidedId e := by
    intro hu; obtain ⟨v, hv⟩ := hu.exists_right_inv
    rcases Unitization.eq_one_or_exists_coe v with rfl | ⟨s, rfl⟩
    · exact ⟨b, Unitization.one_eq_coe_iff.mp (by simpa only [mul_one] using hv.symm)⟩
    · exact ⟨b * s, Unitization.one_eq_coe_iff.mp
        (by simpa only [Unitization.coe_mul] using hv.symm)⟩
  constructor
  · obtain ⟨u, hu⟩ := hU.exists_mul_left (Unitization.coe a) (Unitization.coe b)
    rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨c, rfl⟩
    · rw [one_mul] at hu
      have hba : a * b = a := Unitization.coe_injective (by rw [Unitization.coe_mul, hu])
      obtain ⟨e, he⟩ := hex_id
        (huc.isUnit_of_mul_eq_left (Unitization.coe a) (Unitization.coe b) hu)
      exact ⟨e, by rw [hba, (isTwoSidedId_iff.mp he a).1]⟩
    · exact ⟨c, Unitization.coe_injective (by rw [Unitization.coe_mul, Unitization.coe_mul, hu])⟩
  · obtain ⟨u, hu⟩ := hU.exists_mul_right (Unitization.coe a) (Unitization.coe b)
    rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨d, rfl⟩
    · rw [mul_one] at hu
      have hba : b * a = a := Unitization.coe_injective (by rw [Unitization.coe_mul, hu])
      obtain ⟨e, he⟩ := hex_id
        (huc.isUnit_of_mul_eq_right (Unitization.coe a) (Unitization.coe b) hu)
      exact ⟨e, by rw [hba, (isTwoSidedId_iff.mp he a).2]⟩
    · exact ⟨d, Unitization.coe_injective (by rw [Unitization.coe_mul, Unitization.coe_mul, hu])⟩

/-- In a duo semigroup `S`, membership in `idealSpan S X hX` reduces to right multiplication in
`Unitization S`. -/
theorem mem_idealSpan_of_duo_semigroup {S : Type*} [Semigroup S] (hS : IsDuo S)
    {X : Set S} {hX : X.Nonempty} {z : S} :
    z ∈ idealSpan S X hX ↔
      ∃ x ∈ X, ∃ v : Unitization S, Unitization.coe z = Unitization.coe x * v := by
  rw [mem_idealSpan_iff]; constructor
  · rintro ⟨u, v, x, hx, h⟩; obtain ⟨w, hw⟩ := hS.unitization.exists_mul_right (Unitization.coe x) u
    exact ⟨x, hx, w * v, by rw [h, hw, mul_assoc]⟩
  · rintro ⟨x, hx, v, h⟩; exact ⟨1, v, x, hx, by rw [one_mul, h]⟩

/-- In a duo semigroup `S`, `(idealSpan S X hX : Set S) = X ∪ X * Set.univ`. -/
theorem coe_idealSpan_of_duo_semigroup {S : Type*} [Semigroup S] (hS : IsDuo S)
    (X : Set S) (hX : X.Nonempty) :
    (idealSpan S X hX : Set S) = X ∪ X * Set.univ := by
  ext z; change z ∈ idealSpan S X hX ↔ z ∈ X ∪ X * Set.univ
  rw [mem_idealSpan_of_duo_semigroup hS]; constructor
  · rintro ⟨x, hx, v, hv⟩; rcases Unitization.eq_one_or_exists_coe v with rfl | ⟨s, rfl⟩
    · rw [mul_one, Unitization.coe_inj] at hv; exact Or.inl (hv ▸ hx)
    · rw [← Unitization.coe_mul, Unitization.coe_inj] at hv
      exact Or.inr ⟨x, hx, s, Set.mem_univ s, hv.symm⟩
  · rintro (hz | ⟨x, hx, s, -, rfl⟩)
    · exact ⟨z, hz, 1, by rw [mul_one]⟩
    · exact ⟨x, hx, Unitization.coe s, by rw [Unitization.coe_mul]⟩

/-- In a duo semigroup `S`, `z ∈ idealSpan S {a} _` iff
`∃ v : Unitization S, Unitization.coe z = Unitization.coe a * v`. -/
theorem mem_idealSpan_singleton_of_duo_semigroup {S : Type*} [Semigroup S] (hS : IsDuo S)
    {a z : S} :
    z ∈ idealSpan S {a} (Set.singleton_nonempty a) ↔
      ∃ v : Unitization S, Unitization.coe z = Unitization.coe a * v := by
  rw [mem_idealSpan_of_duo_semigroup hS]; simp only [Set.mem_singleton_iff, exists_eq_left]

/-- In a duo semigroup `S`,
`(idealSpan S {a} _ : Set S) = insert a (Set.range (a * ·))`. -/
theorem coe_idealSpan_singleton_of_duo_semigroup {S : Type*} [Semigroup S] (hS : IsDuo S)
    (a : S) :
    (idealSpan S {a} (Set.singleton_nonempty a) : Set S) = insert a (Set.range (a * ·)) := by
  rw [coe_idealSpan_of_duo_semigroup hS {a} (Set.singleton_nonempty a)]
  ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_mul, Set.mem_univ, true_and,
    exists_eq_left, Set.mem_insert_iff, Set.mem_range]

/-- Every duo monoid is Dedekind-finite. -/
theorem isDedekindFiniteMonoid_of_duo {H : Type*} [Monoid H] (hH : IsDuo H) :
    IsDedekindFiniteMonoid H := by
  rw [isDedekindFiniteMonoid_iff]; intro a b hab
  obtain ⟨x, hx⟩ := hH.exists_mul_left a b
  obtain ⟨u, rfl⟩ := isUnit_iff_exists_mul_one_and_one.mpr ⟨⟨b, hab⟩, ⟨x, hx.symm.trans hab⟩⟩
  have hbu : b = (u⁻¹ : Hˣ) := by
    calc b = (u⁻¹ : Hˣ) * ((u : H) * b) := by rw [Units.inv_mul_cancel_left]
      _ = (u⁻¹ : Hˣ) := by rw [hab, mul_one]
  rw [hbu, Units.inv_mul]

/-- When a duo monoid `H` is not a group, the set of non-units `H \ {x | IsUnit x}` forms an
element of `IdealSemigroup H`. -/
def nonUnitsIdeal (H : Type*) [Monoid H] (hH : IsDuo H) (hne : ¬ ∀ x : H, IsUnit x) :
    IdealSemigroup H :=
  have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
  IdealSemigroup.mk
    (⟨{x : H | ¬ IsUnit x}, Set.nonempty_def.mpr (not_forall.mp hne)⟩ : PowerSemigroup H)
    ⟨fun _ _ hx hu ↦ hx (IsUnit.mul_iff.mp hu).2,
     fun _ _ hx hu ↦ hx (IsUnit.mul_iff.mp hu).1⟩

theorem nonUnitsIdeal_def (H : Type*) [Monoid H] (hH : IsDuo H) (hne : ¬ ∀ x : H, IsUnit x) :
    nonUnitsIdeal H hH hne =
      IdealSemigroup.mk
        (⟨{x : H | ¬ IsUnit x}, Set.nonempty_def.mpr (not_forall.mp hne)⟩ : PowerSemigroup H)
        (have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
         ⟨fun _ _ hx hu ↦ hx (IsUnit.mul_iff.mp hu).2,
          fun _ _ hx hu ↦ hx (IsUnit.mul_iff.mp hu).1⟩) := by rfl

@[simp, grind =] theorem coe_nonUnitsIdeal (H : Type*) [Monoid H] (hH : IsDuo H)
    (hne : ¬ ∀ x : H, IsUnit x) :
    ((nonUnitsIdeal H hH hne : IdealSemigroup H) : Set H) = {x : H | ¬ IsUnit x} :=
  IdealSemigroup.coe_mk
    (⟨{x : H | ¬ IsUnit x}, Set.nonempty_def.mpr (not_forall.mp hne)⟩ : PowerSemigroup H) _

@[simp, grind =] theorem mem_nonUnitsIdeal_iff {H : Type*} [Monoid H] {hH : IsDuo H}
    {hne : ¬ ∀ x : H, IsUnit x} {x : H} : x ∈ nonUnitsIdeal H hH hne ↔ ¬ IsUnit x := by
  rw [← SetLike.mem_coe, coe_nonUnitsIdeal]; rfl

/-- `nonUnitsIdeal` is a proper ideal of `H`. -/
theorem nonUnitsIdeal_ne_one (H : Type*) [Monoid H] (hH : IsDuo H)
    (hne : ¬ ∀ x : H, IsUnit x) : nonUnitsIdeal H hH hne ≠ 1 := fun h1 ↦
  (mem_nonUnitsIdeal_iff.mp (h1 ▸ IdealSemigroup.mem_one 1)) isUnit_one

end DuoRemarks

/-! ### Proposition 10: Reduced Quotients of Duo Semigroups -/

section ReducedQuotientDuo

/-- Two elements `a, b : S` are associated iff they generate the same principal ideal. -/
theorem isAssociated_iff_idealSpan_eq {S : Type*} [Semigroup S] {a b : S} :
    IsAssociated a b ↔
      idealSpan S {a} (Set.singleton_nonempty a) =
        idealSpan S {b} (Set.singleton_nonempty b) := by
  rw [isAssociated_iff]
  have hle : ∀ x y : S, SemigroupDvd x y ↔
      idealSpan S {y} (Set.singleton_nonempty y) ≤
        idealSpan S {x} (Set.singleton_nonempty x) := fun x y ↦ by
    rw [semigroupDvd_iff_mem_idealSpan_singleton, idealSpan_le_iff, Set.singleton_subset_iff,
      SetLike.mem_coe]
  rw [hle a b, hle b a, le_antisymm_iff, and_comm]

/-- In a duo semigroup `S`, `reducedCon S` coincides with associatedness. -/
theorem reducedCon_iff_isAssociated_of_duo {S : Type*} [Semigroup S] (hS : IsDuo S)
    {a b : S} : reducedCon S a b ↔ IsAssociated a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_reducedCon_of_isAssociated h⟩
  let c : Con S :=
    { r := IsAssociated, iseqv := isAssociated_equivalence S
      mul' := by
        intro w x y z hwx hyz; rw [isAssociated_iff_idealSpan_eq] at hwx hyz ⊢
        have h1 : idealSpan S {w * y} (Set.singleton_nonempty (w * y)) =
            idealSpan S {w} (Set.singleton_nonempty w) *
              idealSpan S {y} (Set.singleton_nonempty y) := by
          rw [idealSpan_mul_idealSpan_of_duo hS]; simp only [Set.singleton_mul_singleton]
        have h2 : idealSpan S {x * z} (Set.singleton_nonempty (x * z)) =
            idealSpan S {x} (Set.singleton_nonempty x) *
              idealSpan S {z} (Set.singleton_nonempty z) := by
          rw [idealSpan_mul_idealSpan_of_duo hS]; simp only [Set.singleton_mul_singleton]
        rw [h1, h2, hwx, hyz] }
  exact (reducedCon_le_iff (c := c).mpr fun _ _ hxy ↦ hxy) h

/-- The reduced quotient of a duo semigroup is duo. -/
theorem IsDuo.reducedQuotient {S : Type*} [Semigroup S] (hS : IsDuo S) :
    IsDuo (ReducedQuotient S) := by
  rw [isDuo_iff]; intro x y
  obtain ⟨a, rfl⟩ := ReducedQuotient.proj_surjective x
  obtain ⟨b, rfl⟩ := ReducedQuotient.proj_surjective y
  obtain ⟨c, hc⟩ := hS.exists_mul_left a b; obtain ⟨d, hd⟩ := hS.exists_mul_right a b
  exact ⟨⟨ReducedQuotient.proj c, by rw [← map_mul, hc, map_mul]⟩,
    ⟨ReducedQuotient.proj d, by rw [← map_mul, hd, map_mul]⟩⟩

/-- If `S` is a cancellative duo semigroup, then `ReducedQuotient S` is cancellative. -/
theorem isCancelMul_reducedQuotient_of_duo {S : Type*} [Semigroup S] [IsCancelMul S]
    (hS : IsDuo S) : IsCancelMul (ReducedQuotient S) := by
  have : IsCancelMul (Unitization S) := Unitization.isCancelMul
  have hU := hS.unitization
  refine { mul_left_cancel := fun x y z h ↦ ?_, mul_right_cancel := fun x y z h ↦ ?_ }
  · dsimp only at h
    obtain ⟨a, rfl⟩ := ReducedQuotient.proj_surjective x
    obtain ⟨b, rfl⟩ := ReducedQuotient.proj_surjective y
    obtain ⟨c, rfl⟩ := ReducedQuotient.proj_surjective z
    rw [← map_mul, ← map_mul, ReducedQuotient.proj_eq_iff,
      reducedCon_iff_isAssociated_of_duo hS, isAssociated_iff] at h
    rw [ReducedQuotient.proj_eq_iff, reducedCon_iff_isAssociated_of_duo hS, isAssociated_iff]
    have cancel_left : ∀ p q : S, SemigroupDvd (a * p) (a * q) → SemigroupDvd p q := by
      intro p q hpq; obtain ⟨u, v, huv⟩ := semigroupDvd_iff_unitization.mp hpq
      rw [Unitization.coe_mul, Unitization.coe_mul] at huv
      obtain ⟨u', hu'⟩ := hU.exists_mul_right (Unitization.coe a) u
      refine semigroupDvd_iff_unitization.mpr ⟨u', v, mul_left_cancel (a := Unitization.coe a) ?_⟩
      calc Unitization.coe a * Unitization.coe q
          = (u * Unitization.coe a) * Unitization.coe p * v := by
              simpa only [mul_assoc] using huv
        _ = Unitization.coe a * (u' * Unitization.coe p * v) := by rw [hu']; simp only [mul_assoc]
    exact ⟨cancel_left b c h.1, cancel_left c b h.2⟩
  · dsimp only at h
    obtain ⟨a, rfl⟩ := ReducedQuotient.proj_surjective x
    obtain ⟨b, rfl⟩ := ReducedQuotient.proj_surjective y
    obtain ⟨c, rfl⟩ := ReducedQuotient.proj_surjective z
    rw [← map_mul, ← map_mul, ReducedQuotient.proj_eq_iff,
      reducedCon_iff_isAssociated_of_duo hS, isAssociated_iff] at h
    rw [ReducedQuotient.proj_eq_iff, reducedCon_iff_isAssociated_of_duo hS, isAssociated_iff]
    have cancel_right : ∀ p q : S, SemigroupDvd (p * a) (q * a) → SemigroupDvd p q := by
      intro p q hpq; obtain ⟨u, v, huv⟩ := semigroupDvd_iff_unitization.mp hpq
      rw [Unitization.coe_mul, Unitization.coe_mul] at huv
      obtain ⟨v', hv'⟩ := hU.exists_mul_left (Unitization.coe a) v
      refine semigroupDvd_iff_unitization.mpr ⟨u, v', mul_right_cancel (b := Unitization.coe a) ?_⟩
      calc Unitization.coe q * Unitization.coe a
          = u * Unitization.coe p * (Unitization.coe a * v) := by
              rw [huv]; simp only [mul_assoc]
        _ = (u * Unitization.coe p * v') * Unitization.coe a := by rw [hv']; simp only [mul_assoc]
    exact ⟨cancel_right b c h.1, cancel_right c b h.2⟩

/-- The reduced quotient of a duo monoid is a reduced monoid. -/
theorem isReducedMonoid_reducedQuotient_of_monoid {H : Type*} [Monoid H] (hH : IsDuo H) :
    IsReducedMonoid (ReducedQuotient H) := by
  rw [isReducedMonoid_iff]; intro u hu; obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨a, rfl⟩ := ReducedQuotient.proj_surjective u
  obtain ⟨b, rfl⟩ := ReducedQuotient.proj_surjective v
  rw [← map_mul, ← ReducedQuotient.proj_one, ReducedQuotient.proj_eq_iff,
    reducedCon_iff_isAssociated_of_duo hH, isAssociated_iff] at hv
  obtain ⟨x, y, hxy⟩ := semigroupDvd_monoid_iff.mp hv.1
  rw [← ReducedQuotient.proj_one, ReducedQuotient.proj_eq_iff,
    reducedCon_iff_isAssociated_of_duo hH, isAssociated_iff]
  exact ⟨semigroupDvd_monoid_iff.mpr ⟨x, b * y, by simpa only [mul_assoc] using hxy⟩,
    semigroupDvd_monoid_iff.mpr ⟨1, a, by rw [one_mul, one_mul]⟩⟩

/-- The reduced quotient of `Unitization S` for a duo semigroup `S` is a reduced monoid. -/
theorem isReducedMonoid_reducedQuotient_unitization {S : Type*} [Semigroup S] (hS : IsDuo S) :
    IsReducedMonoid (ReducedQuotient (Unitization S)) :=
  isReducedMonoid_reducedQuotient_of_monoid hS.unitization

private def principalIdealHom {S : Type*} [Semigroup S] (hS : IsDuo S) :
    S →ₙ* principalIdealSubsemigroup S where
  toFun a := ⟨idealSpan S {a} (Set.singleton_nonempty a), by
    rw [principalIdealSubsemigroup_def]
    exact Subsemigroup.subset_closure (isPrincipalTwoSidedIdeal_iff.mpr ⟨a, rfl⟩)⟩
  map_mul' a b := Subtype.ext (by
    change idealSpan S {a * b} (Set.singleton_nonempty (a * b)) =
      idealSpan S {a} (Set.singleton_nonempty a) * idealSpan S {b} (Set.singleton_nonempty b)
    rw [idealSpan_mul_idealSpan_of_duo hS]; simp only [Set.singleton_mul_singleton])

private lemma principalIdealHom_lift_proj {S : Type*} [Semigroup S] (hS : IsDuo S)
    (hcompat : ∀ a b : S, reducedCon S a b → principalIdealHom hS a = principalIdealHom hS b)
    (a : S) :
    Quotient.lift (principalIdealHom hS) hcompat (ReducedQuotient.proj a) =
      principalIdealHom hS a := by rw [ReducedQuotient.proj_def]; rfl

/-- For a duo semigroup `S`, `ReducedQuotient S` is canonically isomorphic to
`principalIdealSubsemigroup S`, sending `proj a` to `idealSpan S {a} _`. -/
noncomputable def reducedQuotientMulEquivPrincipal {S : Type*} [Semigroup S] (hS : IsDuo S) :
    ReducedQuotient S ≃* principalIdealSubsemigroup S where
  toFun := Quotient.lift (principalIdealHom hS) fun a b hab ↦ by
    have hcon : reducedCon S a b := hab
    rw [reducedCon_iff_isAssociated_of_duo hS, isAssociated_iff_idealSpan_eq] at hcon
    exact Subtype.ext hcon
  invFun I :=
    ReducedQuotient.proj (Classical.choose (isPrincipalTwoSidedIdeal_iff.mp
      ((mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo hS).mp I.2)))
  left_inv q := by
    obtain ⟨a, rfl⟩ := ReducedQuotient.proj_surjective q; rw [principalIdealHom_lift_proj]
    have hspec := Classical.choose_spec (isPrincipalTwoSidedIdeal_iff.mp
      ((mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo hS).mp (principalIdealHom hS a).2))
    rw [ReducedQuotient.proj_eq_iff, reducedCon_iff_isAssociated_of_duo hS,
      isAssociated_iff_idealSpan_eq]
    exact hspec.symm
  right_inv I := by
    have hspec := Classical.choose_spec (isPrincipalTwoSidedIdeal_iff.mp
      ((mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo hS).mp I.2))
    rw [principalIdealHom_lift_proj]; exact Subtype.ext hspec.symm
  map_mul' q₁ q₂ := by
    obtain ⟨a, rfl⟩ := ReducedQuotient.proj_surjective q₁
    obtain ⟨b, rfl⟩ := ReducedQuotient.proj_surjective q₂
    rw [← map_mul ReducedQuotient.proj, principalIdealHom_lift_proj, principalIdealHom_lift_proj,
      principalIdealHom_lift_proj]
    exact map_mul (principalIdealHom hS) a b

@[simp, grind =] theorem reducedQuotientMulEquivPrincipal_proj {S : Type*} [Semigroup S]
    (hS : IsDuo S) (a : S) :
    (reducedQuotientMulEquivPrincipal hS (ReducedQuotient.proj a) : IdealSemigroup S) =
      idealSpan S {a} (Set.singleton_nonempty a) :=
  congrArg Subtype.val (principalIdealHom_lift_proj hS _ a)

@[simp, grind =] theorem reducedQuotientMulEquivPrincipal_symm_idealSpan {S : Type*} [Semigroup S]
    (hS : IsDuo S) (a : S)
    (ha : idealSpan S {a} (Set.singleton_nonempty a) ∈ principalIdealSubsemigroup S := by
      rw [principalIdealSubsemigroup_def]
      exact Subsemigroup.subset_closure (isPrincipalTwoSidedIdeal_iff.mpr ⟨a, rfl⟩)) :
    (reducedQuotientMulEquivPrincipal hS).symm
      ⟨idealSpan S {a} (Set.singleton_nonempty a), ha⟩ = ReducedQuotient.proj a :=
  (reducedQuotientMulEquivPrincipal hS).symm_apply_eq.mpr
    (Subtype.ext (reducedQuotientMulEquivPrincipal_proj hS a)).symm

end ReducedQuotientDuo

/-! ### Remark 11 and Example 12 -/

section UnitCancellativeDuo

/-- In a unit-cancellative duo monoid `H`, `IsAssociated a b` iff `b = a * u` for some unit
`u : Hˣ`. -/
theorem isAssociated_iff_exists_unit_right {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) {a b : H} :
    IsAssociated a b ↔ ∃ u : Hˣ, b = a * (u : H) := by
  have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
  rw [isAssociated_iff, semigroupDvd_duo_monoid_iff hH, semigroupDvd_duo_monoid_iff hH]
  constructor
  · rintro ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
    have hcd : a * (c * d) = a := by rw [← mul_assoc, ← hd]
    obtain ⟨u, hu⟩ := (IsUnit.mul_iff.mp (huc.isUnit_of_mul_eq_left a (c * d) hcd)).1
    exact ⟨u, by rw [hu]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨(u : H), rfl⟩, ⟨(u⁻¹ : Hˣ), by rw [mul_assoc, Units.mul_inv, mul_one]⟩⟩

/-- In a unit-cancellative duo monoid `H`, `IsAssociated a b` iff `b = u * a` for some unit
`u : Hˣ`. -/
theorem isAssociated_iff_exists_unit_left {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) {a b : H} :
    IsAssociated a b ↔ ∃ u : Hˣ, b = (u : H) * a := by
  have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
  have dvd_left : ∀ x y : H, SemigroupDvd x y ↔ ∃ w : H, y = w * x := fun x y ↦ by
    rw [semigroupDvd_monoid_iff]
    refine ⟨?_, fun ⟨w, hw⟩ ↦ ⟨w, 1, by rw [mul_one, hw]⟩⟩
    rintro ⟨u, v, rfl⟩; obtain ⟨z, hz⟩ := hH.exists_mul_left x v
    exact ⟨u * z, by rw [mul_assoc, hz, mul_assoc]⟩
  rw [isAssociated_iff, dvd_left a b, dvd_left b a]; constructor
  · rintro ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
    have hdc : (d * c) * a = a := by rw [mul_assoc, ← hd]
    obtain ⟨u, hu⟩ := (IsUnit.mul_iff.mp (huc.isUnit_of_mul_eq_right _ _ hdc)).2
    exact ⟨u, by rw [hu]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨(u : H), rfl⟩, ⟨(u⁻¹ : Hˣ), by rw [← mul_assoc, Units.inv_mul, one_mul]⟩⟩

/-- In a unit-cancellative duo monoid `H`, `a * Hˣ = Hˣ * a` for every `a : H`. -/
theorem mul_units_eq_units_mul_of_unitCancellative_duo {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (a : H) :
    ({a} : Set H) * {u : H | IsUnit u} = {u : H | IsUnit u} * {a} := by
  ext b
  have hL : b ∈ ({a} : Set H) * {u : H | IsUnit u} ↔ ∃ u : Hˣ, b = a * (u : H) := by
    rw [Set.mem_mul]
    exact ⟨fun ⟨a', ha', x, ⟨u, hu⟩, h⟩ ↦ ⟨u, by cases ha'; rw [← h, ← hu]⟩,
      fun ⟨u, hu⟩ ↦ ⟨a, rfl, (u : H), u.isUnit, hu.symm⟩⟩
  have hR : b ∈ {u : H | IsUnit u} * ({a} : Set H) ↔ ∃ u : Hˣ, b = (u : H) * a := by
    rw [Set.mem_mul]
    exact ⟨fun ⟨x, ⟨u, hu⟩, a', ha', h⟩ ↦ ⟨u, by cases ha'; rw [← h, ← hu]⟩,
      fun ⟨u, hu⟩ ↦ ⟨(u : H), u.isUnit, a, rfl, hu.symm⟩⟩
  rw [hL, hR, ← isAssociated_iff_exists_unit_right hH huc,
    isAssociated_iff_exists_unit_left hH huc]

/-- In a unit-cancellative duo monoid `H`, `X * Hˣ = Hˣ * X` for every `X : Set H`. -/
theorem set_mul_units_eq_units_mul_of_unitCancellative_duo {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (X : Set H) :
    X * {u : H | IsUnit u} = {u : H | IsUnit u} * X := by
  ext b; rw [Set.mem_mul, Set.mem_mul]; constructor
  · rintro ⟨a', ha', u, hu, rfl⟩
    have hmem : a' * u ∈ ({a'} : Set H) * {u : H | IsUnit u} := ⟨a', rfl, u, hu, rfl⟩
    rw [mul_units_eq_units_mul_of_unitCancellative_duo hH huc a', Set.mem_mul] at hmem
    rcases hmem with ⟨v, hv, a'', ha'', hveq⟩; cases ha''; exact ⟨v, hv, a', ha', hveq⟩
  · rintro ⟨u, hu, a', ha', rfl⟩
    have hmem : u * a' ∈ {u : H | IsUnit u} * ({a'} : Set H) := ⟨u, hu, a', rfl, rfl⟩
    rw [← mul_units_eq_units_mul_of_unitCancellative_duo hH huc a', Set.mem_mul] at hmem
    rcases hmem with ⟨a'', ha'', v, hv, hveq⟩; cases ha''; exact ⟨a', ha', v, hv, hveq⟩

/-- If `S` is a duo semigroup whose unitization `Unitization S` is reduced and
unit-cancellative, then two elements of `S` are associated iff they are equal. -/
theorem isAssociated_iff_eq_of_reduced_unitCancellative_duo {S : Type*} [Semigroup S]
    (hS : IsDuo S) (hred : IsReducedMonoid (Unitization S))
    (huc : Monoid.IsUnitCancellativeMonoid (Unitization S)) {a b : S} :
    IsAssociated a b ↔ a = b := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h ▸ (isAssociated_equivalence S).refl a⟩
  have habU : IsAssociated (Unitization.coe a) (Unitization.coe b) := by
    rw [isAssociated_iff] at hab ⊢
    exact ⟨semigroupDvd_monoid_iff.mpr (semigroupDvd_iff_unitization.mp hab.1),
      semigroupDvd_monoid_iff.mpr (semigroupDvd_iff_unitization.mp hab.2)⟩
  obtain ⟨u, hu⟩ := (isAssociated_iff_exists_unit_right hS.unitization huc).mp habU
  rw [hred.eq_one_of_isUnit u.isUnit, mul_one, Unitization.coe_inj] at hu; exact hu.symm

/-- If `S` is a duo semigroup whose unitization `Unitization S` is reduced and
unit-cancellative, then `ReducedQuotient.proj` defines an isomorphism `S ≃* ReducedQuotient S`. -/
noncomputable def reducedQuotientMulEquivOfReduced {S : Type*} [Semigroup S]
    (hS : IsDuo S) (hred : IsReducedMonoid (Unitization S))
    (huc : Monoid.IsUnitCancellativeMonoid (Unitization S)) :
    S ≃* ReducedQuotient S :=
  MulEquiv.ofBijective ReducedQuotient.proj
    ⟨fun a b hab ↦ by
      rwa [ReducedQuotient.proj_eq_iff, reducedCon_iff_isAssociated_of_duo hS,
        isAssociated_iff_eq_of_reduced_unitCancellative_duo hS hred huc] at hab,
     ReducedQuotient.proj_surjective⟩

@[simp, grind =] theorem reducedQuotientMulEquivOfReduced_apply {S : Type*} [Semigroup S]
    (hS : IsDuo S) (hred : IsReducedMonoid (Unitization S))
    (huc : Monoid.IsUnitCancellativeMonoid (Unitization S)) (a : S) :
    reducedQuotientMulEquivOfReduced hS hred huc a = ReducedQuotient.proj a := by rfl

/-- The subsemigroup of non-units `H \ Hˣ` of a duo monoid `H` that is not a group. -/
def nonUnitsSubsemigroup (H : Type*) [Monoid H] (hH : IsDuo H)
    (_hne : ∃ x : H, ¬ IsUnit x) : Subsemigroup H where
  carrier := {x : H | ¬ IsUnit x}
  mul_mem' {_ _} ha _ hab :=
    have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
    ha (IsUnit.mul_iff.mp hab).1

theorem nonUnitsSubsemigroup_def (H : Type*) [Monoid H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) :
    (nonUnitsSubsemigroup H hH hne : Set H) = {x : H | ¬ IsUnit x} := by rfl

@[simp, grind =] theorem coe_nonUnitsSubsemigroup (H : Type*) [Monoid H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) :
    (nonUnitsSubsemigroup H hH hne : Set H) = {x : H | ¬ IsUnit x} := by rfl

@[simp, grind =] theorem mem_nonUnitsSubsemigroup_iff {H : Type*} [Monoid H] {hH : IsDuo H}
    {hne : ∃ x : H, ¬ IsUnit x} {x : H} :
    x ∈ nonUnitsSubsemigroup H hH hne ↔ ¬ IsUnit x := by rfl

instance instNonempty_nonUnitsSubsemigroup {H : Type*} [Monoid H] {hH : IsDuo H}
    {hne : ∃ x : H, ¬ IsUnit x} : Nonempty (nonUnitsSubsemigroup H hH hne) :=
  let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩

/-- In a unit-cancellative duo monoid `H`, `a * K = K * a` for every `a : H`, where
`K = {x : H | ¬ IsUnit x}`. -/
theorem mul_nonUnits_eq_nonUnits_mul_of_unitCancellative_duo {H : Type*} [Monoid H]
    (hH : IsDuo H) (huc : Monoid.IsUnitCancellativeMonoid H) (a : H) :
    ({a} : Set H) * {x : H | ¬ IsUnit x} = {x : H | ¬ IsUnit x} * {a} := by
  ext z; rw [Set.mem_mul, Set.mem_mul]; constructor
  · rintro ⟨a', ha', x, hx, hzx⟩; cases ha'
    obtain ⟨y, hy⟩ := hH.exists_mul_left a x
    refine ⟨y, fun hyu ↦ ?_, a, rfl, by rw [← hzx, hy]⟩
    have hmem : y * a ∈ {u : H | IsUnit u} * ({a} : Set H) := ⟨y, hyu, a, rfl, rfl⟩
    rw [← mul_units_eq_units_mul_of_unitCancellative_duo hH huc a, Set.mem_mul] at hmem
    rcases hmem with ⟨a'', ha'', u, ⟨u', hu'⟩, hu⟩; cases ha''; rw [← hu'] at hu
    have hax : a * (x * (u'⁻¹ : Hˣ)) = a := by
      rw [← mul_assoc, hy, ← hu, mul_assoc, Units.mul_inv, mul_one]
    exact hx ((Units.isUnit_mul_units x u'⁻¹).mp (huc.isUnit_of_mul_eq_left _ _ hax))
  · rintro ⟨x, hx, a', ha', hzx⟩; cases ha'
    obtain ⟨y, hy⟩ := hH.exists_mul_right a x
    refine ⟨a, rfl, y, fun hyu ↦ ?_, by rw [← hzx, hy]⟩
    have hmem : a * y ∈ ({a} : Set H) * {u : H | IsUnit u} := ⟨a, rfl, y, hyu, rfl⟩
    rw [mul_units_eq_units_mul_of_unitCancellative_duo hH huc a, Set.mem_mul] at hmem
    rcases hmem with ⟨u, ⟨u', hu'⟩, a'', ha'', hu⟩; cases ha''; rw [← hu'] at hu
    have hxa : ((u'⁻¹ : Hˣ) * x) * a = a := by
      rw [mul_assoc, hy, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    exact hx ((Units.isUnit_units_mul u'⁻¹ x).mp (huc.isUnit_of_mul_eq_right _ _ hxa))

/-- The non-units subsemigroup `K = H \ Hˣ` of a unit-cancellative duo monoid `H` is duo. -/
theorem isDuo_nonUnitsSubsemigroup {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (hne : ∃ x : H, ¬ IsUnit x) :
    IsDuo (nonUnitsSubsemigroup H hH hne) := by
  rw [isDuo_iff]; rintro ⟨a, ha⟩ ⟨b, hb⟩; constructor
  · have hmem : a * b ∈ ({a} : Set H) * {x : H | ¬ IsUnit x} := ⟨a, rfl, b, hb, rfl⟩
    rw [mul_nonUnits_eq_nonUnits_mul_of_unitCancellative_duo hH huc a, Set.mem_mul] at hmem
    rcases hmem with ⟨c, hc, a', ha', hcEq⟩; cases ha'; exact ⟨⟨c, hc⟩, Subtype.ext hcEq.symm⟩
  · have hmem : b * a ∈ {x : H | ¬ IsUnit x} * ({a} : Set H) := ⟨b, hb, a, rfl, rfl⟩
    rw [← mul_nonUnits_eq_nonUnits_mul_of_unitCancellative_duo hH huc a, Set.mem_mul] at hmem
    rcases hmem with ⟨a', ha', d, hd, hdEq⟩; cases ha'; exact ⟨⟨d, hd⟩, Subtype.ext hdEq.symm⟩

/-- The non-units subsemigroup `K = H \ Hˣ` of a unit-cancellative duo monoid `H` has no
two-sided identity. -/
theorem not_exists_isTwoSidedId_nonUnitsSubsemigroup {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (hne : ∃ x : H, ¬ IsUnit x) :
    ¬ ∃ e : nonUnitsSubsemigroup H hH hne, IsTwoSidedId e := by
  rintro ⟨e, he⟩
  have hee : (e : H) * (e : H) = (e : H) := congrArg Subtype.val (isTwoSidedId_iff.mp he e).1
  exact e.2 (huc.isUnit_of_mul_eq_left _ _ hee)

/-- If `H` is cancellative, then `nonUnitsSubsemigroup H hH hne` is cancellative. -/
theorem isCancelMul_nonUnitsSubsemigroup {H : Type*} [Monoid H] [IsCancelMul H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) : IsCancelMul (nonUnitsSubsemigroup H hH hne) :=
  { mul_left_cancel := fun _ _ _ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    mul_right_cancel := fun _ _ _ h ↦ Subtype.ext (mul_right_cancel (congrArg Subtype.val h)) }

private inductive TwoUnitNonCancelMonoid : Type
  | unit : Bool → TwoUnitNonCancelMonoid
  | pos : ℕ+ → TwoUnitNonCancelMonoid

private def twoUnitMul : TwoUnitNonCancelMonoid → TwoUnitNonCancelMonoid → TwoUnitNonCancelMonoid
  | TwoUnitNonCancelMonoid.unit a, TwoUnitNonCancelMonoid.unit b =>
      TwoUnitNonCancelMonoid.unit (a == b)
  | TwoUnitNonCancelMonoid.unit _, TwoUnitNonCancelMonoid.pos n => TwoUnitNonCancelMonoid.pos n
  | TwoUnitNonCancelMonoid.pos n, TwoUnitNonCancelMonoid.unit _ => TwoUnitNonCancelMonoid.pos n
  | TwoUnitNonCancelMonoid.pos n, TwoUnitNonCancelMonoid.pos m =>
      TwoUnitNonCancelMonoid.pos (n + m)

private local instance instMonoidTwoUnitNonCancelMonoid : Monoid TwoUnitNonCancelMonoid where
  mul := twoUnitMul; one := TwoUnitNonCancelMonoid.unit true
  mul_assoc a b c := by
    cases a with
    | unit x => cases b with
      | unit y => cases c with | unit z => cases x <;> cases y <;> cases z <;> rfl | pos _ => rfl
      | pos _ => cases c <;> rfl
    | pos n => cases b with
      | unit _ => cases c <;> rfl
      | pos m => cases c with
        | unit _ => rfl
        | pos k =>
          change TwoUnitNonCancelMonoid.pos (n + m + k) =
            TwoUnitNonCancelMonoid.pos (n + (m + k))
          rw [add_assoc]
  one_mul a := by cases a with | unit x => cases x <;> rfl | pos _ => rfl
  mul_one a := by cases a with | unit x => cases x <;> rfl | pos _ => rfl

private lemma twoUnit_isUnit_iff (x : TwoUnitNonCancelMonoid) :
    IsUnit x ↔ ∃ b : Bool, x = TwoUnitNonCancelMonoid.unit b := by
  constructor
  · rintro ⟨⟨x, v, hv, _⟩, rfl⟩
    cases x with | unit b => exact ⟨b, rfl⟩ | pos _ => cases v <;> cases hv
  · rintro ⟨b, rfl⟩
    cases b
    · exact ⟨⟨TwoUnitNonCancelMonoid.unit false, TwoUnitNonCancelMonoid.unit false, rfl, rfl⟩,
        rfl⟩
    · exact ⟨⟨TwoUnitNonCancelMonoid.unit true, TwoUnitNonCancelMonoid.unit true, rfl, rfl⟩,
        rfl⟩

private lemma twoUnit_list_prod_pos (l : List TwoUnitNonCancelMonoid) (hl : l ≠ [])
    (hnu : ∀ x ∈ l, ¬ IsUnit x) :
    ∃ m : ℕ+, l.prod = TwoUnitNonCancelMonoid.pos m ∧ l.length ≤ (m : ℕ) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    have hx : ∃ r : ℕ+, x = TwoUnitNonCancelMonoid.pos r := by
      cases x with
      | unit b =>
        exact absurd ((twoUnit_isUnit_iff _).mpr ⟨b, rfl⟩) (hnu _ List.mem_cons_self)
      | pos r => exact ⟨r, rfl⟩
    obtain ⟨r, rfl⟩ := hx
    cases xs with
    | nil => exact ⟨r, by simp, r.pos⟩
    | cons y ys =>
      obtain ⟨s, hs, hsl⟩ := ih (List.cons_ne_nil y ys) fun z hz ↦
        hnu z (List.mem_cons_of_mem _ hz)
      refine ⟨r + s, by rw [List.prod_cons, hs]; rfl, ?_⟩
      simp only [List.length_cons] at hsl ⊢; simp only [PNat.add_coe]; have hr := r.pos; omega

/-- There exists a commutative (hence duo), unit-cancellative, strongly Archimedean (hence
Archimedean) monoid `H` with non-empty non-units subsemigroup `K = H \ Hˣ` such that `K` is
cancellative while `H` is not cancellative. -/
theorem exa_more_examples_last_sentence_false :
    ¬ ∀ (H : Type) [Monoid H] (hH : IsDuo H),
      Monoid.IsUnitCancellativeMonoid H → IsStronglyArchimedean H →
        ∀ (hne : ∃ x : H, ¬ IsUnit x),
          (IsCancelMul (nonUnitsSubsemigroup H hH hne) ↔ IsCancelMul H) := by
  intro h
  have hduo : IsDuo TwoUnitNonCancelMonoid := by
    rw [isDuo_iff]; intro a b
    have hcomm : a * b = b * a := by
      cases a with
      | unit x => cases b with | unit y => cases x <;> cases y <;> rfl | pos _ => rfl
      | pos n => cases b with
        | unit _ => rfl
        | pos m =>
          change TwoUnitNonCancelMonoid.pos (n + m) = TwoUnitNonCancelMonoid.pos (m + n)
          rw [add_comm]
    exact ⟨⟨b, hcomm⟩, ⟨b, hcomm.symm⟩⟩
  have huc : Monoid.IsUnitCancellativeMonoid TwoUnitNonCancelMonoid := by
    rw [Monoid.isUnitCancellativeMonoid_iff]
    refine ⟨fun x y hxy ↦ ?_, fun x y hyx ↦ ?_⟩
    · cases y with
      | unit b => exact (twoUnit_isUnit_iff _).mpr ⟨b, rfl⟩
      | pos n =>
        have hn := n.pos
        cases x with
        | unit _ => cases hxy
        | pos m =>
          have hmn := congrArg PNat.val (TwoUnitNonCancelMonoid.pos.inj hxy)
          change (m : ℕ) + n = m at hmn; omega
    · cases y with
      | unit b => exact (twoUnit_isUnit_iff _).mpr ⟨b, rfl⟩
      | pos n =>
        have hn := n.pos
        cases x with
        | unit _ => cases hyx
        | pos m =>
          have hnm := congrArg PNat.val (TwoUnitNonCancelMonoid.pos.inj hyx)
          change (n : ℕ) + m = m at hnm; omega
  have hSA : IsStronglyArchimedean TwoUnitNonCancelMonoid := by
    rw [isStronglyArchimedean_monoid_iff]; intro a
    cases a with
    | unit b =>
      refine ⟨1, fun l hl hnu ↦ ?_⟩
      cases l with
      | nil => cases hl
      | cons x xs =>
        cases xs with
        | nil =>
          cases x with
          | unit c =>
            exact absurd ((twoUnit_isUnit_iff _).mpr ⟨c, rfl⟩) (hnu _ List.mem_cons_self)
          | pos n => exact ⟨1, TwoUnitNonCancelMonoid.pos n, by cases b <;> rfl⟩
        | cons _ _ => simp at hl
    | pos n =>
      refine ⟨n, fun l hl hnu ↦ ?_⟩
      have hlne : l ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hl; exact n.pos.ne hl
      obtain ⟨m, hm, hlen⟩ := twoUnit_list_prod_pos l hlne hnu; rw [hl] at hlen
      rcases lt_or_eq_of_le hlen with hlt | heq
      · refine ⟨1, TwoUnitNonCancelMonoid.pos ⟨(m : ℕ) - (n : ℕ), Nat.sub_pos_of_lt hlt⟩, ?_⟩
        rw [one_mul, hm]
        change TwoUnitNonCancelMonoid.pos m = TwoUnitNonCancelMonoid.pos (n + _)
        congr 1; apply Subtype.ext; change (m : ℕ) = (n : ℕ) + ((m : ℕ) - (n : ℕ)); omega
      · refine ⟨1, 1, ?_⟩; rw [one_mul, mul_one, hm]; congr 1; exact PNat.eq heq.symm
  have hne : ∃ x : TwoUnitNonCancelMonoid, ¬ IsUnit x :=
    ⟨TwoUnitNonCancelMonoid.pos 1, fun hu ↦ by
      obtain ⟨_, hc⟩ := (twoUnit_isUnit_iff _).mp hu; cases hc⟩
  have hKcancel : IsCancelMul (nonUnitsSubsemigroup TwoUnitNonCancelMonoid hduo hne) := by
    have to_pos : ∀ a : nonUnitsSubsemigroup TwoUnitNonCancelMonoid hduo hne,
        ∃ n : ℕ+, (a : TwoUnitNonCancelMonoid) = TwoUnitNonCancelMonoid.pos n :=
      fun ⟨a, ha⟩ ↦ by
        cases a with
        | unit b => exact absurd ((twoUnit_isUnit_iff _).mpr ⟨b, rfl⟩) ha
        | pos n => exact ⟨n, rfl⟩
    refine { mul_left_cancel := fun a b c hab ↦ ?_, mul_right_cancel := fun a b c hab ↦ ?_ }
    · dsimp only at hab
      obtain ⟨n, hn⟩ := to_pos a; obtain ⟨m, hm⟩ := to_pos b; obtain ⟨k, hk⟩ := to_pos c
      have hval : (a : TwoUnitNonCancelMonoid) * b = a * c := congrArg Subtype.val hab
      rw [hn, hm, hk] at hval
      change TwoUnitNonCancelMonoid.pos (n + m) = TwoUnitNonCancelMonoid.pos (n + k) at hval
      exact Subtype.ext (by rw [hm, hk, add_left_cancel (TwoUnitNonCancelMonoid.pos.inj hval)])
    · dsimp only at hab
      obtain ⟨n, hn⟩ := to_pos b; obtain ⟨m, hm⟩ := to_pos a; obtain ⟨k, hk⟩ := to_pos c
      have hval : (b : TwoUnitNonCancelMonoid) * a = c * a := congrArg Subtype.val hab
      rw [hn, hm, hk] at hval
      change TwoUnitNonCancelMonoid.pos (n + m) = TwoUnitNonCancelMonoid.pos (k + m) at hval
      exact Subtype.ext (by rw [hn, hk, add_right_cancel (TwoUnitNonCancelMonoid.pos.inj hval)])
  have hHcancel : IsCancelMul TwoUnitNonCancelMonoid :=
    (h TwoUnitNonCancelMonoid hduo huc hSA hne).mp hKcancel
  have htf : TwoUnitNonCancelMonoid.unit true = TwoUnitNonCancelMonoid.unit false :=
    @mul_left_cancel _ _ hHcancel.toIsLeftCancelMul (TwoUnitNonCancelMonoid.pos 1)
      (TwoUnitNonCancelMonoid.unit true) (TwoUnitNonCancelMonoid.unit false) rfl
  cases htf

/-- In a unit-cancellative duo monoid `H` where units act faithfully on non-units
(`a * u = a → u = 1` for non-units `a`), `nonUnitsSubsemigroup H hH hne` is cancellative iff `H` is
cancellative. -/
theorem isCancelMul_nonUnitsSubsemigroup_iff_of_unitAction {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (hne : ∃ x : H, ¬ IsUnit x)
    (hact : ∀ a : H, ¬ IsUnit a → ∀ u : Hˣ, a * (u : H) = a → u = 1) :
    IsCancelMul (nonUnitsSubsemigroup H hH hne) ↔ IsCancelMul H := by
  have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
  refine ⟨fun hK ↦ ?_, fun hC ↦ @isCancelMul_nonUnitsSubsemigroup H _ hC hH hne⟩
  have cancel_left_mixed : ∀ {a x : H} {u : Hˣ}, ¬ IsUnit x → a * x = a * (u : H) → False := by
    intro a x u hx heq
    have hfix : a * (x * (u⁻¹ : Hˣ)) = a := by
      rw [← mul_assoc, heq, mul_assoc, Units.mul_inv, mul_one]
    exact hx ((Units.isUnit_mul_units x u⁻¹).mp (huc.isUnit_of_mul_eq_left _ _ hfix))
  have cancel_right_mixed : ∀ {a x : H} {u : Hˣ}, ¬ IsUnit x → x * a = (u : H) * a → False := by
    intro a x u hx heq
    have hfix : ((u⁻¹ : Hˣ) * x) * a = a := by
      rw [mul_assoc, heq, ← mul_assoc, Units.inv_mul, one_mul]
    exact hx ((Units.isUnit_units_mul u⁻¹ x).mp (huc.isUnit_of_mul_eq_right _ _ hfix))
  refine { mul_left_cancel := fun a b c hab ↦ ?_, mul_right_cancel := fun a b c hab ↦ ?_ }
  · dsimp only at hab
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      simpa only [Units.inv_mul_cancel_left] using congrArg (((u⁻¹ : Hˣ) : H) * ·) hab
    · by_cases hb : IsUnit b <;> by_cases hc : IsUnit c
      · obtain ⟨u, rfl⟩ := hb; obtain ⟨v, rfl⟩ := hc
        have huv : a * ((u * v⁻¹ : Hˣ) : H) = a := by
          rw [Units.val_mul, ← mul_assoc, hab, mul_assoc, Units.mul_inv, mul_one]
        exact congrArg Units.val (mul_inv_eq_one.mp (hact a ha (u * v⁻¹) huv))
      · obtain ⟨u, rfl⟩ := hb; exact absurd hab.symm (cancel_left_mixed hc)
      · obtain ⟨v, rfl⟩ := hc; exact absurd hab (cancel_left_mixed hb)
      · exact congrArg Subtype.val
          (@mul_left_cancel _ _ hK.toIsLeftCancelMul ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ (Subtype.ext hab))
  · dsimp only at hab
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      simpa only [mul_assoc, Units.mul_inv, mul_one] using congrArg (· * ((u⁻¹ : Hˣ) : H)) hab
    · by_cases hb : IsUnit b <;> by_cases hc : IsUnit c
      · obtain ⟨u, rfl⟩ := hb; obtain ⟨v, rfl⟩ := hc
        have hwa : (((v⁻¹ * u : Hˣ) : H) * a) = a := by
          rw [Units.val_mul, mul_assoc, hab, ← mul_assoc, Units.inv_mul, one_mul]
        have hnuw : ¬ IsUnit (a * ((v⁻¹ * u : Hˣ) : H)) :=
          fun hau ↦ ha ((Units.isUnit_mul_units a (v⁻¹ * u)).mp hau)
        have hmulK : (⟨a * ((v⁻¹ * u : Hˣ) : H), hnuw⟩ : nonUnitsSubsemigroup H hH hne) *
            ⟨a, ha⟩ = ⟨a, ha⟩ * ⟨a, ha⟩ := Subtype.ext (by
          change (a * ((v⁻¹ * u : Hˣ) : H)) * a = a * a; rw [mul_assoc, hwa])
        have haw := congrArg Subtype.val (@mul_right_cancel _ _ hK.toIsRightCancelMul
          ⟨a * ((v⁻¹ * u : Hˣ) : H), hnuw⟩ ⟨a, ha⟩ ⟨a, ha⟩ hmulK)
        exact congrArg Units.val (inv_mul_eq_one.mp (hact a ha (v⁻¹ * u) haw)).symm
      · obtain ⟨u, rfl⟩ := hb; exact absurd hab.symm (cancel_right_mixed hc)
      · obtain ⟨v, rfl⟩ := hc; exact absurd hab (cancel_right_mixed hb)
      · exact congrArg Subtype.val
          (@mul_right_cancel _ _ hK.toIsRightCancelMul ⟨b, hb⟩ ⟨a, ha⟩ ⟨c, hc⟩ (Subtype.ext hab))

/-- When `H` is a reduced unit-cancellative duo monoid with a non-unit,
`nonUnitsSubsemigroup H hH hne` is cancellative iff `H` is cancellative. -/
theorem isCancelMul_nonUnitsSubsemigroup_iff_of_isReducedMonoid {H : Type*} [Monoid H]
    (hH : IsDuo H) (hred : IsReducedMonoid H) (huc : Monoid.IsUnitCancellativeMonoid H)
    (hne : ∃ x : H, ¬ IsUnit x) :
    IsCancelMul (nonUnitsSubsemigroup H hH hne) ↔ IsCancelMul H :=
  isCancelMul_nonUnitsSubsemigroup_iff_of_unitAction hH huc hne fun _ _ u _ ↦
    Units.ext (hred.eq_one_of_isUnit u.isUnit)

/-- If `H` is an Archimedean duo monoid with a non-unit, then `nonUnitsSubsemigroup H hH hne`
is Archimedean. -/
theorem isArchimedean_nonUnitsSubsemigroup {H : Type*} [Monoid H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) (hA : IsArchimedean H) :
    IsArchimedean (nonUnitsSubsemigroup H hH hne) := by
  have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
  rw [isArchimedean_iff]; intro a b _
  obtain ⟨k, u, v, hbk⟩ := (isArchimedean_monoid_iff.mp hA) (a : H) (b : H) b.2
  obtain ⟨w, hw⟩ := hH.exists_mul_right (a : H) u
  have hnu : ¬ IsUnit ((w * v) * (b : H)) := fun h ↦ b.2 (IsUnit.mul_iff.mp h).2
  let c : nonUnitsSubsemigroup H hH hne := ⟨(w * v) * (b : H), hnu⟩
  refine ⟨k + 1, semigroupDvd_iff_unitization.mpr ⟨1, Unitization.coe c, ?_⟩⟩
  rw [one_mul, ← Unitization.coe_mul, Unitization.coe_inj]; apply Subtype.ext
  let emb : nonUnitsSubsemigroup H hH hne →ₙ* H := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have hpp : ((Semigroup.ppow b (k + 1) : nonUnitsSubsemigroup H hH hne) : H) =
      (b : H) ^ ((k : ℕ) + 1) := by
    rw [← PNat.one_coe, ← PNat.add_coe, ← Semigroup.ppow_eq_pow]; exact Semigroup.map_ppow emb b _
  change ((Semigroup.ppow b (k + 1) : nonUnitsSubsemigroup H hH hne) : H) = (a : H) * (c : H)
  rw [hpp, pow_succ, hbk, hw]; dsimp only [c]; simp only [mul_assoc]

private lemma list_coe_lift {S : Type*} [Semigroup S] (l : List (Unitization S))
    (hcoe : ∀ u ∈ l, ∃ s : S, Unitization.coe s = u) :
    ∃ lS : List S, lS.length = l.length ∧ lS.map Unitization.coe = l := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨s, rfl⟩ := hcoe x List.mem_cons_self
    obtain ⟨xsS, hlen, hmap⟩ := ih fun u hu ↦ hcoe u (List.mem_cons_of_mem _ hu)
    exact ⟨s :: xsS, by simp [hlen], by simp [hmap]⟩

private lemma list_coe_prod {S : Type*} [Semigroup S] (lS : List S) (hl : lS ≠ []) :
    ∃ p : S, (lS.map Unitization.coe).prod = Unitization.coe p ∧
      ∀ (H : Type*) [Monoid H] (f : S →ₙ* H), f p = (lS.map f).prod := by
  induction lS with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp, fun _ _ _ ↦ by simp⟩
    | cons y ys =>
      obtain ⟨p, hpU, hpH⟩ := ih (List.cons_ne_nil y ys)
      refine ⟨x * p, ?_, fun H _ f ↦ ?_⟩
      · rw [List.map_cons, List.prod_cons, hpU, Unitization.coe_mul]
      · rw [map_mul, hpH H f]; simp only [List.map_cons, List.prod_cons]

/-- If `H` is a strongly Archimedean duo monoid with a non-unit, then
`nonUnitsSubsemigroup H hH hne` is strongly Archimedean. -/
theorem isStronglyArchimedean_nonUnitsSubsemigroup {H : Type*} [Monoid H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) (hSA : IsStronglyArchimedean H) :
    IsStronglyArchimedean (nonUnitsSubsemigroup H hH hne) := by
  have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
  rw [isStronglyArchimedean_iff]; intro a
  obtain ⟨k, hk⟩ := isStronglyArchimedean_monoid_iff.mp hSA (a : H)
  refine ⟨k + 1, fun l hl hnu ↦ ?_⟩
  have hcoe : ∀ u ∈ l, ∃ s : nonUnitsSubsemigroup H hH hne, Unitization.coe s = u := by
    intro u hu; rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩
    · exact absurd isUnit_one (hnu 1 hu)
    · exact ⟨s, rfl⟩
  have hlen : 0 < l.length := by rw [hl]; simp
  let l_init := l.dropLast; let u_last := l.getLast (List.ne_nil_of_length_pos hlen)
  have hsplit : l = l_init ++ [u_last] := (List.dropLast_append_getLast _).symm
  obtain ⟨lK, hlKlen, hlKmap⟩ := list_coe_lift l_init fun u hu ↦ hcoe u (List.dropLast_subset l hu)
  have hlK_k : lK.length = (k : ℕ) := by
    rw [hlKlen, List.length_dropLast, hl, PNat.add_coe, PNat.one_coe]; omega
  have hlK_ne : lK ≠ [] := by intro h; rw [h, List.length_nil] at hlK_k; exact (k.2).ne hlK_k
  obtain ⟨p, hpU, hpH⟩ := list_coe_prod lK hlK_ne
  obtain ⟨s_last, hs_last⟩ := hcoe u_last (List.getLast_mem _)
  obtain ⟨u, v, huv⟩ := hk (lK.map Subtype.val) (by simpa only [List.length_map] using hlK_k)
    fun b hb ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; exact y.2
  obtain ⟨w, hw⟩ := hH.exists_mul_right (a : H) u
  have hnu_tail : ¬ IsUnit ((w * v) * (s_last : H)) := fun h ↦ s_last.2 (IsUnit.mul_iff.mp h).2
  let tail : nonUnitsSubsemigroup H hH hne := ⟨(w * v) * (s_last : H), hnu_tail⟩
  refine ⟨1, Unitization.coe tail, ?_⟩; rw [one_mul, ← Unitization.coe_mul]
  have hprod_l : l.prod = Unitization.coe (p * s_last) := by
    conv_lhs => rw [hsplit, List.prod_append, List.prod_singleton, ← hlKmap, hpU, ← hs_last,
      ← Unitization.coe_mul]
  rw [hprod_l, Unitization.coe_inj]; apply Subtype.ext
  have hp_eq : (p : H) = (lK.map Subtype.val).prod := hpH H ⟨Subtype.val, fun _ _ ↦ rfl⟩
  change (p : H) * (s_last : H) = (a : H) * ((w * v) * (s_last : H))
  rw [hp_eq, huv, hw]; simp only [mul_assoc]

/-- If `S` has no two-sided identity, then `Unitization S` is a reduced monoid. -/
theorem isReducedMonoid_unitization_of_no_id {S : Type*} [Semigroup S]
    (hno : ¬ ∃ e : S, IsTwoSidedId e) : IsReducedMonoid (Unitization S) := by
  rw [isReducedMonoid_iff]; intro u hu
  rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩
  · rfl
  · exfalso; obtain ⟨v, hv⟩ := hu.exists_right_inv
    rcases Unitization.eq_one_or_exists_coe v with rfl | ⟨t, rfl⟩
    · rw [mul_one] at hv; exact hno ⟨s, Unitization.one_eq_coe_iff.mp hv.symm⟩
    · rw [← Unitization.coe_mul] at hv; exact hno ⟨s * t, Unitization.one_eq_coe_iff.mp hv.symm⟩

/-- If `S` is Archimedean, then `Unitization S` is Archimedean. -/
theorem isArchimedean_unitization {S : Type*} [Semigroup S] (hS : IsArchimedean S) :
    IsArchimedean (Unitization S) := by
  rw [isArchimedean_monoid_iff]; intro a b hb
  rcases Unitization.eq_one_or_exists_coe b with rfl | ⟨b₀, rfl⟩
  · exact absurd isUnit_one hb
  · rcases Unitization.eq_one_or_exists_coe a with rfl | ⟨a₀, rfl⟩
    · exact ⟨1, 1, Unitization.coe b₀, by rw [PNat.one_coe, pow_one, one_mul, one_mul]⟩
    · obtain ⟨k, hk⟩ := isArchimedean_iff.mp hS a₀ b₀ hb
      obtain ⟨u, v, huv⟩ := semigroupDvd_iff_unitization.mp hk
      exact ⟨k, u, v, by rw [← Unitization.coe_ppow, huv]⟩

/-- If `S` is strongly Archimedean, then `Unitization S` is strongly Archimedean. -/
theorem isStronglyArchimedean_unitization {S : Type*} [Semigroup S]
    (hS : IsStronglyArchimedean S) : IsStronglyArchimedean (Unitization S) := by
  rw [isStronglyArchimedean_monoid_iff]; intro a
  rcases Unitization.eq_one_or_exists_coe a with rfl | ⟨a₀, rfl⟩
  · refine ⟨1, fun l hl _ ↦ ?_⟩
    cases l with
    | nil => cases hl
    | cons x xs => cases xs with | nil => exact ⟨x, 1, by simp⟩ | cons _ _ => simp at hl
  · exact isStronglyArchimedean_iff.mp hS a₀

/-- If `S` is a semigroup, then `Unitization S` is cancellative iff `S` is. -/
theorem isCancelMul_unitization_iff {S : Type*} [Semigroup S] :
    IsCancelMul (Unitization S) ↔ IsCancelMul S := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ Unitization.isCancelMul⟩
  exact
    { mul_left_cancel := fun a b c hab ↦ by
        dsimp only at hab
        exact Unitization.coe_injective (mul_left_cancel
          (by rw [← Unitization.coe_mul, ← Unitization.coe_mul, hab]))
      mul_right_cancel := fun a b c hab ↦ by
        dsimp only at hab
        exact Unitization.coe_injective (mul_right_cancel
          (by rw [← Unitization.coe_mul, ← Unitization.coe_mul, hab])) }

/-- `Unitization (nonUnitsSubsemigroup H hH hne)` is duo. -/
theorem isDuo_unitization_nonUnits {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (hne : ∃ x : H, ¬ IsUnit x) :
    IsDuo (Unitization (nonUnitsSubsemigroup H hH hne)) :=
  (isDuo_nonUnitsSubsemigroup hH huc hne).unitization

/-- `Unitization (nonUnitsSubsemigroup H hH hne)` is a reduced monoid. -/
theorem isReducedMonoid_unitization_nonUnits {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (hne : ∃ x : H, ¬ IsUnit x) :
    IsReducedMonoid (Unitization (nonUnitsSubsemigroup H hH hne)) :=
  isReducedMonoid_unitization_of_no_id (not_exists_isTwoSidedId_nonUnitsSubsemigroup hH huc hne)

/-- `Unitization (nonUnitsSubsemigroup H hH hne)` is unit-cancellative. -/
theorem isUnitCancellative_unitization_nonUnits {H : Type*} [Monoid H] (hH : IsDuo H)
    (huc : Monoid.IsUnitCancellativeMonoid H) (hne : ∃ x : H, ¬ IsUnit x) :
    Monoid.IsUnitCancellativeMonoid (Unitization (nonUnitsSubsemigroup H hH hne)) := by
  rw [Monoid.isUnitCancellativeMonoid_iff]
  have hside : ∀ {x y : Unitization (nonUnitsSubsemigroup H hH hne)},
      (x * y = x ∨ y * x = x) → IsUnit y := fun {x y} h ↦ by
    rcases Unitization.eq_one_or_exists_coe y with rfl | ⟨b, rfl⟩
    · exact isUnit_one
    · rcases Unitization.eq_one_or_exists_coe x with rfl | ⟨a, rfl⟩
      · rcases h with h | h
        · rw [one_mul] at h; exact h ▸ isUnit_one
        · rw [mul_one] at h; exact h ▸ isUnit_one
      · rcases h with h | h <;> rw [← Unitization.coe_mul, Unitization.coe_inj] at h
        · exact absurd (huc.isUnit_of_mul_eq_left _ _ (congrArg Subtype.val h)) b.2
        · exact absurd (huc.isUnit_of_mul_eq_right _ _ (congrArg Subtype.val h)) b.2
  exact ⟨fun _ _ h ↦ hside (Or.inl h), fun _ _ h ↦ hside (Or.inr h)⟩

/-- `Unitization (nonUnitsSubsemigroup H hH hne)` is cancellative iff
`nonUnitsSubsemigroup H hH hne` is cancellative. -/
theorem isCancelMul_unitization_nonUnits_iff {H : Type*} [Monoid H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) :
    IsCancelMul (Unitization (nonUnitsSubsemigroup H hH hne)) ↔
      IsCancelMul (nonUnitsSubsemigroup H hH hne) :=
  isCancelMul_unitization_iff

/-- If `H` is cancellative, then `Unitization (nonUnitsSubsemigroup H hH hne)` is cancellative. -/
theorem isCancelMul_unitization_nonUnits {H : Type*} [Monoid H] [IsCancelMul H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) :
    IsCancelMul (Unitization (nonUnitsSubsemigroup H hH hne)) :=
  (isCancelMul_unitization_nonUnits_iff hH hne).mpr (isCancelMul_nonUnitsSubsemigroup hH hne)

/-- If `H` is Archimedean, then `Unitization (nonUnitsSubsemigroup H hH hne)` is Archimedean. -/
theorem isArchimedean_unitization_nonUnits {H : Type*} [Monoid H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) (hA : IsArchimedean H) :
    IsArchimedean (Unitization (nonUnitsSubsemigroup H hH hne)) :=
  isArchimedean_unitization (isArchimedean_nonUnitsSubsemigroup hH hne hA)

/-- If `H` is strongly Archimedean, then `Unitization (nonUnitsSubsemigroup H hH hne)` is
strongly Archimedean. -/
theorem isStronglyArchimedean_unitization_nonUnits {H : Type*} [Monoid H] (hH : IsDuo H)
    (hne : ∃ x : H, ¬ IsUnit x) (hSA : IsStronglyArchimedean H) :
    IsStronglyArchimedean (Unitization (nonUnitsSubsemigroup H hH hne)) :=
  isStronglyArchimedean_unitization (isStronglyArchimedean_nonUnitsSubsemigroup hH hne hSA)

end UnitCancellativeDuo

/-! ### Lemmas 13, 14, and 15: Divisor-Closed Subsemigroups -/

section DivisorClosedSubsemigroups

/-- The image of a divisor-closed subsemigroup under a semigroup isomorphism is
divisor-closed. -/
theorem IsDivisorClosed.map_mulEquiv {M N : Type*} [Semigroup M] [Semigroup N]
    (f : M ≃* N) {H : Subsemigroup M} (hH : IsDivisorClosed M H) :
    IsDivisorClosed N (H.map (f : M →ₙ* N)) := by
  rw [isDivisorClosed_iff]; intro x y hxy hy
  rw [Subsemigroup.mem_map_equiv] at hy ⊢; rw [semigroupDvd_iff_greenJLE] at hxy
  exact isDivisorClosed_iff.mp hH
    (semigroupDvd_iff_greenJLE.mpr ((MulEquiv.greenJLE_iff f.symm).mpr hxy)) hy

/-- `H.map f` is divisor-closed in `N` iff `H` is divisor-closed in `M`. -/
theorem isDivisorClosed_map_mulEquiv_iff {M N : Type*} [Semigroup M] [Semigroup N]
    (f : M ≃* N) (H : Subsemigroup M) :
    IsDivisorClosed N (H.map (f : M →ₙ* N)) ↔ IsDivisorClosed M H := by
  refine ⟨fun hN ↦ ?_, fun hM ↦ hM.map_mulEquiv f⟩
  have hback := hN.map_mulEquiv f.symm
  have hid : (H.map (f : M →ₙ* N)).map (f.symm : N →ₙ* M) = H := by
    ext x; simp only [Subsemigroup.mem_map_equiv, MulEquiv.symm_symm, MulEquiv.symm_apply_apply]
  rwa [hid] at hback

/-- `divisorClosedClosure` commutes with semigroup isomorphisms. -/
theorem divisorClosedClosure_map_mulEquiv {M N : Type*} [Semigroup M] [Semigroup N]
    (f : M ≃* N) (X : Set M) :
    (divisorClosedClosure M X).map (f : M →ₙ* N) = divisorClosedClosure N (f '' X) := by
  apply le_antisymm
  · intro y hy; rw [Subsemigroup.mem_map_equiv] at hy
    have hdc : IsDivisorClosed M ((divisorClosedClosure N (f '' X)).map (f.symm : N →ₙ* M)) :=
      (isDivisorClosed_divisorClosedClosure (f '' X)).map_mulEquiv f.symm
    have hsub : X ⊆ ((divisorClosedClosure N (f '' X)).map (f.symm : N →ₙ* M) : Set M) := by
      intro x hx; change x ∈ (divisorClosedClosure N (f '' X)).map (f.symm : N →ₙ* M)
      rw [Subsemigroup.mem_map_equiv, MulEquiv.symm_symm]
      exact subset_divisorClosedClosure (f '' X) ⟨x, hx, rfl⟩
    have hle := ((divisorClosedClosure_le_iff hdc).mpr hsub) hy
    rw [Subsemigroup.mem_map_equiv, MulEquiv.symm_symm] at hle
    simpa only [MulEquiv.apply_symm_apply] using hle
  · refine (divisorClosedClosure_le_iff
      ((isDivisorClosed_divisorClosedClosure X).map_mulEquiv f)).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Subsemigroup.mem_map_of_mem (f : M →ₙ* N) (subset_divisorClosedClosure X hx)

/-- Iterative step `D_n(X)` in the bottom-up construction of `divisorClosedClosure S X`. -/
def divClosedStep (S : Type*) [Semigroup S] (X : Set S) : ℕ → Set S
  | 0 => X
  | n + 1 =>
    (Subsemigroup.closure {x : S | ∃ y ∈ divClosedStep S X n, SemigroupDvd x y} : Set S)

@[simp, grind =] theorem divClosedStep_zero (S : Type*) [Semigroup S] (X : Set S) :
    divClosedStep S X 0 = X := by rfl

theorem divClosedStep_succ (S : Type*) [Semigroup S] (X : Set S) (n : ℕ) :
    divClosedStep S X (n + 1) =
      (Subsemigroup.closure {x : S | ∃ y ∈ divClosedStep S X n, SemigroupDvd x y} : Set S) := by
  rfl

/-- Each stage `divClosedStep S X n` is contained in `divClosedStep S X (n + 1)`. -/
theorem divClosedStep_subset_succ (S : Type*) [Semigroup S] (X : Set S) (n : ℕ) :
    divClosedStep S X n ⊆ divClosedStep S X (n + 1) := fun x hx ↦
  divClosedStep_succ S X n ▸ Subsemigroup.subset_closure ⟨x, hx, SemigroupDvd.refl x⟩

/-- Monotonicity of `divClosedStep S X` in the step index. -/
theorem divClosedStep_mono (S : Type*) [Semigroup S] (X : Set S) {m n : ℕ} (hmn : m ≤ n) :
    divClosedStep S X m ⊆ divClosedStep S X n := by
  induction n, hmn using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih => exact ih.trans (divClosedStep_subset_succ S X k)

/-- For any subset `X` of a semigroup `S`,
`(divisorClosedClosure S X : Set S) = ⋃ n : ℕ, divClosedStep S X n`. -/
theorem coe_divisorClosedClosure_eq_iUnion {S : Type*} [Semigroup S] (X : Set S) :
    (divisorClosedClosure S X : Set S) = ⋃ n : ℕ, divClosedStep S X n := by
  have hsub_union : ⋃ n : ℕ, divClosedStep S X n ⊆ (divisorClosedClosure S X : Set S) := by
    refine Set.iUnion_subset fun n ↦ ?_
    induction n with
    | zero => rw [divClosedStep_zero]; exact subset_divisorClosedClosure X
    | succ k ih =>
      rw [divClosedStep_succ, SetLike.coe_subset_coe, Subsemigroup.closure_le]
      rintro x ⟨y, hy, hxy⟩
      exact (isDivisorClosed_iff.mp (isDivisorClosed_divisorClosedClosure X)) hxy (ih hy)
  let N : Subsemigroup S :=
    { carrier := ⋃ n : ℕ, divClosedStep S X n
      mul_mem' := by
        rintro a b ha hb; rw [Set.mem_iUnion] at ha hb ⊢
        obtain ⟨i, hi⟩ := ha; obtain ⟨j, hj⟩ := hb; refine ⟨max i j + 1, ?_⟩
        have ha' := divClosedStep_mono S X (Nat.le_trans (le_max_left i j) (Nat.le_succ _)) hi
        have hb' := divClosedStep_mono S X (Nat.le_trans (le_max_right i j) (Nat.le_succ _)) hj
        rw [divClosedStep_succ] at ha' hb' ⊢; exact Subsemigroup.mul_mem _ ha' hb' }
  have hN_dc : IsDivisorClosed S N := by
    rw [isDivisorClosed_iff]; rintro x y hxy hy
    change y ∈ ⋃ n : ℕ, divClosedStep S X n at hy; rw [Set.mem_iUnion] at hy
    obtain ⟨k, hk⟩ := hy; change x ∈ ⋃ n : ℕ, divClosedStep S X n
    refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
    rw [divClosedStep_succ]; exact Subsemigroup.subset_closure ⟨y, hk, hxy⟩
  have hX_sub : X ⊆ (N : Set S) := fun x hx ↦ Set.mem_iUnion.mpr ⟨0, by rwa [divClosedStep_zero]⟩
  exact Set.Subset.antisymm ((divisorClosedClosure_le_iff hN_dc).mpr hX_sub) hsub_union

private lemma principalIdeal_mul_factors_mem {S : Type*} [Semigroup S] [IsCancelMul S]
    (hS : IsDuo S) {I J : IdealSemigroup S} (hIJ : I * J ∈ principalIdealSubsemigroup S) :
    I ∈ principalIdealSubsemigroup S ∧ J ∈ principalIdealSubsemigroup S := by
  have : IsCancelMul (Unitization S) := Unitization.isCancelMul
  obtain ⟨a, ha⟩ := isPrincipalTwoSidedIdeal_iff.mp
    ((mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo hS).mp hIJ)
  have ha_mem : a ∈ I * J := ha ▸ subset_idealSpan (Set.singleton_nonempty a) rfl
  obtain ⟨x, hxI, y, hyJ, hxy⟩ := IdealSemigroup.mem_mul.mp ha_mem
  have hIx : I = idealSpan S {x} (Set.singleton_nonempty x) := by
    refine le_antisymm (fun z hzI ↦ ?_) (idealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr hxI))
    have hzy : z * y ∈ idealSpan S {a} (Set.singleton_nonempty a) :=
      ha ▸ IdealSemigroup.mem_mul.mpr ⟨z, hzI, y, hyJ, rfl⟩
    obtain ⟨b, hb⟩ := (mem_idealSpan_singleton_of_duo_semigroup hS).mp hzy
    obtain ⟨c, hc⟩ := hS.unitization.exists_mul_left (Unitization.coe y) b
    have hcancel : (Unitization.coe z : Unitization S) * Unitization.coe y =
        (Unitization.coe x * c) * Unitization.coe y := by
      rw [← Unitization.coe_mul, hb, ← hxy, Unitization.coe_mul, mul_assoc, hc, mul_assoc]
    exact (mem_idealSpan_singleton_of_duo_semigroup hS).mpr ⟨c, mul_right_cancel hcancel⟩
  have hJy : J = idealSpan S {y} (Set.singleton_nonempty y) := by
    refine le_antisymm (fun w hwJ ↦ ?_) (idealSpan_le_iff.mpr (Set.singleton_subset_iff.mpr hyJ))
    have hxw : x * w ∈ idealSpan S {a} (Set.singleton_nonempty a) :=
      ha ▸ IdealSemigroup.mem_mul.mpr ⟨x, hxI, w, hwJ, rfl⟩
    obtain ⟨b, hb⟩ := (mem_idealSpan_singleton_of_duo_semigroup hS).mp hxw
    have hcancel : (Unitization.coe x : Unitization S) * Unitization.coe w =
        Unitization.coe x * (Unitization.coe y * b) := by
      rw [← Unitization.coe_mul, hb, ← hxy, Unitization.coe_mul, mul_assoc]
    exact (mem_idealSpan_singleton_of_duo_semigroup hS).mpr ⟨b, mul_left_cancel hcancel⟩
  exact ⟨(mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo hS).mpr
      (isPrincipalTwoSidedIdeal_iff.mpr ⟨x, hIx⟩),
    (mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo hS).mpr
      (isPrincipalTwoSidedIdeal_iff.mpr ⟨y, hJy⟩)⟩

/-- If `S` is a cancellative duo semigroup, then `principalIdealSubsemigroup S` is a
divisor-closed subsemigroup of `IdealSemigroup S`. -/
theorem isDivisorClosed_principalIdealSubsemigroup {S : Type*} [Semigroup S] [IsCancelMul S]
    (hS : IsDuo S) : IsDivisorClosed (IdealSemigroup S) (principalIdealSubsemigroup S) := by
  rw [isDivisorClosed_iff]; intro K L hKL hL
  obtain ⟨U, V, hUV⟩ := semigroupDvd_iff_unitization.mp hKL
  rcases Unitization.eq_one_or_exists_coe U with rfl | ⟨H₁, rfl⟩ <;>
    rcases Unitization.eq_one_or_exists_coe V with rfl | ⟨H₂, rfl⟩
  · rw [one_mul, mul_one, Unitization.coe_inj] at hUV; exact hUV ▸ hL
  · rw [one_mul, ← Unitization.coe_mul, Unitization.coe_inj] at hUV
    rw [hUV] at hL; exact (principalIdeal_mul_factors_mem hS hL).1
  · rw [mul_one, ← Unitization.coe_mul, Unitization.coe_inj] at hUV
    rw [hUV] at hL; exact (principalIdeal_mul_factors_mem hS hL).2
  · rw [← Unitization.coe_mul, ← Unitization.coe_mul, Unitization.coe_inj] at hUV
    rw [hUV] at hL
    exact (principalIdeal_mul_factors_mem hS (principalIdeal_mul_factors_mem hS hL).1).2

end DivisorClosedSubsemigroups

end Papers.arxiv_2410_15622
