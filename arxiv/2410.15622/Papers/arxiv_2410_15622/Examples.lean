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
public import PaperLib.RingTheory.PowerSeries.Skew
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Quaternion

/-!
# Examples of Non-Commutative Strongly Archimedean, Cancellative, Duo Monoids

This module formalizes Examples 7(1)–(2) of García-Sánchez and Tringali, *Semigroups of ideals
and isomorphism problems* (`arXiv:2410.15622`), constructing a concrete family of non-commutative
strongly Archimedean, cancellative, duo monoids from right discrete valuation domains and skew
formal power series rings over finite fields under the Frobenius automorphism.

## Main declarations

- `IsRightDiscreteValuationDomain`, `IsNormalizingRightDVD`: right discrete valuation domains and
  the normalizing condition $p R^\times = R^\times p$.
- `isUnit_nonZeroDivisors_iff`, `pow_mul_unit_eq_unit_mul_pow`, `pow_mul_unit_pow_eq`,
  `prod_nonUnits_mem_pow_mul`: coset and non-unit power identities in $R^\bullet$.
- `isStronglyArchimedean_nonZeroDivisors_of_rightDVD`, `isDuo_nonZeroDivisors_of_rightDVD`,
  `isCancelMul_nonZeroDivisors`, `isFGUpToUnits_nonZeroDivisors_of_rightDVD`: $R^\bullet$ is a
  strongly Archimedean, cancellative, duo monoid that is finitely generated up to units.
- `noZeroDivisors_univariateSkewPowerSeries`, `isDomain_univariateSkewPowerSeries`: domain
  structure on skew formal power series `UnivariateSkewPowerSeries f` for injective `f`.
- `skewSeries_C_mul_X`, `isUnit_skewSeries_iff_coeff_zero_ne_zero`, `skewSeries_mul_X_eq`,
  `skewSeries_X_mul_eq`, `isRightDiscreteValuationDomain_skewSeries_X`,
  `isNormalizingRightDVD_skewSeries_X`: $F\llbracket x; \sigma \rrbracket$ is a normalizing right
  discrete valuation domain with uniformizer $x$.
- `isStronglyArchimedean_nonZeroDivisors_skewSeries`, `isDuo_nonZeroDivisors_skewSeries`,
  `isCancelMul_nonZeroDivisors_skewSeries`, `comm_nonZeroDivisors_skewSeries_iff`: structural
  properties and commutativity criterion for $(F\llbracket x; \sigma \rrbracket)^\bullet$.
- `exists_noncomm_stronglyArchimedean_cancel_duo`: concrete non-commutative witness over
  `GaloisField 2 2` with `frobeniusEquiv (GaloisField 2 2) 2`.
- `nonZeroDivisors_eq_iUnion_pow_mul_units_false`,
  `comm_nonZeroDivisors_skewSeries_divisionRing_false`: concrete counterexamples on `ℚ` and
  `Quaternion ℚ` for the omitted hypotheses in Examples 7(1)–(2).

## Source correspondence

- `main.tex` (`arXiv:2410.15622`):
  - Section 1, Examples 7(1):
    `IsRightDiscreteValuationDomain`, `IsNormalizingRightDVD`, `isUnit_nonZeroDivisors_iff`,
    `pow_mul_unit_eq_unit_mul_pow`, `pow_mul_unit_pow_eq`, `prod_nonUnits_mem_pow_mul`,
    `isStronglyArchimedean_nonZeroDivisors_of_rightDVD`, `isDuo_nonZeroDivisors_of_rightDVD`,
    `isCancelMul_nonZeroDivisors`, `nonZeroDivisors_eq_iUnion_pow_mul_units_false`.
  - Section 1, Examples 7(2):
    `skewSeries_C_mul_X`, `noZeroDivisors_univariateSkewPowerSeries`,
    `isDomain_univariateSkewPowerSeries`, `isUnit_skewSeries_iff_coeff_zero_ne_zero`,
    `skewSeries_mul_X_eq`, `skewSeries_X_mul_eq`,
    `isRightDiscreteValuationDomain_skewSeries_X`, `isNormalizingRightDVD_skewSeries_X`,
    `isStronglyArchimedean_nonZeroDivisors_skewSeries`, `isDuo_nonZeroDivisors_skewSeries`,
    `isCancelMul_nonZeroDivisors_skewSeries`, `comm_nonZeroDivisors_skewSeries_iff`,
    `comm_nonZeroDivisors_skewSeries_divisionRing_false`,
    `exists_noncomm_stronglyArchimedean_cancel_duo`.
  - Section 3, line 488: `isFGUpToUnits_nonZeroDivisors_of_rightDVD`,
    `isFGUpToUnits_nonZeroDivisors_skewSeries`.

## Formalization Notes

- In Examples 7(1) (`main.tex:215`), the identity $(p^n R^\times)^k = p^{nk} R^\times$ holds for
  all $n \in \mathbb{N}$ and positive $k \in \mathbb{N}^+$ (`pow_mul_unit_pow_eq`), while for
  $k = 0$ we have $(p^n R^\times)^0 = \{1\} \subseteq R^\times = p^{n \cdot 0} R^\times$
  (`pow_mul_unit_pow_subset`), which is a strict inclusion whenever $R^\times \ne \{1\}$
  (`pow_mul_unit_pow_zero_ne_of_nontrivial_units`).
- In Examples 7(1) (`main.tex:213-215`), $R^\bullet = \bigcup_{n \in \mathbb{N}} p^n R^\times$
  additionally requires $p \ne 0$ (`nonZeroDivisors_eq_iUnion_pow_mul_units_iff`), refuted for
  general normalizing right discrete valuation domains on `ℚ` with `p = 0` in
  `nonZeroDivisors_eq_iUnion_pow_mul_units_false`; in Examples 7(2), $x \ne 0$ holds
  automatically.
- In Examples 7(2) (`main.tex:230`), over a general division ring $F$, commutativity of
  $R^\bullet$ requires both $F$ commutative and $\sigma = \mathrm{id}_F$
  (`comm_nonZeroDivisors_skewSeries_iff_divisionRing`), refuted on `Quaternion ℚ` with
  `σ = RingEquiv.refl _` in `comm_nonZeroDivisors_skewSeries_divisionRing_false`; over a field
  $F$ it reduces to $\sigma = \mathrm{id}_F$ (`comm_nonZeroDivisors_skewSeries_iff`).
-/

public section

namespace Papers.arxiv_2410_15622

open scoped Pointwise

/-! ### Examples 7(1): Right discrete valuation domains -/

section RightDVD

/-- A ring `R` with element `p` is a *right discrete valuation domain* (with uniformizer `p`) if
`R` is a domain, `p` is a non-unit, and every nonzero element `a : R` has the form `p ^ n * u`
for some `n : ℕ` and unit `u : Rˣ`. -/
def IsRightDiscreteValuationDomain (R : Type*) [Ring R] (p : R) : Prop :=
  IsDomain R ∧ ¬ IsUnit p ∧ ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a = p ^ n * (u : R)

theorem isRightDiscreteValuationDomain_def (R : Type*) [Ring R] (p : R) :
    IsRightDiscreteValuationDomain R p =
      (IsDomain R ∧ ¬ IsUnit p ∧ ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a = p ^ n * (u : R)) := by
  rfl

@[simp, grind =]
theorem isRightDiscreteValuationDomain_iff {R : Type*} [Ring R] {p : R} :
    IsRightDiscreteValuationDomain R p ↔
      IsDomain R ∧ ¬ IsUnit p ∧ ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a = p ^ n * (u : R) :=
  Iff.rfl

theorem isRightDiscreteValuationDomain_iff_of_isDomain {R : Type*} [Ring R] [IsDomain R] {p : R} :
    IsRightDiscreteValuationDomain R p ↔
      ¬ IsUnit p ∧ ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a = p ^ n * (u : R) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨‹IsDomain R›, h⟩⟩

/-- A right discrete valuation domain `(R, p)` satisfies the normalizing unit condition
`p * Rˣ = Rˣ * p`. -/
def IsNormalizingRightDVD (R : Type*) [Ring R] (p : R) : Prop :=
  IsRightDiscreteValuationDomain R p ∧
    (fun u : Rˣ ↦ p * (u : R)) '' Set.univ = (fun u : Rˣ ↦ (u : R) * p) '' Set.univ

theorem isNormalizingRightDVD_def (R : Type*) [Ring R] (p : R) :
    IsNormalizingRightDVD R p =
      (IsRightDiscreteValuationDomain R p ∧
        (fun u : Rˣ ↦ p * (u : R)) '' Set.univ = (fun u : Rˣ ↦ (u : R) * p) '' Set.univ) := by
  rfl

theorem isNormalizingRightDVD_iff_range {R : Type*} [Ring R] {p : R} :
    IsNormalizingRightDVD R p ↔
      IsRightDiscreteValuationDomain R p ∧
        Set.range (fun u : Rˣ ↦ p * (u : R)) = Set.range (fun u : Rˣ ↦ (u : R) * p) := by
  simp only [isNormalizingRightDVD_def, Set.image_univ]

theorem isNormalizingRightDVD_iff {R : Type*} [Ring R] {p : R} :
    IsNormalizingRightDVD R p ↔
      IsRightDiscreteValuationDomain R p ∧
        ∀ u : Rˣ, (∃ v : Rˣ, p * (u : R) = (v : R) * p) ∧
          (∃ w : Rˣ, (u : R) * p = p * (w : R)) := by
  rw [isNormalizingRightDVD_iff_range]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h u
    have h1 : p * (u : R) ∈ Set.range (fun v : Rˣ ↦ (v : R) * p) := h ▸ ⟨u, rfl⟩
    have h2 : (u : R) * p ∈ Set.range (fun w : Rˣ ↦ p * (w : R)) := h.symm ▸ ⟨u, rfl⟩
    rcases h1 with ⟨v, hv⟩
    rcases h2 with ⟨w, hw⟩
    exact ⟨⟨v, hv.symm⟩, ⟨w, hw.symm⟩⟩
  · intro h
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := (h u).1
      exact ⟨v, hv.symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := (h u).2
      exact ⟨w, hw.symm⟩

section Properties

variable {R : Type*} [Ring R]

/-- The units of `nonZeroDivisors R` correspond precisely to the units of `R`. -/
theorem isUnit_nonZeroDivisors_iff {x : nonZeroDivisors R} :
    IsUnit x ↔ IsUnit (x : R) := by
  constructor
  · intro hx
    exact hx.map (nonZeroDivisors R).subtype
  · rintro ⟨u, hu⟩
    refine ⟨⟨⟨(u : R), u.isUnit.mem_nonZeroDivisors⟩,
      ⟨((u⁻¹ : Rˣ) : R), u⁻¹.isUnit.mem_nonZeroDivisors⟩, ?_, ?_⟩, ?_⟩
    · ext; exact u.mul_inv
    · ext; exact u.inv_mul
    · ext; exact hu

private theorem unitSubmonoid_mul_self :
    (IsUnit.submonoid R : Set R) * (IsUnit.submonoid R : Set R) =
      (IsUnit.submonoid R : Set R) := by
  ext x
  simp only [Set.mem_mul, SetLike.mem_coe, IsUnit.mem_submonoid_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ha.mul hb
  · intro hx
    exact ⟨x, hx, 1, isUnit_one, mul_one x⟩

/-- At `k = 0`, `({p ^ n} * Rˣ) ^ 0 ≠ {p ^ (n * 0)} * Rˣ` whenever `Rˣ` is nontrivial. -/
theorem pow_mul_unit_pow_zero_ne_of_nontrivial_units {p : R} (hR : ¬ Subsingleton Rˣ) (n : ℕ) :
    (({p ^ n} : Set R) * (IsUnit.submonoid R : Set R)) ^ 0 ≠
      ({p ^ (n * 0)} : Set R) * (IsUnit.submonoid R : Set R) := by
  intro heq
  rw [pow_zero, Nat.mul_zero, pow_zero, Set.singleton_one, one_mul] at heq
  apply hR
  refine ⟨fun u v ↦ ?_⟩
  have hu : (u : R) ∈ (1 : Set R) := heq ▸ SetLike.mem_coe.mpr u.isUnit
  have hv : (v : R) ∈ (1 : Set R) := heq ▸ SetLike.mem_coe.mpr v.isUnit
  exact Units.ext ((Set.mem_one.mp hu).trans (Set.mem_one.mp hv).symm)

private theorem pow_mul_unit_eq_unit_mul_pow_aux {p : R} (hp : IsNormalizingRightDVD R p) :
    ∀ (n : ℕ) (u : Rˣ),
      (∃ v : Rˣ, p ^ n * (u : R) = (v : R) * p ^ n) ∧
        (∃ w : Rˣ, (u : R) * p ^ n = p ^ n * (w : R)) := by
  have h1 := (isNormalizingRightDVD_iff.mp hp).2
  intro n
  induction n with
  | zero =>
    intro u
    exact ⟨⟨u, by simp⟩, ⟨u, by simp⟩⟩
  | succ n ih =>
    intro u
    constructor
    · obtain ⟨v₁, hv₁⟩ := (h1 u).1
      obtain ⟨v₂, hv₂⟩ := (ih v₁).1
      refine ⟨v₂, ?_⟩
      calc
        p ^ (n + 1) * (u : R) = p ^ n * (p * (u : R)) := by rw [pow_succ, mul_assoc]
        _ = p ^ n * ((v₁ : R) * p) := by rw [hv₁]
        _ = (p ^ n * (v₁ : R)) * p := by rw [mul_assoc]
        _ = ((v₂ : R) * p ^ n) * p := by rw [hv₂]
        _ = (v₂ : R) * p ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
    · obtain ⟨w₁, hw₁⟩ := (h1 u).2
      obtain ⟨w₂, hw₂⟩ := (ih w₁).2
      refine ⟨w₂, ?_⟩
      calc
        (u : R) * p ^ (n + 1) = (u : R) * (p * p ^ n) := by rw [pow_succ']
        _ = ((u : R) * p) * p ^ n := by rw [← mul_assoc]
        _ = (p * (w₁ : R)) * p ^ n := by rw [hw₁]
        _ = p * ((w₁ : R) * p ^ n) := by rw [mul_assoc]
        _ = p * (p ^ n * (w₂ : R)) := by rw [hw₂]
        _ = p ^ (n + 1) * (w₂ : R) := by rw [← mul_assoc, ← pow_succ']

/-- For a normalizing right discrete valuation domain `(R, p)` and any `n : ℕ`,
`p ^ n * Rˣ = Rˣ * p ^ n` elementwise. -/
theorem pow_mul_unit_eq_unit_mul_pow_units {p : R} (hp : IsNormalizingRightDVD R p)
    (n : ℕ) (u : Rˣ) :
    (∃ v : Rˣ, p ^ n * (u : R) = (v : R) * p ^ n) ∧
      (∃ w : Rˣ, (u : R) * p ^ n = p ^ n * (w : R)) :=
  pow_mul_unit_eq_unit_mul_pow_aux hp n u

/-- For a normalizing right discrete valuation domain `(R, p)` and any `n : ℕ`,
`{p ^ n} * Rˣ = Rˣ * {p ^ n}` as subsets of `R`. -/
theorem pow_mul_unit_eq_unit_mul_pow {p : R} (hp : IsNormalizingRightDVD R p) (n : ℕ) :
    ({p ^ n} : Set R) * (IsUnit.submonoid R : Set R) =
      (IsUnit.submonoid R : Set R) * ({p ^ n} : Set R) := by
  ext x
  simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe, IsUnit.mem_submonoid_iff]
  constructor
  · rintro ⟨a, rfl, b, ⟨u, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := (pow_mul_unit_eq_unit_mul_pow_units hp n u).1
    exact ⟨(v : R), v.isUnit, p ^ n, rfl, hv.symm⟩
  · rintro ⟨a, ⟨u, rfl⟩, b, rfl, rfl⟩
    obtain ⟨w, hw⟩ := (pow_mul_unit_eq_unit_mul_pow_units hp n u).2
    exact ⟨p ^ n, rfl, (w : R), w.isUnit, hw.symm⟩

/-- For any right discrete valuation domain `(R, p)`, every non-zero-divisor belongs to
`⋃ n, {p ^ n} * Rˣ`. -/
theorem nonZeroDivisors_subset_iUnion_pow_mul_units {p : R}
    (hp : IsRightDiscreteValuationDomain R p) :
    (nonZeroDivisors R : Set R) ⊆
      ⋃ n : ℕ, ({p ^ n} : Set R) * (IsUnit.submonoid R : Set R) := by
  have _ : IsDomain R := hp.1
  intro a ha
  have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  obtain ⟨n, u, rfl⟩ := hp.2.2 a ha0
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_mul.mpr ⟨p ^ n, rfl, (u : R),
    SetLike.mem_coe.mpr u.isUnit, rfl⟩⟩

/-- When `p ≠ 0`, `R^\bullet = ⋃ n, p ^ n * Rˣ` (and conversely this set equality forces
`p ≠ 0`). -/
theorem nonZeroDivisors_eq_iUnion_pow_mul_units_iff {p : R}
    (hp : IsRightDiscreteValuationDomain R p) :
    (nonZeroDivisors R : Set R) =
      (⋃ n : ℕ, ({p ^ n} : Set R) * (IsUnit.submonoid R : Set R)) ↔ p ≠ 0 := by
  have _ : IsDomain R := hp.1
  constructor
  · intro h h0
    have hmem : (0 : R) ∈ (⋃ n : ℕ, ({p ^ n} : Set R) * (IsUnit.submonoid R : Set R)) := by
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_mul.mpr ⟨p ^ 1, rfl, 1, ?_, ?_⟩⟩
      · exact SetLike.mem_coe.mpr isUnit_one
      · rw [pow_one, h0, zero_mul]
    rw [← h] at hmem
    exact zero_notMem_nonZeroDivisors hmem
  · intro hp0
    refine Set.Subset.antisymm (nonZeroDivisors_subset_iUnion_pow_mul_units hp) ?_
    intro x hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨n, a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have hb0 : b ≠ 0 := (SetLike.mem_coe.mp hb).ne_zero
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (pow_ne_zero n hp0) hb0)

/-- When `p ≠ 0`, `R^\bullet = ⋃ n, p ^ n * Rˣ`. -/
theorem nonZeroDivisors_eq_iUnion_pow_mul_units {p : R}
    (hp : IsRightDiscreteValuationDomain R p) (hp0 : p ≠ 0) :
    (nonZeroDivisors R : Set R) =
      ⋃ n : ℕ, ({p ^ n} : Set R) * (IsUnit.submonoid R : Set R) :=
  (nonZeroDivisors_eq_iUnion_pow_mul_units_iff hp).mpr hp0

/-- For `p = 0` in `ℚ`, `(ℚ, 0)` is a normalizing right discrete valuation domain while
`nonZeroDivisors ℚ` does not equal `⋃ n : ℕ, {0 ^ n} * (IsUnit.submonoid ℚ : Set ℚ)`. -/
theorem nonZeroDivisors_eq_iUnion_pow_mul_units_false :
    ¬ ∀ (R : Type) [Ring R] (p : R), IsNormalizingRightDVD R p →
      (nonZeroDivisors R : Set R) =
        ⋃ n : ℕ, ({p ^ n} : Set R) * (IsUnit.submonoid R : Set R) := by
  intro h
  have h0 : IsRightDiscreteValuationDomain ℚ (0 : ℚ) :=
    ⟨inferInstance, not_isUnit_zero, fun a ha ↦ ⟨0, Units.mk0 a ha, by simp⟩⟩
  have hnorm : IsNormalizingRightDVD ℚ (0 : ℚ) := by
    rw [isNormalizingRightDVD_iff]
    refine ⟨h0, fun u ↦ ⟨⟨u, by simp⟩, ⟨u, by simp⟩⟩⟩
  have heq := h ℚ 0 hnorm
  exact (nonZeroDivisors_eq_iUnion_pow_mul_units_iff h0).mp heq rfl

/-- For all `n : ℕ` and positive `k : ℕ`, `({p ^ n} * Rˣ) ^ k = {p ^ (n * k)} * Rˣ`. -/
theorem pow_mul_unit_pow_eq {p : R} (hp : IsNormalizingRightDVD R p) (n : ℕ)
    {k : ℕ} (hk : 0 < k) :
    (({p ^ n} : Set R) * (IsUnit.submonoid R : Set R)) ^ k =
      ({p ^ (n * k)} : Set R) * (IsUnit.submonoid R : Set R) := by
  induction k, hk using Nat.le_induction with
  | base => simp only [pow_one, Nat.mul_one]
  | succ k _ ih =>
    rw [pow_succ, ih, mul_assoc, ← mul_assoc (IsUnit.submonoid R : Set R),
      ← pow_mul_unit_eq_unit_mul_pow hp n, mul_assoc ({p ^ n} : Set R),
      unitSubmonoid_mul_self, ← mul_assoc, Set.singleton_mul_singleton,
      ← pow_add, Nat.mul_succ]

/-- For all `n, k : ℕ`, `({p ^ n} * Rˣ) ^ k ⊆ {p ^ (n * k)} * Rˣ`. -/
theorem pow_mul_unit_pow_subset {p : R} (hp : IsNormalizingRightDVD R p) (n k : ℕ) :
    (({p ^ n} : Set R) * (IsUnit.submonoid R : Set R)) ^ k ⊆
      ({p ^ (n * k)} : Set R) * (IsUnit.submonoid R : Set R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro x hx
    rw [pow_zero, Set.mem_one] at hx
    subst hx
    rw [Nat.mul_zero, pow_zero]
    exact Set.mem_mul.mpr ⟨1, rfl, 1, SetLike.mem_coe.mpr isUnit_one, one_mul 1⟩
  · exact (pow_mul_unit_pow_eq hp n hk).subset

private lemma mem_nonZeroDivisors_of_mul_right_mem [IsDomain R] {a b : R}
    (hab : a * b ∈ nonZeroDivisors R) : b ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_of_ne_zero fun hb ↦ ?_
  have hab0 : a * b = 0 := by rw [hb, mul_zero]
  exact nonZeroDivisors.ne_zero hab hab0

private lemma prod_nonUnits_mem_pow_length_mul {p : R} (hp : IsNormalizingRightDVD R p) :
    ∀ l : List (nonZeroDivisors R), (∀ x ∈ l, ¬ IsUnit x) →
      ∃ y : nonZeroDivisors R, (l.prod : R) = p ^ l.length * (y : R) := by
  have _ : IsDomain R := hp.1.1
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨1, by simp⟩
  | cons x xs ih =>
    intro hnu
    have hxnu : ¬ IsUnit x := hnu x List.mem_cons_self
    have hxsnu : ∀ z ∈ xs, ¬ IsUnit z := fun z hz ↦ hnu z (List.mem_cons_of_mem x hz)
    obtain ⟨y, hy⟩ := ih hxsnu
    have hx0 : (x : R) ≠ 0 := nonZeroDivisors.coe_ne_zero x
    obtain ⟨m, u, hxu⟩ := hp.1.2.2 (x : R) hx0
    cases m with
    | zero =>
      rw [pow_zero, one_mul] at hxu
      exact False.elim (hxnu (isUnit_nonZeroDivisors_iff.mpr ⟨u, hxu.symm⟩))
    | succ m =>
      obtain ⟨w, hw⟩ := (pow_mul_unit_eq_unit_mul_pow_units hp xs.length u).2
      let rhs : R := p ^ m * ((w : R) * (y : R))
      have hprod : ((x :: xs).prod : R) = p ^ (xs.length + 1) * rhs := by
        calc
          ((x :: xs).prod : R) = (x : R) * (xs.prod : R) := by simp
          _ = (p ^ (m + 1) * (u : R)) * (p ^ xs.length * (y : R)) := by rw [hxu, hy]
          _ = p ^ (m + 1) * ((u : R) * p ^ xs.length) * (y : R) := by simp only [mul_assoc]
          _ = p ^ (m + 1) * (p ^ xs.length * (w : R)) * (y : R) := by rw [hw]
          _ = (p ^ (m + 1) * p ^ xs.length) * ((w : R) * (y : R)) := by simp only [mul_assoc]
          _ = p ^ (xs.length + 1) * (p ^ m * ((w : R) * (y : R))) := by
            rw [← pow_add, show m + 1 + xs.length = (xs.length + 1) + m by omega, pow_add,
              mul_assoc]
      have hrhs : rhs ∈ nonZeroDivisors R :=
        mem_nonZeroDivisors_of_mul_right_mem (a := p ^ (xs.length + 1))
          (hprod ▸ (x :: xs).prod.prop)
      exact ⟨⟨rhs, hrhs⟩, by simpa only [List.length_cons] using hprod⟩

/-- For any normalizing right discrete valuation domain `(R, p)` and any `n : ℕ`, the product of
`n + 1` non-units in `nonZeroDivisors R` lies in `p ^ n * nonZeroDivisors R`. -/
theorem prod_nonUnits_mem_pow_mul {p : R} (hp : IsNormalizingRightDVD R p) (n : ℕ)
    (l : List (nonZeroDivisors R)) (hl : l.length = n + 1) (hnu : ∀ x ∈ l, ¬ IsUnit x) :
    ∃ y : nonZeroDivisors R, (l.prod : R) = p ^ n * (y : R) := by
  have _ : IsDomain R := hp.1.1
  obtain ⟨y, hy⟩ := prod_nonUnits_mem_pow_length_mul hp l hnu
  rw [hl, pow_succ, mul_assoc] at hy
  have hpy : p * (y : R) ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_of_mul_right_mem (a := p ^ n) ?_
    rw [← hy]
    exact l.prod.prop
  exact ⟨⟨p * (y : R), hpy⟩, hy⟩

/-- The monoid `nonZeroDivisors R` of nonzero elements of a normalizing right discrete valuation
domain is strongly Archimedean. -/
theorem isStronglyArchimedean_nonZeroDivisors_of_rightDVD {p : R}
    (hp : IsNormalizingRightDVD R p) : IsStronglyArchimedean (nonZeroDivisors R) := by
  have _ : IsDomain R := hp.1.1
  rw [isStronglyArchimedean_monoid_iff]
  intro a
  obtain ⟨n, u, ha⟩ := hp.1.2.2 (a : R) (nonZeroDivisors.coe_ne_zero a)
  refine ⟨⟨n + 1, Nat.succ_pos n⟩, fun l hl hnu ↦ ?_⟩
  obtain ⟨y, hy⟩ := prod_nonUnits_mem_pow_mul hp n l hl hnu
  let uInv : nonZeroDivisors R := ⟨((u⁻¹ : Rˣ) : R), u⁻¹.isUnit.mem_nonZeroDivisors⟩
  refine ⟨1, uInv * y, Subtype.ext ?_⟩
  calc
    (l.prod : R) = p ^ n * (y : R) := hy
    _ = (p ^ n * ((u : R) * ((u⁻¹ : Rˣ) : R))) * (y : R) := by simp
    _ = 1 * (a : R) * (uInv * y : nonZeroDivisors R) := by
      rw [one_mul, Submonoid.coe_mul, ha]
      simp only [uInv, mul_assoc]

/-- The monoid `nonZeroDivisors R` of nonzero elements of a normalizing right discrete valuation
domain is duo. -/
theorem isDuo_nonZeroDivisors_of_rightDVD {p : R} (hp : IsNormalizingRightDVD R p) :
    IsDuo (nonZeroDivisors R) := by
  have _ : IsDomain R := hp.1.1
  rw [isDuo_iff]
  intro a b
  obtain ⟨m, u, ha⟩ := hp.1.2.2 (a : R) (nonZeroDivisors.coe_ne_zero a)
  obtain ⟨n, v, hb⟩ := hp.1.2.2 (b : R) (nonZeroDivisors.coe_ne_zero b)
  obtain ⟨w, hw⟩ := (pow_mul_unit_eq_unit_mul_pow_units hp n u).2
  obtain ⟨z, hz⟩ := (pow_mul_unit_eq_unit_mul_pow_units hp (m + n) (w * v)).1
  obtain ⟨u', hu'⟩ := (pow_mul_unit_eq_unit_mul_pow_units hp m u).1
  obtain ⟨v', hv'⟩ := (pow_mul_unit_eq_unit_mul_pow_units hp m v).2
  have hc_eq : ((z : R) * p ^ n * ((u'⁻¹ : Rˣ) : R)) * (a : R) =
      (a * b : nonZeroDivisors R) := by
    calc
      ((z : R) * p ^ n * ((u'⁻¹ : Rˣ) : R)) * (a : R)
          = (z : R) * p ^ n * (((u'⁻¹ : Rˣ) : R) * ((u' : R) * p ^ m)) := by
            rw [ha, hu', mul_assoc]
      _ = (z : R) * (p ^ n * p ^ m) := by
            simp only [← mul_assoc, Units.inv_mul, mul_one]
      _ = (z : R) * p ^ (m + n) := by rw [← pow_add, add_comm]
      _ = p ^ (m + n) * ((w * v : Rˣ) : R) := hz.symm
      _ = (p ^ m * p ^ n) * ((w : R) * (v : R)) := by rw [pow_add, Units.val_mul]
      _ = p ^ m * (p ^ n * (w : R)) * (v : R) := by simp only [mul_assoc]
      _ = p ^ m * ((u : R) * p ^ n) * (v : R) := by rw [hw]
      _ = (p ^ m * (u : R)) * (p ^ n * (v : R)) := by simp only [mul_assoc]
      _ = (a * b : nonZeroDivisors R) := by rw [← ha, ← hb, Submonoid.coe_mul]
  have hc_nzd : (z : R) * p ^ n * ((u'⁻¹ : Rˣ) : R) ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    rw [h0, zero_mul] at hc_eq
    exact nonZeroDivisors.coe_ne_zero (a * b) hc_eq.symm
  have hd_eq : (a : R) * (((u⁻¹ : Rˣ) : R) * p ^ n * ((v' * u : Rˣ) : R)) =
      (b * a : nonZeroDivisors R) := by
    calc
      (a : R) * (((u⁻¹ : Rˣ) : R) * p ^ n * ((v' * u : Rˣ) : R))
          = (p ^ m * (u : R)) * (((u⁻¹ : Rˣ) : R) * p ^ n * ((v' : R) * (u : R))) := by
            rw [ha, Units.val_mul]
      _ = p ^ m * ((u : R) * ((u⁻¹ : Rˣ) : R)) * (p ^ n * (v' : R)) * (u : R) := by
            simp only [mul_assoc]
      _ = p ^ n * (p ^ m * (v' : R)) * (u : R) := by
            rw [Units.mul_inv, mul_one, ← mul_assoc, ← mul_assoc, ← pow_add, add_comm, pow_add,
              mul_assoc]
      _ = p ^ n * ((v : R) * p ^ m) * (u : R) := by rw [← hv']
      _ = (p ^ n * (v : R)) * (p ^ m * (u : R)) := by simp only [mul_assoc]
      _ = (b * a : nonZeroDivisors R) := by rw [← hb, ← ha, Submonoid.coe_mul]
  have hd_nzd : ((u⁻¹ : Rˣ) : R) * p ^ n * ((v' * u : Rˣ) : R) ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_of_mul_right_mem (a := (a : R)) ?_
    rw [hd_eq]
    exact (b * a).prop
  exact ⟨⟨⟨_, hc_nzd⟩, Subtype.ext hc_eq.symm⟩, ⟨⟨_, hd_nzd⟩, Subtype.ext hd_eq.symm⟩⟩

/-- The monoid `nonZeroDivisors R` of a right discrete valuation domain `(R, p)` is finitely
generated up to units. -/
theorem isFGUpToUnits_nonZeroDivisors_of_rightDVD {p : R}
    (hp : IsRightDiscreteValuationDomain R p) : IsFGUpToUnits (nonZeroDivisors R) := by
  classical
  have _ : IsDomain R := hp.1
  rw [isFGUpToUnits_iff]
  by_cases hp0 : p = 0
  · refine ⟨{1}, fun x ↦ ?_⟩
    obtain ⟨n, u, hx⟩ := hp.2.2 (x : R) (nonZeroDivisors.coe_ne_zero x)
    cases n with
    | zero =>
      rw [pow_zero, one_mul] at hx
      let ux : (nonZeroDivisors R)ˣ := unitsNonZeroDivisorsEquiv.symm u
      refine ⟨[x], fun y hy ↦ ?_, List.prod_singleton⟩
      rw [List.mem_singleton.mp hy]
      refine ⟨ux, 1, 1, Finset.mem_singleton_self 1, Subtype.ext ?_⟩
      simp [ux, hx]
    | succ n =>
      rw [hp0, zero_pow (Nat.succ_ne_zero n), zero_mul] at hx
      exact False.elim (nonZeroDivisors.coe_ne_zero x hx)
  · have hp_nzd : p ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hp0
    let pNzd : nonZeroDivisors R := ⟨p, hp_nzd⟩
    refine ⟨{1, pNzd}, fun x ↦ ?_⟩
    obtain ⟨n, u, hx⟩ := hp.2.2 (x : R) (nonZeroDivisors.coe_ne_zero x)
    let ux : (nonZeroDivisors R)ˣ := unitsNonZeroDivisorsEquiv.symm u
    cases n with
    | zero =>
      rw [pow_zero, one_mul] at hx
      refine ⟨[x], fun y hy ↦ ?_, List.prod_singleton⟩
      rw [List.mem_singleton.mp hy]
      refine ⟨ux, 1, 1, Finset.mem_insert_self 1 {pNzd}, Subtype.ext ?_⟩
      simp [ux, hx]
    | succ n =>
      refine ⟨List.replicate n pNzd ++ [pNzd * (ux : nonZeroDivisors R)], fun y hy ↦ ?_, ?_⟩
      · rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
        rcases hy with ⟨_, rfl⟩ | rfl
        · exact ⟨1, 1, pNzd, Finset.mem_insert_of_mem (Finset.mem_singleton_self pNzd), by simp⟩
        · exact ⟨1, ux, pNzd, Finset.mem_insert_of_mem (Finset.mem_singleton_self pNzd), by simp⟩
      · ext
        simp only [List.prod_append, List.prod_replicate, List.prod_singleton,
          Submonoid.coe_mul, SubmonoidClass.coe_pow, pNzd, ux]
        change p ^ n * (p * (u : R)) = (x : R)
        rw [← mul_assoc, ← pow_succ, ← hx]

end Properties

/-- The monoid `nonZeroDivisors R` of nonzero elements of any domain `R` is cancellative. -/
theorem isCancelMul_nonZeroDivisors (R : Type*) [Ring R] [IsDomain R] :
    IsCancelMul (nonZeroDivisors R) :=
  ⟨⟩

end RightDVD

/-! ### Examples 7(2): Skew formal power series rings and finite-field witness -/

section SkewPowerSeries

private lemma iterate_ringHom_map_zero {A : Type*} [Ring A] (f : A →+* A) (n : ℕ) :
    f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zero]

/-- If `A` has no zero divisors and `f : A →+* A` is injective, then
`UnivariateSkewPowerSeries f` has no zero divisors. -/
theorem noZeroDivisors_univariateSkewPowerSeries {A : Type*} [Ring A] [NoZeroDivisors A]
    {f : A →+* A} (hf : Function.Injective f) :
    NoZeroDivisors (UnivariateSkewPowerSeries f) := by
  classical
  refine ⟨fun {p q} hpq ↦ ?_⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨hp, hq⟩
  have hpe : ∃ n : ℕ, p.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (UnivariateSkewPowerSeries.ext h)
  have hqe : ∃ n : ℕ, q.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (UnivariateSkewPowerSeries.ext h)
  let m : ℕ := Nat.find hpe
  let n : ℕ := Nat.find hqe
  have hm : p.coeff m ≠ 0 := Nat.find_spec hpe
  have hn : q.coeff n ≠ 0 := Nat.find_spec hqe
  have hm_lt : ∀ i < m, p.coeff i = 0 := fun i hi ↦ not_not.mp (Nat.find_min hpe hi)
  have hn_lt : ∀ j < n, q.coeff j = 0 := fun j hj ↦ not_not.mp (Nat.find_min hqe hj)
  have hcoeff : (p * q).coeff (m + n) = p.coeff m * f^[m] (q.coeff n) := by
    rw [UnivariateSkewPowerSeries.coeff_mul, Finset.sum_eq_single (m, n)]
    · intro ij hij hne_ij
      rw [Finset.mem_antidiagonal] at hij
      rcases lt_trichotomy ij.1 m with hlt | heq | hgt
      · simp [hm_lt ij.1 hlt]
      · have hij2 : ij.2 ≠ n := fun h2 ↦ hne_ij (Prod.ext heq h2)
        omega
      · have hj : ij.2 < n := by omega
        rw [hn_lt ij.2 hj, iterate_ringHom_map_zero, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))
  have hfn : f^[m] (q.coeff n) ≠ 0 := by
    intro h0
    apply hn
    apply hf.iterate m
    rw [h0, iterate_ringHom_map_zero]
  have hnz : p.coeff m * f^[m] (q.coeff n) ≠ 0 := mul_ne_zero hm hfn
  rw [← hcoeff, hpq, UnivariateSkewPowerSeries.coeff_zero] at hnz
  exact hnz rfl

/-- If `A` is a domain and `f : A →+* A` is injective, then `UnivariateSkewPowerSeries f` is a
domain. -/
theorem isDomain_univariateSkewPowerSeries {A : Type*} [Ring A] [IsDomain A]
    {f : A →+* A} (hf : Function.Injective f) :
    IsDomain (UnivariateSkewPowerSeries f) := by
  have _ : NoZeroDivisors (UnivariateSkewPowerSeries f) :=
    noZeroDivisors_univariateSkewPowerSeries hf
  exact NoZeroDivisors.to_isDomain (UnivariateSkewPowerSeries f)

section DivisionRingBase

open UnivariateSkewPowerSeries

variable {F : Type*} [DivisionRing F]

/-- Over a division ring `F`, a skew power series `f : UnivariateSkewPowerSeries τ` is a unit
if and only if its constant coefficient `f.coeff 0` is nonzero. -/
theorem isUnit_skewSeries_iff_coeff_zero_ne_zero {τ : F →+* F}
    {f : UnivariateSkewPowerSeries τ} :
    IsUnit f ↔ f.coeff 0 ≠ 0 := by
  rw [isUnit_iff_coeff_zero, isUnit_iff_ne_zero]

variable (σ : F ≃+* F)

/-- In `UnivariateSkewPowerSeries (σ.symm : F →+* F)`, scalars twist past `X` via
`C a * X = X * C (σ a)`. -/
theorem skewSeries_C_mul_X (a : F) :
    (C a : UnivariateSkewPowerSeries (σ.symm : F →+* F)) * X = X * C (σ a) := by
  rw [X_mul_C]
  simp

/-- In `UnivariateSkewPowerSeries (σ.symm : F →+* F)`, `f * X = X * g` where `g` applies `σ`
coefficientwise to `f`. -/
theorem skewSeries_mul_X_eq (f : UnivariateSkewPowerSeries (σ.symm : F →+* F)) :
    f * X = X * mk fun k ↦ σ (f.coeff k) := by
  ext n
  rcases n with _ | k
  · simp
  · simp

/-- In `UnivariateSkewPowerSeries (σ.symm : F →+* F)`, `X * f = h * X` where `h` applies
`σ.symm` coefficientwise to `f`. -/
theorem skewSeries_X_mul_eq (f : UnivariateSkewPowerSeries (σ.symm : F →+* F)) :
    X * f = (mk fun k ↦ σ.symm (f.coeff k)) * X := by
  ext n
  rcases n with _ | k
  · simp
  · simp

private lemma ringEquiv_symm_iterate_iterate (n : ℕ) (a : F) :
    (σ.symm : F →+* F)^[n] ((σ : F →+* F)^[n] a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    change σ.symm ((σ.symm : F →+* F)^[n] ((σ : F →+* F)^[n] (σ a))) = a
    rw [ih (σ a)]
    exact σ.symm_apply_apply a

private lemma ringEquiv_iterate_ne_zero {n : ℕ} {a : F} (ha : a ≠ 0) :
    (σ : F →+* F)^[n] a ≠ 0 := by
  intro h0
  apply ha
  have hinj : Function.Injective (σ : F →+* F) := σ.injective
  apply hinj.iterate n
  exact h0.trans (iterate_ringHom_map_zero (σ : F →+* F) n).symm

/-- Over a division ring `F` with automorphism `σ`, `UnivariateSkewPowerSeries (σ.symm : F →+* F)`
is a right discrete valuation domain with uniformizer `X`. -/
theorem isRightDiscreteValuationDomain_skewSeries_X :
    IsRightDiscreteValuationDomain (UnivariateSkewPowerSeries (σ.symm : F →+* F)) X := by
  classical
  refine ⟨isDomain_univariateSkewPowerSeries σ.symm.injective, fun hX ↦ ?_, fun a ha ↦ ?_⟩
  · rw [isUnit_skewSeries_iff_coeff_zero_ne_zero, coeff_X_zero] at hX
    exact hX rfl
  · have hae : ∃ k : ℕ, a.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (UnivariateSkewPowerSeries.ext h)
    let n : ℕ := Nat.find hae
    have hn : a.coeff n ≠ 0 := Nat.find_spec hae
    have hn_lt : ∀ k < n, a.coeff k = 0 := fun k hk ↦ not_not.mp (Nat.find_min hae hk)
    let u0 : UnivariateSkewPowerSeries (σ.symm : F →+* F) :=
      mk fun j ↦ (σ : F →+* F)^[n] (a.coeff (n + j))
    have hu0 : IsUnit u0 := by
      rw [isUnit_skewSeries_iff_coeff_zero_ne_zero]
      change (σ : F →+* F)^[n] (a.coeff (n + 0)) ≠ 0
      rw [Nat.add_zero]
      exact ringEquiv_iterate_ne_zero σ hn
    obtain ⟨u, hu⟩ := hu0
    refine ⟨n, u, ext fun m ↦ ?_⟩
    rw [hu, coeff_X_pow_mul]
    by_cases hm : n ≤ m
    · simp only [hm, ↓reduceIte]
      change a.coeff m = (σ.symm : F →+* F)^[n] ((σ : F →+* F)^[n] (a.coeff (n + (m - n))))
      rw [ringEquiv_symm_iterate_iterate, Nat.add_sub_of_le hm]
    · simp only [hm, ↓reduceIte]
      exact hn_lt m (Nat.lt_of_not_ge hm)

/-- Over a division ring `F` with automorphism `σ`, `(UnivariateSkewPowerSeries σ.symm, X)`
is a normalizing right discrete valuation domain. -/
theorem isNormalizingRightDVD_skewSeries_X :
    IsNormalizingRightDVD (UnivariateSkewPowerSeries (σ.symm : F →+* F)) X := by
  rw [isNormalizingRightDVD_iff]
  refine ⟨isRightDiscreteValuationDomain_skewSeries_X σ, fun u ↦ ⟨?_, ?_⟩⟩
  · let h : UnivariateSkewPowerSeries (σ.symm : F →+* F) :=
      mk fun k ↦ σ.symm (u.1.coeff k)
    have hh : IsUnit h := by
      rw [isUnit_skewSeries_iff_coeff_zero_ne_zero]
      change σ.symm (u.1.coeff 0) ≠ 0
      intro h0
      have hu0 : u.1.coeff 0 = 0 :=
        σ.symm.injective (h0.trans (map_zero σ.symm).symm)
      exact (isUnit_skewSeries_iff_coeff_zero_ne_zero.mp u.isUnit) hu0
    obtain ⟨v, hv⟩ := hh
    exact ⟨v, by rw [hv]; exact skewSeries_X_mul_eq σ u.1⟩
  · let g : UnivariateSkewPowerSeries (σ.symm : F →+* F) :=
      mk fun k ↦ σ (u.1.coeff k)
    have hg : IsUnit g := by
      rw [isUnit_skewSeries_iff_coeff_zero_ne_zero]
      change σ (u.1.coeff 0) ≠ 0
      intro h0
      have hu0 : u.1.coeff 0 = 0 :=
        σ.injective (h0.trans (map_zero σ).symm)
      exact (isUnit_skewSeries_iff_coeff_zero_ne_zero.mp u.isUnit) hu0
    obtain ⟨w, hw⟩ := hg
    exact ⟨w, by rw [hw]; exact skewSeries_mul_X_eq σ u.1⟩

/-- The monoid of nonzero elements of `UnivariateSkewPowerSeries (σ.symm : F →+* F)` is strongly
Archimedean. -/
theorem isStronglyArchimedean_nonZeroDivisors_skewSeries :
    IsStronglyArchimedean (nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F))) :=
  isStronglyArchimedean_nonZeroDivisors_of_rightDVD (isNormalizingRightDVD_skewSeries_X σ)

/-- The monoid of nonzero elements of `UnivariateSkewPowerSeries (σ.symm : F →+* F)` is duo. -/
theorem isDuo_nonZeroDivisors_skewSeries :
    IsDuo (nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F))) :=
  isDuo_nonZeroDivisors_of_rightDVD (isNormalizingRightDVD_skewSeries_X σ)

/-- The monoid of nonzero elements of `UnivariateSkewPowerSeries (σ.symm : F →+* F)` is
cancellative. -/
theorem isCancelMul_nonZeroDivisors_skewSeries :
    IsCancelMul (nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F))) := by
  have _ : IsDomain (UnivariateSkewPowerSeries (σ.symm : F →+* F)) :=
    isDomain_univariateSkewPowerSeries σ.symm.injective
  exact isCancelMul_nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F))

/-- The monoid of nonzero elements of `UnivariateSkewPowerSeries (σ.symm : F →+* F)` is
finitely generated up to units. -/
theorem isFGUpToUnits_nonZeroDivisors_skewSeries :
    IsFGUpToUnits (nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F))) :=
  isFGUpToUnits_nonZeroDivisors_of_rightDVD (isRightDiscreteValuationDomain_skewSeries_X σ)

/-- Over a division ring `F`, `(UnivariateSkewPowerSeries (σ.symm : F →+* F))^\bullet` is
commutative if and only if `F` is commutative and `σ = RingEquiv.refl F`. -/
theorem comm_nonZeroDivisors_skewSeries_iff_divisionRing :
    (∀ x y : nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)), x * y = y * x) ↔
      (∀ a b : F, a * b = b * a) ∧ σ = RingEquiv.refl F := by
  have _ : IsDomain (UnivariateSkewPowerSeries (σ.symm : F →+* F)) :=
    isDomain_univariateSkewPowerSeries σ.symm.injective
  constructor
  · intro hcomm
    refine ⟨fun a b ↦ ?_, RingEquiv.ext fun a ↦ ?_⟩
    · by_cases ha : a = 0
      · simp [ha]
      · by_cases hb : b = 0
        · simp [hb]
        · have ha_nzd : (C a : UnivariateSkewPowerSeries (σ.symm : F →+* F)) ∈
              nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) :=
            mem_nonZeroDivisors_of_ne_zero (by simpa using ha)
          have hb_nzd : (C b : UnivariateSkewPowerSeries (σ.symm : F →+* F)) ∈
              nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) :=
            mem_nonZeroDivisors_of_ne_zero (by simpa using hb)
          have h := congr_arg
            (fun z : nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) ↦
              z.1.coeff 0)
            (hcomm ⟨C a, ha_nzd⟩ ⟨C b, hb_nzd⟩)
          simpa using h
    · by_cases ha : a = 0
      · simp [ha]
      · have ha_nzd : (C a : UnivariateSkewPowerSeries (σ.symm : F →+* F)) ∈
            nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) :=
          mem_nonZeroDivisors_of_ne_zero (by simpa using ha)
        have hX_nzd : (X : UnivariateSkewPowerSeries (σ.symm : F →+* F)) ∈
            nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) :=
          mem_nonZeroDivisors_of_ne_zero X_ne_zero
        have h := congr_arg
          (fun z : nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) ↦
            z.1.coeff 1)
          (hcomm ⟨C a, ha_nzd⟩ ⟨X, hX_nzd⟩)
        change ((C a : UnivariateSkewPowerSeries (σ.symm : F →+* F)) * X).coeff 1 =
          (X * C a).coeff 1 at h
        rw [skewSeries_C_mul_X, coeff_X_mul_succ, coeff_C_zero, coeff_X_mul_succ,
          coeff_C_zero] at h
        exact σ.symm.injective h
  · rintro ⟨hF, rfl⟩ x y
    ext n
    simp only [Submonoid.coe_mul, coeff_mul]
    refine Finset.sum_nbij' (fun ij ↦ (ij.2, ij.1)) (fun ij ↦ (ij.2, ij.1)) ?_ ?_ ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      omega
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      omega
    · intro ij _; rfl
    · intro ij _; rfl
    · intro ij _
      have hid : ∀ (k : ℕ) (a : F),
          ((RingEquiv.refl F).symm : F →+* F)^[k] a = a := fun k a ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, RingEquiv.symm_refl]
          rfl
      rw [hid, hid]
      exact hF _ _

/-- The quaternions `ℍ[ℚ]` with identity twist `RingEquiv.refl (Quaternion ℚ)` give a
counterexample to claiming that `(UnivariateSkewPowerSeries (σ.symm : F →+* F))^\bullet` over
a division ring `F` is commutative iff `σ = RingEquiv.refl F`. -/
theorem comm_nonZeroDivisors_skewSeries_divisionRing_false :
    ¬ ∀ (F : Type) [DivisionRing F] (σ : F ≃+* F),
      (∀ x y : nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)),
        x * y = y * x) ↔ σ = RingEquiv.refl F := by
  intro h
  have hcomm := (h (Quaternion ℚ) (RingEquiv.refl (Quaternion ℚ))).mpr rfl
  have hF := ((comm_nonZeroDivisors_skewSeries_iff_divisionRing
    (RingEquiv.refl (Quaternion ℚ))).mp hcomm).1
  let i : Quaternion ℚ := ⟨0, 1, 0, 0⟩
  let j : Quaternion ℚ := ⟨0, 0, 1, 0⟩
  have hk := congr_arg QuaternionAlgebra.imK (hF i j)
  have h1 : (1 : ℚ) = -1 := by simpa [i, j, Quaternion.imK_mul] using hk
  have h2 : (2 : ℚ) = 0 := calc
    (2 : ℚ) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + (-1) := by rw [← h1]
    _ = 0 := add_neg_cancel 1
  exact two_ne_zero h2

end DivisionRingBase

section FieldBase

/-- Over a field `F`, `(UnivariateSkewPowerSeries (σ.symm : F →+* F))^\bullet` is commutative
if and only if `σ = RingEquiv.refl F`. -/
theorem comm_nonZeroDivisors_skewSeries_iff {F : Type*} [Field F] (σ : F ≃+* F) :
    (∀ x y : nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)), x * y = y * x) ↔
      σ = RingEquiv.refl F := by
  rw [comm_nonZeroDivisors_skewSeries_iff_divisionRing]
  exact and_iff_right fun a b ↦ mul_comm a b

/-- `Std.Commutative` formulation of `comm_nonZeroDivisors_skewSeries_iff`. -/
theorem stdCommutative_nonZeroDivisors_skewSeries_iff {F : Type*} [Field F] (σ : F ≃+* F) :
    Std.Commutative
      (· * · : nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) →
        nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F)) →
        nonZeroDivisors (UnivariateSkewPowerSeries (σ.symm : F →+* F))) ↔
      σ = RingEquiv.refl F := by
  rw [← comm_nonZeroDivisors_skewSeries_iff σ]
  exact ⟨fun h x y ↦ h.comm x y, fun h ↦ ⟨h⟩⟩

end FieldBase

/-! ### Concrete non-commutative witness over `GaloisField 2 2` -/

section GaloisWitness

open UnivariateSkewPowerSeries

private lemma card_galoisField22 : Nat.card (GaloisField 2 2) = 4 :=
  (GaloisField.card 2 2 (by decide)).trans (by decide)

/-- There exists an element `a : GaloisField 2 2` such that `a ^ 2 ≠ a`. -/
theorem exists_sq_ne_self_galoisField22 : ∃ a : GaloisField 2 2, a ^ 2 ≠ a := by
  classical
  by_contra h
  push Not at h
  have hinj : Function.Injective (fun a : GaloisField 2 2 ↦ if a = 0 then true else false) := by
    intro a b hab
    have h01 : ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 := fun x ↦ by
      have hx : x * (x - 1) = 0 := by
        rw [mul_sub, mul_one, ← sq, h x, sub_self]
      rcases mul_eq_zero.mp hx with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
    · rfl
    · simp only [↓reduceIte, one_ne_zero] at hab
      cases hab
    · simp only [one_ne_zero, ↓reduceIte] at hab
      cases hab
    · rfl
  have hle : Nat.card (GaloisField 2 2) ≤ Nat.card Bool :=
    Nat.card_le_card_of_injective _ hinj
  rw [card_galoisField22, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
  omega

/-- The Frobenius automorphism `frobeniusEquiv (GaloisField 2 2) 2` is not the identity. -/
theorem frobeniusEquiv_galoisField22_ne_refl :
    frobeniusEquiv (GaloisField 2 2) 2 ≠ RingEquiv.refl (GaloisField 2 2) := by
  intro heq
  obtain ⟨a, ha⟩ := exists_sq_ne_self_galoisField22
  apply ha
  have h := congr_arg (fun e : GaloisField 2 2 ≃+* GaloisField 2 2 ↦ e a) heq
  rw [frobeniusEquiv_def, RingEquiv.refl_apply] at h
  exact h

/-- Concrete non-commutative witness over `F = GaloisField 2 2` with
`σ = frobeniusEquiv (GaloisField 2 2) 2`: the monoid
`M = nonZeroDivisors (UnivariateSkewPowerSeries σ.symm.toRingHom)` is strongly Archimedean,
cancellative, and duo, yet contains elements `C a` and `X` that do not commute. -/
theorem exists_noncomm_stronglyArchimedean_cancel_duo :
    let σ := frobeniusEquiv (GaloisField 2 2) 2
    let τ : GaloisField 2 2 →+* GaloisField 2 2 := σ.symm
    let M := nonZeroDivisors (UnivariateSkewPowerSeries τ)
    IsStronglyArchimedean M ∧ IsCancelMul M ∧ IsDuo M ∧
      ∃ (a : GaloisField 2 2) (ha : (C a : UnivariateSkewPowerSeries τ) ∈ M)
        (hx : (X : UnivariateSkewPowerSeries τ) ∈ M),
        (⟨C a, ha⟩ : M) * ⟨X, hx⟩ ≠ ⟨X, hx⟩ * ⟨C a, ha⟩ := by
  intro σ τ M
  refine ⟨isStronglyArchimedean_nonZeroDivisors_skewSeries σ,
    isCancelMul_nonZeroDivisors_skewSeries σ,
    isDuo_nonZeroDivisors_skewSeries σ, ?_⟩
  obtain ⟨a, ha⟩ := exists_sq_ne_self_galoisField22
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (by simp)
  have _ : IsDomain (UnivariateSkewPowerSeries τ) :=
    isDomain_univariateSkewPowerSeries σ.symm.injective
  have ha_mem : (C a : UnivariateSkewPowerSeries τ) ∈ M :=
    mem_nonZeroDivisors_of_ne_zero (by simpa using ha0)
  have hx_mem : (X : UnivariateSkewPowerSeries τ) ∈ M :=
    mem_nonZeroDivisors_of_ne_zero X_ne_zero
  refine ⟨a, ha_mem, hx_mem, fun hcomm ↦ ?_⟩
  have h1 := congr_arg (fun z : M ↦ z.1.coeff 1) hcomm
  change ((C a : UnivariateSkewPowerSeries τ) * X).coeff 1 = (X * C a).coeff 1 at h1
  rw [skewSeries_C_mul_X σ a, coeff_X_mul_succ, coeff_C_zero, coeff_X_mul_succ,
    coeff_C_zero] at h1
  have hfix : σ a = a := σ.symm.injective h1
  apply ha
  rw [← frobeniusEquiv_def (GaloisField 2 2) 2 a]
  exact hfix

/-- Existential statement of a non-commutative, strongly Archimedean, cancellative, duo monoid. -/
theorem exists_noncomm_stronglyArchimedean_cancel_duo_monoid :
    ∃ (M : Type) (_ : Monoid M),
      IsStronglyArchimedean M ∧ IsCancelMul M ∧ IsDuo M ∧ ∃ x y : M, x * y ≠ y * x := by
  obtain ⟨hSA, hC, hD, a, ha, hx, hne⟩ := exists_noncomm_stronglyArchimedean_cancel_duo
  exact ⟨_, inferInstance, hSA, hC, hD, ⟨_, ha⟩, ⟨_, hx⟩, hne⟩

/-- On the concrete normalizing right discrete valuation domain
`UnivariateSkewPowerSeries (frobeniusEquiv (GaloisField 2 2) 2).symm.toRingHom`, the `k = 0`
equality `({X ^ n} * Rˣ) ^ 0 = {X ^ (n * 0)} * Rˣ` fails for every `n : ℕ`. -/
theorem skewSeries_galoisField22_pow_zero_ne (n : ℕ) :
    let σ := frobeniusEquiv (GaloisField 2 2) 2
    let R := UnivariateSkewPowerSeries (σ.symm : GaloisField 2 2 →+* GaloisField 2 2)
    (({(X : R) ^ n} : Set R) * (IsUnit.submonoid R : Set R)) ^ 0 ≠
      ({(X : R) ^ (n * 0)} : Set R) * (IsUnit.submonoid R : Set R) := by
  intro σ R
  have _ : IsDomain R := isDomain_univariateSkewPowerSeries σ.symm.injective
  refine pow_mul_unit_pow_zero_ne_of_nontrivial_units (R := R) (p := (X : R)) ?_ n
  rintro ⟨hsub⟩
  obtain ⟨a, ha⟩ := exists_sq_ne_self_galoisField22
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simp)
  have ha1 : a ≠ 1 := by rintro rfl; exact ha (by simp)
  have hu : IsUnit (C a : R) := by
    rw [isUnit_skewSeries_iff_coeff_zero_ne_zero, coeff_C_zero]
    exact ha0
  obtain ⟨u, hu'⟩ := hu
  have heq : (u : R) = 1 := congr_arg Units.val (hsub u 1)
  have hc : (C a : R).coeff 0 = (1 : R).coeff 0 :=
    congr_arg (fun p : R ↦ p.coeff 0) (hu'.symm.trans heq)
  simp only [coeff_C_zero, coeff_one_zero] at hc
  exact ha1 hc

end GaloisWitness

end SkewPowerSeries

end Papers.arxiv_2410_15622
