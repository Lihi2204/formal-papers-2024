module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.BentPartitions

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Multiplicative Inverse Differential Uniformity and `ℤ_{2^k}`-Bent Inversion

This module formalizes Section 4.2 (lines 1201–1269) of Anbar, Kudin, Meidl, Pasalic, and
Polujan (`arXiv:2402.05677v1`), together with the characteristic-2 differential uniformity of the
multiplicative inverse map `x ↦ x⁻¹`:

1. **Differential uniformity of `x ↦ x⁻¹` over finite fields of characteristic `2`**:
   * `exists_sq_add_self_add_one_eq_zero_iff_even`: `t ^ 2 + t + 1 = 0` has a solution in `E` if
     and only if `[E : 𝔽₂]` is even.
   * `isAlmostPerfectCNonlinear_inv_of_odd`: `x ↦ x⁻¹` is APN (`1`-differential uniformity `2`)
     when `[E : 𝔽₂]` is odd.
   * `isDifferentiallyCUniform_inv_four_of_even`: `x ↦ x⁻¹` is differentially `(1, 4)`-uniform
     when `[E : 𝔽₂]` is even.
2. **Non-gbentness of linear Maiorana–McFarland sums (Proposition 4.9)**:
   * `not_isBivariateGbent_linear_inv`: for linearly independent `α₀, …, α_k ∈ E` (`k > 2` for
     odd `[E : 𝔽₂]`, `k > 3` for even `[E : 𝔽₂]`), `F(x, y) = ∑ 2^i (Tr(x α_i y) + h_i(y))` is
     not gbent.
   * `exists_not_isBivariateGbent_linear_inv_odd`,
     `exists_not_isBivariateGbent_linear_inv_even`: intended-domain non-vacuity witnesses over
     `GaloisField 2 5` (`k = 3`) and `GaloisField 2 6` (`k = 4`).
3. **`ℤ_{2^k}`-bentness from inverse permutations (Theorem 4.10)**:
   * `isBivariateZ2kBent_inverse`: for linearly independent `α₀, …, α_{k-1} ∈ E`,
     `F(x, y) = ∑ 2^i Tr(x α_i y⁻¹)` is bivariate `ℤ_{2^k}`-bent.
   * `not_bijective_mul_inv_add_self`: for `α ≠ 0`, `y ↦ α y⁻¹ + y` is not bijective
     (non-completeness of the inverse permutations, line 1236).
   * `exists_isBivariateZ2kBent_inverse_galoisField_two_three`: concrete witness over
     `GaloisField 2 3` for `k = 3`.

## Main declarations

* `exists_sq_add_self_add_one_eq_zero_iff_even`, `isAlmostPerfectCNonlinear_inv_of_odd`,
  `isDifferentiallyCUniform_inv_four_of_even`.
* `not_isBivariateGbent_linear_inv`, `exists_not_isBivariateGbent_linear_inv_odd`,
  `exists_not_isBivariateGbent_linear_inv_even`.
* `isBivariateZ2kBent_inverse`, `not_bijective_mul_inv_add_self`,
  `exists_isBivariateZ2kBent_inverse_galoisField_two_three`.

## Source correspondence

* Section 4.2, Proposition (`\label{ex: negabent}`, lines 1206–1234):
  `exists_sq_add_self_add_one_eq_zero_iff_even`, `isAlmostPerfectCNonlinear_inv_of_odd`,
  `isDifferentiallyCUniform_inv_four_of_even`, `not_isBivariateGbent_linear_inv`,
  `exists_not_isBivariateGbent_linear_inv_odd`, `exists_not_isBivariateGbent_linear_inv_even`.
* Section 4.2, non-completeness remark (line 1236) & Theorem (`\label{ex: inverseZk}`,
  lines 1238–1252): `not_bijective_mul_inv_add_self`, `isBivariateZ2kBent_inverse`,
  `exists_isBivariateZ2kBent_inverse_galoisField_two_three`.

## Formalization Notes

None.
-/

public section

namespace FiniteField

/-- The `c`-differential count `|{x ∈ F | f (x + a) - c * f x = b}|` over a finite field `F`. -/
noncomputable def cDiffCount (F : Type*) [Field F] [Finite F]
    (f : F → F) (c a b : F) : ℕ :=
  Nat.card {x : F // f (x + a) - c * f x = b}

/-- Express `cDiffCount` as the cardinality of a filtered `Finset`. -/
lemma cDiffCount_eq_card_filter (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c a b : F) :
    cDiffCount F f c a b = (Finset.univ.filter fun x : F ↦ f (x + a) - c * f x = b).card := by
  rw [cDiffCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The `c`-differential uniformity of `f : F → F`, defined as the supremum of `cDiffCount` over
all pairs `(a, b)` with `a ≠ 0` when `c = 1`. -/
noncomputable def cDiffUniformity (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) : ℕ :=
  sSup {n : ℕ | ∃ a b : F, (c = 1 → a ≠ 0) ∧ cDiffCount F f c a b = n}

private lemma cDiffCount_le_card {F : Type*} [Field F] [Finite F] (f : F → F) (c a b : F) :
    cDiffCount F f c a b ≤ Nat.card F := by
  classical
  let _ := Fintype.ofFinite F
  rw [cDiffCount_eq_card_filter, Nat.card_eq_fintype_card]
  exact Finset.card_filter_le _ _

/-- Each admissible `c`-differential count is at most `cDiffUniformity`. -/
lemma cDiffCount_le_cDiffUniformity {F : Type*} [Field F] [Finite F]
    {f : F → F} {c a b : F} (ha : c = 1 → a ≠ 0) :
    cDiffCount F f c a b ≤ cDiffUniformity F f c := by
  refine le_csSup ⟨Nat.card F, ?_⟩ ⟨a, b, ha, rfl⟩
  rintro _ ⟨a', b', _, rfl⟩
  exact cDiffCount_le_card f c a' b'

/-- Upper-bound characterization of `cDiffUniformity`. -/
lemma cDiffUniformity_le_iff {F : Type*} [Field F] [Finite F]
    {f : F → F} {c : F} {d : ℕ} :
    cDiffUniformity F f c ≤ d ↔ ∀ a b : F, (c = 1 → a ≠ 0) → cDiffCount F f c a b ≤ d := by
  constructor
  · intro h a b ha
    exact (cDiffCount_le_cDiffUniformity ha).trans h
  · intro h
    refine csSup_le ⟨cDiffCount F f c 1 0, 1, 0, fun _ ↦ one_ne_zero, rfl⟩ ?_
    rintro _ ⟨a, b, ha, rfl⟩
    exact h a b ha

/-- `f : F → F` is differentially `(c, d)`-uniform if its `c`-differential uniformity is `d`. -/
def IsDifferentiallyCUniform (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) (d : ℕ) : Prop :=
  cDiffUniformity F f c = d

/-- Characterization of `IsDifferentiallyCUniform`. -/
lemma isDifferentiallyCUniform_iff (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) (d : ℕ) :
    IsDifferentiallyCUniform F f c d ↔ cDiffUniformity F f c = d :=
  Iff.rfl

/-- `f : F → F` is almost perfect `c`-nonlinear (APcN) if its `c`-differential uniformity is `2`. -/
def IsAlmostPerfectCNonlinear (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) : Prop :=
  cDiffUniformity F f c = 2

/-- Characterization of `IsAlmostPerfectCNonlinear`. -/
lemma isAlmostPerfectCNonlinear_iff (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) :
    IsAlmostPerfectCNonlinear F f c ↔ cDiffUniformity F f c = 2 :=
  Iff.rfl

end FiniteField

namespace Papers.arxiv_2402_05677

open Finset

private lemma charP_two {E : Type*} [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

private lemma exists_linearIndependent_of_le_finrank
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {r : ℕ} (hr : r ≤ Module.finrank (ZMod 2) E) :
    ∃ α : Fin r → E, LinearIndependent (ZMod 2) α := by
  let _ : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) E
  exact ⟨b ∘ Fin.castLE hr, b.linearIndependent.comp _ (Fin.castLE_injective hr)⟩

/-! ### 1. Differential Uniformity of `x ↦ x⁻¹` in Characteristic `2` -/

private lemma finrank_pos_of_finite_field
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] :
    1 ≤ Module.finrank (ZMod 2) E := by
  let _ := Fintype.ofFinite E
  have hcard : 2 ≤ Fintype.card E := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  rw [card_eq_two_pow_finrank (E := E)] at hcard
  by_contra hlt
  have h0 : Module.finrank (ZMod 2) E = 0 := by omega
  rw [h0, pow_zero] at hcard
  omega

/-- Over a finite field `E` of characteristic `2`, the quadratic `t ^ 2 + t + 1 = 0` has a
solution in `E` if and only if the extension degree `[E : 𝔽₂]` is even. -/
theorem exists_sq_add_self_add_one_eq_zero_iff_even
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] :
    (∃ t : E, t ^ 2 + t + 1 = 0) ↔ Even (Module.finrank (ZMod 2) E) := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two
  set m := Module.finrank (ZMod 2) E
  have hm_pos : 1 ≤ m := finrank_pos_of_finite_field (E := E)
  have hpow_ge2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  have hcard_units : Fintype.card Eˣ = 2 ^ m - 1 := by
    rw [Fintype.card_units, card_eq_two_pow_finrank (E := E)]
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    have ht1 : t ≠ 1 := by
      rintro rfl
      have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
      have h10 : (1 : E) = 0 := by linear_combination ht - h11
      exact one_ne_zero h10
    have hcube : t ^ 3 = 1 := by
      have hmul : (t - 1) * (t ^ 2 + t + 1) = t ^ 3 - 1 := by ring
      rw [ht, mul_zero] at hmul
      exact (sub_eq_zero.mp hmul.symm)
    let u : Eˣ := Units.mk0 t ht0
    have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hcube)
    have hu1 : u ≠ 1 := fun h ↦ ht1 (congrArg Units.val h)
    have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hord3 : orderOf u = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hu1
      · exact h3
    have hdvd : 3 ∣ 2 ^ m - 1 := hord3 ▸ hcard_units ▸ orderOf_dvd_card (x := u)
    have hzmod : ((2 ^ m - 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ m), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at hzmod
    by_contra hneven
    rcases Nat.not_even_iff_odd.mp hneven with ⟨r, hr⟩
    rw [hr, pow_add, pow_mul, show ((2 : ZMod 3) ^ 2) = 1 by decide, one_pow, one_mul,
      pow_one] at hzmod
    exact absurd hzmod (by decide)
  · rintro ⟨r, hr⟩
    have hm2 : m = 2 * r := by omega
    have hr_pos : 1 ≤ r := by omega
    have hm_ge2 : 2 ≤ m := by omega
    have hpow_ge4 : 4 ≤ 2 ^ m :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm_ge2)
    have hzmod : ((2 ^ m - 1 : ℕ) : ZMod 3) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ m), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        hm2, pow_mul, show ((2 : ZMod 3) ^ 2) = 1 by decide, one_pow, sub_self]
    have hdvd : 3 ∣ 2 ^ m - 1 := (ZMod.natCast_eq_zero_iff _ 3).mp hzmod
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord : orderOf g = 2 ^ m - 1 := by
      rw [← Nat.card_zpowers g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg,
        Subgroup.card_top, Nat.card_eq_fintype_card, hcard_units]
    set q := (2 ^ m - 1) / 3
    have h3q : 3 * q = 2 ^ m - 1 := Nat.mul_div_cancel' hdvd
    have hq_pos : 0 < q := by omega
    have hq_lt : q < orderOf g := by omega
    let u : Eˣ := g ^ q
    have hu3 : u ^ 3 = 1 := by
      dsimp only [u]
      rw [← pow_mul, mul_comm, h3q, ← hord, pow_orderOf_eq_one]
    have hu1 : u ≠ 1 := by
      intro h1
      have hle : orderOf g ≤ q := Nat.le_of_dvd hq_pos (orderOf_dvd_of_pow_eq_one h1)
      omega
    let t : E := (u : E)
    have ht1 : t ≠ 1 := fun h ↦ hu1 (Units.ext h)
    refine ⟨t, ?_⟩
    have hmul : (t - 1) * (t ^ 2 + t + 1) = 0 := by
      calc (t - 1) * (t ^ 2 + t + 1) = t ^ 3 - 1 := by ring
        _ = ((u ^ 3 : Eˣ) : E) - 1 := by simp [t]
        _ = 0 := by rw [hu3, Units.val_one, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht1)

private lemma inv_diff_zero_empty {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {a : E} (ha : a ≠ 0) (x : E) : (x + a)⁻¹ - 1 * x⁻¹ ≠ 0 := by
  have : CharP E 2 := charP_two
  rw [one_mul, sub_eq_add_neg, CharTwo.neg_eq]
  intro h
  by_cases hx0 : x = 0
  · rw [hx0, zero_add, inv_zero, add_zero] at h
    exact inv_ne_zero ha h
  · by_cases hxa : x = a
    · rw [hxa, CharTwo.add_self_eq_zero, inv_zero, zero_add] at h
      exact inv_ne_zero ha h
    · have hxa0 : x + a ≠ 0 := fun h0 ↦ hxa (CharTwo.add_eq_zero.mp h0)
      have hmul := congrArg (fun z : E ↦ z * (x * (x + a))) h
      have hlhs : ((x + a)⁻¹ + x⁻¹) * (x * (x + a)) = x + (x + a) := by
        rw [add_mul]
        congr 1
        · calc (x + a)⁻¹ * (x * (x + a)) = ((x + a)⁻¹ * (x + a)) * x := by ring
            _ = x := by rw [inv_mul_cancel₀ hxa0, one_mul]
        · calc x⁻¹ * (x * (x + a)) = (x⁻¹ * x) * (x + a) := by ring
            _ = x + a := by rw [inv_mul_cancel₀ hx0, one_mul]
      rw [hlhs, zero_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at hmul
      exact ha hmul

private lemma cDiffCount_inv_ne_inv_le_two {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {a b : E} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ a⁻¹) :
    FiniteField.cDiffCount E (fun x : E ↦ x⁻¹) 1 a b ≤ 2 := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two
  rw [FiniteField.cDiffCount_eq_card_filter]
  let P : Polynomial E :=
    Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C (b * a) * Polynomial.X + Polynomial.C a
  have hP2 : P.coeff 2 = b := by simp [P]
  have hP0 : P ≠ 0 := fun h ↦ hb0 (by simpa [h] using hP2.symm)
  have hPdeg : P.natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | omega | simp
  have hsub : (Finset.univ.filter fun x : E ↦ (x + a)⁻¹ - 1 * x⁻¹ = b) ⊆ P.roots.toFinset := by
    intro x hx
    have heq : (x + a)⁻¹ + x⁻¹ = b := by
      simpa [one_mul, sub_eq_add_neg, CharTwo.neg_eq] using (Finset.mem_filter.mp hx).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_add, inv_zero, add_zero] at heq
      exact hb1 heq.symm
    have hxa : x ≠ a := by
      rintro rfl
      rw [CharTwo.add_self_eq_zero, inv_zero, zero_add] at heq
      exact hb1 heq.symm
    have hxa0 : x + a ≠ 0 := fun h0 ↦ hxa (CharTwo.add_eq_zero.mp h0)
    have hmul := congrArg (fun z : E ↦ z * (x * (x + a))) heq
    have hlhs : ((x + a)⁻¹ + x⁻¹) * (x * (x + a)) = a := by
      calc ((x + a)⁻¹ + x⁻¹) * (x * (x + a))
          = ((x + a)⁻¹ * (x + a)) * x + (x⁻¹ * x) * (x + a) := by ring
        _ = x + (x + a) := by rw [inv_mul_cancel₀ hxa0, inv_mul_cancel₀ hx0, one_mul, one_mul]
        _ = a := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hroot : b * x ^ 2 + b * a * x + a = 0 := by
      rw [hlhs] at hmul
      have hlin : a + b * x * (x + a) = 0 :=
        CharTwo.add_eq_zero.mpr (by rw [mul_assoc]; exact hmul)
      linear_combination hlin
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simpa [P] using hroot
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg))

private lemma cDiffCount_inv_zero {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {a : E} (ha : a ≠ 0) :
    FiniteField.cDiffCount E (fun x : E ↦ x⁻¹) 1 a 0 = 0 := by
  classical
  let _ := Fintype.ofFinite E
  rw [FiniteField.cDiffCount_eq_card_filter]
  have hemp : (Finset.univ.filter fun x : E ↦ (x + a)⁻¹ - 1 * x⁻¹ = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    exact inv_diff_zero_empty ha x
  rw [hemp, Finset.card_empty]

private lemma inv_diff_eq_inv_iff_quadratic {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {a x : E} (ha : a ≠ 0) (hx0 : x ≠ 0) (hxa : x ≠ a) :
    ((x + a)⁻¹ - 1 * x⁻¹ = a⁻¹) ↔ (x * a⁻¹) ^ 2 + (x * a⁻¹) + 1 = 0 := by
  have : CharP E 2 := charP_two
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  rw [one_mul, sub_eq_add_neg, CharTwo.neg_eq]
  set t := x * a⁻¹
  have ht0 : t ≠ 0 := mul_ne_zero hx0 (inv_ne_zero ha)
  have ht1 : t + 1 ≠ 0 := by
    intro h0
    apply hxa
    have ht_eq : t = 1 := CharTwo.add_eq_zero.mp h0
    calc x = t * a := by dsimp only [t]; rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
      _ = a := by rw [ht_eq, one_mul]
  have hx_eq : x = a * t := by
    dsimp only [t]
    calc x = (x * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
      _ = a * (x * a⁻¹) := by ring
  have hstep : (x + a)⁻¹ + x⁻¹ = a⁻¹ * ((t + 1)⁻¹ + t⁻¹) := by
    rw [hx_eq, show a * t + a = a * (t + 1) by ring, mul_inv, mul_inv, mul_add]
  rw [hstep]
  constructor
  · intro h
    have h1 : (t + 1)⁻¹ + t⁻¹ = 1 := mul_left_cancel₀ (inv_ne_zero ha) (by simpa using h)
    have hmul := congrArg (fun z : E ↦ z * (t * (t + 1))) h1
    have hlhs : ((t + 1)⁻¹ + t⁻¹) * (t * (t + 1)) = 1 := by
      calc ((t + 1)⁻¹ + t⁻¹) * (t * (t + 1))
          = ((t + 1)⁻¹ * (t + 1)) * t + (t⁻¹ * t) * (t + 1) := by ring
        _ = t + (t + 1) := by rw [inv_mul_cancel₀ ht1, inv_mul_cancel₀ ht0, one_mul, one_mul]
        _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hlhs, one_mul] at hmul
    linear_combination -hmul + h2
  · intro h
    have hmul : t * (t + 1) = 1 := by linear_combination h - h2
    have h1 : (t + 1)⁻¹ + t⁻¹ = 1 := by
      apply mul_right_cancel₀ (mul_ne_zero ht0 ht1)
      calc ((t + 1)⁻¹ + t⁻¹) * (t * (t + 1))
          = ((t + 1)⁻¹ * (t + 1)) * t + (t⁻¹ * t) * (t + 1) := by ring
        _ = t + (t + 1) := by rw [inv_mul_cancel₀ ht1, inv_mul_cancel₀ ht0, one_mul, one_mul]
        _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = 1 * (t * (t + 1)) := by rw [one_mul, hmul]
    rw [h1, mul_one]

/-- Over a finite field `E` of characteristic `2` and odd degree `[E : 𝔽₂]`, the multiplicative
inverse `x ↦ x⁻¹` is almost perfect nonlinear (`1`-differential uniformity `2`). -/
theorem isAlmostPerfectCNonlinear_inv_of_odd
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hodd : Odd (Module.finrank (ZMod 2) E)) :
    FiniteField.IsAlmostPerfectCNonlinear E (fun x : E ↦ x⁻¹) 1 := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two
  rw [FiniteField.isAlmostPerfectCNonlinear_iff]
  refine le_antisymm ?_ ?_
  · refine FiniteField.cDiffUniformity_le_iff.mpr fun a b ha_imp ↦ ?_
    have ha : a ≠ 0 := ha_imp rfl
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [cDiffCount_inv_zero ha]; omega
    · rcases eq_or_ne b a⁻¹ with rfl | hb1
      · rw [FiniteField.cDiffCount_eq_card_filter]
        have hno_t : ¬ ∃ t : E, t ^ 2 + t + 1 = 0 := by
          rw [exists_sq_add_self_add_one_eq_zero_iff_even]
          exact Nat.not_even_iff_odd.mpr hodd
        have hsub : (Finset.univ.filter fun x : E ↦ (x + a)⁻¹ - 1 * x⁻¹ = a⁻¹) ⊆ {0, a} := by
          intro x hx
          by_contra hx0a
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx0a
          have hq := (inv_diff_eq_inv_iff_quadratic ha hx0a.1 hx0a.2).mp
            (Finset.mem_filter.mp hx).2
          exact hno_t ⟨x * a⁻¹, hq⟩
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · exact cDiffCount_inv_ne_inv_le_two ha hb0 hb1
  · have hle := FiniteField.cDiffCount_le_cDiffUniformity (F := E) (f := fun x : E ↦ x⁻¹)
      (c := 1) (a := 1) (b := 1) fun _ ↦ one_ne_zero
    rw [FiniteField.cDiffCount_eq_card_filter] at hle
    have h0mem : (0 : E) ∈ Finset.univ.filter fun x : E ↦ (x + 1)⁻¹ - 1 * x⁻¹ = 1 := by
      simp
    have h1mem : (1 : E) ∈ Finset.univ.filter fun x : E ↦ (x + 1)⁻¹ - 1 * x⁻¹ = 1 := by
      simp [CharTwo.add_self_eq_zero, CharTwo.neg_eq]
    have hsub : ({0, 1} : Finset E) ⊆
        Finset.univ.filter fun x : E ↦ (x + 1)⁻¹ - 1 * x⁻¹ = 1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0mem
      · rw [Finset.mem_singleton.mp hx1]; exact h1mem
    have h2 : 2 ≤ (Finset.univ.filter fun x : E ↦ (x + 1)⁻¹ - 1 * x⁻¹ = 1).card := by
      rw [← Finset.card_pair (zero_ne_one (α := E))]
      exact Finset.card_le_card hsub
    exact h2.trans hle

/-- Over a finite field `E` of characteristic `2` and even degree `[E : 𝔽₂]`, the
multiplicative inverse `x ↦ x⁻¹` is differentially `(1, 4)`-uniform. -/
theorem isDifferentiallyCUniform_inv_four_of_even
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (heven : Even (Module.finrank (ZMod 2) E)) :
    FiniteField.IsDifferentiallyCUniform E (fun x : E ↦ x⁻¹) 1 4 := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two
  rw [FiniteField.isDifferentiallyCUniform_iff]
  refine le_antisymm ?_ ?_
  · refine FiniteField.cDiffUniformity_le_iff.mpr fun a b ha_imp ↦ ?_
    have ha : a ≠ 0 := ha_imp rfl
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [cDiffCount_inv_zero ha]; omega
    · rcases eq_or_ne b a⁻¹ with rfl | hb1
      · rw [FiniteField.cDiffCount_eq_card_filter]
        let Q : Polynomial E :=
          Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C (a ^ 2)
        have hQ2 : Q.coeff 2 = 1 := by
          simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_C]
          simp
        have hQ0 : Q ≠ 0 := fun h ↦
          one_ne_zero (α := E) (hQ2.symm.trans (by rw [h, Polynomial.coeff_zero]))
        have hQdeg : Q.natDegree ≤ 2 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
          simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_C]
          split_ifs <;> first | omega | simp
        have hsub : (Finset.univ.filter fun x : E ↦ (x + a)⁻¹ - 1 * x⁻¹ = a⁻¹) ⊆
            {0, a} ∪ Q.roots.toFinset := by
          intro x hx
          by_cases hx0 : x = 0
          · simp [hx0]
          · by_cases hxa : x = a
            · simp [hxa]
            · have hq := (inv_diff_eq_inv_iff_quadratic ha hx0 hxa).mp
                (Finset.mem_filter.mp hx).2
              have hroot : x ^ 2 + a * x + a ^ 2 = 0 := by
                have hmul := congrArg (fun z : E ↦ z * a ^ 2) hq
                calc x ^ 2 + a * x + a ^ 2
                    = (x * (a⁻¹ * a)) ^ 2 + a * (x * (a⁻¹ * a)) + a ^ 2 := by
                        rw [inv_mul_cancel₀ ha, mul_one]
                  _ = ((x * a⁻¹) ^ 2 + (x * a⁻¹) + 1) * a ^ 2 := by ring
                  _ = 0 := by simpa using hmul
              refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
                ((Polynomial.mem_roots hQ0).mpr ?_))
              simpa [Q, Polynomial.IsRoot.def] using hroot
        have hcardQ : Q.roots.toFinset.card ≤ 2 :=
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two hcardQ))
      · exact (cDiffCount_inv_ne_inv_le_two ha hb0 hb1).trans (by decide)
  · obtain ⟨t, ht⟩ := exists_sq_add_self_add_one_eq_zero_iff_even.mpr heven
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    have ht1 : t ≠ 1 := by
      rintro rfl
      have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
      have h10 : (1 : E) = 0 := by linear_combination ht - h11
      exact one_ne_zero h10
    have htp1_0 : t + 1 ≠ 0 := fun h ↦ ht1 (CharTwo.add_eq_zero.mp h)
    have htp1_1 : t + 1 ≠ 1 := fun h ↦ ht0 (by linear_combination h)
    have ht_tp1 : t ≠ t + 1 := fun h ↦ one_ne_zero (by linear_combination -h)
    have hinv_t : t⁻¹ = t + 1 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination ht - h2
    have hinv_tp1 : (t + 1)⁻¹ = t := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_comm]
      linear_combination ht - h2
    let S : Finset E := Finset.univ.filter fun x : E ↦ (x + 1)⁻¹ - 1 * x⁻¹ = 1
    have h0mem : (0 : E) ∈ S := by simp [S]
    have h1mem : (1 : E) ∈ S := by simp [S, CharTwo.add_self_eq_zero, CharTwo.neg_eq]
    have htmem : t ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, one_mul, sub_eq_add_neg,
        CharTwo.neg_eq, hinv_tp1, hinv_t]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have htp1mem : t + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, one_mul, sub_eq_add_neg,
        CharTwo.neg_eq]
      rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero, hinv_t, hinv_tp1]
      linear_combination t * h2
    have hcard4 : ({0, 1, t, t + 1} : Finset E).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ht_tp1]
      · simp [ht1.symm, htp1_1.symm]
      · simp [ht0.symm, htp1_0.symm, zero_ne_one]
    have hsub : ({0, 1, t, t + 1} : Finset E) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h0mem
      · exact h1mem
      · exact htmem
      · exact htp1mem
    have hle := FiniteField.cDiffCount_le_cDiffUniformity (F := E) (f := fun x : E ↦ x⁻¹)
      (c := 1) (a := 1) (b := 1) fun _ ↦ one_ne_zero
    rw [FiniteField.cDiffCount_eq_card_filter] at hle
    exact (hcard4 ▸ Finset.card_le_card hsub).trans hle

/-! ### 2. Non-Gbentness of Linear Maiorana–McFarland Sums -/

private lemma trace_smul_mul {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (c : ZMod 2) (x y : E) :
    c * Algebra.trace (ZMod 2) E (x * y) = Algebra.trace (ZMod 2) E (x * (c • y)) := by
  rw [← smul_eq_mul, ← map_smul, mul_smul_comm]

private lemma not_isBivariateGbent_coeff_formula
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (α : Fin (k + 1) → E) (hα : LinearIndependent (ZMod 2) α)
    (h : Fin (k + 1) → E → ZMod 2) :
    let f : Fin (k + 1) → E × E → ZMod 2 := fun i q ↦
      Algebra.trace (ZMod 2) E (q.1 * (α i * q.2)) + h i q.2
    let βOf : (Fin k → ZMod 2) → E := fun c ↦
      α ⟨k, Nat.lt_succ_self k⟩ + ∑ j : Fin k, c j • α ⟨j.val, by omega⟩
    (∀ c : Fin k → ZMod 2, βOf c ≠ 0) ∧
      Function.Injective βOf ∧
      (IsBivariateGbent (genBoolBitsEquiv f) →
        ∀ (c₀ c₁ c₂ c₃ : Fin k → ZMod 2), c₀ + c₁ + c₂ = c₃ →
          (βOf c₀)⁻¹ + (βOf c₁)⁻¹ + (βOf c₂)⁻¹ + (βOf c₃)⁻¹ = 0) := by
  have : CharP E 2 := charP_two
  intro f βOf
  have hβ_ne : ∀ c : Fin k → ZMod 2, βOf c ≠ 0 := by
    intro c h0
    let d : Fin (k + 1) → ZMod 2 := fun i ↦ if hi : i.val < k then c ⟨i.val, hi⟩ else 1
    have hsum : ∑ i : Fin (k + 1), d i • α i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [d, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, one_smul, add_comm]
      exact h0
    have hd := Fintype.linearIndependent_iff.mp hα d hsum ⟨k, Nat.lt_succ_self k⟩
    simp [d] at hd
  have hβ_inj : Function.Injective βOf := by
    intro c₁ c₂ heq
    ext j
    let d : Fin (k + 1) → ZMod 2 :=
      fun i ↦ if hi : i.val < k then c₁ ⟨i.val, hi⟩ - c₂ ⟨i.val, hi⟩ else 0
    have hsum : ∑ i : Fin (k + 1), d i • α i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [d, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, zero_smul, add_zero]
      have heq' : ∑ j : Fin k, (c₁ j - c₂ j) • α ⟨j.val, by omega⟩ = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (by linear_combination heq)
      exact heq'
    have hd := Fintype.linearIndependent_iff.mp hα d hsum ⟨j.val, by omega⟩
    simp only [d, Fin.isLt, ↓reduceDIte, Fin.eta] at hd
    exact sub_eq_zero.mp hd
  refine ⟨hβ_ne, hβ_inj, fun hgb c₀ c₁ c₂ c₃ hcsum ↦ ?_⟩
  have hadd := ((isBivariateGbent_iff_dual_add_eq (by omega : 1 ≤ k + 1) f).mp hgb).2
  let gOf : (Fin k → ZMod 2) → E × E → ZMod 2 := fun c q ↦
    f ⟨k, Nat.lt_succ_self k⟩ q + ∑ j : Fin k, c j * f ⟨j.val, by omega⟩ q
  let hOf : (Fin k → ZMod 2) → E → ZMod 2 := fun c y ↦
    h ⟨k, Nat.lt_succ_self k⟩ y + ∑ j : Fin k, c j * h ⟨j.val, by omega⟩ y
  have hg_mem : ∀ c : Fin k → ZMod 2, gOf c ∈ bitAffineSpace f := fun c ↦
    (mem_bitAffineSpace_iff (by omega : 1 ≤ k + 1)).mpr ⟨c, rfl⟩
  have hg_eq : ∀ (c : Fin k → ZMod 2) (q : E × E),
      gOf c q = Algebra.trace (ZMod 2) E (q.1 * (βOf c * q.2)) + hOf c q.2 := fun c q ↦ by
    dsimp only [gOf, f, hOf, βOf]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have htr : Algebra.trace (ZMod 2) E (q.1 * (α ⟨k, Nat.lt_succ_self k⟩ * q.2)) +
        ∑ j : Fin k, c j * Algebra.trace (ZMod 2) E (q.1 * (α ⟨j.val, by omega⟩ * q.2)) =
        Algebra.trace (ZMod 2) E (q.1 * ((α ⟨k, Nat.lt_succ_self k⟩ +
          ∑ j : Fin k, c j • α ⟨j.val, by omega⟩) * q.2)) := by
      simp_rw [trace_smul_mul, ← smul_mul_assoc, ← map_sum, ← map_add, ← Finset.mul_sum,
        ← Finset.sum_mul, ← mul_add, ← add_mul]
    rw [← htr]
    ring
  have hdual_c : ∀ (c : Fin k → ZMod 2) (p : E × E),
      bivariateBentDual (gOf c) p =
        Algebra.trace (ZMod 2) E (p.2 * ((βOf c)⁻¹ * p.1)) + hOf c ((βOf c)⁻¹ * p.1) :=
    fun c p ↦ by
      let π : Equiv.Perm E := Equiv.mulLeft₀ (βOf c) (hβ_ne c)
      have hg_mm : gOf c = fun q : E × E ↦
          Algebra.trace (ZMod 2) E (q.1 * π q.2) + hOf c q.2 :=
        funext fun q ↦ hg_eq c q
      rw [hg_mm]
      exact bivariateBentDual_maioranaMcFarland π (hOf c) p
  have hg3 : gOf c₀ + gOf c₁ + gOf c₂ = gOf c₃ := by
    ext q
    simp only [Pi.add_apply, gOf]
    have htop : f ⟨k, Nat.lt_succ_self k⟩ q + f ⟨k, Nat.lt_succ_self k⟩ q = 0 :=
      CharTwo.add_self_eq_zero _
    have hsum_j : ∑ j : Fin k, c₀ j * f ⟨j.val, by omega⟩ q +
        ∑ j : Fin k, c₁ j * f ⟨j.val, by omega⟩ q +
        ∑ j : Fin k, c₂ j * f ⟨j.val, by omega⟩ q =
        ∑ j : Fin k, c₃ j * f ⟨j.val, by omega⟩ q := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun hcsum j
      simp only [Pi.add_apply] at hj
      rw [← hj]; ring
    linear_combination htop + hsum_j
  have hdual_eq := hadd (gOf c₀) (hg_mem c₀) (gOf c₁) (hg_mem c₁) (gOf c₂) (hg_mem c₂)
    (gOf c₃) (hg_mem c₃) hg3
  set w : E := (βOf c₀)⁻¹ + (βOf c₁)⁻¹ + (βOf c₂)⁻¹ + (βOf c₃)⁻¹
  have hconst0 : hOf c₀ ((βOf c₀)⁻¹ * 1) + hOf c₁ ((βOf c₁)⁻¹ * 1) +
      hOf c₂ ((βOf c₂)⁻¹ * 1) + hOf c₃ ((βOf c₃)⁻¹ * 1) = 0 := by
    have hp := congrFun hdual_eq (1, 0)
    simp only [Pi.add_apply, hdual_c, zero_mul, map_zero, zero_add] at hp
    exact CharTwo.add_eq_zero.mpr hp
  have htr0 : ∀ y : E, Algebra.trace (ZMod 2) E (y * w) = 0 := fun y ↦ by
    have hp := congrFun hdual_eq (1, y)
    simp only [Pi.add_apply, hdual_c] at hp
    have hp0 := CharTwo.add_eq_zero.mpr hp
    have htr_sum : Algebra.trace (ZMod 2) E (y * ((βOf c₀)⁻¹ * 1)) +
        Algebra.trace (ZMod 2) E (y * ((βOf c₁)⁻¹ * 1)) +
        Algebra.trace (ZMod 2) E (y * ((βOf c₂)⁻¹ * 1)) +
        Algebra.trace (ZMod 2) E (y * ((βOf c₃)⁻¹ * 1)) =
        Algebra.trace (ZMod 2) E (y * w) := by
      simp only [mul_one, ← map_add, ← mul_add, w]
    linear_combination hp0 - hconst0 - htr_sum
  by_contra hw0
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod 2) E 1
  have h1 := htr0 (a * w⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hw0, mul_one, ha] at h1
  exact one_ne_zero h1

/-- **Proposition 4.9 (`\label{ex: negabent}`, lines 1206–1234)**: for linearly independent
`α₀, …, α_k ∈ E` over `𝔽₂` with `k > 2` (if `[E : 𝔽₂]` is odd) or `k > 3` (if `[E : 𝔽₂]` is
even) and arbitrary `hᵢ : E → ZMod 2`, the generalized Boolean function
`F(x, y) = ∑_{i=0}^k 2^i (Tr(x α_i y) + h_i(y))` is not bivariate gbent. -/
theorem not_isBivariateGbent_linear_inv
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (α : Fin (k + 1) → E) (hα : LinearIndependent (ZMod 2) α)
    (hodd : Odd (Module.finrank (ZMod 2) E) → 2 < k)
    (heven : Even (Module.finrank (ZMod 2) E) → 3 < k)
    (h : Fin (k + 1) → E → ZMod 2) :
    ¬ IsBivariateGbent
        (genBoolBitsEquiv (fun (i : Fin (k + 1)) (q : E × E) ↦
          Algebra.trace (ZMod 2) E (q.1 * (α i * q.2)) + h i q.2)) := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two
  intro hgb
  obtain ⟨_, hβ_inj, hinv_sum⟩ := not_isBivariateGbent_coeff_formula α hα h
  let βOf : (Fin k → ZMod 2) → E := fun c ↦
    α ⟨k, Nat.lt_succ_self k⟩ + ∑ j : Fin k, c j • α ⟨j.val, by omega⟩
  change Function.Injective βOf at hβ_inj
  have hz2_inv : ∀ x : E, x + x = 0 := CharTwo.add_self_eq_zero
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have hk2 : 2 < k := by
    rcases Nat.even_or_odd (Module.finrank (ZMod 2) E) with he | ho
    · have := heven he; omega
    · exact hodd ho
  let cOf : ℕ → Fin k → ZMod 2 := fun m j ↦ if j.val = m then 1 else 0
  let c₀ : Fin k → ZMod 2 := cOf 0
  let c₁ : Fin k → ZMod 2 := cOf 1
  let c₂ : Fin k → ZMod 2 := cOf 2
  let c₃ : Fin k → ZMod 2 := c₀ + c₁ + c₂
  have hsum1 := hinv_sum hgb c₀ c₁ c₂ c₃ rfl
  let β₀ := βOf c₀
  let β₁ := βOf c₁
  let β₂ := βOf c₂
  let β₃ := βOf c₃
  have hβ_add1 : β₀ + β₁ + β₂ = β₃ := by
    dsimp only [β₀, β₁, β₂, β₃, βOf, c₃]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    linear_combination hz2_inv (α ⟨k, Nat.lt_succ_self k⟩)
  have h01 : c₀ ≠ c₁ := fun h ↦ by simpa [c₀, c₁, cOf] using congrFun h ⟨0, by omega⟩
  let δ : E := β₀ + β₁
  let b : E := β₀⁻¹ + β₁⁻¹
  have hδ0 : δ ≠ 0 := fun h ↦ h01 (hβ_inj (CharTwo.add_eq_zero.mp h))
  let S : Finset E := Finset.univ.filter fun x : E ↦ (x + δ)⁻¹ - 1 * x⁻¹ = b
  have hsol : ∀ x y : E, x + δ = y → x⁻¹ + y⁻¹ = b → x ∈ S := fun x y hxy hinv ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, one_mul, sub_eq_add_neg,
      CharTwo.neg_eq, hxy, add_comm y⁻¹ x⁻¹]
    exact hinv
  have hm0 : β₀ ∈ S := hsol β₀ β₁ (by dsimp only [δ]; linear_combination β₀ * h2) rfl
  have hm1 : β₁ ∈ S := hsol β₁ β₀ (by dsimp only [δ]; linear_combination β₁ * h2)
    (by dsimp only [b]; ring)
  have hm2 : β₂ ∈ S := hsol β₂ β₃ (by dsimp only [δ]; linear_combination hβ_add1)
    (by dsimp only [b]; linear_combination hsum1 - b * h2)
  have hm3 : β₃ ∈ S := hsol β₃ β₂
    (by dsimp only [δ]; linear_combination -hβ_add1 + (β₀ + β₁) * h2)
    (by dsimp only [b]; linear_combination hsum1 - b * h2)
  have hle : S.card ≤ FiniteField.cDiffUniformity E (fun x : E ↦ x⁻¹) 1 := by
    have hle' := FiniteField.cDiffCount_le_cDiffUniformity (F := E) (f := fun x : E ↦ x⁻¹)
      (c := 1) (a := δ) (b := b) fun _ ↦ hδ0
    rwa [FiniteField.cDiffCount_eq_card_filter] at hle'
  rcases Nat.even_or_odd (Module.finrank (ZMod 2) E) with hE_even | hE_odd
  · have hk : 3 < k := heven hE_even
    have hc4 : FiniteField.cDiffUniformity E (fun x : E ↦ x⁻¹) 1 = 4 :=
      (FiniteField.isDifferentiallyCUniform_iff E (fun x : E ↦ x⁻¹) 1 4).mp
        (isDifferentiallyCUniform_inv_four_of_even hE_even)
    let c₂' : Fin k → ZMod 2 := cOf 3
    let c₃' : Fin k → ZMod 2 := c₀ + c₁ + c₂'
    have hsum2 := hinv_sum hgb c₀ c₁ c₂' c₃' rfl
    let β₂' := βOf c₂'
    let β₃' := βOf c₃'
    have hβ_add2 : β₀ + β₁ + β₂' = β₃' := by
      dsimp only [β₀, β₁, β₂', β₃', βOf, c₃']
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      linear_combination hz2_inv (α ⟨k, Nat.lt_succ_self k⟩)
    have hm2' : β₂' ∈ S := hsol β₂' β₃' (by dsimp only [δ]; linear_combination hβ_add2)
      (by dsimp only [b]; linear_combination hsum2 - b * h2)
    have hm3' : β₃' ∈ S := hsol β₃' β₂'
      (by dsimp only [δ]; linear_combination -hβ_add2 + (β₀ + β₁) * h2)
      (by dsimp only [b]; linear_combination hsum2 - b * h2)
    let p6 : Fin 6 → Fin k → ZMod 2 := ![c₀, c₁, c₂, c₃, c₂', c₃']
    let w6 : Fin 6 → Fin 4 → ZMod 2 :=
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
        ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 1]]
    have hw6 : ∀ (i : Fin 6) (t : Fin 4), p6 i ⟨t.val, by omega⟩ = w6 i t := by
      intro i t
      fin_cases i <;> fin_cases t <;> simp [p6, w6, c₀, c₁, c₂, c₃, c₂', c₃', cOf]
    have hp6_inj : Function.Injective p6 := fun i j hij ↦
      (by decide : Function.Injective w6)
        (funext fun t ↦ by rw [← hw6 i t, ← hw6 j t, hij])
    let T : Finset E := Finset.univ.image (fun i : Fin 6 ↦ βOf (p6 i))
    have hTsub : T ⊆ S := by
      rw [Finset.image_subset_iff]
      intro i _
      fin_cases i <;> [exact hm0; exact hm1; exact hm2; exact hm3; exact hm2'; exact hm3']
    have h6 : 6 ≤ S.card := by
      have hcard : T.card = 6 := by
        dsimp only [T]
        rw [Finset.card_image_of_injective Finset.univ (f := fun i : Fin 6 ↦ βOf (p6 i))
          (hβ_inj.comp hp6_inj), Finset.card_fin]
      exact hcard ▸ Finset.card_le_card hTsub
    omega
  · have hc2 : FiniteField.cDiffUniformity E (fun x : E ↦ x⁻¹) 1 = 2 :=
      (FiniteField.isAlmostPerfectCNonlinear_iff E (fun x : E ↦ x⁻¹) 1).mp
        (isAlmostPerfectCNonlinear_inv_of_odd hE_odd)
    let p4 : Fin 4 → Fin k → ZMod 2 := ![c₀, c₁, c₂, c₃]
    let w4 : Fin 4 → Fin 3 → ZMod 2 :=
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]
    have hw4 : ∀ (i : Fin 4) (t : Fin 3), p4 i ⟨t.val, by omega⟩ = w4 i t := by
      intro i t
      fin_cases i <;> fin_cases t <;> simp [p4, w4, c₀, c₁, c₂, c₃, cOf]
    have hp4_inj : Function.Injective p4 := fun i j hij ↦
      (by decide : Function.Injective w4)
        (funext fun t ↦ by rw [← hw4 i t, ← hw4 j t, hij])
    let T : Finset E := Finset.univ.image (fun i : Fin 4 ↦ βOf (p4 i))
    have hTsub : T ⊆ S := by
      rw [Finset.image_subset_iff]
      intro i _
      fin_cases i <;> [exact hm0; exact hm1; exact hm2; exact hm3]
    have h4 : 4 ≤ S.card := by
      have hcard : T.card = 4 := by
        dsimp only [T]
        rw [Finset.card_image_of_injective Finset.univ (f := fun i : Fin 4 ↦ βOf (p4 i))
          (hβ_inj.comp hp4_inj), Finset.card_fin]
      exact hcard ▸ Finset.card_le_card hTsub
    omega

/-- Non-vacuity witness for Proposition 4.9 in odd degree: on
`GaloisField 2 5` (`k = 3`), there exist `4` linearly independent elements giving a non-gbent
linear Maiorana–McFarland sum for any `h : Fin 4 → GaloisField 2 5 → ZMod 2`. -/
theorem exists_not_isBivariateGbent_linear_inv_odd :
    ∃ α : Fin 4 → GaloisField 2 5,
      LinearIndependent (ZMod 2) α ∧
      ∀ h : Fin 4 → GaloisField 2 5 → ZMod 2,
        ¬ IsBivariateGbent
            (genBoolBitsEquiv (fun (i : Fin 4) (q : GaloisField 2 5 × GaloisField 2 5) ↦
              Algebra.trace (ZMod 2) (GaloisField 2 5) (q.1 * (α i * q.2)) + h i q.2)) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 :=
    GaloisField.finrank 2 (by decide : 5 ≠ 0)
  obtain ⟨α, hα⟩ := exists_linearIndependent_of_le_finrank
    (E := GaloisField 2 5) (r := 4) (by rw [hfin]; decide)
  refine ⟨α, hα, fun h ↦ not_isBivariateGbent_linear_inv α hα
    (fun _ ↦ by decide) (fun he ↦ by rw [hfin] at he; exact absurd he (by decide)) h⟩

/-- Non-vacuity witness for Proposition 4.9 in even degree: on
`GaloisField 2 6` (`k = 4`), there exist `5` linearly independent elements giving a non-gbent
linear Maiorana–McFarland sum for any `h : Fin 5 → GaloisField 2 6 → ZMod 2`. -/
theorem exists_not_isBivariateGbent_linear_inv_even :
    ∃ α : Fin 5 → GaloisField 2 6,
      LinearIndependent (ZMod 2) α ∧
      ∀ h : Fin 5 → GaloisField 2 6 → ZMod 2,
        ¬ IsBivariateGbent
            (genBoolBitsEquiv (fun (i : Fin 5) (q : GaloisField 2 6 × GaloisField 2 6) ↦
              Algebra.trace (ZMod 2) (GaloisField 2 6) (q.1 * (α i * q.2)) + h i q.2)) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 :=
    GaloisField.finrank 2 (by decide : 6 ≠ 0)
  obtain ⟨α, hα⟩ := exists_linearIndependent_of_le_finrank
    (E := GaloisField 2 6) (r := 5) (by rw [hfin]; decide)
  refine ⟨α, hα, fun h ↦ not_isBivariateGbent_linear_inv α hα
    (fun ho ↦ by rw [hfin] at ho; exact absurd ho (by decide)) (fun _ ↦ by decide) h⟩

/-! ### 3. `ℤ_{2^k}`-Bent Functions from Inverse Permutations -/

private lemma involutive_mul_inv {E : Type*} [Field E] {β : E} (hβ : β ≠ 0) :
    Function.Involutive (fun y : E ↦ β * y⁻¹) := by
  intro y
  dsimp only
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]

private lemma two_pow_mul_genBoolBitsEquiv {γ : Type*} {k : ℕ} (t : ℕ)
    (f : Fin k → γ → ZMod 2) (q : γ) :
    (2 ^ t : ZMod (2 ^ k)) * genBoolBitsEquiv f q =
      genBoolBitsEquiv (fun j : Fin k ↦ fun q ↦
        if hjt : t ≤ j.val then f ⟨j.val - t, by omega⟩ q else 0) q := by
  rw [genBoolBitsEquiv_apply, genBoolBitsEquiv_apply, zmodTwoPowFromBits_def,
    zmodTwoPowFromBits_def, Finset.mul_sum]
  let f' : Fin k → γ → ZMod 2 := fun j q ↦
    if hjt : t ≤ j.val then f ⟨j.val - t, by omega⟩ q else 0
  have hlhs_split :
      (∑ j : Fin k, (2 ^ t : ZMod (2 ^ k)) *
          ((2 ^ j.val : ZMod (2 ^ k)) * ((f j q).val : ZMod (2 ^ k)))) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ t + i.val < k),
          (2 ^ (t + i.val) : ZMod (2 ^ k)) * ((f i q).val : ZMod (2 ^ k)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ t + i.val < k)]
    have hhi : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ t + i.val < k),
        (2 ^ t : ZMod (2 ^ k)) *
          ((2 ^ i.val : ZMod (2 ^ k)) * ((f i q).val : ZMod (2 ^ k)))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : k ≤ t + i.val := not_lt.mp (Finset.mem_filter.mp hi).2
      have hdvd : 2 ^ k ∣ 2 ^ (t + i.val) := Nat.pow_dvd_pow 2 hge
      have hpow0 : (2 ^ (t + i.val) : ZMod (2 ^ k)) = 0 := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using
          (ZMod.natCast_eq_zero_iff (2 ^ (t + i.val)) (2 ^ k)).mpr hdvd
      rw [← mul_assoc, ← pow_add, hpow0, zero_mul]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← pow_add]
  have hrhs_split :
      (∑ j : Fin k, (2 ^ j.val : ZMod (2 ^ k)) * ((f' j q).val : ZMod (2 ^ k))) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ t ≤ j.val),
          (2 ^ j.val : ZMod (2 ^ k)) * ((f' j q).val : ZMod (2 ^ k)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ t ≤ j.val)]
    have hlo : (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ t ≤ j.val),
        (2 ^ j.val : ZMod (2 ^ k)) * ((f' j q).val : ZMod (2 ^ k))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : ¬ t ≤ j.val := (Finset.mem_filter.mp hj).2
      simp [f', hlt]
    rw [hlo, add_zero]
  rw [hlhs_split, hrhs_split]
  refine Finset.sum_bij (fun i hi ↦ ⟨t + i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun i hi ↦ by simp)
    (fun i₁ _ i₂ _ h ↦ by ext; have := congrArg Fin.val h; dsimp at this; omega)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · have hjt : t ≤ j.val := (Finset.mem_filter.mp hj).2
    have hjlt : j.val < k := j.isLt
    refine ⟨⟨j.val - t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    ext; dsimp; omega
  · have hidx : (⟨t + i.val - t, by have := i.isLt; omega⟩ : Fin k) = i := by
      ext; dsimp; omega
    dsimp only [f']
    split_ifs
    · rw [hidx]
    · omega

/-- **Theorem 4.10 (`\label{ex: inverseZk}`, lines 1238–1252)**: for linearly independent
`α₀, …, α_{k-1} ∈ E` over `𝔽₂`, the generalized Boolean function
`F(x, y) = ∑_{i=0}^{k-1} 2^i Tr(x α_i y⁻¹)` (with `0⁻¹ = 0`) is bivariate `ℤ_{2^k}`-bent. -/
theorem isBivariateZ2kBent_inverse
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (α : Fin k → E) (hα : LinearIndependent (ZMod 2) α) :
    IsBivariateZ2kBent
      (genBoolBitsEquiv (fun (i : Fin k) (q : E × E) ↦
        Algebra.trace (ZMod 2) E (q.1 * (α i * q.2⁻¹)))) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isBivariateZ2kBent_iff]
    intro c hc _
    have hval : c.val = 0 := Nat.lt_one_iff.mp (by simpa using c.val_lt)
    exact absurd (ZMod.val_injective _ (hval.trans ZMod.val_zero.symm)) hc
  · rw [isBivariateZ2kBent_iff_forall_two_pow_mul_isBivariateGbent]
    intro t ht
    let f : Fin k → E × E → ZMod 2 := fun i q ↦
      Algebra.trace (ZMod 2) E (q.1 * (α i * q.2⁻¹))
    let f' : Fin k → E × E → ZMod 2 := fun j q ↦
      if hjt : t ≤ j.val then f ⟨j.val - t, by omega⟩ q else 0
    have heq : (fun q : E × E ↦ (2 ^ t : ZMod (2 ^ k)) * genBoolBitsEquiv f q) =
        genBoolBitsEquiv f' := funext fun q ↦ two_pow_mul_genBoolBitsEquiv t f q
    rw [heq]
    refine (isBivariateGbent_iff_dual_add hk f').mpr ?_
    let βOf : (Fin (k - 1) → ZMod 2) → E := fun c ↦
      α ⟨(k - 1) - t, by omega⟩ +
        ∑ j : Fin (k - 1), if hjt : t ≤ j.val then c j • α ⟨j.val - t, by omega⟩ else 0
    have hβ_ne : ∀ c : Fin (k - 1) → ZMod 2, βOf c ≠ 0 := by
      intro c h0
      let d : Fin k → ZMod 2 := fun i ↦
        (if i.val = (k - 1) - t then 1 else 0) +
          ∑ j : Fin (k - 1),
            if hjt : t ≤ j.val then (if j.val - t = i.val then c j else 0) else 0
      have hsum : ∑ i : Fin k, d i • α i = 0 := by
        have h1 : (∑ i : Fin k, (if i.val = (k - 1) - t then (1 : ZMod 2) else 0) • α i) =
            α ⟨(k - 1) - t, by omega⟩ := by
          rw [Finset.sum_eq_single_of_mem ⟨(k - 1) - t, by omega⟩ (Finset.mem_univ _)]
          · simp
          · intro i _ hi
            have hne : i.val ≠ (k - 1) - t := fun h ↦ hi (Fin.ext h)
            simp [hne]
        have h2 : (∑ i : Fin k,
              (∑ j : Fin (k - 1),
                if hjt : t ≤ j.val then (if j.val - t = i.val then c j else 0) else 0) • α i) =
            ∑ j : Fin (k - 1), if hjt : t ≤ j.val then c j • α ⟨j.val - t, by omega⟩ else 0 := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjt : t ≤ j.val
          · simp only [hjt, ↓reduceDIte]
            rw [Finset.sum_eq_single_of_mem ⟨j.val - t, by omega⟩ (Finset.mem_univ _)]
            · simp
            · intro i _ hi
              have hne : j.val - t ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
              simp [hne]
          · simp [hjt]
        simp_rw [d, add_smul, Finset.sum_add_distrib]
        rw [h1, h2]
        exact h0
      have hd := Fintype.linearIndependent_iff.mp hα d hsum ⟨(k - 1) - t, by omega⟩
      have hd_val : d ⟨(k - 1) - t, by omega⟩ = 1 := by
        dsimp only [d]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hz : (∑ j : Fin (k - 1),
            if hjt : t ≤ j.val then
              (if j.val - t = (k - 1) - t then c j else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjt : t ≤ j.val
          · have hlt : j.val - t ≠ (k - 1) - t := by omega
            simp [hjt, hlt]
          · simp [hjt]
        rw [hz, add_zero]
      rw [hd_val] at hd
      exact one_ne_zero hd
    let gOf : (Fin (k - 1) → ZMod 2) → E × E → ZMod 2 := fun c q ↦
      f' ⟨k - 1, by omega⟩ q + ∑ j : Fin (k - 1), c j * f' ⟨j.val, by omega⟩ q
    have hg_mem : ∀ g : E × E → ZMod 2,
        g ∈ bitAffineSpace f' ↔ ∃ c : Fin (k - 1) → ZMod 2, g = gOf c :=
      fun g ↦ mem_bitAffineSpace_iff hk
    have hg_eq : ∀ (c : Fin (k - 1) → ZMod 2) (q : E × E),
        gOf c q = Algebra.trace (ZMod 2) E (q.1 * (βOf c * q.2⁻¹)) := fun c q ↦ by
      dsimp only [gOf, f', f, βOf]
      have hterm : ∀ j : Fin (k - 1),
          c j * (if hjt : t ≤ (⟨j.val, by omega⟩ : Fin k).val then
              Algebra.trace (ZMod 2) E (q.1 * (α ⟨j.val - t, by omega⟩ * q.2⁻¹)) else 0) =
            Algebra.trace (ZMod 2) E (q.1 * ((if hjt : t ≤ j.val then
              c j • α ⟨j.val - t, by omega⟩ else 0) * q.2⁻¹)) := fun j ↦ by
        by_cases hjt : t ≤ j.val
        · simp only [hjt, ↓reduceDIte]
          rw [trace_smul_mul, ← smul_mul_assoc]
        · simp [hjt]
      split_ifs
      · simp_rw [hterm, ← map_sum, ← map_add, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_add,
          ← add_mul]
      · omega
    let πOf : (Fin (k - 1) → ZMod 2) → Equiv.Perm E := fun c ↦
      (involutive_mul_inv (hβ_ne c)).toPerm (fun y : E ↦ βOf c * y⁻¹)
    have hg_mm : ∀ c : Fin (k - 1) → ZMod 2, gOf c = fun q : E × E ↦
        Algebra.trace (ZMod 2) E (q.1 * πOf c q.2) + (0 : E → ZMod 2) q.2 :=
      fun c ↦ funext fun q ↦ by rw [hg_eq c q]; simp [πOf]
    have hg_dual : ∀ (c : Fin (k - 1) → ZMod 2) (p : E × E),
        bivariateBentDual (gOf c) p =
          Algebra.trace (ZMod 2) E (p.2 * (βOf c * p.1⁻¹)) := fun c p ↦ by
      rw [hg_mm c, bivariateBentDual_maioranaMcFarland (πOf c) 0 p]
      have hsymm : (πOf c).symm p.1 = βOf c * p.1⁻¹ := by
        dsimp only [πOf]; rw [Function.Involutive.toPerm_symm]; rfl
      simp [hsymm]
    refine ⟨fun g hg ↦ ?_, fun g₀ hg₀ g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    · rcases (hg_mem g).mp hg with ⟨c, rfl⟩
      rw [hg_mm c]
      exact isBivariateBent_maioranaMcFarland (πOf c) 0
    · rcases (hg_mem g₀).mp hg₀ with ⟨c₀, rfl⟩
      rcases (hg_mem g₁).mp hg₁ with ⟨c₁, rfl⟩
      rcases (hg_mem g₂).mp hg₂ with ⟨c₂, rfl⟩
      have hsum_g : gOf c₀ + gOf c₁ + gOf c₂ = gOf (c₀ + c₁ + c₂) := by
        ext q
        have htop : f' ⟨k - 1, by omega⟩ q + f' ⟨k - 1, by omega⟩ q = 0 :=
          CharTwo.add_self_eq_zero _
        simp only [Pi.add_apply, gOf, add_mul, Finset.sum_add_distrib]
        linear_combination htop
      have hsum_β : βOf (c₀ + c₁ + c₂) = βOf c₀ + βOf c₁ + βOf c₂ := by
        have : CharP E 2 := charP_two
        dsimp only [βOf]
        have htop : α ⟨(k - 1) - t, by omega⟩ + α ⟨(k - 1) - t, by omega⟩ = 0 :=
          CharTwo.add_self_eq_zero _
        have hsum_j : ∑ j : Fin (k - 1), (if hjt : t ≤ j.val then
              (c₀ j + c₁ j + c₂ j) • α ⟨j.val - t, by omega⟩ else 0) =
            ∑ j : Fin (k - 1), (if hjt : t ≤ j.val then
                c₀ j • α ⟨j.val - t, by omega⟩ else 0) +
              ∑ j : Fin (k - 1), (if hjt : t ≤ j.val then
                c₁ j • α ⟨j.val - t, by omega⟩ else 0) +
              ∑ j : Fin (k - 1), (if hjt : t ≤ j.val then
                c₂ j • α ⟨j.val - t, by omega⟩ else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp [add_smul]
        simp only [Pi.add_apply]
        rw [hsum_j]
        linear_combination -htop
      ext p
      rw [hsum_g, hg_dual (c₀ + c₁ + c₂) p, hsum_β]
      simp only [Pi.add_apply, hg_dual, add_mul, mul_add, map_add]

/-- Non-completeness of the multiplicative inverse permutations `y ↦ α * y⁻¹` (Section 4.2,
line 1236): for any nonzero `α` in a finite field `E` of characteristic `2`, the map
`y ↦ α * y⁻¹ + y` is not bijective because `0` and the unique square root `s` of `α` both map
to `0`. -/
theorem not_bijective_mul_inv_add_self
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {α : E} (hα : α ≠ 0) :
    ¬ Function.Bijective (fun y : E ↦ α * y⁻¹ + y) := by
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two
  have hsq_inj : Function.Injective (fun s : E ↦ s ^ 2) := by
    intro s₁ s₂ hs
    dsimp only at hs
    have hdiff : (s₁ + s₂) ^ 2 = 0 := by
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      linear_combination hs + (s₂ ^ 2 + s₁ * s₂) * h2
    exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have hsq_surj : Function.Surjective (fun s : E ↦ s ^ 2) :=
    (Finite.injective_iff_surjective.mp hsq_inj)
  obtain ⟨s, hs⟩ := hsq_surj α
  dsimp only at hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hs
    exact hα hs.symm
  have h0 : (fun y : E ↦ α * y⁻¹ + y) 0 = 0 := by simp
  have hs_val : (fun y : E ↦ α * y⁻¹ + y) s = 0 := by
    dsimp only
    rw [← hs, sq, mul_assoc, mul_inv_cancel₀ hs0, mul_one, CharTwo.add_self_eq_zero]
  intro hbij
  exact hs0 (hbij.1 (hs_val.trans h0.symm))

/-- Non-vacuity witness for Theorem 4.10 on `GaloisField 2 3` for
`k = 3`: there exist `3` linearly independent elements in `GaloisField 2 3` yielding a
bivariate `ℤ₈`-bent function from multiplicative inverse permutations. -/
theorem exists_isBivariateZ2kBent_inverse_galoisField_two_three :
    ∃ α : Fin 3 → GaloisField 2 3,
      LinearIndependent (ZMod 2) α ∧
      IsBivariateZ2kBent
        (genBoolBitsEquiv (fun (i : Fin 3) (q : GaloisField 2 3 × GaloisField 2 3) ↦
          Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (α i * q.2⁻¹)))) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide : 3 ≠ 0)
  obtain ⟨α, hα⟩ := exists_linearIndependent_of_le_finrank
    (E := GaloisField 2 3) (r := 3) (by rw [hfin])
  exact ⟨α, hα, isBivariateZ2kBent_inverse α hα⟩

end Papers.arxiv_2402_05677
