/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPowerSeries.Order

import PaperLib.AlgebraicGeometry.ArtinModuli.StandardBasisFlatness
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPowerSeries.Derivative

/-!
# Ordinary Plane Curve Singularities and Milnor/Tjurina Numbers

Formal power series theory in `MvPowerSeries (Fin 2) K` for ordinary plane curve singularities,
built directly on `MvPowerSeries.order` and `MvPowerSeries.homogeneousComponentPolynomial`:
1. Homogeneous degree pieces `homogeneousComponentPolynomial`, `MvPowerSeries.order` bridges, and
   smooth formal branches `IsSmoothBranch`;
2. Ordinary $r$-fold singularities `IsOrdinarySingularity` ($r \ge 2$, square-free initial form),
   coprimality of partial derivatives of square-free binary forms in characteristic zero, and the
   branch-product characterization via pairwise linearly independent tangents;
3. Homogeneous Koszul and $\mathfrak{m}$-adic initial-ideal theory yielding
   $\mathfrak{m}^{2m - 1} \subseteq (p, q)$, initial-ideal preservation, and
   $\mathrm{length}_K(K\llbracket X_0, X_1 \rrbracket / (p, q)) = m^2$, giving $\mu(f) = (r - 1)^2$
   for every ordinary $r$-fold singularity and automatic $\tau(f) = \mu(f) = (r - 1)^2$ for
   $r \in \{2, 3, 4\}$.

## Main declarations
- `coeff_homogeneousComponentPolynomial`, `homogeneousComponentPolynomial_add`,
  `homogeneousComponentPolynomial_pderiv`, `homogeneousComponentPolynomial_coe_mvPolynomial`,
  `homogeneousComponentPolynomial_mul_of_le_order`, `le_order_iff_mem_maximalIdeal_pow`,
  `order_unit_mul`, `order_mul_eq_add`, `order_finset_prod_eq_sum`, `IsSmoothBranch`.
- `IsOrdinarySingularity`, `isOrdinarySingularity_unit_mul`,
  `isRelPrime_pderiv_of_squarefree_isHomogeneous`,
  `squarefree_of_isRelPrime_pderiv`, `prime_of_isHomogeneous_one`,
  `linearIndependent_pair_iff_not_associated`,
  `isOrdinarySingularity_prod_isSmoothBranch`.
- `biExp`, `biExp_def`, `biExp_zero`,
  `biExp_one`, `biExp_degree`,
  `maximalIdeal_pow_le_span_of_isRelPrime_initialForm`,
  `homogeneousComponentPolynomial_mem_span_of_mem_span_of_isRelPrime`,
  `length_quotient_span_pair_of_isRelPrime_initialForm`,
  `jacobianIdeal_eq_span_pair`, `pderiv_order_and_coprime`,
  `IsOrdinarySingularity.milnorNumber_eq`,
  `IsOrdinarySingularity.tjurinaNumber_eq_of_le_four`.

## Source correspondence
Corresponds to ordinary $r$-fold singularity multiplicity and Tjurina-vs-Milnor background for
Section 1 and Section 3 (Proposition 3.1, Theorem 1.5, Theorem 1.8, Examples 1--2) of
`arXiv:2412.08436` (`source.tex`, lines 83--85, 111--116, 137--143, 199--268).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open MvPowerSeries

/-! ### 1. Homogeneous degree pieces, order, and smooth branches -/

section HomogeneousComponentPolyHelpers
variable {σ R : Type*} [Finite σ] [CommSemiring R]

/-- The `d`-th coefficient of `homogeneousComponentPolynomial n f` is `coeff d f` if `d.degree = n`,
else `0`. -/
theorem coeff_homogeneousComponentPolynomial (n : ℕ) (f : MvPowerSeries σ R)
    (d : σ →₀ ℕ) :
    (homogeneousComponentPolynomial n f).coeff d = if d.degree = n then coeff d f else 0 := by
  rw [← MvPolynomial.coeff_coe, coe_homogeneousComponentPolynomial, coeff_homogeneousComponent]

/-- The degree-`n` polynomial component of `0` is `0`. -/
theorem homogeneousComponentPolynomial_zero (n : ℕ) :
    homogeneousComponentPolynomial n (0 : MvPowerSeries σ R) = 0 := by
  ext d; simp [coeff_homogeneousComponentPolynomial]

/-- The degree-`0` polynomial component of `f` is `MvPolynomial.C (constantCoeff f)`. -/
theorem homogeneousComponentPolynomial_zero_degree (f : MvPowerSeries σ R) :
    homogeneousComponentPolynomial 0 f = MvPolynomial.C (constantCoeff f) :=
  MvPolynomial.coe_injective σ R <| by
    rw [coe_homogeneousComponentPolynomial, homogeneousComponent_zero, MvPolynomial.coe_C]

/-- `homogeneousComponentPolynomial n` preserves addition. -/
theorem homogeneousComponentPolynomial_add (n : ℕ) (f g : MvPowerSeries σ R) :
    homogeneousComponentPolynomial n (f + g) =
      homogeneousComponentPolynomial n f + homogeneousComponentPolynomial n g :=
  MvPolynomial.coe_injective σ R <| by
    simp only [coe_homogeneousComponentPolynomial, MvPolynomial.coe_add, map_add]

/-- `homogeneousComponentPolynomial n` preserves scalar multiplication. -/
theorem homogeneousComponentPolynomial_smul (n : ℕ) (c : R)
    (f : MvPowerSeries σ R) :
    homogeneousComponentPolynomial n (c • f) = c • homogeneousComponentPolynomial n f := by
  ext d; simp only [coeff_homogeneousComponentPolynomial, MvPolynomial.coeff_smul, map_smul,
    smul_eq_mul]
  split_ifs <;> simp

/-- `homogeneousComponentPolynomial n` commutes with multiplication by `C a`. -/
theorem homogeneousComponentPolynomial_C_mul (n : ℕ) (a : R)
    (f : MvPowerSeries σ R) :
    homogeneousComponentPolynomial n (C a * f) =
      MvPolynomial.C a * homogeneousComponentPolynomial n f := by
  rw [← smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, homogeneousComponentPolynomial_smul]

/-- Partial differentiation shifts `homogeneousComponentPolynomial` down by one degree. -/
theorem homogeneousComponentPolynomial_pderiv (n : ℕ) (i : σ) (f : MvPowerSeries σ R) :
    homogeneousComponentPolynomial n (pderiv i f) =
      MvPolynomial.pderiv i (homogeneousComponentPolynomial (n + 1) f) := by
  classical ext d
  rw [coeff_homogeneousComponentPolynomial, MvPolynomial.coeff_pderiv,
    coeff_homogeneousComponentPolynomial, coeff_pderiv]
  have hdeg : (d + Finsupp.single i 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  by_cases h : d.degree = n <;> simp [hdeg, h]

/-- The degree-`n` polynomial component of a coerced polynomial is its degree-`n` component. -/
theorem homogeneousComponentPolynomial_coe_mvPolynomial (n : ℕ)
    (p : MvPolynomial σ R) :
    homogeneousComponentPolynomial n (p : MvPowerSeries σ R) =
      MvPolynomial.homogeneousComponent n p := by
  ext d
  rw [coeff_homogeneousComponentPolynomial, MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_coe, Finsupp.degree_eq_weight_one]

/-- Coercing a homogeneous degree-`n` polynomial preserves `homogeneousComponentPolynomial n`. -/
theorem homogeneousComponentPolynomial_coe_of_isHomogeneous {n : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous n) : homogeneousComponentPolynomial n (p : MvPowerSeries σ R) = p := by
  rw [homogeneousComponentPolynomial_coe_mvPolynomial, MvPolynomial.homogeneousComponent_eq_self hp]

/-- Lower-degree polynomial homogeneous components vanish below `f.order`. -/
theorem homogeneousComponentPolynomial_eq_zero_of_lt_order {n : ℕ} {f : MvPowerSeries σ R}
    (hn : (n : ℕ∞) < f.order) : homogeneousComponentPolynomial n f = 0 :=
  MvPolynomial.coe_injective σ R <| by
    rw [coe_homogeneousComponentPolynomial, MvPolynomial.coe_zero]
    exact homogeneousComponent_of_lt_order_eq_zero hn

/-- If `f.order = (r : ℕ∞)`, its degree-`r` polynomial component is nonzero. -/
theorem homogeneousComponentPolynomial_ne_zero_of_order_eq {r : ℕ} {f : MvPowerSeries σ R}
    (hf : f.order = (r : ℕ∞)) : homogeneousComponentPolynomial r f ≠ 0 := fun h0 ↦
  homogeneousComponent_of_order hf.symm (by
    rw [← coe_homogeneousComponentPolynomial, h0, MvPolynomial.coe_zero])

/-- If `(r : ℕ∞) ≤ f.order` and `(s : ℕ∞) ≤ g.order`, the degree-`(r + s)` polynomial part of
`f * g` is the product of the initial parts. -/
theorem homogeneousComponentPolynomial_mul_of_le_order {r s : ℕ} {f g : MvPowerSeries σ R}
    (hf : (r : ℕ∞) ≤ f.order) (hg : (s : ℕ∞) ≤ g.order) :
    homogeneousComponentPolynomial (r + s) (f * g) =
      homogeneousComponentPolynomial r f * homogeneousComponentPolynomial s g :=
  MvPolynomial.coe_injective σ R <| by
    rw [coe_homogeneousComponentPolynomial, MvPolynomial.coe_mul,
      coe_homogeneousComponentPolynomial, coe_homogeneousComponentPolynomial]
    exact homogeneousComponent_mul_of_le_order hf hg

end HomogeneousComponentPolyHelpers

section OrderSemiringNoFinite
variable {σ R : Type*} [CommSemiring R]

/-- A homogeneous polynomial of degree `r` coerced to `MvPowerSeries` has order at least `r`. -/
theorem le_order_coe_of_isHomogeneous {r : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous r) : (r : ℕ∞) ≤ (p : MvPowerSeries σ R).order :=
  nat_le_order fun d hd ↦ by
    rw [MvPolynomial.coeff_coe]
    exact hp.coeff_eq_zero hd.ne

/-- Adding a series of order `≥ r + 1` to one of exact order `r` preserves exact order `r`. -/
theorem order_add_of_order_eq {r : ℕ} {f g : MvPowerSeries σ R}
    (hf : f.order = (r : ℕ∞)) (hg : ((r + 1 : ℕ) : ℕ∞) ≤ g.order) :
    (f + g).order = (r : ℕ∞) := by
  rw [order_add_of_order_ne, hf, min_eq_left]
  · exact le_trans (by exact_mod_cast Nat.le_succ r) hg
  · exact ne_of_lt (lt_of_eq_of_lt hf (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self r)) hg))

/-- A smooth formal branch is a formal power series of exact order `1`. -/
def IsSmoothBranch (f : MvPowerSeries σ R) : Prop := f.order = 1

/-- Definitional unfolding of `IsSmoothBranch`. -/
theorem isSmoothBranch_def (f : MvPowerSeries σ R) : IsSmoothBranch f ↔ f.order = 1 := by rfl

/-- Characterization of `IsSmoothBranch f` as `f.order = 1`. -/
@[simp, grind =] theorem isSmoothBranch_iff (f : MvPowerSeries σ R) :
    IsSmoothBranch f ↔ f.order = 1 := Iff.rfl
end OrderSemiringNoFinite

section HomogeneousComponentPolyOrder
variable {σ R : Type*} [Finite σ] [CommSemiring R]

/-- Adding a series of order `≥ r + 1` leaves `homogeneousComponentPolynomial r` unchanged. -/
theorem homogeneousComponentPolynomial_add_of_le_order {r : ℕ} {f g : MvPowerSeries σ R}
    (hg : ((r + 1 : ℕ) : ℕ∞) ≤ g.order) :
    homogeneousComponentPolynomial r (f + g) = homogeneousComponentPolynomial r f := by
  rw [homogeneousComponentPolynomial_add,
    homogeneousComponentPolynomial_eq_zero_of_lt_order
      (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self r)) hg),
    add_zero]

/-- `f.order = (r : ℕ∞)` iff `(r : ℕ∞) ≤ f.order` and `homogeneousComponentPolynomial r f ≠ 0`. -/
theorem order_eq_nat_iff_le_order_and_ne_zero {r : ℕ} {f : MvPowerSeries σ R} :
    f.order = (r : ℕ∞) ↔ (r : ℕ∞) ≤ f.order ∧ homogeneousComponentPolynomial r f ≠ 0 := by
  refine ⟨fun h ↦ ⟨le_of_eq h.symm, homogeneousComponentPolynomial_ne_zero_of_order_eq h⟩,
    fun ⟨hle, hne⟩ ↦ le_antisymm ?_ hle⟩
  by_contra! hgt
  exact hne (homogeneousComponentPolynomial_eq_zero_of_lt_order hgt)
end HomogeneousComponentPolyOrder

section OrderUnit
variable {σ R : Type*} [CommRing R]

/-- Multiplying a series on the left by a unit preserves its order. -/
theorem order_unit_mul {u f : MvPowerSeries σ R} (hu : IsUnit u) : (u * f).order = f.order := by
  refine le_antisymm ?_ (le_trans (by simp) le_order_mul)
  obtain ⟨u₀, rfl⟩ := hu
  simpa [← mul_assoc] using
    (le_add_self.trans le_order_mul : (↑u₀ * f).order ≤ (↑u₀⁻¹ * (↑u₀ * f)).order)
end OrderUnit

section OrderRing
variable {σ R : Type*} [Finite σ] [CommRing R]

/-- `homogeneousComponentPolynomial n` preserves negation. -/
theorem homogeneousComponentPolynomial_neg (n : ℕ) (f : MvPowerSeries σ R) :
    homogeneousComponentPolynomial n (-f) = -homogeneousComponentPolynomial n f := by
  ext d; simp only [coeff_homogeneousComponentPolynomial, MvPolynomial.coeff_neg, map_neg]
  split_ifs <;> simp

/-- `homogeneousComponentPolynomial n` preserves subtraction. -/
theorem homogeneousComponentPolynomial_sub (n : ℕ) (f g : MvPowerSeries σ R) :
    homogeneousComponentPolynomial n (f - g) =
      homogeneousComponentPolynomial n f - homogeneousComponentPolynomial n g := by
  ext d; simp only [coeff_homogeneousComponentPolynomial, MvPolynomial.coeff_sub, map_sub]
  split_ifs <;> simp

/-- Over a domain, exact finite orders add under multiplication. -/
theorem order_mul_eq_add [IsDomain R] {r s : ℕ} {f g : MvPowerSeries σ R}
    (hf : f.order = (r : ℕ∞)) (hg : g.order = (s : ℕ∞)) :
    (f * g).order = ((r + s : ℕ) : ℕ∞) := by
  rw [order_eq_nat_iff_le_order_and_ne_zero]
  refine ⟨by push_cast; rw [← hf, ← hg]; exact le_order_mul, ?_⟩
  rw [homogeneousComponentPolynomial_mul_of_le_order (le_of_eq hf.symm) (le_of_eq hg.symm)]
  exact mul_ne_zero (homogeneousComponentPolynomial_ne_zero_of_order_eq hf)
    (homogeneousComponentPolynomial_ne_zero_of_order_eq hg)

/-- Degree-`(∑ r)` polynomial component of a finite product of power series. -/
theorem homogeneousComponentPolynomial_finset_prod_of_le_order {ι : Type*} {s : Finset ι}
    {r : ι → ℕ} {g : ι → MvPowerSeries σ R} (hg : ∀ i ∈ s, (r i : ℕ∞) ≤ (g i).order) :
    homogeneousComponentPolynomial (∑ i ∈ s, r i) (∏ i ∈ s, g i) =
      ∏ i ∈ s, homogeneousComponentPolynomial (r i) (g i) := by
  classical
  exact MvPolynomial.coe_injective σ R <| by
    rw [coe_homogeneousComponentPolynomial]
    simp_rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, coe_homogeneousComponentPolynomial]
    exact homogeneousComponent_prod_of_le_order s hg

/-- Over a domain, exact finite orders add over finite products. -/
theorem order_finset_prod_eq_sum [IsDomain R] {ι : Type*} {s : Finset ι} {r : ι → ℕ}
    {g : ι → MvPowerSeries σ R} (hg : ∀ i ∈ s, (g i).order = (r i : ℕ∞)) :
    (∏ i ∈ s, g i).order = ((∑ i ∈ s, r i : ℕ) : ℕ∞) := by
  rw [order_eq_nat_iff_le_order_and_ne_zero]
  refine ⟨?_, ?_⟩
  · have hsum : (∑ i ∈ s, (r i : ℕ∞)) = ((∑ i ∈ s, r i : ℕ) : ℕ∞) := by push_cast; rfl
    rw [← hsum]
    exact (Finset.sum_congr rfl fun i hi ↦ (hg i hi).symm).trans_le (le_order_prod g s)
  · rw [homogeneousComponentPolynomial_finset_prod_of_le_order fun i hi ↦ le_of_eq (hg i hi).symm]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
      homogeneousComponentPolynomial_ne_zero_of_order_eq (hg i hi)
end OrderRing

section OrderField
variable {K : Type*} [Field K]
/-- Over a field `K`, a power series in `MvPowerSeries (Fin d) K` has order `≥ r` if and only if
it lies in the `r`-th power of the maximal ideal. -/
theorem le_order_iff_mem_maximalIdeal_pow {d r : ℕ} {f : MvPowerSeries (Fin d) K} :
    (r : ℕ∞) ≤ f.order ↔ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) K) ^ r := by
  rw [le_order_iff, TauCeti.Deformation.mem_pow_maximalIdeal_mvPowerSeries_iff]
  exact ⟨fun h e he ↦ h e (Nat.cast_lt.mpr he), fun h e he ↦ h e (Nat.cast_lt.mp he)⟩
end OrderField

/-! ### 2. Ordinary $r$-fold singularities and homogeneous Koszul theory -/

section OrdinarySingularityBasic
/-- A formal plane curve germ `f ∈ R⟦X₀, X₁⟧` has an ordinary `r`-fold singularity if `r ≥ 2`,
`f` has exact order `r`, and its initial homogeneous form `homogeneousComponentPolynomial r f` is
square-free. -/
def IsOrdinarySingularity {R : Type*} [CommSemiring R] (r : ℕ)
    (f : MvPowerSeries (Fin 2) R) : Prop :=
  2 ≤ r ∧ f.order = (r : ℕ∞) ∧ Squarefree (homogeneousComponentPolynomial r f)
/-- Definitional unfolding of `IsOrdinarySingularity`. -/
theorem isOrdinarySingularity_def {R : Type*} [CommSemiring R] (r : ℕ)
    (f : MvPowerSeries (Fin 2) R) :
    IsOrdinarySingularity r f ↔
      2 ≤ r ∧ f.order = (r : ℕ∞) ∧ Squarefree (homogeneousComponentPolynomial r f) := by rfl
/-- Characterization of `IsOrdinarySingularity`. -/
@[grind =] theorem isOrdinarySingularity_iff {R : Type*} [CommSemiring R] (r : ℕ)
    (f : MvPowerSeries (Fin 2) R) :
    IsOrdinarySingularity r f ↔
      2 ≤ r ∧ f.order = (r : ℕ∞) ∧ Squarefree (homogeneousComponentPolynomial r f) := Iff.rfl
/-- Multiplication by a unit preserves `IsOrdinarySingularity r`. -/
theorem isOrdinarySingularity_unit_mul {R : Type*} [CommRing R] {r : ℕ}
    {u f : MvPowerSeries (Fin 2) R} (hu : IsUnit u) :
    IsOrdinarySingularity r (u * f) ↔ IsOrdinarySingularity r f := by
  have hpart (g : MvPowerSeries (Fin 2) R) (hg : (r : ℕ∞) ≤ g.order) (v : MvPowerSeries (Fin 2) R) :
      homogeneousComponentPolynomial r (v * g) =
        MvPolynomial.C (constantCoeff v) * homogeneousComponentPolynomial r g := by
    simpa [homogeneousComponentPolynomial_zero_degree] using
      homogeneousComponentPolynomial_mul_of_le_order zero_le hg
  have hsq_unit {c P : MvPolynomial (Fin 2) R} (hc : IsUnit c) :
      Squarefree (c * P) ↔ Squarefree P := by
    refine ⟨fun h a ha ↦ h a (ha.trans (dvd_mul_left P c)), fun h a ⟨b, hb⟩ ↦ h a ?_⟩
    obtain ⟨c₀, rfl⟩ := hc
    exact ⟨↑c₀⁻¹ * b, by calc P = ↑c₀⁻¹ * (↑c₀ * P) := by simp [← mul_assoc]
      _ = a * a * (↑c₀⁻¹ * b) := by rw [hb]; ring⟩
  refine ⟨fun ⟨hr, hord, hsq⟩ ↦ ?_, fun ⟨hr, hord, hsq⟩ ↦ ?_⟩
  · obtain ⟨u₀, rfl⟩ := hu
    have hf_ord : f.order = (r : ℕ∞) := by rwa [← order_unit_mul (Units.isUnit u₀)]
    refine ⟨hr, hf_ord, ?_⟩; rw [hpart f (le_of_eq hf_ord.symm) ↑u₀] at hsq
    exact (hsq_unit ((isUnit_iff_constantCoeff.mp (Units.isUnit u₀)).map MvPolynomial.C)).mp hsq
  · refine ⟨hr, (order_unit_mul hu).trans hord, ?_⟩; rw [hpart f (le_of_eq hord.symm) u]
    exact (hsq_unit ((isUnit_iff_constantCoeff.mp hu).map MvPolynomial.C)).mpr hsq
/-- If the partial derivatives of `P ∈ R[X₀, X₁]` have no non-unit common divisor, then `P` is
square-free. -/
theorem squarefree_of_isRelPrime_pderiv {R : Type*} [CommRing R] {P : MvPolynomial (Fin 2) R}
    (h : ∀ g, g ∣ MvPolynomial.pderiv 0 P → g ∣ MvPolynomial.pderiv 1 P → IsUnit g) :
    Squarefree P := fun a ⟨b, hb⟩ ↦
  h a ⟨2 * MvPolynomial.pderiv 0 a * b + a * MvPolynomial.pderiv 0 b, by
      rw [hb]; simp [Derivation.leibniz, smul_eq_mul]; ring⟩
    ⟨2 * MvPolynomial.pderiv 1 a * b + a * MvPolynomial.pderiv 1 b, by
      rw [hb]; simp [Derivation.leibniz, smul_eq_mul]; ring⟩
/-- Over a field of characteristic zero, the partial derivatives of a square-free homogeneous
binary polynomial of degree `r ≥ 1` have no non-unit common divisor. -/
theorem isRelPrime_pderiv_of_squarefree_isHomogeneous {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hsq : Squarefree P) :
    ∀ g, g ∣ MvPolynomial.pderiv 0 P → g ∣ MvPolynomial.pderiv 1 P → IsUnit g := by
  intro g hg0 hg1
  have hP0 : P ≠ 0 := hsq.ne_zero
  have hgP : g ∣ P := by
    have heuler := hP.sum_X_mul_pderiv; rw [Fin.sum_univ_two, nsmul_eq_mul] at heuler
    obtain ⟨q, hq⟩ : g ∣ MvPolynomial.C (r : K) * P := by
      rw [MvPolynomial.C_eq_natCast, ← heuler]
      exact dvd_add (dvd_mul_of_dvd_right hg0 _) (dvd_mul_of_dvd_right hg1 _)
    exact ⟨MvPolynomial.C (r : K)⁻¹ * q, by
      calc P = MvPolynomial.C (r : K)⁻¹ * (MvPolynomial.C (r : K) * P) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
              map_one, one_mul]
        _ = g * (MvPolynomial.C (r : K)⁻¹ * q) := by rw [hq]; ring⟩
  by_contra hnu
  obtain ⟨π, hπ_irr, hπ_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor hnu fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hgP))
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  obtain ⟨Q, hPQ⟩ := hπ_dvd.trans hgP
  have hnotQ : ¬ (π ∣ Q) := fun ⟨R, hR⟩ ↦
    hπ_prime.not_isUnit (hsq π ⟨R, by rw [hPQ, hR]; ring⟩)
  have hπ_hom : π.IsHomogeneous π.totalDegree :=
    (hPQ ▸ hP).of_mul_left (right_ne_zero_of_mul (hPQ ▸ hP0))
  have hdeg_pos : 1 ≤ π.totalDegree := by
    by_contra hlt
    have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : π.totalDegree = 0)
    exact hπ_prime.not_isUnit (h0 ▸ (isUnit_iff_ne_zero.mpr fun hc ↦
      hπ_prime.ne_zero (by rw [h0, hc, map_zero])).map MvPolynomial.C)
  have hderiv_zero (i : Fin 2) (hπdi : π ∣ MvPolynomial.pderiv i P) :
      MvPolynomial.pderiv i π = 0 := by
    have hleib : MvPolynomial.pderiv i P =
        MvPolynomial.pderiv i π * Q + π * MvPolynomial.pderiv i Q := by
      rw [hPQ]; simp [Derivation.leibniz, smul_eq_mul]; ring
    have hd : π ∣ MvPolynomial.pderiv i π * Q := by
      have := dvd_sub hπdi (dvd_mul_right π (MvPolynomial.pderiv i Q))
      rwa [hleib, add_sub_cancel_right] at this
    obtain ⟨q, hq⟩ := (hπ_prime.dvd_or_dvd hd).resolve_right hnotQ
    by_contra hne
    have hdeg_eq := congrArg MvPolynomial.totalDegree hq
    rw [MvPolynomial.totalDegree_mul_of_isDomain hπ_prime.ne_zero (fun h0 ↦ hne (by simp [hq, h0])),
      hπ_hom.pderiv.totalDegree hne] at hdeg_eq; omega
  have heul := hπ_hom.sum_X_mul_pderiv
  rw [Fin.sum_univ_two, hderiv_zero 0 (hπ_dvd.trans hg0), hderiv_zero 1 (hπ_dvd.trans hg1),
    mul_zero, mul_zero, add_zero, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast] at heul
  rcases mul_eq_zero.mp heul.symm with hC0 | hπ0
  · exact Nat.cast_ne_zero.mpr (by omega) (MvPolynomial.C_eq_zero.mp hC0)
  · exact hπ_prime.ne_zero hπ0

/-- Every nonzero linear homogeneous polynomial in `MvPolynomial (Fin 2) K` over a field `K` is
prime. -/
theorem prime_of_isHomogeneous_one {K : Type*} [Field K] {L : MvPolynomial (Fin 2) K}
    (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0) : Prime L := by
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hL.totalDegree hL0] at hdeg; omega
  · have ha0 : a ≠ 0 := fun h0 ↦ hL0 (by simp [hab, h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hL0 (by simp [hab, h0])
    have hdeg := congrArg MvPolynomial.totalDegree hab
    rw [hL.totalDegree hL0, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0] at hdeg
    have unit_deg0 {p : MvPolynomial (Fin 2) K} (hp0 : p ≠ 0) (hd : p.totalDegree = 0) :
        IsUnit p := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
      exact hd ▸ (isUnit_iff_ne_zero.mpr fun hc ↦ hp0 (by rw [hd, hc, map_zero])).map MvPolynomial.C
    exact (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0).imp (unit_deg0 ha0) (unit_deg0 hb0)

/-- Two nonzero polynomials in `MvPolynomial (Fin 2) K` over a field `K` are linearly independent
over `K` if and only if they are not associated. -/
theorem linearIndependent_pair_iff_not_associated {K : Type*} [Field K]
    {L₁ L₂ : MvPolynomial (Fin 2) K} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) :
    LinearIndependent K ![L₁, L₂] ↔ ¬ Associated L₁ L₂ := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hlin ⟨u, hu⟩ ↦ ?_, fun hna g hg i ↦ ?_⟩
  · obtain ⟨c, _, hc_eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (Units.isUnit u)
    have hcomb : ∑ i : Fin 2, (![c, (-1 : K)] : Fin 2 → K) i • ![L₁, L₂] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        MvPolynomial.smul_eq_C_mul, neg_smul, one_smul, ← hc_eq]
      rw [mul_comm (u : MvPolynomial (Fin 2) K) L₁, hu, add_neg_cancel]
    have h1 := hlin ![c, -1] hcomb 1; simp at h1
  · rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at hg
      fin_cases i <;> [exact (smul_eq_zero.mp hg).resolve_right h₁; exact hg1]
    · exfalso
      have hg0 : g 0 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul, zero_add] at hg; exact hg1 ((smul_eq_zero.mp hg).resolve_right h₂)
      have hL2 : L₂ = (-(g 1)⁻¹ * g 0) • L₁ := by
        have h' : g 1 • L₂ = (-g 0) • L₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
        calc L₂ = (g 1)⁻¹ • (g 1 • L₂) := by rw [inv_smul_smul₀ hg1]
          _ = (-(g 1)⁻¹ * g 0) • L₁ := by rw [h', smul_smul]; ring_nf
      obtain ⟨u, hu⟩ := (isUnit_iff_ne_zero.mpr
        (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hg1)) hg0)).map (MvPolynomial.C (σ := Fin 2))
      exact hna ⟨u, by rw [hu, mul_comm, ← MvPolynomial.smul_eq_C_mul, ← hL2]⟩

/-- A finite product of smooth branches (with a unit factor) has an ordinary `s.card`-fold
singularity (`2 ≤ s.card`) if and only if the initial linear forms of the branches are pairwise
linearly independent over `K`. -/
theorem isOrdinarySingularity_prod_isSmoothBranch {K : Type*} [Field K] {ι : Type*}
    {s : Finset ι} {u : MvPowerSeries (Fin 2) K} {g : ι → MvPowerSeries (Fin 2) K}
    (hu : IsUnit u) (hg : ∀ i ∈ s, IsSmoothBranch (g i)) (hs : 2 ≤ s.card) :
    IsOrdinarySingularity s.card (u * ∏ i ∈ s, g i) ↔
      (s : Set ι).Pairwise fun i j ↦
        LinearIndependent K
          ![homogeneousComponentPolynomial 1 (g i), homogeneousComponentPolynomial 1 (g j)] := by
  rw [isOrdinarySingularity_unit_mul hu, isOrdinarySingularity_iff]
  have hord : (∏ i ∈ s, g i).order = (s.card : ℕ∞) := by
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using
      order_finset_prod_eq_sum (r := fun _ ↦ 1) (g := g) hg
  have hpart :
      homogeneousComponentPolynomial s.card (∏ i ∈ s, g i) =
        ∏ i ∈ s, homogeneousComponentPolynomial 1 (g i) := by
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using
      homogeneousComponentPolynomial_finset_prod_of_le_order (r := fun _ ↦ 1) (g := g)
        fun i hi ↦ le_of_eq (hg i hi).symm
  rw [and_iff_right hs, and_iff_right hord, hpart]
  have hprime (i : ι) (hi : i ∈ s) : Prime (homogeneousComponentPolynomial 1 (g i)) :=
    prime_of_isHomogeneous_one (isHomogeneous_homogeneousComponentPolynomial 1 (g i))
      (homogeneousComponentPolynomial_ne_zero_of_order_eq (hg i hi))
  have hsq_iff : Squarefree (∏ i ∈ s, homogeneousComponentPolynomial 1 (g i)) ↔
      (s : Set ι).Pairwise fun i j ↦
        ¬ Associated (homogeneousComponentPolynomial 1 (g i))
            (homogeneousComponentPolynomial 1 (g j)) := by
    classical clear hs hord hpart; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      have hpa := hprime a (Finset.mem_insert_self a t)
      have hpt : ∀ i ∈ t, Prime (homogeneousComponentPolynomial 1 (g i)) :=
        fun i hi ↦ hprime i (Finset.mem_insert_of_mem hi)
      have hgt : ∀ i ∈ t, IsSmoothBranch (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have : Std.Symm (fun i j : ι ↦
          ¬ Associated (homogeneousComponentPolynomial 1 (g i))
              (homogeneousComponentPolynomial 1 (g j))) :=
        ⟨fun _ _ h h' ↦ h h'.symm⟩
      rw [Finset.prod_insert hat, Finset.coe_insert, Set.pairwise_insert_of_symm]
      refine ⟨fun hsq ↦ ⟨(ih hgt hpt).mp hsq.of_mul_right, fun j hj _ hass ↦
        hpa.not_isUnit (hsq _ (mul_dvd_mul_left _ (hass.dvd.trans (Finset.dvd_prod_of_mem _ hj))))⟩,
        fun ⟨hpw, hna⟩ x hx ↦ ?_⟩
      by_cases hxa : homogeneousComponentPolynomial 1 (g a) ∣ x
      · exfalso
        have hd :
            homogeneousComponentPolynomial 1 (g a) ∣
              ∏ i ∈ t, homogeneousComponentPolynomial 1 (g i) :=
          (mul_dvd_mul_iff_left hpa.ne_zero).mp ((mul_dvd_mul hxa hxa).trans hx)
        obtain ⟨j, hj, haj⟩ := hpa.exists_mem_finset_dvd hd
        exact hna j hj (fun heq ↦ hat (heq ▸ hj)) (hpa.associated_of_dvd (hpt j hj) haj)
      · obtain ⟨q, hq⟩ := hx
        obtain ⟨q', rfl⟩ : homogeneousComponentPolynomial 1 (g a) ∣ q :=
          (hpa.dvd_or_dvd (hq ▸ dvd_mul_right _ _)).resolve_left fun h ↦
            hxa ((hpa.dvd_or_dvd h).elim id id)
        exact (ih hgt hpt).mpr hpw x ⟨q', mul_left_cancel₀ hpa.ne_zero (by rw [hq]; ring)⟩
  rw [hsq_iff]
  refine ⟨fun h i hi j hj hne ↦ ?_, fun h i hi j hj hne ↦ ?_⟩
  · exact (linearIndependent_pair_iff_not_associated
      (homogeneousComponentPolynomial_ne_zero_of_order_eq (hg i hi))
      (homogeneousComponentPolynomial_ne_zero_of_order_eq (hg j hj))).mpr (h hi hj hne)
  · exact (linearIndependent_pair_iff_not_associated
      (homogeneousComponentPolynomial_ne_zero_of_order_eq (hg i hi))
      (homogeneousComponentPolynomial_ne_zero_of_order_eq (hg j hj))).mp (h hi hj hne)
end OrdinarySingularityBasic

/-! ### 3. Exact homogeneous Koszul and initial-ideal Milnor number theorem -/

section HomogeneousKoszul
/-- The bivariate exponent `a • e₀ + b • e₁ : Fin 2 →₀ ℕ`. -/
noncomputable def biExp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
/-- Definitional unfolding of `biExp`. -/
theorem biExp_def (a b : ℕ) : biExp a b = Finsupp.single 0 a + Finsupp.single 1 b := by rfl
/-- The `0`-th coordinate of `biExp a b` is `a`. -/
@[simp, grind =] theorem biExp_zero (a b : ℕ) : biExp a b 0 = a := by simp [biExp]
/-- The `1`-st coordinate of `biExp a b` is `b`. -/
@[simp, grind =] theorem biExp_one (a b : ℕ) : biExp a b 1 = b := by simp [biExp]
/-- The total degree of `biExp a b` is `a + b`. -/
@[simp, grind =] theorem biExp_degree (a b : ℕ) : (biExp a b).degree = a + b := by
  simp [biExp, Finsupp.degree_single]

variable {K : Type*} [Field K]

private noncomputable def homogSubmoduleEquivFun (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) K n ≃ₗ[K] (Fin (n + 1) → K) where
  toFun p k := p.1.coeff (biExp k (n - k))
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp
  invFun v := ⟨∑ k : Fin (n + 1), MvPolynomial.monomial (biExp k (n - k)) (v k), by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ MvPolynomial.isHomogeneous_monomial _ ?_
    rw [biExp_degree]; exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)⟩
  left_inv p := by
    apply Subtype.ext; ext d; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d.degree = n
    · have hsum : d 0 + d 1 = n := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hd
      let k₀ : Fin (n + 1) := ⟨d 0, by omega⟩
      have hk₀ : biExp k₀ (n - k₀) = d :=
        Finsupp.ext fun i ↦ by fin_cases i <;> simp [biExp, k₀]; omega
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; exact ite_eq_right fun h ↦
          absurd (Fin.ext (by simpa [biExp] using DFunLike.congr_fun h 0)) hne
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    · rw [((MvPolynomial.mem_homogeneousSubmodule n p.1).mp p.2).coeff_eq_zero hd]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hd ?_
      rw [← h, biExp_degree, Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)]
  right_inv v := by
    ext k; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hne; exact ite_eq_right fun h ↦
        absurd (Fin.ext (by simpa [biExp] using DFunLike.congr_fun h 0)) hne
    · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma finite_homogeneousSubmodule (n : ℕ) :
    Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin 2) K n) :=
  Module.Finite.equiv (homogSubmoduleEquivFun (K := K) n).symm
private lemma finrank_homogeneousSubmodule (n : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 2) K n) = n + 1 := by
  rw [(homogSubmoduleEquivFun (K := K) n).finrank_eq, Module.finrank_fin_fun]

private noncomputable def koszulMap {m : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (n : ℕ) (hn : m ≤ n) :
    (MvPolynomial.homogeneousSubmodule (Fin 2) K (n - m) ×
      MvPolynomial.homogeneousSubmodule (Fin 2) K (n - m)) →ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin 2) K n where
  toFun ab := ⟨ab.1.1 * P + ab.2.1 * Q, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have h1 := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp ab.1.2).mul hP
    have h2 := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp ab.2.2).mul hQ
    rw [Nat.sub_add_cancel hn] at h1 h2; exact h1.add h2⟩
  map_add' _ _ := by apply Subtype.ext; dsimp; ring
  map_smul' _ _ := by apply Subtype.ext; dsimp; simp [smul_add]

private lemma range_koszulMap_eq_comap {m : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) {n : ℕ} (hn : m ≤ n) :
    LinearMap.range (koszulMap hP hQ n hn) =
      ((Ideal.span ({P, Q} : Set (MvPolynomial (Fin 2) K))).restrictScalars K).comap
        (MvPolynomial.homogeneousSubmodule (Fin 2) K n).subtype := by
  ext ⟨F, hF⟩
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.restrictScalars_mem, Ideal.mem_span_pair]
  refine ⟨fun ⟨⟨⟨A, _⟩, ⟨B, _⟩⟩, hEq⟩ ↦ ⟨A, B, by simpa [koszulMap, Subtype.ext_iff] using hEq⟩,
    fun ⟨A, B, hAB⟩ ↦ ⟨⟨⟨MvPolynomial.homogeneousComponent (n - m) A,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩,
      ⟨MvPolynomial.homogeneousComponent (n - m) B,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩⟩, Subtype.ext ?_⟩⟩
  have hcomp := congrArg (MvPolynomial.homogeneousComponent n) hAB
  rw [map_add, hP.homogeneousComponent_mul_right, hQ.homogeneousComponent_mul_right,
    ite_eq_left hn, ite_eq_left hn,
    MvPolynomial.homogeneousComponent_eq_self ((MvPolynomial.mem_homogeneousSubmodule n F).mp hF)]
    at hcomp
  exact hcomp

private lemma comap_span_pair_eq_bot_of_lt {m : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) {n : ℕ} (hn : n < m) :
    ((Ideal.span ({P, Q} : Set (MvPolynomial (Fin 2) K))).restrictScalars K).comap
      (MvPolynomial.homogeneousSubmodule (Fin 2) K n).subtype = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨F, hF⟩ hmem; rw [Submodule.mem_bot]; apply Subtype.ext
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp
    ((Submodule.mem_comap (f := (MvPolynomial.homogeneousSubmodule (Fin 2) K n).subtype)).mp hmem)
  change A * P + B * Q = F at hAB
  have hcomp := congrArg (MvPolynomial.homogeneousComponent n) hAB
  rw [map_add, hP.homogeneousComponent_mul_right, hQ.homogeneousComponent_mul_right,
    ite_eq_right (not_le.mpr hn), ite_eq_right (not_le.mpr hn), add_zero,
    MvPolynomial.homogeneousComponent_eq_self ((MvPolynomial.mem_homogeneousSubmodule n F).mp hF)]
    at hcomp
  exact hcomp.symm

private lemma koszulMap_injective_of_lt {m : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (hQ0 : Q ≠ 0)
    (hcop : ∀ d, d ∣ P → d ∣ Q → IsUnit d) {n : ℕ} (hmn : m ≤ n) (hn2 : n < 2 * m) :
    Function.Injective (koszulMap hP hQ n hmn) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨⟨A, hA⟩, ⟨B, _⟩⟩ hzero
  have hAB : A * P + B * Q = 0 := congrArg Subtype.val hzero
  have hrel : IsRelPrime Q P := fun d hdQ hdP ↦ hcop d hdP hdQ
  have hQA : Q ∣ A := IsRelPrime.dvd_of_dvd_mul_right hrel ⟨-B, by linear_combination hAB⟩
  have hA0 : A = 0 := by
    by_contra hAne; obtain ⟨C, hC⟩ := hQA
    have hdeg := congrArg MvPolynomial.totalDegree hC
    rw [((MvPolynomial.mem_homogeneousSubmodule _ _).mp hA).totalDegree hAne,
      MvPolynomial.totalDegree_mul_of_isDomain hQ0 (fun h0 ↦ hAne (by simp [hC, h0])),
      hQ.totalDegree hQ0] at hdeg; omega
  exact Prod.ext (Subtype.ext hA0) (Subtype.ext
    ((mul_eq_zero.mp (by rwa [hA0, zero_mul, zero_add] at hAB)).resolve_right hQ0))

private lemma koszulMap_surjective_of_ge {m : ℕ} (hm : 1 ≤ m) {P Q : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (hQ0 : Q ≠ 0)
    (hcop : ∀ d, d ∣ P → d ∣ Q → IsUnit d) {n : ℕ} (hn : 2 * m - 1 ≤ n) :
    Function.Surjective (koszulMap hP hQ n (by omega)) := by
  have hmn : m ≤ n := by omega
  have := finite_homogeneousSubmodule (K := K) (n - m)
  have := finite_homogeneousSubmodule (K := K) n
  rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker (koszulMap hP hQ n hmn)
  rw [Module.finrank_prod, finrank_homogeneousSubmodule] at hrk
  rw [finrank_homogeneousSubmodule]
  by_cases hn2 : n < 2 * m
  · rw [LinearMap.ker_eq_bot.mpr (koszulMap_injective_of_lt hP hQ hQ0 hcop hmn hn2),
      finrank_bot, add_zero] at hrk; omega
  · let Ψ : MvPolynomial.homogeneousSubmodule (Fin 2) K (n - 2 * m) →ₗ[K]
        LinearMap.ker (koszulMap hP hQ n hmn) :=
      { toFun := fun C ↦
          ⟨(⟨C.1 * Q, by
              rw [MvPolynomial.mem_homogeneousSubmodule]
              simpa [show n - 2 * m + m = n - m by omega] using
                ((MvPolynomial.mem_homogeneousSubmodule _ _).mp C.2).mul hQ⟩,
            ⟨-(C.1 * P), by
              rw [MvPolynomial.mem_homogeneousSubmodule]
              simpa [show n - 2 * m + m = n - m by omega] using
                (((MvPolynomial.mem_homogeneousSubmodule _ _).mp C.2).mul hP).neg⟩),
            by rw [LinearMap.mem_ker]; apply Subtype.ext; dsimp [koszulMap]; ring⟩
        map_add' := fun _ _ ↦ by
          apply Subtype.ext; apply Prod.ext <;> (apply Subtype.ext; dsimp; ring)
        map_smul' := fun _ _ ↦ by
          apply Subtype.ext; apply Prod.ext <;> (apply Subtype.ext; dsimp; simp) }
    have hΨ_bij : Function.Bijective Ψ := by
      refine ⟨fun C₁ C₂ hEq ↦ Subtype.ext (mul_right_cancel₀ hQ0
        (by simpa [Ψ] using congrArg (fun x ↦ x.1.1.1) hEq)), fun ⟨⟨⟨A, hA⟩, ⟨B, _⟩⟩, hker⟩ ↦ ?_⟩
      have hAB : A * P + B * Q = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hker)
      have hrel : IsRelPrime Q P := fun d hdQ hdP ↦ hcop d hdP hdQ
      have hQAP : Q ∣ A * P := ⟨-B, by linear_combination hAB⟩
      obtain ⟨C, hAC⟩ := hrel.dvd_of_dvd_mul_right hQAP
      have hC_hom : C.IsHomogeneous (n - 2 * m) := by
        by_cases hC0 : C = 0
        · rw [hC0]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · have hA0 : A ≠ 0 := by rw [hAC]; exact mul_ne_zero hQ0 hC0
          have hA_hom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hA
          have hdeg := congrArg MvPolynomial.totalDegree hAC
          rw [hA_hom.totalDegree hA0, MvPolynomial.totalDegree_mul_of_isDomain hQ0 hC0,
            hQ.totalDegree hQ0] at hdeg
          have hCQ_hom : (C * Q).IsHomogeneous (n - m) := by rwa [mul_comm, ← hAC]
          have := hCQ_hom.of_mul_left hQ0
          rwa [show C.totalDegree = n - 2 * m by omega] at this
      have hB_eq : B = -(C * P) := mul_right_cancel₀ hQ0 (by linear_combination hAB - P * hAC)
      refine ⟨⟨C, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hC_hom⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · dsimp [Ψ]; rw [hAC, mul_comm]
      · dsimp [Ψ]; exact hB_eq.symm
    rw [← (LinearEquiv.ofBijective Ψ hΨ_bij).finrank_eq, finrank_homogeneousSubmodule] at hrk
    omega

private lemma le_order_series_sub_sum (s : ℕ) (A : ℕ → MvPolynomial (Fin 2) K)
    (hA : ∀ k, (A k).IsHomogeneous (s + k)) (N : ℕ) :
    ((s + N : ℕ) : ℕ∞) ≤
      ((show MvPowerSeries (Fin 2) K from fun d ↦
          if s ≤ d.degree then (A (d.degree - s)).coeff d else 0) -
        ∑ k ∈ Finset.range N, (A k : MvPowerSeries (Fin 2) K)).order := by
  rw [le_order_iff]; intro d hd; rw [Nat.cast_lt] at hd; rw [map_sub, map_sum, sub_eq_zero]
  change (if s ≤ d.degree then (A (d.degree - s)).coeff d else 0) =
    ∑ k ∈ Finset.range N, (A k).coeff d
  by_cases hds : s ≤ d.degree
  · rw [ite_eq_left hds, Finset.sum_eq_single (d.degree - s)]
    · intro k _ hne; exact (hA k).coeff_eq_zero (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hds]
    exact (Finset.sum_eq_zero fun k _ ↦ (hA k).coeff_eq_zero (by omega)).symm

/-- **Maximal-ideal containment for coprime degree-`m` initial forms**: if `p, q ∈ K⟦X₀, X₁⟧` have
exact order `m ≥ 1` with coprime initial forms `P, Q`, then `𝔪 ^ (2 * m - 1) ≤ (p, q)`. -/
theorem maximalIdeal_pow_le_span_of_isRelPrime_initialForm {m : ℕ} (hm : 1 ≤ m)
    {P Q : MvPolynomial (Fin 2) K} {p q : MvPowerSeries (Fin 2) K}
    (hp : p.order = (m : ℕ∞)) (hq : q.order = (m : ℕ∞))
    (hP_eq : homogeneousComponentPolynomial m p = P)
    (hQ_eq : homogeneousComponentPolynomial m q = Q)
    (hcop : ∀ d, d ∣ P → d ∣ Q → IsUnit d) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) K) ^ (2 * m - 1) ≤ Ideal.span {p, q} := by
  have hP : P.IsHomogeneous m := hP_eq ▸ isHomogeneous_homogeneousComponentPolynomial m p
  have hQ : Q.IsHomogeneous m := hQ_eq ▸ isHomogeneous_homogeneousComponentPolynomial m q
  have hQ0 : Q ≠ 0 := hQ_eq ▸ homogeneousComponentPolynomial_ne_zero_of_order_eq hq
  have hstep : ∀ k : ℕ, ∀ r : MvPowerSeries (Fin 2) K,
      ((2 * m - 1 + k : ℕ) : ℕ∞) ≤ r.order →
      ∃ A B : MvPolynomial (Fin 2) K,
        A.IsHomogeneous (m - 1 + k) ∧ B.IsHomogeneous (m - 1 + k) ∧
        ((2 * m - 1 + (k + 1) : ℕ) : ℕ∞) ≤
          (r - (A : MvPowerSeries (Fin 2) K) * p - (B : MvPowerSeries (Fin 2) K) * q).order := by
    intro k r hr
    obtain ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hAB⟩ := koszulMap_surjective_of_ge hm hP hQ hQ0 hcop
      (n := 2 * m - 1 + k) (by omega)
      ⟨homogeneousComponentPolynomial (2 * m - 1 + k) r,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (isHomogeneous_homogeneousComponentPolynomial _ r)⟩
    have hAB_val : A * P + B * Q = homogeneousComponentPolynomial (2 * m - 1 + k) r :=
      congrArg Subtype.val hAB
    have hA' : A.IsHomogeneous (m - 1 + k) := by
      have h := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hA
      rwa [show 2 * m - 1 + k - m = m - 1 + k by omega] at h
    have hB' : B.IsHomogeneous (m - 1 + k) := by
      have h := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hB
      rwa [show 2 * m - 1 + k - m = m - 1 + k by omega] at h
    have hAp_ge : ((2 * m - 1 + k : ℕ) : ℕ∞) ≤ ((A : MvPowerSeries (Fin 2) K) * p).order := by
      have h := (add_le_add (le_order_coe_of_isHomogeneous hA') hp.symm.le).trans le_order_mul
      rwa [← Nat.cast_add, show m - 1 + k + m = 2 * m - 1 + k by omega] at h
    have hBq_ge : ((2 * m - 1 + k : ℕ) : ℕ∞) ≤ ((B : MvPowerSeries (Fin 2) K) * q).order := by
      have h := (add_le_add (le_order_coe_of_isHomogeneous hB') hq.symm.le).trans le_order_mul
      rwa [← Nat.cast_add, show m - 1 + k + m = 2 * m - 1 + k by omega] at h
    refine ⟨A, B, hA', hB', ?_⟩
    have hrem_ge : ((2 * m - 1 + k : ℕ) : ℕ∞) ≤
        (r - (A : MvPowerSeries (Fin 2) K) * p - (B : MvPowerSeries (Fin 2) K) * q).order :=
      le_order_sub (le_order_sub hr hAp_ge) hBq_ge
    have hcomp0 :
        (r - (A : MvPowerSeries (Fin 2) K) * p -
          (B : MvPowerSeries (Fin 2) K) * q).homogeneousComponent (2 * m - 1 + k) = 0 := by
      rw [← coe_homogeneousComponentPolynomial, homogeneousComponentPolynomial_sub,
        homogeneousComponentPolynomial_sub, ← hAB_val,
        show 2 * m - 1 + k = (m - 1 + k) + m by omega,
        homogeneousComponentPolynomial_mul_of_le_order
          (le_order_coe_of_isHomogeneous hA') hp.symm.le,
        homogeneousComponentPolynomial_mul_of_le_order
          (le_order_coe_of_isHomogeneous hB') hq.symm.le,
        homogeneousComponentPolynomial_coe_of_isHomogeneous hA',
        homogeneousComponentPolynomial_coe_of_isHomogeneous hB', hP_eq, hQ_eq,
        show A * P + B * Q - A * P - B * Q = 0 by ring, MvPolynomial.coe_zero]
    simpa only [Nat.add_assoc] using succ_le_order_of_homogeneousComponent_eq_zero hrem_ge hcomp0
  choose stepA stepB hstepA hstepB hstepRem using hstep
  intro w hw
  let seq : (k : ℕ) →
      {r : MvPowerSeries (Fin 2) K // ((2 * m - 1 + k : ℕ) : ℕ∞) ≤ r.order} :=
    Nat.rec ⟨w, by simpa using le_order_iff_mem_maximalIdeal_pow.mpr hw⟩ fun k prev ↦
      ⟨prev.1 - (stepA k prev.1 prev.2 : MvPowerSeries (Fin 2) K) * p -
        (stepB k prev.1 prev.2 : MvPowerSeries (Fin 2) K) * q, hstepRem k prev.1 prev.2⟩
  let Aseq (k : ℕ) := stepA k (seq k).1 (seq k).2
  let Bseq (k : ℕ) := stepB k (seq k).1 (seq k).2
  have htele (N : ℕ) :
      w - (∑ k ∈ Finset.range N, (Aseq k : MvPowerSeries (Fin 2) K)) * p -
        (∑ k ∈ Finset.range N, (Bseq k : MvPowerSeries (Fin 2) K)) * q = (seq N).1 := by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul, sub_zero]; rfl
    | succ N ih =>
      have hsucc : (seq (N + 1)).1 = (seq N).1 - (Aseq N : MvPowerSeries (Fin 2) K) * p -
          (Bseq N : MvPowerSeries (Fin 2) K) * q := rfl
      rw [hsucc, ← ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
  let a : MvPowerSeries (Fin 2) K := fun d ↦
    if m - 1 ≤ d.degree then (Aseq (d.degree - (m - 1))).coeff d else 0
  let b : MvPowerSeries (Fin 2) K := fun d ↦
    if m - 1 ≤ d.degree then (Bseq (d.degree - (m - 1))).coeff d else 0
  refine Ideal.mem_span_pair.mpr ⟨a, b, (ext fun d ↦ ?_).symm⟩
  let N := d.degree + 1
  have h1 : ((2 * m - 1 + N : ℕ) : ℕ∞) ≤
      ((a - ∑ k ∈ Finset.range N, (Aseq k : MvPowerSeries (Fin 2) K)) * p).order := by
    have h := (add_le_add (le_order_series_sub_sum (m - 1) Aseq (fun k ↦ hstepA k _ _) N)
      hp.symm.le).trans le_order_mul
    rwa [← Nat.cast_add, show m - 1 + N + m = 2 * m - 1 + N by omega] at h
  have h2 : ((2 * m - 1 + N : ℕ) : ℕ∞) ≤
      ((b - ∑ k ∈ Finset.range N, (Bseq k : MvPowerSeries (Fin 2) K)) * q).order := by
    have h := (add_le_add (le_order_series_sub_sum (m - 1) Bseq (fun k ↦ hstepB k _ _) N)
      hq.symm.le).trans le_order_mul
    rwa [← Nat.cast_add, show m - 1 + N + m = 2 * m - 1 + N by omega] at h
  have hord_diff : ((2 * m - 1 + N : ℕ) : ℕ∞) ≤ (w - (a * p + b * q)).order := by
    rw [show w - (a * p + b * q) = (seq N).1 -
        (a - ∑ k ∈ Finset.range N, (Aseq k : MvPowerSeries (Fin 2) K)) * p -
        (b - ∑ k ∈ Finset.range N, (Bseq k : MvPowerSeries (Fin 2) K)) * q by rw [← htele N]; ring]
    exact le_order_sub (le_order_sub (seq N).2 h1) h2
  have hlt_ord : (d.degree : ℕ∞) < (w - (a * p + b * q)).order :=
    lt_of_lt_of_le (Nat.cast_lt.mpr (by dsimp [N]; omega)) hord_diff
  have h0 := coeff_of_lt_order hlt_ord
  rwa [map_sub, sub_eq_zero] at h0

/-- **Initial-ideal equality for coprime degree-`m` initial forms**: every element of `(p, q)` of
order `≥ n` has its degree-`n` homogeneous part in `(P, Q)`. -/
theorem homogeneousComponentPolynomial_mem_span_of_mem_span_of_isRelPrime {m : ℕ} (hm : 1 ≤ m)
    {P Q : MvPolynomial (Fin 2) K} {p q : MvPowerSeries (Fin 2) K}
    (hp : p.order = (m : ℕ∞)) (hq : q.order = (m : ℕ∞))
    (hP_eq : homogeneousComponentPolynomial m p = P)
    (hQ_eq : homogeneousComponentPolynomial m q = Q)
    (hcop : ∀ d, d ∣ P → d ∣ Q → IsUnit d)
    {w : MvPowerSeries (Fin 2) K} (hw : w ∈ Ideal.span ({p, q} : Set (MvPowerSeries (Fin 2) K)))
    {n : ℕ} (hn : (n : ℕ∞) ≤ w.order) :
    homogeneousComponentPolynomial n w ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin 2) K)) := by
  have hP : P.IsHomogeneous m := hP_eq ▸ isHomogeneous_homogeneousComponentPolynomial m p
  have hQ : Q.IsHomogeneous m := hQ_eq ▸ isHomogeneous_homogeneousComponentPolynomial m q
  have hQ0 : Q ≠ 0 := hQ_eq ▸ homogeneousComponentPolynomial_ne_zero_of_order_eq hq
  by_cases hge : 2 * m - 1 ≤ n
  · obtain ⟨⟨⟨A, _⟩, ⟨B, _⟩⟩, hAB⟩ := koszulMap_surjective_of_ge hm hP hQ hQ0 hcop hge
      ⟨homogeneousComponentPolynomial n w,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (isHomogeneous_homogeneousComponentPolynomial n w)⟩
    exact Ideal.mem_span_pair.mpr ⟨A, B, congrArg Subtype.val hAB⟩
  · obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hw
    by_cases hlt : n < m
    · have h1 : (m : ℕ∞) ≤ (u * p).order := by
        simpa using (add_le_add zero_le hp.symm.le).trans le_order_mul
      have h2 : (m : ℕ∞) ≤ (v * q).order := by
        simpa using (add_le_add zero_le hq.symm.le).trans le_order_mul
      rw [homogeneousComponentPolynomial_eq_zero_of_lt_order
        (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) (le_order_add h1 h2))]
      exact Ideal.zero_mem _
    · have huv : ∀ k ≤ n - m, (k : ℕ∞) ≤ u.order ∧ (k : ℕ∞) ≤ v.order := by
        intro k hk
        induction k with
        | zero => exact ⟨zero_le, zero_le⟩
        | succ k ih =>
          obtain ⟨hu, hv⟩ := ih (Nat.le_of_succ_le hk)
          have h0 : homogeneousComponentPolynomial (k + m) (u * p + v * q) = 0 :=
            homogeneousComponentPolynomial_eq_zero_of_lt_order
              (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hn)
          rw [homogeneousComponentPolynomial_add,
            homogeneousComponentPolynomial_mul_of_le_order hu hp.symm.le,
            homogeneousComponentPolynomial_mul_of_le_order hv hq.symm.le, hP_eq, hQ_eq] at h0
          let x : MvPolynomial.homogeneousSubmodule (Fin 2) K (k + m - m) ×
              MvPolynomial.homogeneousSubmodule (Fin 2) K (k + m - m) :=
            (⟨homogeneousComponentPolynomial k u, by
                rw [MvPolynomial.mem_homogeneousSubmodule, Nat.add_sub_cancel]
                exact isHomogeneous_homogeneousComponentPolynomial k u⟩,
             ⟨homogeneousComponentPolynomial k v, by
                rw [MvPolynomial.mem_homogeneousSubmodule, Nat.add_sub_cancel]
                exact isHomogeneous_homogeneousComponentPolynomial k v⟩)
          have hx_eq : x = 0 := koszulMap_injective_of_lt hP hQ hQ0 hcop (n := k + m) (by omega)
            (by omega) ((Subtype.ext h0).trans (map_zero _).symm)
          have hx1 : homogeneousComponentPolynomial k u = 0 := congrArg (fun z ↦ z.1.1) hx_eq
          have hx2 : homogeneousComponentPolynomial k v = 0 := congrArg (fun z ↦ z.2.1) hx_eq
          have hku0 : u.homogeneousComponent k = 0 := by
            rw [← coe_homogeneousComponentPolynomial, hx1, MvPolynomial.coe_zero]
          have hkv0 : v.homogeneousComponent k = 0 := by
            rw [← coe_homogeneousComponentPolynomial, hx2, MvPolynomial.coe_zero]
          exact ⟨succ_le_order_of_homogeneousComponent_eq_zero hu hku0,
            succ_le_order_of_homogeneousComponent_eq_zero hv hkv0⟩
      obtain ⟨hu, hv⟩ := huv (n - m) le_rfl
      rw [show n = (n - m) + m by omega, homogeneousComponentPolynomial_add,
        homogeneousComponentPolynomial_mul_of_le_order hu hp.symm.le,
        homogeneousComponentPolynomial_mul_of_le_order hv hq.symm.le, hP_eq, hQ_eq]
      exact Ideal.mem_span_pair.mpr
        ⟨homogeneousComponentPolynomial (n - m) u,
          homogeneousComponentPolynomial (n - m) v, rfl⟩

private lemma sum_triangular_sq (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.range (2 * m - 1), (if d < m then d + 1 else 2 * m - 1 - d) = m ^ 2 := by
  have hsplit : Finset.range (2 * m - 1) = Finset.range m ∪ Finset.Ico m (2 * m - 1) := by
    ext d; simp; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have h1 : ∑ d ∈ Finset.range m, (if d < m then d + 1 else 2 * m - 1 - d) =
      ∑ d ∈ Finset.range m, (d + 1) :=
    Finset.sum_congr rfl fun d hd ↦ ite_eq_left (Finset.mem_range.mp hd)
  have h2 : ∑ d ∈ Finset.Ico m (2 * m - 1), (if d < m then d + 1 else 2 * m - 1 - d) =
      ∑ j ∈ Finset.range (m - 1), (j + 1) := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * m - 1 - m = m - 1 by omega,
      ← Finset.sum_range_reflect (fun j ↦ j + 1) (m - 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega)]; omega
  have hind (k : ℕ) : 2 * ∑ j ∈ Finset.range k, (j + 1) = k * (k + 1) := by
    induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [h1, h2]; have ha := hind m; have hb := hind (m - 1); rw [Nat.sub_add_cancel hm] at hb
  have h2sq : m * (m + 1) + (m - 1) * m = 2 * m ^ 2 := by zify [hm]; ring
  omega

/-- **Exact quotient length for coprime degree-`m` initial forms**: if `p, q ∈ K⟦X₀, X₁⟧` have
exact order `m ≥ 1` with coprime initial forms `P, Q`, then
`Module.length K (K⟦X₀, X₁⟧ ⧸ (p, q)) = m ^ 2`. -/
theorem length_quotient_span_pair_of_isRelPrime_initialForm {m : ℕ} (hm : 1 ≤ m)
    {P Q : MvPolynomial (Fin 2) K} {p q : MvPowerSeries (Fin 2) K}
    (hp : p.order = (m : ℕ∞)) (hq : q.order = (m : ℕ∞))
    (hP_eq : homogeneousComponentPolynomial m p = P)
    (hQ_eq : homogeneousComponentPolynomial m q = Q)
    (hcop : ∀ d, d ∣ P → d ∣ Q → IsUnit d) :
    Module.length K (MvPowerSeries (Fin 2) K ⧸ Ideal.span {p, q}) = ((m ^ 2 : ℕ) : ℕ∞) := by
  let I : Ideal (MvPowerSeries (Fin 2) K) := Ideal.span {p, q}
  let I₀ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {P, Q}
  have hP : P.IsHomogeneous m := hP_eq ▸ isHomogeneous_homogeneousComponentPolynomial m p
  have hQ : Q.IsHomogeneous m := hQ_eq ▸ isHomogeneous_homogeneousComponentPolynomial m q
  have hQ0 : Q ≠ 0 := hQ_eq ▸ homogeneousComponentPolynomial_ne_zero_of_order_eq hq
  have hsup : IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) K) ^ (2 * m - 1) ⊔ I = I :=
    sup_eq_right.mpr
      (maximalIdeal_pow_le_span_of_isRelPrime_initialForm hm hp hq hP_eq hQ_eq hcop)
  have hhomog_eq (d : ℕ) (w : MvPowerSeries (Fin 2) K) :
      TauCeti.Deformation.homogPart d w = homogeneousComponentPolynomial d w := by
    ext e; rw [TauCeti.Deformation.coeff_homogPart, coeff_homogeneousComponentPolynomial]
  have hinit_comap (d : ℕ) :
      ((TauCeti.Deformation.initialIdeal I).restrictScalars K).comap
          (MvPolynomial.homogeneousSubmodule (Fin 2) K d).subtype =
        (I₀.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin 2) K d).subtype := by
    ext ⟨F, hF⟩
    have hF' := (MvPolynomial.mem_homogeneousSubmodule d F).mp hF
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem,
      TauCeti.Deformation.mem_initialIdeal_of_isHomogeneous_iff I hF']
    refine ⟨fun ⟨w, hwI, hwpow, hEq⟩ ↦ ?_, fun hFI₀ ↦ ?_⟩
    · rw [← hEq, hhomog_eq]
      exact homogeneousComponentPolynomial_mem_span_of_mem_span_of_isRelPrime hm hp hq hP_eq
        hQ_eq hcop hwI (le_order_iff_mem_maximalIdeal_pow.mpr hwpow)
    · by_cases hdm : d < m
      · have hbot := comap_span_pair_eq_bot_of_lt hP hQ hdm
        have hx : (⟨F, hF⟩ : MvPolynomial.homogeneousSubmodule (Fin 2) K d) ∈
            ((I₀.restrictScalars K).comap
              (MvPolynomial.homogeneousSubmodule (Fin 2) K d).subtype) := hFI₀
        rw [hbot, Submodule.mem_bot] at hx
        have hF0 : F = 0 := congrArg Subtype.val hx
        exact ⟨0, Ideal.zero_mem I, Ideal.zero_mem _,
          by rw [hhomog_eq, hF0, homogeneousComponentPolynomial_zero]⟩
      · have hmd : m ≤ d := not_lt.mp hdm
        have hmem : (⟨F, hF⟩ : MvPolynomial.homogeneousSubmodule (Fin 2) K d) ∈
            LinearMap.range (koszulMap hP hQ d hmd) := by
          rw [range_koszulMap_eq_comap hP hQ hmd]; exact hFI₀
        obtain ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hAB⟩ := hmem
        have hA' := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hA
        have hB' := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hB
        refine ⟨(A : MvPowerSeries (Fin 2) K) * p + (B : MvPowerSeries (Fin 2) K) * q,
          Ideal.mem_span_pair.mpr ⟨A, B, rfl⟩, le_order_iff_mem_maximalIdeal_pow.mp ?_, ?_⟩
        · have h1 := (add_le_add (le_order_coe_of_isHomogeneous hA') hp.symm.le).trans
            le_order_mul
          have h2 := (add_le_add (le_order_coe_of_isHomogeneous hB') hq.symm.le).trans
            le_order_mul
          rw [← Nat.cast_add, Nat.sub_add_cancel hmd] at h1 h2
          exact le_order_add h1 h2
        · rw [hhomog_eq, show d = (d - m) + m by omega, homogeneousComponentPolynomial_add,
            homogeneousComponentPolynomial_mul_of_le_order
              (le_order_coe_of_isHomogeneous hA') hp.symm.le,
            homogeneousComponentPolynomial_mul_of_le_order
              (le_order_coe_of_isHomogeneous hB') hq.symm.le,
            homogeneousComponentPolynomial_coe_of_isHomogeneous hA',
            homogeneousComponentPolynomial_coe_of_isHomogeneous hB', hP_eq, hQ_eq]
          exact congrArg Subtype.val hAB
  obtain ⟨hfin_sup, hrank_sup⟩ := TauCeti.Deformation.finrank_quotient_pow_sup_eq I (2 * m - 1)
  have hfin : Module.Finite K (MvPowerSeries (Fin 2) K ⧸ I) := hsup ▸ hfin_sup
  let Hsub (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) K d
  have hrank_I : Module.finrank K (MvPowerSeries (Fin 2) K ⧸ I) =
      ∑ d ∈ Finset.range (2 * m - 1),
        Module.finrank K (Hsub d ⧸ (I₀.restrictScalars K).comap (Hsub d).subtype) := by
    rw [← (Ideal.quotientEquivAlgOfEq K hsup).toLinearEquiv.finrank_eq, hrank_sup]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [hinit_comap d]
  have hdeg_dim (d : ℕ) (hd : d < 2 * m - 1) :
      Module.finrank K (Hsub d ⧸ (I₀.restrictScalars K).comap (Hsub d).subtype) =
        if d < m then d + 1 else 2 * m - 1 - d := by
    have := finite_homogeneousSubmodule (K := K) d
    set Jd := (I₀.restrictScalars K).comap (Hsub d).subtype
    have hadd := Submodule.finrank_quotient_add_finrank Jd
    rw [finrank_homogeneousSubmodule] at hadd
    by_cases hdm : d < m
    · rw [ite_eq_left hdm]
      have hbot : Jd = ⊥ := comap_span_pair_eq_bot_of_lt hP hQ hdm
      have hJ0 : Module.finrank K Jd = 0 := by rw [hbot, finrank_bot]
      omega
    · rw [ite_eq_right hdm]; have hmd : m ≤ d := not_lt.mp hdm
      have := finite_homogeneousSubmodule (K := K) (d - m)
      have hrk := LinearMap.finrank_range_add_finrank_ker (koszulMap hP hQ d hmd)
      rw [LinearMap.ker_eq_bot.mpr (koszulMap_injective_of_lt hP hQ hQ0 hcop hmd (by omega)),
        finrank_bot, add_zero, Module.finrank_prod, finrank_homogeneousSubmodule] at hrk
      have hJd : Jd = LinearMap.range (koszulMap hP hQ d hmd) :=
        (range_koszulMap_eq_comap hP hQ hmd).symm
      have hJ : Module.finrank K Jd = d - m + 1 + (d - m + 1) := by rw [hJd]; exact hrk
      omega
  rw [Module.length_eq_finrank, hrank_I]; congr 1
  rw [Finset.sum_congr rfl fun d hd ↦ hdeg_dim d (Finset.mem_range.mp hd)]
  exact sum_triangular_sq m hm
end HomogeneousKoszul

section OrdinarySingularityMilnorTjurina

/-- Over any commutative ring `R`, the Jacobian ideal of `f ∈ R⟦X₀, X₁⟧` is generated by its two
partial derivatives `pderiv 0 f` and `pderiv 1 f`. -/
theorem jacobianIdeal_eq_span_pair {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 2) R) :
    jacobianIdeal f = Ideal.span {pderiv 0 f, pderiv 1 f} := by
  change RingTheory.jacobianIdeal _ f = _
  rw [RingTheory.jacobianIdeal_def]; congr 1; ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [left; right] <;> exact hi.symm, ?_⟩
  rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]

variable {K : Type*} [Field K]

private noncomputable def milnorEquivQuotientSpanPair (f : MvPowerSeries (Fin 2) K) :
    MilnorAlgebra f ≃ₐ[K]
      (MvPowerSeries (Fin 2) K ⧸ Ideal.span ({pderiv 0 f, pderiv 1 f} : Set _)) := by
  let J : Ideal (MvPowerSeries (Fin 2) K) := Ideal.span {pderiv 0 f, pderiv 1 f}
  have h1 : ∀ i : Fin 2, Ideal.Quotient.mkₐ K J (pderiv i f) = 0 := fun i ↦ by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    fin_cases i
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h2 : ∀ a ∈ J, mkMilnor f a = 0 := fun _ hg ↦
    RingTheory.mkMilnor_eq_zero_iff.mpr (show _ ∈ jacobianIdeal f from
      (jacobianIdeal_eq_span_pair f).symm ▸ hg)
  exact AlgEquiv.ofAlgHom (RingTheory.liftMilnor _ f (Ideal.Quotient.mkₐ K J) h1)
    (Ideal.Quotient.liftₐ J (mkMilnor f) h2)
    (Ideal.Quotient.algHom_ext K (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.liftₐ_apply,
        Ideal.Quotient.mkₐ_eq_mk]
      exact RingTheory.liftMilnor_mkMilnor _ f (Ideal.Quotient.mkₐ K J) h1 x))
    (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change (Ideal.Quotient.liftₐ J (mkMilnor f) h2)
        (RingTheory.liftMilnor _ f (Ideal.Quotient.mkₐ K J) h1 (mkMilnor f x)) = _
      rw [RingTheory.liftMilnor_mkMilnor, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
      rfl))

variable [CharZero K]

/-- For an ordinary `r`-fold singularity `f ∈ K⟦X₀, X₁⟧` over a field of characteristic zero,
both partial derivatives `pderiv 0 f` and `pderiv 1 f` have exact order `r - 1` and coprime
degree-`(r - 1)` initial forms. -/
theorem pderiv_order_and_coprime {r : ℕ} {f : MvPowerSeries (Fin 2) K}
    (hf : IsOrdinarySingularity r f) :
    (pderiv 0 f).order = ((r - 1 : ℕ) : ℕ∞) ∧
      (pderiv 1 f).order = ((r - 1 : ℕ) : ℕ∞) ∧
      (∀ d, d ∣ homogeneousComponentPolynomial (r - 1) (pderiv 0 f) →
        d ∣ homogeneousComponentPolynomial (r - 1) (pderiv 1 f) → IsUnit d) := by
  obtain ⟨hr, hord, hsq⟩ := hf
  have hrm : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  have hP0 : homogeneousComponentPolynomial (r - 1) (pderiv 0 f) =
      MvPolynomial.pderiv 0 (homogeneousComponentPolynomial r f) := by
    rw [homogeneousComponentPolynomial_pderiv, hrm]
  have hP1 : homogeneousComponentPolynomial (r - 1) (pderiv 1 f) =
      MvPolynomial.pderiv 1 (homogeneousComponentPolynomial r f) := by
    rw [homogeneousComponentPolynomial_pderiv, hrm]
  have hcop : ∀ d, d ∣ homogeneousComponentPolynomial (r - 1) (pderiv 0 f) →
      d ∣ homogeneousComponentPolynomial (r - 1) (pderiv 1 f) → IsUnit d := by
    rw [hP0, hP1]
    exact isRelPrime_pderiv_of_squarefree_isHomogeneous
      (isHomogeneous_homogeneousComponentPolynomial r f) (by omega) hsq
  have hnot_unit (P : MvPolynomial (Fin 2) K) (hP : P.IsHomogeneous (r - 1)) : ¬ IsUnit P := by
    intro hu; have hc : MvPolynomial.constantCoeff P = 0 := hP.constantCoeff_eq_zero (by omega)
    obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    rw [hceq, MvPolynomial.constantCoeff_C] at hc; exact hcu.ne_zero hc
  have hle_pd (i : Fin 2) : ((r - 1 : ℕ) : ℕ∞) ≤ (pderiv i f).order :=
    le_order_pderiv (by rw [hord]; exact_mod_cast (by omega : r - 1 + 1 ≤ r)) i
  refine ⟨order_eq_nat_iff_le_order_and_ne_zero.mpr ⟨hle_pd 0, fun h0 ↦ hnot_unit _
      (isHomogeneous_homogeneousComponentPolynomial _ _) (hcop _ (h0 ▸ dvd_zero _) (dvd_refl _))⟩,
    order_eq_nat_iff_le_order_and_ne_zero.mpr ⟨hle_pd 1, fun h0 ↦ hnot_unit _
      (isHomogeneous_homogeneousComponentPolynomial _ _) (hcop _ (dvd_refl _) (h0 ▸ dvd_zero _))⟩,
    hcop⟩

/-- **Exact Milnor number formula for ordinary `r`-fold singularities**: every ordinary `r`-fold
plane curve singularity in `K⟦X₀, X₁⟧` (`[CharZero K]`) has Milnor number `μ(f) = (r - 1)^2`. -/
theorem IsOrdinarySingularity.milnorNumber_eq {r : ℕ} {f : MvPowerSeries (Fin 2) K}
    (hf : IsOrdinarySingularity r f) : milnorNumber f = (((r - 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨h0, h1, hcop⟩ := pderiv_order_and_coprime hf
  rw [milnorNumber_def, (milnorEquivQuotientSpanPair f).toLinearEquiv.length_eq]
  exact length_quotient_span_pair_of_isRelPrime_initialForm (by have := hf.1; omega)
    h0 h1 rfl rfl hcop

/-- **Automatic Tjurina equality for ordinary singularities of multiplicity `r ≤ 4`**: every
ordinary `r`-fold plane curve singularity with `r ≤ 4` satisfies `f ∈ J_f` and
`τ(f) = μ(f) = (r - 1)^2`. -/
theorem IsOrdinarySingularity.tjurinaNumber_eq_of_le_four {r : ℕ} {f : MvPowerSeries (Fin 2) K}
    (hf : IsOrdinarySingularity r f) (hr4 : r ≤ 4) :
    tjurinaNumber f = (((r - 1) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨h0, h1, hcop⟩ := pderiv_order_and_coprime hf
  have hr2 : 2 ≤ r := hf.1
  have hpow : IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) K) ^ (2 * (r - 1) - 1) ≤
      jacobianIdeal f := by
    rw [jacobianIdeal_eq_span_pair]
    exact maximalIdeal_pow_le_span_of_isRelPrime_initialForm (by omega) h0 h1 rfl rfl hcop
  have hX_ge (i : Fin 2) : (1 : ℕ∞) ≤ (X i : MvPowerSeries (Fin 2) K).order := by
    rw [← MvPolynomial.coe_X]
    simp
  have hX_part (i : Fin 2) :
      homogeneousComponentPolynomial 1 (X i : MvPowerSeries (Fin 2) K) = MvPolynomial.X i := by
    rw [← MvPolynomial.coe_X]
    exact homogeneousComponentPolynomial_coe_of_isHomogeneous (MvPolynomial.isHomogeneous_X K i)
  have hrem_ge : ((r + 1 : ℕ) : ℕ∞) ≤
      (C (r : K) * f - X 0 * pderiv 0 f - X 1 * pderiv 1 f).order := by
    have hCf : (r : ℕ∞) ≤ (C (r : K) * f).order := by
      simpa using (add_le_add zero_le hf.2.1.symm.le).trans le_order_mul
    have hXp (i : Fin 2) (hi : ((r - 1 : ℕ) : ℕ∞) ≤ (pderiv i f).order) :
        (r : ℕ∞) ≤ (X i * pderiv i f).order ∧
          homogeneousComponentPolynomial r (X i * pderiv i f) =
            MvPolynomial.X i * MvPolynomial.pderiv i (homogeneousComponentPolynomial r f) := by
      have hge := (add_le_add (hX_ge i) hi).trans le_order_mul
      have hpart := homogeneousComponentPolynomial_mul_of_le_order (r := 1) (hX_ge i) hi
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (r - 1) = r by omega] at hge
      rw [show 1 + (r - 1) = r by omega, hX_part i, homogeneousComponentPolynomial_pderiv,
        show r - 1 + 1 = r by omega] at hpart
      exact ⟨hge, hpart⟩
    have hrem_r : (r : ℕ∞) ≤ (C (r : K) * f - X 0 * pderiv 0 f - X 1 * pderiv 1 f).order :=
      le_order_sub (le_order_sub hCf (hXp 0 h0.symm.le).1) (hXp 1 h1.symm.le).1
    have hcomp0 :
        (C (r : K) * f - X 0 * pderiv 0 f - X 1 * pderiv 1 f).homogeneousComponent r = 0 := by
      rw [← coe_homogeneousComponentPolynomial, homogeneousComponentPolynomial_sub,
        homogeneousComponentPolynomial_sub, homogeneousComponentPolynomial_C_mul,
        (hXp 0 h0.symm.le).2, (hXp 1 h1.symm.le).2]
      have heul := (isHomogeneous_homogeneousComponentPolynomial r f).sum_X_mul_pderiv
      rw [Fin.sum_univ_two, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast] at heul
      have h0eq : MvPolynomial.C (r : K) * homogeneousComponentPolynomial r f -
          MvPolynomial.X 0 * MvPolynomial.pderiv 0 (homogeneousComponentPolynomial r f) -
          MvPolynomial.X 1 * MvPolynomial.pderiv 1 (homogeneousComponentPolynomial r f) = 0 := by
        linear_combination -heul
      rw [h0eq, MvPolynomial.coe_zero]
    exact succ_le_order_of_homogeneousComponent_eq_zero hrem_r hcomp0
  have hrem_mem := hpow (Ideal.pow_le_pow_right (by omega : 2 * (r - 1) - 1 ≤ r + 1)
    (le_order_iff_mem_maximalIdeal_pow.mp hrem_ge))
  have hf_mem : f ∈ jacobianIdeal f := by
    have hcf : C (r : K) * f ∈ jacobianIdeal f := by
      have hm0 : X 0 * pderiv 0 f ∈ jacobianIdeal f :=
        Ideal.mul_mem_left _ (X 0) (RingTheory.derivation_mem_jacobianIdeal _ f 0)
      have hm1 : X 1 * pderiv 1 f ∈ jacobianIdeal f :=
        Ideal.mul_mem_left _ (X 1) (RingTheory.derivation_mem_jacobianIdeal _ f 1)
      have hsum := Ideal.add_mem _ (Ideal.add_mem _ hrem_mem hm0) hm1
      have h_eq : C (r : K) * f - X 0 * pderiv 0 f - X 1 * pderiv 1 f +
          X 0 * pderiv 0 f + X 1 * pderiv 1 f = C (r : K) * f := by ring
      rwa [h_eq] at hsum
    have hmul := Ideal.mul_mem_left _ (C (r : K)⁻¹) hcf
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      map_one, one_mul] at hmul
  rw [jacobianIdeal_eq_span_pair, Ideal.mem_span_pair] at hf_mem
  obtain ⟨a, b, hab⟩ := hf_mem
  have heuler : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (![a, b] : Fin 2 → MvPowerSeries (Fin 2) K) i * pderiv i f = 1 * f := by
    rw [Fin.sum_univ_two, one_mul]; exact hab
  exact (RingTheory.tjurinaNumber_eq_milnorNumber_of_euler isUnit_one heuler).trans
    hf.milnorNumber_eq
end OrdinarySingularityMilnorTjurina

end Papers.arxiv_2412_08436
