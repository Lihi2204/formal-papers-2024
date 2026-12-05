module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "The Proportion of
   Irreducible p-adic Polynomials", arXiv:2408.10534, https://arxiv.org/abs/2408.10534. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2408_10534.HaarMeasure
public import Papers.arxiv_2408_10534.HenselBridges
public import Papers.arxiv_2408_10534.QuarticHenselClaims
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Double-Quadratic Quartic Congruence Locus and Irreducible Proportion

This module formalizes the double-quadratic congruence locus analysis of `arXiv:2408.10534`
(Section 4, `Lemma \ref{lemmaDoubleQUadratics}`):

* `Papers.arxiv_2408_10534.doubleQuadTracelessSet` and
  `Papers.arxiv_2408_10534.doubleQuadSet`: the modulo-`p` double-quadratic congruence loci
  around `(X ^ 2 + C ζ) ^ 2` in `Fin 3 → ℤ_[p]` and `Fin 4 → ℤ_[p]`.
* `Papers.arxiv_2408_10534.padicIntPiHaar_doubleQuadTracelessSet`,
  `Papers.arxiv_2408_10534.padicIntPiHaar_doubleQuadSet`, and
  `Papers.arxiv_2408_10534.padicIntPiHaar_inter_doubleQuadSet`: exact Haar measures and trace
  reduction between `Fin 4 → ℤ_[p]` and `Fin 3 → ℤ_[p]` for odd primes `p ≠ 2`.
* `Papers.arxiv_2408_10534.ambigDoubleQuadSet` and
  `Papers.arxiv_2408_10534.henselDoubleQuadSet`: tower of ambiguous square cylinders and
  Hensel-reducible double-quadratic cylinders, with exact cylinder measures and null intersection.
* `Papers.arxiv_2408_10534.`
    `padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadTracelessSet`,
  `Papers.arxiv_2408_10534.lemmaDoubleQUadratics_traceless`, and
  `Papers.arxiv_2408_10534.lemmaDoubleQUadratics`: exact conditional irreducible proportion
  `(2 * p ^ 2 + 1) / (2 * (p ^ 2 + 1))` when `p ≠ 2` and `X ^ 2 + C (PadicInt.toZMod ζ)` is
  irreducible in `(ZMod p)[X]`.

## Source correspondence

* `new.tex`:
  * `Lemma \ref{lemmaDoubleQUadratics}`: `lemmaDoubleQUadratics` (and traceless form
    `lemmaDoubleQUadratics_traceless`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial TauCeti TauCeti.Polynomial
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2408_10534

/-! ### 1. Double-Quadratic Congruence Sets and Trace Elimination -/

section CongruenceSets

/-- Set of lower coefficient tuples `c : Fin 3 → ℤ_[p]` whose traceless monic quartic
`tracelessMonicOfCoeff 4 c` reduces modulo `p` to `(X ^ 2 + C ζ) ^ 2`. -/
def doubleQuadTracelessSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) : Set (Fin 3 → ℤ_[p]) :=
  {c | (tracelessMonicOfCoeff 4 c).map PadicInt.toZMod =
    ((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod}

/-- Definitional unfolding for `doubleQuadTracelessSet`. -/
theorem doubleQuadTracelessSet_def (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    doubleQuadTracelessSet p ζ =
      {c | (tracelessMonicOfCoeff 4 c).map PadicInt.toZMod =
        ((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod} :=
  rfl

@[simp]
theorem mem_doubleQuadTracelessSet {p : ℕ} [Fact p.Prime] {ζ : ℤ_[p]}
    {c : Fin 3 → ℤ_[p]} :
    c ∈ doubleQuadTracelessSet p ζ ↔
      (tracelessMonicOfCoeff 4 c).map PadicInt.toZMod =
        ((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod :=
  Iff.rfl

/-- Set of lower coefficient tuples `c : Fin 4 → ℤ_[p]` whose monic quartic `monicOfCoeff c`
reduces modulo `p` to `(X ^ 2 + C ζ) ^ 2`. -/
def doubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) : Set (Fin 4 → ℤ_[p]) :=
  {c | (monicOfCoeff c).map PadicInt.toZMod = ((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod}

/-- Definitional unfolding for `doubleQuadSet`. -/
theorem doubleQuadSet_def (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    doubleQuadSet p ζ =
      {c | (monicOfCoeff c).map PadicInt.toZMod = ((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod} :=
  rfl

@[simp]
theorem mem_doubleQuadSet {p : ℕ} [Fact p.Prime] {ζ : ℤ_[p]} {c : Fin 4 → ℤ_[p]} :
    c ∈ doubleQuadSet p ζ ↔
      (monicOfCoeff c).map PadicInt.toZMod = ((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod :=
  Iff.rfl

private def zmodOneEquiv (p : ℕ) : ZMod (p ^ 1) ≃+* ZMod p :=
  ZMod.ringEquivCongr (pow_one p)

private theorem zmodOneEquiv_toZModPow_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    zmodOneEquiv p (PadicInt.toZModPow 1 x) = PadicInt.toZMod x := by
  have h1 : x - (x.appr 1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    simpa only [pow_one] using PadicInt.appr_spec 1 x
  have hcongr := PadicInt.zmod_congr_of_sub_mem_max_ideal x (x.appr 1) x.zmodRepr h1
    (PadicInt.sub_zmodRepr_mem x)
  have htoZMod : PadicInt.toZMod x = (x.zmodRepr : ZMod p) := rfl
  have hpow : PadicInt.toZModPow 1 x = (x.appr 1 : ZMod (p ^ 1)) := rfl
  rw [htoZMod, hpow, map_natCast, hcongr]

private theorem map_toZModPow_one_eq_iff {p : ℕ} [Fact p.Prime] (f g : ℤ_[p][X]) :
    f.map (PadicInt.toZModPow 1) = g.map (PadicInt.toZModPow 1) ↔
      f.map PadicInt.toZMod = g.map PadicInt.toZMod := by
  have hmap : ∀ h : ℤ_[p][X],
      (h.map (PadicInt.toZModPow 1)).map (zmodOneEquiv p).toRingHom = h.map PadicInt.toZMod := by
    intro h
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact zmodOneEquiv_toZModPow_one x
  constructor
  · intro heq
    rw [← hmap f, ← hmap g, heq]
  · intro heq
    apply Polynomial.map_injective (zmodOneEquiv p).toRingHom (zmodOneEquiv p).injective
    rw [hmap f, hmap g, heq]

private theorem toZMod_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem toZModPow_eq_iff_pow_dvd {p : ℕ} [Fact p.Prime] (m : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔ (p : ℤ_[p]) ^ m ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

private theorem map_toZModPow_of_le {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    {f g : ℤ_[p][X]}
    (hcongr : f.map (PadicInt.toZModPow n) = g.map (PadicInt.toZModPow n)) :
    f.map (PadicInt.toZModPow m) = g.map (PadicInt.toZModPow m) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← Polynomial.map_map, ← Polynomial.map_map,
    hcongr]

private theorem natDegree_monicOfCoeff_le {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    (monicOfCoeff c).natDegree ≤ n := by
  nontriviality R
  exact (natDegree_monicOfCoeff c).le

private theorem coeff_sq_X_sq_add_C {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    ((X ^ 2 + C z : R[X]) ^ 2).coeff m =
      if m = 4 then 1 else if m = 2 then 2 * z else if m = 0 then z ^ 2 else 0 := by
  have hexp : (X ^ 2 + C z : R[X]) ^ 2 = X ^ 4 + C (2 * z) * X ^ 2 + C (z ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem eq_quartic_of_lower_coeffs {R : Type*} [CommRing R]
    {f g : R[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 4)
    (hg_mon : g.Monic) (hg_deg : g.natDegree = 4)
    (h0 : f.coeff 0 = g.coeff 0) (h1 : f.coeff 1 = g.coeff 1)
    (h2 : f.coeff 2 = g.coeff 2) (h3 : f.coeff 3 = g.coeff 3) :
    f = g := by
  have h4f : f.coeff 4 = 1 := hf_deg ▸ hf_mon.coeff_natDegree
  have h4g : g.coeff 4 = 1 := hg_deg ▸ hg_mon.coeff_natDegree
  ext m
  rcases lt_trichotomy m 4 with hm | rfl | hm
  · interval_cases m <;> assumption
  · rw [h4f, h4g]
  · rw [coeff_eq_zero_of_natDegree_lt (hf_deg ▸ hm),
      coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hm)]

private theorem map_one_quartic_eq_sq_iff {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = 4) (ζ : ℤ_[p]) :
    f.map (PadicInt.toZModPow 1) = ((X ^ 2 + C ζ) ^ 2).map (PadicInt.toZModPow 1) ↔
      PadicInt.toZModPow 1 (f.coeff 0) = PadicInt.toZModPow 1 (ζ ^ 2) ∧
        PadicInt.toZModPow 1 (f.coeff 1) = 0 ∧
        PadicInt.toZModPow 1 (f.coeff 2) = PadicInt.toZModPow 1 (2 * ζ) ∧
        PadicInt.toZModPow 1 (f.coeff 3) = 0 := by
  have h1_iff : ∀ x y : ℤ_[p],
      PadicInt.toZModPow 1 x = PadicInt.toZModPow 1 y ↔ PadicInt.toZMod x = PadicInt.toZMod y :=
    fun x y ↦ by
      rw [← zmodOneEquiv_toZModPow_one x, ← zmodOneEquiv_toZModPow_one y]
      exact (zmodOneEquiv p).injective.eq_iff.symm
  have h1_zero : ∀ x : ℤ_[p], PadicInt.toZModPow 1 x = 0 ↔ PadicInt.toZMod x = 0 := fun x ↦ by
    rw [← map_zero (PadicInt.toZModPow 1)]
    exact (h1_iff x 0).trans (by rw [map_zero])
  rw [map_toZModPow_one_eq_iff]
  simp only [h1_iff, h1_zero]
  have hrhs : (((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod) =
      (X ^ 2 + C (PadicInt.toZMod ζ)) ^ 2 := by
    simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  rw [hrhs]
  constructor
  · intro hpoly
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 0) hpoly
      simpa [coeff_sq_X_sq_add_C] using h0
    · have h1 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 1) hpoly
      simpa [coeff_sq_X_sq_add_C] using h1
    · have h2 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 2) hpoly
      rw [coeff_sq_X_sq_add_C] at h2
      simpa [map_mul, map_ofNat] using h2
    · have h3 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 3) hpoly
      simpa [coeff_sq_X_sq_add_C] using h3
  · rintro ⟨h0, h1, h2, h3⟩
    have hmon1 : (f.map PadicInt.toZMod).Monic := hf_mon.map _
    have hdeg1 : (f.map PadicInt.toZMod).natDegree = 4 := by
      rw [hf_mon.natDegree_map, hf_deg]
    have hmon2 : ((X ^ 2 + C (PadicInt.toZMod ζ)) ^ 2).Monic :=
      (monic_X_pow_add_C (PadicInt.toZMod ζ) (by decide : 2 ≠ 0)).pow 2
    have hdeg2 : ((X ^ 2 + C (PadicInt.toZMod ζ)) ^ 2).natDegree = 4 := by
      rw [natDegree_pow, natDegree_X_pow_add_C]
    refine eq_quartic_of_lower_coeffs hmon1 hdeg1 hmon2 hdeg2 ?_ ?_ ?_ ?_ <;>
      rw [coeff_map, coeff_sq_X_sq_add_C]
    · simp only [↓reduceIte, OfNat.zero_ne_ofNat]
      exact h0.trans (map_pow PadicInt.toZMod ζ 2)
    · simp only [↓reduceIte, OfNat.one_ne_ofNat, Nat.one_ne_zero]
      exact h1
    · simp only [↓reduceIte, show (2 : ℕ) ≠ 4 by decide]
      exact h2.trans (by simp only [map_mul, map_ofNat])
    · simp only [↓reduceIte, OfNat.ofNat_ne_zero]
      exact h3

private theorem doubleQuadTracelessSet_eq_cylinder (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    doubleQuadTracelessSet p ζ =
      {c : Fin 3 → ℤ_[p] |
        (fun i : Fin 3 ↦ PadicInt.toZModPow 1 (c i)) =
          ![PadicInt.toZModPow 1 (ζ ^ 2), 0, PadicInt.toZModPow 1 (2 * ζ)]} := by
  ext c
  have h0 : (tracelessMonicOfCoeff 4 c).coeff 0 = c 0 := coeff_tracelessMonicOfCoeff_lt (n := 4) c 0
  have h1 : (tracelessMonicOfCoeff 4 c).coeff 1 = c 1 := coeff_tracelessMonicOfCoeff_lt (n := 4) c 1
  have h2 : (tracelessMonicOfCoeff 4 c).coeff 2 = c 2 := coeff_tracelessMonicOfCoeff_lt (n := 4) c 2
  have h3 : (tracelessMonicOfCoeff 4 c).coeff 3 = 0 :=
    coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) c
  rw [mem_doubleQuadTracelessSet, Set.mem_ofPred_eq, ← map_toZModPow_one_eq_iff,
    map_one_quartic_eq_sq_iff (monic_tracelessMonicOfCoeff 4 c)
      (natDegree_tracelessMonicOfCoeff 4 c) ζ, h0, h1, h2, h3, map_zero, funext_iff]
  refine ⟨fun ⟨ha, hb, hc, _⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_, ?_, rfl⟩⟩
  · fin_cases i <;> simp [ha, hb, hc]
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2

private theorem doubleQuadSet_eq_cylinder (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    doubleQuadSet p ζ =
      {c : Fin 4 → ℤ_[p] |
        (fun i : Fin 4 ↦ PadicInt.toZModPow 1 (c i)) =
          ![PadicInt.toZModPow 1 (ζ ^ 2), 0, PadicInt.toZModPow 1 (2 * ζ), 0]} := by
  ext c
  have h0 : (monicOfCoeff c).coeff 0 = c 0 := coeff_monicOfCoeff (n := 4) c 0
  have h1 : (monicOfCoeff c).coeff 1 = c 1 := coeff_monicOfCoeff (n := 4) c 1
  have h2 : (monicOfCoeff c).coeff 2 = c 2 := coeff_monicOfCoeff (n := 4) c 2
  have h3 : (monicOfCoeff c).coeff 3 = c 3 := coeff_monicOfCoeff (n := 4) c 3
  rw [mem_doubleQuadSet, Set.mem_ofPred_eq, ← map_toZModPow_one_eq_iff,
    map_one_quartic_eq_sq_iff (monic_monicOfCoeff c) (natDegree_monicOfCoeff c) ζ,
    h0, h1, h2, h3, funext_iff]
  refine ⟨fun ⟨ha, hb, hc, hd⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · fin_cases i <;> simp [ha, hb, hc, hd]
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2
  · simpa using h 3

/-- `doubleQuadTracelessSet p ζ` is Borel measurable in `Fin 3 → ℤ_[p]`. -/
theorem measurableSet_doubleQuadTracelessSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    MeasurableSet (doubleQuadTracelessSet p ζ) := by
  rw [doubleQuadTracelessSet_eq_cylinder]
  exact measurableSet_cylinder 1 _

/-- `doubleQuadSet p ζ` is Borel measurable in `Fin 4 → ℤ_[p]`. -/
theorem measurableSet_doubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    MeasurableSet (doubleQuadSet p ζ) := by
  rw [doubleQuadSet_eq_cylinder]
  exact measurableSet_cylinder 1 _

/-- The Haar measure of `doubleQuadTracelessSet p ζ` in `Fin 3 → ℤ_[p]` is `(p : ℝ≥0∞)⁻¹ ^ 3`. -/
theorem padicIntPiHaar_doubleQuadTracelessSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    padicIntPiHaar p 3 (doubleQuadTracelessSet p ζ) = (p : ℝ≥0∞)⁻¹ ^ 3 := by
  rw [doubleQuadTracelessSet_eq_cylinder, padicIntPiHaar_cylinder]

/-- The Haar measure of `doubleQuadSet p ζ` in `Fin 4 → ℤ_[p]` is `(p : ℝ≥0∞)⁻¹ ^ 4`. -/
theorem padicIntPiHaar_doubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    padicIntPiHaar p 4 (doubleQuadSet p ζ) = (p : ℝ≥0∞)⁻¹ ^ 4 := by
  rw [doubleQuadSet_eq_cylinder, padicIntPiHaar_cylinder]

private theorem coeff_X_add_C_pow_eq {R : Type*} [CommRing R] (a : R) (k m : ℕ) :
    ((X + C a : R[X]) ^ k).coeff m =
      if m ≤ k then (Nat.choose k m : R) * a ^ (k - m) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ x : ℕ, (X ^ x * C a ^ (k - x) * (k.choose x : R[X])).coeff m =
      if x = m then (Nat.choose k m : R) * a ^ (k - m) else 0 := by
    intro x
    have hcast : ((Nat.choose k x : ℕ) : R[X]) = C (Nat.choose k x : R) :=
      (map_natCast (C : R →+* R[X]) _).symm
    have heq : (X ^ x * C a ^ (k - x) * (k.choose x : R[X])) =
        C ((Nat.choose k x : R) * a ^ (k - x)) * X ^ x := by
      rw [hcast, ← C_pow, mul_assoc, ← map_mul, mul_comm (X ^ x), mul_comm (a ^ (k - x))]
    rw [heq, coeff_C_mul_X_pow]
    by_cases hxm : m = x
    · subst hxm; simp
    · have hmx : x ≠ m := fun h ↦ hxm h.symm
      simp [hxm, hmx]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

private theorem coeff_shiftPoly_of_natDegree_le {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hdeg : f.natDegree ≤ n) (a : R) (m : ℕ) :
    (shiftPoly a f).coeff m =
      ∑ k ∈ Finset.range (n + 1), f.coeff k * ((X + C a : R[X]) ^ k).coeff m := by
  have hsum : f = ∑ k ∈ Finset.range (n + 1), C (f.coeff k) * X ^ k :=
    as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hsum, shiftPoly_def, sum_comp, finsetSum_coeff]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [C_comp, pow_comp]

private theorem coeff_shiftPoly_self_of_monic {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hdeg : f.natDegree ≤ n) (hcn : f.coeff n = 1) (a : R) :
    (shiftPoly a f).coeff n = 1 := by
  rw [coeff_shiftPoly_of_natDegree_le hdeg a n,
    Finset.sum_eq_single n (fun k hk _ ↦ ?_) (by simp)]
  · simp [hcn, coeff_X_add_C_pow_eq]
  · rw [Finset.mem_range] at hk
    simp [coeff_X_add_C_pow_eq, show ¬ n ≤ k by omega]

private theorem coeff_shiftPoly_sub_one_of_natDegree_le {R : Type*} [CommRing R] {f : R[X]}
    {n : ℕ} (hn : 1 ≤ n) (hdeg : f.natDegree ≤ n) (a : R) :
    (shiftPoly a f).coeff (n - 1) = f.coeff (n - 1) + (n : R) * a * f.coeff n := by
  rw [coeff_shiftPoly_of_natDegree_le hdeg a (n - 1), Finset.sum_range_succ, add_comm]
  have hsum : ∑ k ∈ Finset.range n, f.coeff k * ((X + C a : R[X]) ^ k).coeff (n - 1) =
      f.coeff (n - 1) * ((X + C a : R[X]) ^ (n - 1)).coeff (n - 1) := by
    rw [Finset.sum_eq_single (n - 1) (fun k hk _ ↦ ?_)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.sub_lt hn one_pos)) h)]
    rw [Finset.mem_range] at hk
    simp [coeff_X_add_C_pow_eq, show ¬ n - 1 ≤ k by omega]
  have hsub : n - (n - 1) = 1 := by omega
  have hchoose : n.choose (n - 1) = n := by
    rw [Nat.choose_symm hn, Nat.choose_one_right]
  rw [hsum]
  simp only [coeff_X_add_C_pow_eq, le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, tsub_self,
    pow_zero, mul_one, Nat.sub_le n 1, hsub, hchoose, pow_one]
  ring

private noncomputable def splitTrace4 {R : Type*} [CommRing R] (u : Rˣ) (c : Fin 4 → R) :
    Fin 4 → R :=
  let d : Fin 3 → R := fun j ↦ c ⟨j, Nat.lt_succ_of_lt j.2⟩
  let a : R := ((u⁻¹ : Rˣ) : R) * c 3
  shiftCoeffs 4 a (tracelessLift 4 d)

private noncomputable def unsplitTrace4 {R : Type*} [CommRing R] (u : Rˣ) (c : Fin 4 → R) :
    Fin 4 → R :=
  let a : R := ((u⁻¹ : Rˣ) : R) * c 3
  fun i ↦ if _ : (i : ℕ) < 3 then (shiftPoly (-a) (monicOfCoeff c)).coeff (i : ℕ) else c 3

private theorem unsplitTrace4_splitTrace4 {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = 4)
    (c : Fin 4 → R) :
    unsplitTrace4 u (splitTrace4 u c) = c := by
  set d : Fin 3 → R := fun j ↦ c ⟨j, Nat.lt_succ_of_lt j.2⟩
  set c_last : R := c 3
  set a : R := ((u⁻¹ : Rˣ) : R) * c_last
  set c' : Fin 4 → R := shiftCoeffs 4 a (tracelessLift 4 d)
  have hdeg_tr : (tracelessMonicOfCoeff 4 d).natDegree ≤ 4 := by
    nontriviality R
    exact (natDegree_tracelessMonicOfCoeff 4 d).le
  have hc'_last : c' 3 = c_last := by
    change (shiftPoly a (tracelessMonicOfCoeff 4 d)).coeff 3 = c_last
    rw [coeff_shiftPoly_sub_one_of_natDegree_le (n := 4) (by decide) hdeg_tr a,
      coeff_tracelessMonicOfCoeff_sub_one (by decide), zero_add,
      tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self, mul_one]
    change (4 : R) * (((u⁻¹ : Rˣ) : R) * c_last) = c_last
    rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  ext i
  dsimp only [unsplitTrace4, splitTrace4]
  change (if _ : (i : ℕ) < 3 then
    (shiftPoly (-(((u⁻¹ : Rˣ) : R) * c' 3)) (monicOfCoeff c')).coeff (i : ℕ) else c' 3) = c i
  rw [hc'_last]
  split_ifs with hi
  · rw [show c' = shiftCoeffs 4 a (tracelessLift 4 d) from rfl, monicOfCoeff_shiftCoeffs,
      shiftPoly_add, add_neg_cancel, shiftPoly_zero, coeff_monicOfCoeff, tracelessLift_lt _ hi]
  · have hieq : i = 3 := Fin.ext (by omega)
    rw [hieq]

private theorem splitTrace4_unsplitTrace4 {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) = 4)
    (c : Fin 4 → R) :
    splitTrace4 u (unsplitTrace4 u c) = c := by
  nontriviality R
  set c_last : R := c 3
  set a : R := ((u⁻¹ : Rˣ) : R) * c_last
  set d'' : Fin 3 → R := fun j ↦ (unsplitTrace4 u c) ⟨j, Nat.lt_succ_of_lt j.2⟩
  have hc''_last : unsplitTrace4 u c 3 = c_last := by
    dsimp only [unsplitTrace4]; split_ifs with h <;> [exact absurd h (by decide); rfl]
  have hdeg_le : (shiftPoly (-a) (monicOfCoeff c)).natDegree ≤ 4 := by
    calc (shiftPoly (-a) (monicOfCoeff c)).natDegree
        = ((monicOfCoeff c).comp (X + C (-a))).natDegree := by rw [shiftPoly_def]
      _ ≤ (monicOfCoeff c).natDegree * (X + C (-a)).natDegree := natDegree_comp_le
      _ ≤ 4 * 1 := Nat.mul_le_mul (natDegree_monicOfCoeff_le _) ((natDegree_X_add_C (-a)).le)
      _ = 4 := mul_one 4
  have hc4 : (shiftPoly (-a) (monicOfCoeff c)).coeff 4 = 1 :=
    coeff_shiftPoly_self_of_monic (natDegree_monicOfCoeff_le _) (coeff_monicOfCoeff_self c) (-a)
  have hdeg_s : (shiftPoly (-a) (monicOfCoeff c)).natDegree = 4 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (hc4 ▸ one_ne_zero))
  have hmon_s : (shiftPoly (-a) (monicOfCoeff c)).Monic := by
    rw [Monic, leadingCoeff, hdeg_s]; exact hc4
  have htrace_eq : tracelessMonicOfCoeff 4 d'' = shiftPoly (-a) (monicOfCoeff c) := by
    refine eq_quartic_of_lower_coeffs (monic_tracelessMonicOfCoeff 4 d'')
      (natDegree_tracelessMonicOfCoeff 4 d'') hmon_s hdeg_s ?_ ?_ ?_ ?_
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) d'' ⟨0, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) d'' ⟨1, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) d'' ⟨2, by decide⟩
    · have hc3 : (monicOfCoeff c).coeff 3 = c 3 := by
        simpa using coeff_monicOfCoeff (n := 4) c ⟨3, by decide⟩
      rw [coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) d'',
        coeff_shiftPoly_sub_one_of_natDegree_le (n := 4) (by decide)
          (natDegree_monicOfCoeff_le _) (-a),
        show (4 - 1 : ℕ) = 3 from rfl, hc3, coeff_monicOfCoeff_self, mul_one]
      change 0 = c_last + (4 : R) * (-(((u⁻¹ : Rˣ) : R) * c_last))
      rw [← hu, mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        add_neg_cancel]
  ext i
  dsimp only [splitTrace4]
  rw [hc''_last]
  change (shiftPoly a (monicOfCoeff (tracelessLift 4 d''))).coeff (i : ℕ) = c i
  rw [← tracelessMonicOfCoeff_def, htrace_eq, shiftPoly_add, neg_add_cancel,
    shiftPoly_zero, coeff_monicOfCoeff]

private theorem map_splitTrace4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : Rˣ)
    (c : Fin 4 → R) :
    (fun i ↦ φ (splitTrace4 u c i)) =
      splitTrace4 (Units.map φ.toMonoidHom u) (fun i ↦ φ (c i)) := by
  ext i
  dsimp only [splitTrace4]
  rw [congrFun (map_shiftCoeffs φ 4 _ _) i]
  congr 2
  · simp
  · ext j
    fin_cases j <;> first
      | (simp; done)
      | (change φ (tracelessLift 4 _ ⟨4 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩) =
            tracelessLift 4 _ ⟨4 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩
         rw [tracelessLift_self (by decide : 1 ≤ 4), tracelessLift_self (by decide : 1 ≤ 4),
           map_zero])

private theorem continuous_splitTrace4 (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    Continuous (splitTrace4 u) := by
  let idxInit : Fin 3 → Fin 4 := fun j ↦ ⟨j, Nat.lt_succ_of_lt j.2⟩
  refine continuous_pi fun i ↦ ?_
  have hcoeff : ∀ c : Fin 4 → ℤ_[p],
      splitTrace4 u c i =
        ∑ k ∈ Finset.range 5,
          (monicOfCoeff (tracelessLift 4 (fun j : Fin 3 ↦ c (idxInit j)))).coeff k *
          ((X + C (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c 3) : ℤ_[p][X]) ^ k).coeff (i : ℕ) :=
    fun c ↦ coeff_shiftPoly_of_natDegree_le (natDegree_monicOfCoeff_le _) _ (i : ℕ)
  simp_rw [hcoeff]
  refine continuous_finsetSum _ fun k hk ↦ Continuous.mul ?_ ?_
  · rw [Finset.mem_range] at hk
    rcases lt_or_ge k 3 with hk3 | hk3
    · have hc : ∀ c : Fin 4 → ℤ_[p],
          (monicOfCoeff (tracelessLift 4 (fun j : Fin 3 ↦ c (idxInit j)))).coeff k =
            c (idxInit ⟨k, hk3⟩) := fun c ↦ by
        rw [← tracelessMonicOfCoeff_def (n := 4)]
        exact coeff_tracelessMonicOfCoeff_lt (n := 4) _ ⟨k, hk3⟩
      simp_rw [hc]; exact continuous_apply (idxInit ⟨k, hk3⟩)
    · interval_cases k
      · have hc : ∀ c : Fin 4 → ℤ_[p],
            (monicOfCoeff (tracelessLift 4 (fun j : Fin 3 ↦ c (idxInit j)))).coeff 3 = 0 :=
          fun c ↦ by
            rw [← tracelessMonicOfCoeff_def (n := 4)]
            exact coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) _
        simp_rw [hc]; exact continuous_const
      · simp_rw [coeff_monicOfCoeff_self]; exact continuous_const
  · simp_rw [coeff_X_add_C_pow_eq]
    by_cases hik : (i : ℕ) ≤ k
    · simp only [hik, ↓reduceIte]
      exact continuous_const.mul ((continuous_const.mul (continuous_apply 3)).pow (k - (i : ℕ)))
    · simp only [hik, ↓reduceIte]
      exact continuous_const

/-- Trace-elimination bijection preserves `irreducibleMonicSet p 4 ∩ doubleQuadSet p ζ` up to the
extra `p ∣ c 3` coordinate condition in `Fin 4 → ℤ_[p]`. -/
theorem padicIntPiHaar_inter_doubleQuadSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ζ : ℤ_[p]) :
    padicIntPiHaar p 4 (irreducibleMonicSet p 4 ∩ doubleQuadSet p ζ) =
      padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p ζ) *
        (p : ℝ≥0∞)⁻¹ := by
  have hu2 : IsUnit (2 : ℤ_[p]) := isUnit_two_padicInt hp2
  obtain ⟨u, hu⟩ : IsUnit (4 : ℤ_[p]) := by
    rw [show (4 : ℤ_[p]) = 2 * 2 by ring]
    exact hu2.mul hu2
  have hmp_split : MeasurePreserving (splitTrace4 u) (padicIntPiHaar p 4) (padicIntPiHaar p 4) := by
    refine measurePreserving_of_zmodPowEquiv (splitTrace4 u) (continuous_splitTrace4 p u)
      (fun k ↦ {
        toFun := splitTrace4 (Units.map (PadicInt.toZModPow k).toMonoidHom u)
        invFun := unsplitTrace4 (Units.map (PadicInt.toZModPow k).toMonoidHom u)
        left_inv := unsplitTrace4_splitTrace4 _
          (by change PadicInt.toZModPow k (u : ℤ_[p]) = 4; rw [hu, map_ofNat])
        right_inv := splitTrace4_unsplitTrace4 _
          (by change PadicInt.toZModPow k (u : ℤ_[p]) = 4; rw [hu, map_ofNat])
      }) (fun k c ↦ map_splitTrace4 (PadicInt.toZModPow k) u c)
  let e : (Fin 4 → ℤ_[p]) ≃ᵐ ℤ_[p] × (Fin 3 → ℤ_[p]) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℤ_[p]) (Fin.last 3)
  have hmp_e : MeasurePreserving e (padicIntPiHaar p 4)
      ((padicIntHaar p).prod (padicIntPiHaar p 3)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 4 ↦ padicIntHaar p) (Fin.last 3)
  let T : Set ℤ_[p] := PadicInt.toZModPow 1 ⁻¹' {0}
  let S : Set (Fin 3 → ℤ_[p]) := tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p ζ
  have hpre : splitTrace4 u ⁻¹' (irreducibleMonicSet p 4 ∩ doubleQuadSet p ζ) =
      e ⁻¹' (T ×ˢ S) := by
    ext c
    let d : Fin 3 → ℤ_[p] := fun j ↦ c ⟨j, Nat.lt_succ_of_lt j.2⟩
    let a : ℤ_[p] := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c 3
    have hpoly : monicOfCoeff (splitTrace4 u c) = shiftPoly a (tracelessMonicOfCoeff 4 d) := by
      dsimp only [splitTrace4]
      rw [monicOfCoeff_shiftCoeffs, tracelessMonicOfCoeff_def]
    have hirr_iff : splitTrace4 u c ∈ irreducibleMonicSet p 4 ↔
        d ∈ tracelessIrreducibleMonicSet p 4 := by
      rw [mem_irreducibleMonicSet, mem_tracelessIrreducibleMonicSet, hpoly,
        irreducible_shiftPoly_iff]
    have hdq_iff : splitTrace4 u c ∈ doubleQuadSet p ζ ↔
        c 3 ∈ T ∧ d ∈ doubleQuadTracelessSet p ζ := by
      rw [mem_doubleQuadSet, mem_doubleQuadTracelessSet, hpoly, map_shiftPoly]
      have hT_iff : c 3 ∈ T ↔ PadicInt.toZMod (c 3) = 0 := by
        simp only [T, Set.mem_preimage, Set.mem_singleton_iff]
        rw [← zmodOneEquiv_toZModPow_one (c 3)]
        exact (zmodOneEquiv p).map_eq_zero_iff.symm
      rw [hT_iff]
      constructor
      · intro heq
        have hc3 : PadicInt.toZMod (c 3) = 0 := by
          have h3 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 3) heq
          rw [← map_shiftPoly, coeff_map,
            coeff_shiftPoly_sub_one_of_natDegree_le (n := 4) (by decide)
              (by nontriviality ℤ_[p]; exact (natDegree_tracelessMonicOfCoeff 4 d).le) a,
            coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4), zero_add,
            tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self, mul_one] at h3
          have h4a : ((4 : ℕ) : ℤ_[p]) * a = c 3 := by
            dsimp only [a]
            rw [Nat.cast_ofNat, ← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              one_mul]
          rw [h4a, coeff_map, coeff_sq_X_sq_add_C] at h3
          simpa using h3
        have ha0 : PadicInt.toZMod a = 0 := by simp [a, hc3]
        rw [ha0, shiftPoly_zero] at heq; exact ⟨hc3, heq⟩
      · rintro ⟨hc3, hdq⟩
        have ha0 : PadicInt.toZMod a = 0 := by simp [a, hc3]
        rw [ha0, shiftPoly_zero]; exact hdq
    have he_mem : e c ∈ T ×ˢ S ↔
        (d ∈ tracelessIrreducibleMonicSet p 4 ∧ c 3 ∈ T ∧ d ∈ doubleQuadTracelessSet p ζ) := by
      have he2 : (e c).2 = d := by
        ext j
        simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.removeNth_apply, Fin.succAbove_last]
        rfl
      rw [Set.mem_prod]
      change c 3 ∈ T ∧ (e c).2 ∈ S ↔ _
      rw [he2]; simp only [S, Set.mem_inter_iff]; tauto
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_inter_iff, hirr_iff, hdq_iff, he_mem]
  have hmeas_T : MeasurableSet T := measurableSet_toZModPow_preimage_singleton 1 0
  have hmeas_S : MeasurableSet S :=
    (measurableSet_tracelessIrreducibleMonicSet p 4).inter
      (measurableSet_doubleQuadTracelessSet p ζ)
  rw [← hmp_split.measure_preimage
      ((measurableSet_irreducibleMonicSet p 4).inter
        (measurableSet_doubleQuadSet p ζ)).nullMeasurableSet,
    hpre, hmp_e.measure_preimage (hmeas_T.prod hmeas_S).nullMeasurableSet, Measure.prod_prod,
    padicIntHaar_toZModPow_singleton, pow_one, mul_comm]

end CongruenceSets

/-! ### 2. Ambiguous Double-Quadratic Cylinders (`ambigDoubleQuadSet`) -/

section AmbiguousCylinders

/-- Ambiguous double-quadratic cylinder at level `j`: traceless monic quartics congruent modulo
`p ^ j` to `quarticDiffSqPoly p ζ A 0 0 = (X ^ 2 + p * A + ζ) ^ 2` for some `A : ℤ_[p]`. -/
def ambigDoubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (j : ℕ) : Set (Fin 3 → ℤ_[p]) :=
  {c | ∃ A : ℤ_[p],
    (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow j) =
      (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow j)}

/-- Definitional unfolding for `ambigDoubleQuadSet`. -/
theorem ambigDoubleQuadSet_def (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (j : ℕ) :
    ambigDoubleQuadSet p ζ j =
      {c | ∃ A : ℤ_[p],
        (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow j) =
          (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow j)} :=
  rfl

@[simp]
theorem mem_ambigDoubleQuadSet {p : ℕ} [Fact p.Prime] {ζ : ℤ_[p]} {j : ℕ}
    {c : Fin 3 → ℤ_[p]} :
    c ∈ ambigDoubleQuadSet p ζ j ↔
      ∃ A : ℤ_[p],
        (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow j) =
          (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow j) :=
  Iff.rfl

private theorem map_toZMod_quarticDiffSqPoly_zero_zero (p : ℕ) [Fact p.Prime] (ζ A : ℤ_[p]) :
    (quarticDiffSqPoly p ζ A 0 0).map PadicInt.toZMod =
      ((X ^ 2 + C ζ) ^ 2).map PadicInt.toZMod := by
  have hpA : PadicInt.toZMod ((p : ℤ_[p]) * A + ζ) = PadicInt.toZMod ζ := by
    rw [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add]
  rw [quarticDiffSqPoly_def]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hpA,
    map_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero]

/-- At level `j = 1`, `ambigDoubleQuadSet p ζ 1` coincides with `doubleQuadTracelessSet p ζ`. -/
theorem ambigDoubleQuadSet_one (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    ambigDoubleQuadSet p ζ 1 = doubleQuadTracelessSet p ζ := by
  ext c
  rw [mem_ambigDoubleQuadSet, mem_doubleQuadTracelessSet]
  constructor
  · rintro ⟨A, hA⟩
    rw [map_toZModPow_one_eq_iff, map_toZMod_quarticDiffSqPoly_zero_zero] at hA
    exact hA
  · intro hc
    refine ⟨0, ?_⟩
    rw [map_toZModPow_one_eq_iff, map_toZMod_quarticDiffSqPoly_zero_zero]
    exact hc

/-- The cylinders `ambigDoubleQuadSet p ζ j` are nested decreasingly in `j`. -/
theorem ambigDoubleQuadSet_antitone (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) {m n : ℕ}
    (hmn : m ≤ n) :
    ambigDoubleQuadSet p ζ n ⊆ ambigDoubleQuadSet p ζ m := by
  rintro c ⟨A, hA⟩
  exact ⟨A, map_toZModPow_of_le hmn hA⟩

private theorem map_quarticDiffSqPoly_zero_zero_of_toZModPow {p : ℕ} [Fact p.Prime]
    (ζ : ℤ_[p]) {m : ℕ} {A A' : ℤ_[p]}
    (hA : PadicInt.toZModPow m A = PadicInt.toZModPow m A') :
    (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow (m + 1)) =
      (quarticDiffSqPoly p ζ A' 0 0).map (PadicInt.toZModPow (m + 1)) := by
  rw [toZModPow_eq_iff_pow_dvd] at hA
  have hpA : PadicInt.toZModPow (m + 1) ((p : ℤ_[p]) * A + ζ) =
      PadicInt.toZModPow (m + 1) ((p : ℤ_[p]) * A' + ζ) := by
    rw [toZModPow_eq_iff_pow_dvd,
      show ((p : ℤ_[p]) * A + ζ) - ((p : ℤ_[p]) * A' + ζ) = (p : ℤ_[p]) * (A - A') by ring,
      pow_succ']
    exact mul_dvd_mul_left (p : ℤ_[p]) hA
  rw [quarticDiffSqPoly_def, quarticDiffSqPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, hpA]

private theorem coeff_quarticDiffSqPoly_map {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (φ : ℤ_[p] →+* R) (ζ A B C : ℤ_[p]) :
    ((quarticDiffSqPoly p ζ A B C).map φ).coeff 2 =
        φ (2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ 2 * B ^ 2) ∧
      ((quarticDiffSqPoly p ζ A B C).map φ).coeff 1 =
        φ (-2 * (p : ℤ_[p]) ^ 2 * B * C) ∧
      ((quarticDiffSqPoly p ζ A B C).map φ).coeff 0 =
        φ (((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ 2 * C ^ 2) := by
  rw [quarticDiffSqPoly_eq_expanded]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

private theorem quarticDiffSqPoly_coeff_three {p : ℕ} [Fact p.Prime] (ζ A B C' : ℤ_[p]) :
    (quarticDiffSqPoly p ζ A B C').coeff 3 = 0 := by
  rw [quarticDiffSqPoly_eq_expanded]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

private theorem quarticDiffSqPoly_eq_of_lower_coeffs {p : ℕ} [Fact p.Prime] {m : ℕ}
    {f : ℤ_[p][X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 4) (hf_tr : f.coeff 3 = 0)
    (ζ A B C' : ℤ_[p])
    (hcoeff : ∀ i : Fin 3, (f.map (PadicInt.toZModPow m)).coeff (i : ℕ) =
      ((quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow m)).coeff (i : ℕ)) :
    f.map (PadicInt.toZModPow m) = (quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow m) := by
  have h4 : f.coeff 4 = 1 := hf_deg ▸ hf_mon.coeff_natDegree
  have hq_exp : (quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow m) =
      X ^ 4 +
        C (PadicInt.toZModPow m (2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ 2 * B ^ 2)) * X ^ 2 +
        C (PadicInt.toZModPow m (-2 * (p : ℤ_[p]) ^ 2 * B * C')) * X +
        C (PadicInt.toZModPow m (((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ 2 * C' ^ 2)) := by
    rw [quarticDiffSqPoly_eq_expanded]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
  ext n
  rcases lt_trichotomy n 3 with hn | rfl | hn
  · exact hcoeff ⟨n, hn⟩
  · rw [coeff_map, hf_tr, coeff_map, quarticDiffSqPoly_coeff_three]
  · rw [hq_exp]
    rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hn4
    · rw [coeff_map, h4, map_one]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · rw [coeff_map, coeff_eq_zero_of_natDegree_lt (hf_deg ▸ hn4), map_zero]
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      have hn2 : n ≠ 2 := by omega
      have hn4' : n ≠ 4 := by omega
      simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        hn0, hn1, hn2, hn4', ↓reduceIte, add_zero]

private noncomputable def ambigTuple (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (m : ℕ)
    (r : ZMod (p ^ m)) : Fin 3 → ZMod (p ^ (m + 1)) :=
  fun i ↦ ((quarticDiffSqPoly p ζ (r.val : ℤ_[p]) 0 0).map
    (PadicInt.toZModPow (m + 1))).coeff (i : ℕ)

private theorem ambigTuple_toZModPow (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (m : ℕ) (A : ℤ_[p]) :
    ambigTuple p ζ m (PadicInt.toZModPow m A) =
      fun i : Fin 3 ↦
        ((quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow (m + 1))).coeff (i : ℕ) := by
  ext i
  have hA : PadicInt.toZModPow m ((PadicInt.toZModPow m A).val : ℤ_[p]) =
      PadicInt.toZModPow m A := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  dsimp only [ambigTuple]
  rw [map_quarticDiffSqPoly_zero_zero_of_toZModPow ζ hA]

private theorem ambigTuple_injective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ζ : ℤ_[p]) (m : ℕ) :
    Function.Injective (ambigTuple p ζ m) := by
  intro r₁ r₂ heq
  have h2 : ((quarticDiffSqPoly p ζ (r₁.val : ℤ_[p]) 0 0).map
        (PadicInt.toZModPow (m + 1))).coeff 2 =
      ((quarticDiffSqPoly p ζ (r₂.val : ℤ_[p]) 0 0).map
        (PadicInt.toZModPow (m + 1))).coeff 2 :=
    congrFun heq ⟨2, by decide⟩
  rw [(coeff_quarticDiffSqPoly_map _ ζ (r₁.val : ℤ_[p]) 0 0).1,
    (coeff_quarticDiffSqPoly_map _ ζ (r₂.val : ℤ_[p]) 0 0).1] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h2
  rw [toZModPow_eq_iff_pow_dvd] at h2
  have hdvd : (p : ℤ_[p]) ^ (m + 1) ∣
      (p : ℤ_[p]) * (2 * ((r₁.val : ℤ_[p]) - (r₂.val : ℤ_[p]))) :=
    (show 2 * ((p : ℤ_[p]) * (r₁.val : ℤ_[p]) + ζ) -
        2 * ((p : ℤ_[p]) * (r₂.val : ℤ_[p]) + ζ) =
      (p : ℤ_[p]) * (2 * ((r₁.val : ℤ_[p]) - (r₂.val : ℤ_[p]))) by ring) ▸ h2
  rw [pow_succ'] at hdvd
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm_dvd : (p : ℤ_[p]) ^ m ∣ (r₁.val : ℤ_[p]) - (r₂.val : ℤ_[p]) :=
    (isUnit_two_padicInt hp2).dvd_mul_left.mp ((mul_dvd_mul_iff_left hp0).mp hdvd)
  have hz : PadicInt.toZModPow m (r₁.val : ℤ_[p]) = PadicInt.toZModPow m (r₂.val : ℤ_[p]) :=
    (toZModPow_eq_iff_pow_dvd m _ _).mpr hm_dvd
  simpa only [map_natCast, ZMod.natCast_zmod_val] using hz

private theorem ambigDoubleQuadSet_succ_eq_preimage (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (m : ℕ) :
    ambigDoubleQuadSet p ζ (m + 1) =
      (fun (c : Fin 3 → ℤ_[p]) (i : Fin 3) ↦ PadicInt.toZModPow (m + 1) (c i)) ⁻¹'
        ((Finset.univ.image (ambigTuple p ζ m) : Finset (Fin 3 → ZMod (p ^ (m + 1)))) :
          Set (Fin 3 → ZMod (p ^ (m + 1)))) := by
  ext c
  simp only [mem_ambigDoubleQuadSet, Set.mem_preimage, Finset.mem_coe, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨PadicInt.toZModPow m A, ?_⟩
    rw [ambigTuple_toZModPow]
    ext i
    rw [← hA, coeff_map, coeff_tracelessMonicOfCoeff_lt (n := 4) c i]
  · rintro ⟨r, hr⟩
    refine ⟨(r.val : ℤ_[p]), ?_⟩
    refine quarticDiffSqPoly_eq_of_lower_coeffs
      (monic_tracelessMonicOfCoeff 4 c) (natDegree_tracelessMonicOfCoeff 4 c)
      (coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) c) ζ (r.val : ℤ_[p]) 0 0 fun i ↦ ?_
    rw [coeff_map, coeff_tracelessMonicOfCoeff_lt (n := 4) c i]
    exact (congrFun hr i).symm

private theorem measurableSet_preimage_toZModPow_finset (p n m : ℕ) [Fact p.Prime]
    (S : Finset (Fin n → ZMod (p ^ m))) :
    MeasurableSet
      ((fun (c : Fin n → ℤ_[p]) (i : Fin n) ↦ PadicInt.toZModPow m (c i)) ⁻¹'
        (S : Set (Fin n → ZMod (p ^ m)))) := by
  have huniv : ((fun (c : Fin n → ℤ_[p]) (i : Fin n) ↦ PadicInt.toZModPow m (c i)) ⁻¹'
      (S : Set (Fin n → ZMod (p ^ m)))) =
      ⋃ r ∈ S, {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow m (c i)) = r} := by
    ext c; simp
  rw [huniv]
  exact Finset.measurableSet_biUnion S fun r _ ↦ measurableSet_cylinder m r

/-- For `1 ≤ j`, `ambigDoubleQuadSet p ζ j` is Borel measurable in `Fin 3 → ℤ_[p]`. -/
theorem measurableSet_ambigDoubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) {j : ℕ}
    (hj : 1 ≤ j) :
    MeasurableSet (ambigDoubleQuadSet p ζ j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  rw [ambigDoubleQuadSet_succ_eq_preimage]
  exact measurableSet_preimage_toZModPow_finset p 3 (m + 1) _

/-- For odd `p` and `1 ≤ j`, `ambigDoubleQuadSet p ζ j` has Haar measure
`(p : ℝ≥0∞)⁻¹ ^ (2 * j + 1)`. -/
theorem padicIntPiHaar_ambigDoubleQuadSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ζ : ℤ_[p])
    {j : ℕ} (hj : 1 ≤ j) :
    padicIntPiHaar p 3 (ambigDoubleQuadSet p ζ j) = (p : ℝ≥0∞)⁻¹ ^ (2 * j + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  have hp : p.Prime := Fact.out
  have hne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [ambigDoubleQuadSet_succ_eq_preimage, padicIntPiHaar_preimage_toZModPow (m + 1),
    Finset.card_image_of_injective _ (ambigTuple_injective hp2 ζ m), Finset.card_univ, ZMod.card]
  push_cast
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  rw [show 3 * (m + 1) = m + (2 * (m + 1) + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel hp0 hptop, one_pow, one_mul]

/-- The countable intersection `⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1)` is measurable. -/
theorem measurableSet_iInter_ambigDoubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) :
    MeasurableSet (⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1)) :=
  MeasurableSet.iInter fun j ↦ measurableSet_ambigDoubleQuadSet p ζ (Nat.succ_pos j)

/-- The countable intersection `⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1)` has Haar measure `0`. -/
theorem padicIntPiHaar_iInter_ambigDoubleQuadSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ζ : ℤ_[p]) :
    padicIntPiHaar p 3 (⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1)) = 0 := by
  have hp : p.Prime := Fact.out
  have htend_sub : Tendsto (fun j : ℕ ↦ (p : ℝ≥0∞)⁻¹ ^ (2 * (j + 1) + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.mpr (by exact_mod_cast hp.one_lt))).comp
      (tendsto_atTop_mono (fun j ↦ (by omega : j ≤ 2 * (j + 1) + 1)) tendsto_id)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_sub fun j ↦ ?_) bot_le
  calc padicIntPiHaar p 3 (⋂ n : ℕ, ambigDoubleQuadSet p ζ (n + 1))
      ≤ padicIntPiHaar p 3 (ambigDoubleQuadSet p ζ (j + 1)) := measure_mono (Set.iInter_subset _ j)
    _ = (p : ℝ≥0∞)⁻¹ ^ (2 * (j + 1) + 1) := padicIntPiHaar_ambigDoubleQuadSet hp2 ζ (Nat.succ_pos j)

end AmbiguousCylinders

/-! ### 3. Hensel-Reducible Double-Quadratic Cylinders (`henselDoubleQuadSet`) -/

section HenselCylinders

/-- Hensel-reducible double-quadratic cylinder at level `k`: traceless monic quartics congruent
modulo `p ^ (2 * k + 3)` to `quarticDiffSqPoly p ζ A B C'` for some `A, B, C' : ℤ_[p]` with
`p ^ k ∣ B`, `p ^ k ∣ C'`, and not both divisible by `p ^ (k + 1)`. -/
def henselDoubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (k : ℕ) : Set (Fin 3 → ℤ_[p]) :=
  {c | ∃ A B C' : ℤ_[p],
    (p : ℤ_[p]) ^ k ∣ B ∧ (p : ℤ_[p]) ^ k ∣ C' ∧
      ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ B ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C') ∧
      (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * k + 3)) =
        (quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow (2 * k + 3))}

/-- Definitional unfolding for `henselDoubleQuadSet`. -/
theorem henselDoubleQuadSet_def (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (k : ℕ) :
    henselDoubleQuadSet p ζ k =
      {c | ∃ A B C' : ℤ_[p],
        (p : ℤ_[p]) ^ k ∣ B ∧ (p : ℤ_[p]) ^ k ∣ C' ∧
          ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ B ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C') ∧
          (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * k + 3)) =
            (quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow (2 * k + 3))} :=
  rfl

@[simp]
theorem mem_henselDoubleQuadSet {p : ℕ} [Fact p.Prime] {ζ : ℤ_[p]} {k : ℕ}
    {c : Fin 3 → ℤ_[p]} :
    c ∈ henselDoubleQuadSet p ζ k ↔
      ∃ A B C' : ℤ_[p],
        (p : ℤ_[p]) ^ k ∣ B ∧ (p : ℤ_[p]) ^ k ∣ C' ∧
          ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ B ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C') ∧
          (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * k + 3)) =
            (quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow (2 * k + 3)) :=
  Iff.rfl

/-- Every element of `henselDoubleQuadSet p ζ k` lies in `ambigDoubleQuadSet p ζ (2 * k + 2)`. -/
theorem henselDoubleQuadSet_subset_ambigDoubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p])
    (k : ℕ) :
    henselDoubleQuadSet p ζ k ⊆ ambigDoubleQuadSet p ζ (2 * k + 2) := by
  rintro c ⟨A, B, C', ⟨b, rfl⟩, ⟨c', rfl⟩, _, hcongr⟩
  refine ⟨A, (map_toZModPow_of_le (by omega : 2 * k + 2 ≤ 2 * k + 3) hcongr).trans ?_⟩
  have hp0 : PadicInt.toZModPow (2 * k + 2) ((p : ℤ_[p]) ^ (2 * k + 2)) = 0 := by
    rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self]
  have hsub : quarticDiffSqPoly p ζ A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c') =
      quarticDiffSqPoly p ζ A 0 0 -
        C ((p : ℤ_[p]) ^ (2 * k + 2)) * (C b * X + C c') ^ 2 := by
    rw [quarticDiffSqPoly_def, quarticDiffSqPoly_def]
    simp only [map_mul, map_pow, map_zero]
    rw [show 2 * k + 2 = 2 + k + k by omega, pow_add, pow_add]
    ring
  rw [hsub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hp0, map_zero,
    zero_mul, sub_zero]

private theorem pow_dvd_of_pow_add_dvd_mul {p : ℕ} [Fact p.Prime] (a b : ℕ) {x : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (a + b) ∣ (p : ℤ_[p]) ^ a * x) :
    (p : ℤ_[p]) ^ b ∣ x := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero a hp0)).mp h

/-- `henselDoubleQuadSet p ζ k` is disjoint from `ambigDoubleQuadSet p ζ (2 * k + 3)`. -/
theorem henselDoubleQuadSet_disjoint_ambigDoubleQuadSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X])) (k : ℕ) :
    Disjoint (henselDoubleQuadSet p ζ k) (ambigDoubleQuadSet p ζ (2 * k + 3)) := by
  rw [Set.disjoint_left]
  rintro c ⟨A, B, C', hB, hC', hnot, hcongr1⟩ ⟨A', hcongr2⟩
  have hAA' : (quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDiffSqPoly p ζ A' 0 0).map (PadicInt.toZModPow (2 * k + 3)) :=
    hcongr1.symm.trans hcongr2
  have hdiff : (quarticDiffSqPoly p ζ A B C').map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow (2 * k + 3)) :=
    hAA'.trans (claim2 hp2 hζ hB hC' (dvd_zero _) (dvd_zero _) hAA').2.symm
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨c', rfl⟩ := hC'
  have hc2 := congrArg (fun q : (ZMod (p ^ (2 * k + 3)))[X] ↦ q.coeff 2) hdiff
  have hc0 := congrArg (fun q : (ZMod (p ^ (2 * k + 3)))[X] ↦ q.coeff 0) hdiff
  rw [(coeff_quarticDiffSqPoly_map _ ζ A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c')).1,
    (coeff_quarticDiffSqPoly_map _ ζ A 0 0).1] at hc2
  rw [(coeff_quarticDiffSqPoly_map _ ζ A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c')).2.2,
    (coeff_quarticDiffSqPoly_map _ ζ A 0 0).2.2] at hc0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    at hc2 hc0
  have hp2k_z : (p : ℤ_[p]) ^ (2 * k + 2) = (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k) ^ 2 := by
    rw [show 2 * k + 2 = 2 + k + k by omega, pow_add, pow_add]; ring
  have hdvd_p : ∀ {u x : ℤ_[p]},
      PadicInt.toZModPow (2 * k + 3) (u - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * x) ^ 2) =
        PadicInt.toZModPow (2 * k + 3) u → (p : ℤ_[p]) ∣ x := fun {u x} h ↦ by
    rw [toZModPow_eq_iff_pow_dvd,
      show (u - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * x) ^ 2) - u =
        -((p : ℤ_[p]) ^ (2 * k + 2) * x ^ 2) by rw [hp2k_z]; ring,
      dvd_neg, show 2 * k + 3 = (2 * k + 2) + 1 by omega] at h
    exact PadicInt.prime_p.dvd_of_dvd_pow
      (by simpa [pow_one] using pow_dvd_of_pow_add_dvd_mul (2 * k + 2) 1 h)
  exact hnot ⟨by rw [pow_succ]; exact mul_dvd_mul_left _ (hdvd_p hc2),
    by rw [pow_succ]; exact mul_dvd_mul_left _ (hdvd_p hc0)⟩

/-- The sets `henselDoubleQuadSet p ζ k` (`k : ℕ`) are pairwise disjoint. -/
theorem pairwiseDisjoint_henselDoubleQuadSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X])) :
    Pairwise (Function.onFun Disjoint (henselDoubleQuadSet p ζ)) := by
  intro k₁ k₂ hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (henselDoubleQuadSet_disjoint_ambigDoubleQuadSet hp2 hζ k₁).mono_right
      ((henselDoubleQuadSet_subset_ambigDoubleQuadSet p ζ k₂).trans
        (ambigDoubleQuadSet_antitone p ζ (by omega)))
  · exact absurd rfl hne
  · exact ((henselDoubleQuadSet_disjoint_ambigDoubleQuadSet hp2 hζ k₂).mono_right
      ((henselDoubleQuadSet_subset_ambigDoubleQuadSet p ζ k₁).trans
        (ambigDoubleQuadSet_antitone p ζ (by omega)))).symm

/-- Every polynomial in `henselDoubleQuadSet p ζ k` is reducible in `ℤ_[p][X]`. -/
theorem not_irreducible_of_mem_henselDoubleQuadSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X]))
    {k : ℕ} {c : Fin 3 → ℤ_[p]} (hc : c ∈ henselDoubleQuadSet p ζ k) :
    ¬ Irreducible (tracelessMonicOfCoeff 4 c) := by
  obtain ⟨A, B, C', hB, hC', hnot, hcongr⟩ := hc
  have hβγ : (p : ℤ_[p]) ^ k ∣ ((A + C') - (A - C')) := by
    rw [show (A + C') - (A - C') = 2 * C' by ring]
    exact dvd_mul_of_dvd_right hC' 2
  have hnot' :
      ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ B ∧ (p : ℤ_[p]) ^ (k + 1) ∣ ((A + C') - (A - C'))) := by
    rintro ⟨hB1, hC1⟩
    rw [show (A + C') - (A - C') = 2 * C' by ring] at hC1
    exact hnot ⟨hB1, (isUnit_two_padicInt hp2).dvd_mul_left.mp hC1⟩
  rw [← quarticDiffSqPoly_params p ζ A B C'] at hcongr
  exact claim1 hp2 hζ hB hβγ hnot' (monic_tracelessMonicOfCoeff 4 c)
    (natDegree_tracelessMonicOfCoeff 4 c) hcongr

private noncomputable def linearSqNonzeroFinset (p : ℕ) [Fact p.Prime] :
    Finset ((ZMod p)[X]) :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0)).image
    fun x : ZMod p × ZMod p ↦ (C x.1 * X + C x.2) ^ 2

private noncomputable def henselLiftTuple (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (k : ℕ)
    (a_bar : ZMod (p ^ (2 * k + 2))) (q : (ZMod p)[X]) : Fin 3 → ZMod (p ^ (2 * k + 3)) :=
  let A : ℤ_[p] := (a_bar.val : ℤ_[p])
  let q2 : ℤ_[p] := ((q.coeff 2).val : ℤ_[p])
  let q1 : ℤ_[p] := ((q.coeff 1).val : ℤ_[p])
  let q0 : ℤ_[p] := ((q.coeff 0).val : ℤ_[p])
  ![PadicInt.toZModPow (2 * k + 3) (((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ (2 * k + 2) * q0),
    PadicInt.toZModPow (2 * k + 3) (-(p : ℤ_[p]) ^ (2 * k + 2) * q1),
    PadicInt.toZModPow (2 * k + 3)
      (2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ (2 * k + 2) * q2)]

private theorem coeff_linear_sq {R : Type*} [CommRing R] (u v : R) :
    ((C u * X + C v) ^ 2).coeff 2 = u ^ 2 ∧
      ((C u * X + C v) ^ 2).coeff 1 = 2 * u * v ∧
      ((C u * X + C v) ^ 2).coeff 0 = v ^ 2 := by
  have hexp : (C u * X + C v) ^ 2 = C (u ^ 2) * X ^ 2 + C (2 * u * v) * X + C (v ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

private theorem toZModPow_sub_eq_of_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} {c₁ c₂ x₁ x₂ : ℤ_[p]}
    (hc : (p : ℤ_[p]) ^ (m + 1) ∣ c₁ - c₂) (hx : (p : ℤ_[p]) ∣ x₁ - x₂) :
    PadicInt.toZModPow (m + 1) (c₁ - (p : ℤ_[p]) ^ m * x₁) =
      PadicInt.toZModPow (m + 1) (c₂ - (p : ℤ_[p]) ^ m * x₂) := by
  rw [toZModPow_eq_iff_pow_dvd,
    show (c₁ - (p : ℤ_[p]) ^ m * x₁) - (c₂ - (p : ℤ_[p]) ^ m * x₂) =
      (c₁ - c₂) - (p : ℤ_[p]) ^ m * (x₁ - x₂) by ring]
  exact dvd_sub hc (by rw [pow_succ]; exact mul_dvd_mul_left _ hx)

private theorem dvd_of_toZModPow_sub_eq {p : ℕ} [Fact p.Prime] {m : ℕ} {c x y : ℤ_[p]}
    (h : PadicInt.toZModPow (m + 1) (c - (p : ℤ_[p]) ^ m * x) =
      PadicInt.toZModPow (m + 1) (c - (p : ℤ_[p]) ^ m * y)) :
    (p : ℤ_[p]) ^ (m + 1) ∣ (p : ℤ_[p]) ^ m * (x - y) := by
  rw [toZModPow_eq_iff_pow_dvd] at h
  exact (show -((c - (p : ℤ_[p]) ^ m * x) - (c - (p : ℤ_[p]) ^ m * y)) =
    (p : ℤ_[p]) ^ m * (x - y) by ring) ▸ dvd_neg.mpr h

private theorem p_dvd_val_sub {p : ℕ} [Fact p.Prime] {x : ZMod p} {y : ℤ_[p]}
    (h : x = PadicInt.toZMod y) :
    (p : ℤ_[p]) ∣ ((x.val : ℤ_[p]) - y) := by
  rw [← toZMod_eq_zero_iff_dvd, map_sub, map_natCast, ZMod.natCast_zmod_val, h, sub_self]

private theorem henselLiftTuple_eq_coeff {p : ℕ} [Fact p.Prime] (ζ : ℤ_[p]) (k : ℕ)
    (A b c' : ℤ_[p]) :
    henselLiftTuple p ζ k (PadicInt.toZModPow (2 * k + 2) A)
        ((C (PadicInt.toZMod b) * X + C (PadicInt.toZMod c')) ^ 2) =
      fun i : Fin 3 ↦
        ((quarticDiffSqPoly p ζ A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c')).map
          (PadicInt.toZModPow (2 * k + 3))).coeff (i : ℕ) := by
  let a_bar : ZMod (p ^ (2 * k + 2)) := PadicInt.toZModPow (2 * k + 2) A
  let A_lift : ℤ_[p] := (a_bar.val : ℤ_[p])
  let q : (ZMod p)[X] := (C (PadicInt.toZMod b) * X + C (PadicInt.toZMod c')) ^ 2
  have hA_dvd : (p : ℤ_[p]) ^ (2 * k + 2) ∣ (A_lift - A) := by
    rw [← toZModPow_eq_iff_pow_dvd]
    dsimp only [A_lift, a_bar]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hqc := coeff_linear_sq (PadicInt.toZMod b) (PadicInt.toZMod c')
  have hq2_dvd := p_dvd_val_sub (x := q.coeff 2) (y := b ^ 2) (by rw [hqc.1, map_pow])
  have hq1_dvd := p_dvd_val_sub (x := q.coeff 1) (y := 2 * b * c')
    (by rw [hqc.2.1]; simp only [map_mul, map_ofNat])
  have hq0_dvd := p_dvd_val_sub (x := q.coeff 0) (y := c' ^ 2) (by rw [hqc.2.2, map_pow])
  have hp2k : (p : ℤ_[p]) ^ (2 * k + 2) = (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ k * (p : ℤ_[p]) ^ k := by
    rw [show 2 * k + 2 = 2 + k + k by omega, pow_add, pow_add]
  have hp3 : (p : ℤ_[p]) ^ (2 * k + 3) = (p : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k + 2) := by
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ']
  obtain ⟨hc2, hc1, hc0⟩ := coeff_quarticDiffSqPoly_map (PadicInt.toZModPow (2 * k + 3)) ζ A
    ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c')
  ext i
  dsimp only [henselLiftTuple]
  fin_cases i <;> dsimp only
  · rw [hc0, show ((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * c') ^ 2 =
        ((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ (2 * k + 2) * c' ^ 2 by rw [hp2k]; ring]
    refine toZModPow_sub_eq_of_dvd ?_ hq0_dvd
    rw [show ((p : ℤ_[p]) * A_lift + ζ) ^ 2 - ((p : ℤ_[p]) * A + ζ) ^ 2 =
        (p : ℤ_[p]) * (A_lift - A) * ((p : ℤ_[p]) * (A_lift + A) + 2 * ζ) by ring, hp3,
      mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hA_dvd _)
  · rw [hc1, show -2 * (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) * ((p : ℤ_[p]) ^ k * c') =
        0 - (p : ℤ_[p]) ^ (2 * k + 2) * (2 * b * c') by rw [hp2k]; ring,
      show -(p : ℤ_[p]) ^ (2 * k + 2) * ((q.coeff 1).val : ℤ_[p]) =
        0 - (p : ℤ_[p]) ^ (2 * k + 2) * ((q.coeff 1).val : ℤ_[p]) by ring]
    exact toZModPow_sub_eq_of_dvd (by simp) hq1_dvd
  · rw [hc2, show 2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) ^ 2 =
        2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ (2 * k + 2) * b ^ 2 by rw [hp2k]; ring]
    refine toZModPow_sub_eq_of_dvd ?_ hq2_dvd
    rw [show 2 * ((p : ℤ_[p]) * A_lift + ζ) - 2 * ((p : ℤ_[p]) * A + ζ) =
        (p : ℤ_[p]) * (2 * (A_lift - A)) by ring, hp3]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hA_dvd 2)

private theorem henselLiftTuple_injOn {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ : ℤ_[p]}
    (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X])) (k : ℕ) :
    Set.InjOn (fun x : ZMod (p ^ (2 * k + 2)) × (ZMod p)[X] ↦ henselLiftTuple p ζ k x.1 x.2)
      (((Finset.univ : Finset (ZMod (p ^ (2 * k + 2)))) ×ˢ linearSqNonzeroFinset p :
        Finset (ZMod (p ^ (2 * k + 2)) × (ZMod p)[X])) :
        Set (ZMod (p ^ (2 * k + 2)) × (ZMod p)[X])) := by
  rintro ⟨a₁, q₁⟩ h₁ ⟨a₂, q₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
    linearSqNonzeroFinset, Finset.mem_image] at h₁ h₂
  obtain ⟨⟨b₁₀, c₁₀⟩, _, rfl⟩ := h₁
  obtain ⟨⟨b₂₀, c₂₀⟩, _, rfl⟩ := h₂
  dsimp only at heq
  have hcongr1 := henselLiftTuple_eq_coeff ζ k (a₁.val : ℤ_[p]) (b₁₀.val : ℤ_[p]) (c₁₀.val : ℤ_[p])
  have hcongr2 := henselLiftTuple_eq_coeff ζ k (a₂.val : ℤ_[p]) (b₂₀.val : ℤ_[p]) (c₂₀.val : ℤ_[p])
  simp only [map_natCast, ZMod.natCast_zmod_val] at hcongr1 hcongr2
  have hpoly_eq :
      (quarticDiffSqPoly p ζ (a₁.val : ℤ_[p]) ((p : ℤ_[p]) ^ k * (b₁₀.val : ℤ_[p]))
          ((p : ℤ_[p]) ^ k * (c₁₀.val : ℤ_[p]))).map (PadicInt.toZModPow (2 * k + 3)) =
        (quarticDiffSqPoly p ζ (a₂.val : ℤ_[p]) ((p : ℤ_[p]) ^ k * (b₂₀.val : ℤ_[p]))
          ((p : ℤ_[p]) ^ k * (c₂₀.val : ℤ_[p]))).map (PadicInt.toZModPow (2 * k + 3)) := by
    refine quarticDiffSqPoly_eq_of_lower_coeffs
      (by rw [← quarticDiffSqPoly_params]; exact monic_quarticDoubleQuadPoly p ζ _ _ _)
      (by rw [← quarticDiffSqPoly_params]; exact natDegree_quarticDoubleQuadPoly p ζ _ _ _)
      (quarticDiffSqPoly_coeff_three ζ _ _ _) ζ _ _ _ fun i ↦ ?_
    rw [← congrFun hcongr1 i, ← congrFun hcongr2 i, heq]
  have hA_eq : a₁ = a₂ := by
    have h := (claim2 hp2 hζ (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_right _ _)
      (dvd_mul_right _ _) hpoly_eq).1
    simpa only [map_natCast, ZMod.natCast_zmod_val] using h
  subst hA_eq
  let q₁ : (ZMod p)[X] := (C b₁₀ * X + C c₁₀) ^ 2
  let q₂ : (ZMod p)[X] := (C b₂₀ * X + C c₂₀) ^ 2
  change henselLiftTuple p ζ k a₁ q₁ = henselLiftTuple p ζ k a₁ q₂ at heq
  have hq_coeff : ∀ j : Fin 3, q₁.coeff (j : ℕ) = q₂.coeff (j : ℕ) := fun j ↦ by
    have hj := congrFun heq j
    dsimp only [henselLiftTuple] at hj
    have hdvd : (p : ℤ_[p]) ^ ((2 * k + 2) + 1) ∣ (p : ℤ_[p]) ^ (2 * k + 2) *
        (((q₁.coeff (j : ℕ)).val : ℤ_[p]) - ((q₂.coeff (j : ℕ)).val : ℤ_[p])) := by
      fin_cases j <;> dsimp only at hj
      · exact dvd_of_toZModPow_sub_eq hj
      · rw [neg_mul, ← zero_sub ((p : ℤ_[p]) ^ (2 * k + 2) * _),
          neg_mul, ← zero_sub ((p : ℤ_[p]) ^ (2 * k + 2) * _)] at hj
        exact dvd_of_toZModPow_sub_eq hj
      · exact dvd_of_toZModPow_sub_eq hj
    have hp_dvd := pow_dvd_of_pow_add_dvd_mul (2 * k + 2) 1 hdvd
    rw [pow_one, ← toZMod_eq_zero_iff_dvd, map_sub, map_natCast, map_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hp_dvd
    exact hp_dvd
  have hq_eq : q₁ = q₂ := by
    have h1 := coeff_linear_sq b₁₀ c₁₀
    have h2 := coeff_linear_sq b₂₀ c₂₀
    have hb2 : b₁₀ ^ 2 = b₂₀ ^ 2 := by simpa [q₁, q₂, h1.1, h2.1] using hq_coeff 2
    have hbc : 2 * b₁₀ * c₁₀ = 2 * b₂₀ * c₂₀ := by simpa [q₁, q₂, h1.2.1, h2.2.1] using hq_coeff 1
    have hc2 : c₁₀ ^ 2 = c₂₀ ^ 2 := by simpa [q₁, q₂, h1.2.2, h2.2.2] using hq_coeff 0
    have hexp : ∀ u v : ZMod p, (C u * X + C v) ^ 2 =
        C (u ^ 2) * X ^ 2 + C (2 * u * v) * X + C (v ^ 2) := fun u v ↦ by
      simp only [map_mul, map_pow, map_ofNat]; ring
    change (C b₁₀ * X + C c₁₀) ^ 2 = (C b₂₀ * X + C c₂₀) ^ 2
    rw [hexp, hexp, hb2, hbc, hc2]
  exact Prod.ext rfl hq_eq

private theorem not_pow_succ_dvd_pair_iff {p : ℕ} [Fact p.Prime] (k : ℕ) (x y : ℤ_[p]) :
    ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * x ∧
        (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * y) ↔
      (PadicInt.toZMod x, PadicInt.toZMod y) ≠ (0, 0) := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k hp0),
    mul_dvd_mul_iff_left (pow_ne_zero k hp0), ← toZMod_eq_zero_iff_dvd,
    ← toZMod_eq_zero_iff_dvd, ne_eq, Prod.mk.injEq]

private theorem henselDoubleQuadSet_eq_preimage (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (k : ℕ) :
    henselDoubleQuadSet p ζ k =
      (fun (c : Fin 3 → ℤ_[p]) (i : Fin 3) ↦ PadicInt.toZModPow (2 * k + 3) (c i)) ⁻¹'
        ((((Finset.univ : Finset (ZMod (p ^ (2 * k + 2)))) ×ˢ linearSqNonzeroFinset p).image
          (fun x ↦ henselLiftTuple p ζ k x.1 x.2) :
          Finset (Fin 3 → ZMod (p ^ (2 * k + 3)))) :
          Set (Fin 3 → ZMod (p ^ (2 * k + 3)))) := by
  ext c
  simp only [mem_henselDoubleQuadSet, Set.mem_preimage, Finset.mem_coe, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨A, B, C', ⟨b, rfl⟩, ⟨c', rfl⟩, hnot, hcongr⟩
    refine ⟨PadicInt.toZModPow (2 * k + 2) A,
      (C (PadicInt.toZMod b) * X + C (PadicInt.toZMod c')) ^ 2,
      Finset.mem_image.mpr ⟨(PadicInt.toZMod b, PadicInt.toZMod c'),
        Finset.mem_erase.mpr ⟨(not_pow_succ_dvd_pair_iff k b c').mp hnot, Finset.mem_univ _⟩, rfl⟩,
      ?_⟩
    rw [henselLiftTuple_eq_coeff]
    ext i
    rw [← hcongr, coeff_map, coeff_tracelessMonicOfCoeff_lt (n := 4) c i]
  · rintro ⟨a_bar, q, hq, heq⟩
    obtain ⟨⟨b₀, c₀⟩, hbc, rfl⟩ := Finset.mem_image.mp hq
    have hnot0 : (PadicInt.toZMod (b₀.val : ℤ_[p]), PadicInt.toZMod (c₀.val : ℤ_[p])) ≠ (0, 0) := by
      simpa only [map_natCast, ZMod.natCast_zmod_val] using (Finset.mem_erase.mp hbc).1
    refine ⟨(a_bar.val : ℤ_[p]), (p : ℤ_[p]) ^ k * (b₀.val : ℤ_[p]),
      (p : ℤ_[p]) ^ k * (c₀.val : ℤ_[p]), dvd_mul_right _ _, dvd_mul_right _ _,
      (not_pow_succ_dvd_pair_iff k _ _).mpr hnot0, ?_⟩
    have hcoeff := henselLiftTuple_eq_coeff ζ k (a_bar.val : ℤ_[p]) (b₀.val : ℤ_[p])
      (c₀.val : ℤ_[p])
    change henselLiftTuple p ζ k a_bar ((C b₀ * X + C c₀) ^ 2) = _ at heq
    simp only [map_natCast, ZMod.natCast_zmod_val] at hcoeff
    rw [heq] at hcoeff
    refine quarticDiffSqPoly_eq_of_lower_coeffs
      (monic_tracelessMonicOfCoeff 4 c) (natDegree_tracelessMonicOfCoeff 4 c)
      (coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) c) ζ _ _ _ fun i ↦ ?_
    rw [coeff_map, coeff_tracelessMonicOfCoeff_lt (n := 4) c i, ← congrFun hcoeff i]

/-- For every `k : ℕ`, `henselDoubleQuadSet p ζ k` is Borel measurable in `Fin 3 → ℤ_[p]`. -/
theorem measurableSet_henselDoubleQuadSet (p : ℕ) [Fact p.Prime] (ζ : ℤ_[p]) (k : ℕ) :
    MeasurableSet (henselDoubleQuadSet p ζ k) := by
  rw [henselDoubleQuadSet_eq_preimage]
  exact measurableSet_preimage_toZModPow_finset p 3 (2 * k + 3) _

/-- For odd `p` and irreducible `X ^ 2 + C (PadicInt.toZMod ζ)`, `henselDoubleQuadSet p ζ k` has
Haar measure `((p ^ 2 - 1) / 2) * (p : ℝ≥0∞)⁻¹ ^ (4 * k + 7)`. -/
theorem padicIntPiHaar_henselDoubleQuadSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ : ℤ_[p]}
    (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X])) (k : ℕ) :
    padicIntPiHaar p 3 (henselDoubleQuadSet p ζ k) =
      (((p ^ 2 - 1) / 2 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (4 * k + 7) := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p ^ (2 * k + 2)) := ⟨pow_ne_zero (2 * k + 2) hp.ne_zero⟩
  rw [henselDoubleQuadSet_eq_preimage, padicIntPiHaar_preimage_toZModPow (2 * k + 3),
    Finset.card_image_of_injOn (henselLiftTuple_injOn hp2 hζ k), Finset.card_product,
    Finset.card_univ, ZMod.card, linearSqNonzeroFinset, card_image_linear_sq_nonzero p hp2,
    Nat.cast_mul, Nat.cast_pow]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  calc (p : ℝ≥0∞) ^ (2 * k + 2) * (((p ^ 2 - 1) / 2 : ℕ) : ℝ≥0∞) *
        (p : ℝ≥0∞)⁻¹ ^ (3 * (2 * k + 3))
      = (((p ^ 2 - 1) / 2 : ℕ) : ℝ≥0∞) *
          (((p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) ^ (2 * k + 2) * (p : ℝ≥0∞)⁻¹ ^ (4 * k + 7)) := by
        rw [show 3 * (2 * k + 3) = (2 * k + 2) + (4 * k + 7) by omega, pow_add, mul_pow]
        ring
    _ = (((p ^ 2 - 1) / 2 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (4 * k + 7) := by
        rw [ENNReal.mul_inv_cancel hp0 hptop, one_pow, one_mul]

end HenselCylinders

/-! ### 4. Exhaustive Classification of Reducible Elements in `doubleQuadTracelessSet` -/

section Classification

private theorem eq_of_monic_dvd_sq_irreducible_aux {F : Type*} [Field F] {π u v : F[X]}
    (hπ_mon : π.Monic) (hπ_irr : Irreducible π) (hu_mon : u.Monic)
    (hv_deg : 1 ≤ v.natDegree) (huv : u * v = π * π) (hdvd : π ∣ u) :
    u = π ∧ v = π := by
  obtain ⟨q, hq⟩ := hdvd
  have hqv : q * v = π := mul_left_cancel₀ hπ_mon.ne_zero
    (by calc π * (q * v) = (π * q) * v := by ring
      _ = u * v := by rw [← hq]
      _ = π * π := huv)
  rcases hπ_irr.isUnit_or_isUnit hqv.symm with hqu | hvu
  · have hq_mon : q.Monic := hπ_mon.of_mul_monic_left (hq ▸ hu_mon)
    have hq1 : q = 1 := by
      rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hqu),
        ← natDegree_eq_zero_of_isUnit hqu, ← leadingCoeff, hq_mon.leadingCoeff, map_one]
    rw [hq1, mul_one] at hq
    rw [hq1, one_mul] at hqv
    exact ⟨hq, hqv⟩
  · exact absurd (natDegree_eq_zero_of_isUnit hvu) (by omega)

private theorem eq_of_monic_dvd_sq_irreducible {F : Type*} [Field F] {π u v : F[X]}
    (hπ_mon : π.Monic) (hπ_irr : Irreducible π) (hu_mon : u.Monic) (hv_mon : v.Monic)
    (hu_deg : 1 ≤ u.natDegree) (hv_deg : 1 ≤ v.natDegree) (huv : u * v = π * π) :
    u = π ∧ v = π := by
  have hdvd : π ∣ u * v := ⟨π, huv⟩
  rcases (irreducible_iff_prime.mp hπ_irr).dvd_mul.mp hdvd with h | h
  · exact eq_of_monic_dvd_sq_irreducible_aux hπ_mon hπ_irr hu_mon hv_deg huv h
  · exact (eq_of_monic_dvd_sq_irreducible_aux hπ_mon hπ_irr hv_mon hu_deg
      (mul_comm u v ▸ huv) h).symm

private theorem monic_quad_eq_of_map_eq {p : ℕ} [Fact p.Prime] {g : ℤ_[p][X]}
    (hg : g.Monic) {z₀ : ZMod p} (hmap : g.map PadicInt.toZMod = X ^ 2 + C z₀) :
    g.natDegree = 2 ∧
      ∃ a b : ℤ_[p], PadicInt.toZMod a = 0 ∧ PadicInt.toZMod b = z₀ ∧
        g = X ^ 2 + C a * X + C b := by
  have hdeg : g.natDegree = 2 := by
    rw [← hg.natDegree_map PadicInt.toZMod, hmap, natDegree_X_pow_add_C]
  refine ⟨hdeg, g.coeff 1, g.coeff 0, ?_, ?_, ?_⟩
  · have h1 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 1) hmap
    simpa using h1
  · have h0 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 0) hmap
    simpa using h0
  · ext n
    rcases lt_trichotomy n 2 with hn | rfl | hn
    · interval_cases n <;> simp
    · simp [hdeg ▸ hg.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hn)]
      have hlt1 : (C (g.coeff 1) * X).natDegree < n :=
        (natDegree_C_mul_le _ X).trans_lt (by rw [natDegree_X]; omega)
      have hlt0 : (C (g.coeff 0)).natDegree < n := (natDegree_C _).trans_lt (by omega)
      simp only [coeff_add, coeff_X_pow, show n ≠ 2 by omega, ↓reduceIte,
        coeff_eq_zero_of_natDegree_lt hlt1, coeff_eq_zero_of_natDegree_lt hlt0, add_zero]

private theorem exists_max_pow_dvd_pair {p : ℕ} [Fact p.Prime] {B C' : ℤ_[p]}
    (hnot0 : ¬ (B = 0 ∧ C' = 0)) :
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ B ∧ (p : ℤ_[p]) ^ k ∣ C' ∧
      ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ B ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C') := by
  have hnot_dvd : ∀ x : ℤ_[p], x ≠ 0 → ∃ N : ℕ, ¬ (p : ℤ_[p]) ^ N ∣ x := fun x hx ↦ by
    obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hx)
    exact ⟨N, fun hdvd ↦ by
      rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hdvd; linarith⟩
  have hex : ∃ N : ℕ, ¬ ((p : ℤ_[p]) ^ N ∣ B ∧ (p : ℤ_[p]) ^ N ∣ C') := by
    by_cases hB : B = 0
    · obtain ⟨N, hN⟩ := hnot_dvd C' (fun hC0 ↦ hnot0 ⟨hB, hC0⟩); exact ⟨N, fun h ↦ hN h.2⟩
    · obtain ⟨N, hN⟩ := hnot_dvd B hB; exact ⟨N, fun h ↦ hN h.1⟩
  obtain ⟨N, hN⟩ := hex
  induction N with
  | zero => simp at hN
  | succ n ih =>
    by_cases hn : (p : ℤ_[p]) ^ n ∣ B ∧ (p : ℤ_[p]) ^ n ∣ C'
    · exact ⟨n, hn.1, hn.2, hN⟩
    · exact ih hn

/-- Every reducible element of `doubleQuadTracelessSet p ζ` lies either in
`henselDoubleQuadSet p ζ k` for some `k : ℕ`, or in `⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1)`. -/
theorem mem_henselDoubleQuadSet_or_iInter_of_not_irreducible {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X]))
    {c : Fin 3 → ℤ_[p]} (hc : c ∈ doubleQuadTracelessSet p ζ)
    (hnot : ¬ Irreducible (tracelessMonicOfCoeff 4 c)) :
    (∃ k : ℕ, c ∈ henselDoubleQuadSet p ζ k) ∨
      c ∈ ⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1) := by
  let f : ℤ_[p][X] := tracelessMonicOfCoeff 4 c
  have hf_mon : f.Monic := monic_tracelessMonicOfCoeff 4 c
  have hf_deg : f.natDegree = 4 := natDegree_tracelessMonicOfCoeff 4 c
  obtain ⟨g, h, hg_mon, hh_mon, _, _, hgh⟩ :=
    (not_irreducible_iff_exists_monic_mul hf_mon (by omega)).mp hnot
  have huv : g.map PadicInt.toZMod * h.map PadicInt.toZMod =
      (X ^ 2 + C (PadicInt.toZMod ζ)) * (X ^ 2 + C (PadicInt.toZMod ζ)) := by
    rw [← Polynomial.map_mul, hgh]
    simpa [f, sq, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      using (mem_doubleQuadTracelessSet.mp hc)
  obtain ⟨hg_map, hh_map⟩ := eq_of_monic_dvd_sq_irreducible
    (monic_X_pow_add_C (PadicInt.toZMod ζ) (by decide : 2 ≠ 0)) hζ
    (hg_mon.map PadicInt.toZMod) (hh_mon.map PadicInt.toZMod)
    (by rwa [hg_mon.natDegree_map]) (by rwa [hh_mon.natDegree_map]) huv
  obtain ⟨_, a₁, b₁, ha₁, hb₁, hg_eq⟩ := monic_quad_eq_of_map_eq hg_mon hg_map
  obtain ⟨_, a₂, b₂, ha₂, hb₂, hh_eq⟩ := monic_quad_eq_of_map_eq hh_mon hh_map
  obtain ⟨α, rfl⟩ := (toZMod_eq_zero_iff_dvd a₁).mp ha₁
  obtain ⟨δ, rfl⟩ := (toZMod_eq_zero_iff_dvd a₂).mp ha₂
  obtain ⟨β, hβ⟩ := (toZMod_eq_zero_iff_dvd (b₁ - ζ)).mp (by rw [map_sub, hb₁, sub_self])
  obtain ⟨γ, hγ⟩ := (toZMod_eq_zero_iff_dvd (b₂ - ζ)).mp (by rw [map_sub, hb₂, sub_self])
  have hb₁_eq : b₁ = (p : ℤ_[p]) * β + ζ := by linear_combination hβ
  have hb₂_eq : b₂ = (p : ℤ_[p]) * γ + ζ := by linear_combination hγ
  have htr0 : f.coeff 3 = 0 := coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) c
  have hcoeff3 : f.coeff 3 = (p : ℤ_[p]) * (α + δ) := by
    rw [← hgh, hg_eq, hh_eq, show (X ^ 2 + C ((p : ℤ_[p]) * α) * X + C b₁) *
          (X ^ 2 + C ((p : ℤ_[p]) * δ) * X + C b₂) =
        X ^ 4 + C ((p : ℤ_[p]) * (α + δ)) * X ^ 3 +
          C (b₁ + b₂ + (p : ℤ_[p]) * α * ((p : ℤ_[p]) * δ)) * X ^ 2 +
          C ((p : ℤ_[p]) * α * b₂ + (p : ℤ_[p]) * δ * b₁) * X + C (b₁ * b₂) by
      simp only [map_add, map_mul]; ring]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hδα : δ = -α :=
    eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp (hcoeff3.symm.trans htr0)).resolve_left hp0)
  have hf_dq : f = quarticDoubleQuadPoly p ζ α β γ := by
    rw [quarticDoubleQuadPoly_def, ← hgh, hg_eq, hh_eq, hb₁_eq, hb₂_eq, hδα]
    simp only [mul_neg, map_neg, neg_mul, sub_eq_add_neg]
  obtain ⟨A, B, C', _, _, _, hdiff_eq⟩ := exists_quarticDiffSqPoly_params hp2 ζ α β γ
  have hf_sq : f = quarticDiffSqPoly p ζ A B C' := hf_dq.trans hdiff_eq
  by_cases hBC0 : B = 0 ∧ C' = 0
  · exact Or.inr (Set.mem_iInter.mpr fun j ↦ ⟨A, by
      change f.map (PadicInt.toZModPow (j + 1)) =
        (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow (j + 1))
      rw [hf_sq, hBC0.1, hBC0.2]⟩)
  · obtain ⟨k, hB, hC', hnot⟩ := exists_max_pow_dvd_pair hBC0
    exact Or.inl ⟨k, A, B, C', hB, hC', hnot,
      congrArg (Polynomial.map (PadicInt.toZModPow (2 * k + 3))) hf_sq⟩

private theorem mem_even_sdiff_or_iInter_of_not_irreducible {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X]))
    {c : Fin 3 → ℤ_[p]} (hc : c ∈ doubleQuadTracelessSet p ζ)
    (hnot : ¬ Irreducible (tracelessMonicOfCoeff 4 c)) :
    (∃ k' : ℕ, c ∈ ambigDoubleQuadSet p ζ (2 * k' + 2) \ ambigDoubleQuadSet p ζ (2 * k' + 3) ∧
        c ∈ henselDoubleQuadSet p ζ k') ∨
      c ∈ ⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1) := by
  rcases mem_henselDoubleQuadSet_or_iInter_of_not_irreducible hp2 hζ hc hnot with
    ⟨k', hk'⟩ | hiInter
  · exact Or.inl ⟨k', ⟨henselDoubleQuadSet_subset_ambigDoubleQuadSet p ζ k' hk',
      Set.disjoint_left.mp (henselDoubleQuadSet_disjoint_ambigDoubleQuadSet hp2 hζ k') hk'⟩, hk'⟩
  · exact Or.inr hiInter

/-- Every element of `ambigDoubleQuadSet p ζ (2 * k + 1) \ ambigDoubleQuadSet p ζ (2 * k + 2)`
gives an irreducible polynomial in `ℤ_[p][X]`. -/
theorem irreducible_of_mem_ambigDoubleQuadSet_odd_sdiff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X]))
    (k : ℕ) {c : Fin 3 → ℤ_[p]}
    (hc : c ∈ ambigDoubleQuadSet p ζ (2 * k + 1) \ ambigDoubleQuadSet p ζ (2 * k + 2)) :
    Irreducible (tracelessMonicOfCoeff 4 c) := by
  by_contra hnot
  have hc_dq : c ∈ doubleQuadTracelessSet p ζ :=
    ambigDoubleQuadSet_one p ζ ▸ ambigDoubleQuadSet_antitone p ζ (by omega) hc.1
  rcases mem_even_sdiff_or_iInter_of_not_irreducible hp2 hζ hc_dq hnot with
    ⟨k', ⟨hk'_in, hk'_not⟩, _⟩ | hiInter
  · have hkk' : k ≤ k' := by
      by_contra hlt; exact hk'_not (ambigDoubleQuadSet_antitone p ζ (by omega) hc.1)
    exact hc.2 (ambigDoubleQuadSet_antitone p ζ (by omega) hk'_in)
  · exact hc.2 (Set.mem_iInter.mp hiInter (2 * k + 1))

/-- Every element of `(ambigDoubleQuadSet p ζ (2 * k + 2) \ ambigDoubleQuadSet p ζ (2 * k + 3))`
outside `henselDoubleQuadSet p ζ k` gives an irreducible polynomial in `ℤ_[p][X]`. -/
theorem irreducible_of_mem_ambigDoubleQuadSet_even_sdiff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : ℤ_[p]} (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X]))
    (k : ℕ) {c : Fin 3 → ℤ_[p]}
    (hc : c ∈ (ambigDoubleQuadSet p ζ (2 * k + 2) \ ambigDoubleQuadSet p ζ (2 * k + 3)) \
      henselDoubleQuadSet p ζ k) :
    Irreducible (tracelessMonicOfCoeff 4 c) := by
  by_contra hnot
  have hc_dq : c ∈ doubleQuadTracelessSet p ζ :=
    ambigDoubleQuadSet_one p ζ ▸ ambigDoubleQuadSet_antitone p ζ (by omega) hc.1.1
  rcases mem_even_sdiff_or_iInter_of_not_irreducible hp2 hζ hc_dq hnot with
    ⟨k', ⟨hk'_in, hk'_not⟩, hk'⟩ | hiInter
  · have hkk' : k = k' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hc.1.2 (ambigDoubleQuadSet_antitone p ζ (by omega) hk'_in)
      · exact hk'_not (ambigDoubleQuadSet_antitone p ζ (by omega) hc.1.1)
    subst hkk'; exact hc.2 hk'
  · exact hc.1.2 (Set.mem_iInter.mp hiInter (2 * k + 2))

end Classification

/-! ### 5. Exact Haar Measure and `Lemma \ref{lemmaDoubleQUadratics}` -/

section MainTheorems

/-- Exact Haar measure in `Fin 3 → ℤ_[p]` of
`tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p ζ` for an odd prime `p` and
irreducible quadratic `X ^ 2 + C (PadicInt.toZMod ζ)`. -/
theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadTracelessSet
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ : ℤ_[p]}
    (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X])) :
    (padicIntPiHaar p 3
      (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p ζ)).toReal =
      (2 * (p : ℝ) ^ 2 + 1) / (2 * (p : ℝ) ^ 3 * ((p : ℝ) ^ 2 + 1)) := by
  have hp : p.Prime := Fact.out
  let D : Set (Fin 3 → ℤ_[p]) := doubleQuadTracelessSet p ζ
  let R_set : Set (Fin 3 → ℤ_[p]) := D \ tracelessIrreducibleMonicSet p 4
  let N_set : Set (Fin 3 → ℤ_[p]) := ⋂ j : ℕ, ambigDoubleQuadSet p ζ (j + 1)
  have hR_meas : MeasurableSet R_set :=
    (measurableSet_doubleQuadTracelessSet p ζ).diff (measurableSet_tracelessIrreducibleMonicSet p 4)
  have hUH_sub : (⋃ k : ℕ, henselDoubleQuadSet p ζ k) ⊆ R_set := Set.iUnion_subset fun k c hc ↦
    ⟨(ambigDoubleQuadSet_one p ζ).subset
        (ambigDoubleQuadSet_antitone p ζ (by omega)
          (henselDoubleQuadSet_subset_ambigDoubleQuadSet p ζ k hc)),
     not_irreducible_of_mem_henselDoubleQuadSet hp2 hζ hc⟩
  have hR_sub : R_set ⊆ (⋃ k : ℕ, henselDoubleQuadSet p ζ k) ∪ N_set := fun c ⟨hcD, hcnot⟩ ↦
    (mem_henselDoubleQuadSet_or_iInter_of_not_irreducible hp2 hζ hcD hcnot).imp
      (fun ⟨k, hk⟩ ↦ Set.mem_iUnion.mpr ⟨k, hk⟩) id
  have hR_meas_eq :
      padicIntPiHaar p 3 R_set = padicIntPiHaar p 3 (⋃ k : ℕ, henselDoubleQuadSet p ζ k) := by
    refine le_antisymm ?_ (measure_mono hUH_sub)
    calc padicIntPiHaar p 3 R_set
        ≤ padicIntPiHaar p 3 ((⋃ k : ℕ, henselDoubleQuadSet p ζ k) ∪ N_set) := measure_mono hR_sub
      _ ≤ padicIntPiHaar p 3 (⋃ k : ℕ, henselDoubleQuadSet p ζ k) + padicIntPiHaar p 3 N_set :=
          measure_union_le _ _
      _ = padicIntPiHaar p 3 (⋃ k : ℕ, henselDoubleQuadSet p ζ k) := by
          rw [padicIntPiHaar_iInter_ambigDoubleQuadSet hp2 ζ, add_zero]
  have hR_tsum :
      padicIntPiHaar p 3 R_set =
        (((p ^ 2 - 1) / 2 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ 7 *
          (1 - (p : ℝ≥0∞)⁻¹ ^ 4)⁻¹ := by
    rw [hR_meas_eq, measure_iUnion (pairwiseDisjoint_henselDoubleQuadSet hp2 hζ)
      (fun k ↦ measurableSet_henselDoubleQuadSet p ζ k)]
    have hterm : ∀ k : ℕ, padicIntPiHaar p 3 (henselDoubleQuadSet p ζ k) =
        ((((p ^ 2 - 1) / 2 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ 7) * ((p : ℝ≥0∞)⁻¹ ^ 4) ^ k :=
      fun k ↦ by
        rw [padicIntPiHaar_henselDoubleQuadSet hp2 hζ k,
          show 4 * k + 7 = 7 + 4 * k by omega, pow_add, ← pow_mul, mul_assoc]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hD_ne_top : padicIntPiHaar p 3 D ≠ ∞ := by
    rw [padicIntPiHaar_doubleQuadTracelessSet]
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hI_meas :
      padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ D) =
        padicIntPiHaar p 3 D - padicIntPiHaar p 3 R_set :=
    (show tracelessIrreducibleMonicSet p 4 ∩ D = D \ R_set by ext c; simp [R_set]; tauto) ▸
      measure_sdiff Set.sdiff_subset hR_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hD_ne_top (measure_mono Set.sdiff_subset))
  change (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ D)).toReal = _
  rw [hI_meas, ENNReal.toReal_sub_of_le (measure_mono Set.sdiff_subset) hD_ne_top,
    padicIntPiHaar_doubleQuadTracelessSet, hR_tsum]
  have hp_inv_le : (p : ℝ≥0∞)⁻¹ ^ 4 ≤ 1 :=
    pow_le_one' (ENNReal.inv_le_one.mpr (by exact_mod_cast hp.one_le)) 4
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sub_of_le hp_inv_le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hdiv2 : (((p ^ 2 - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) ^ 2 - 1) / 2 := by
    have hmod : p % 2 = 1 := Or.resolve_left hp.eq_two_or_odd hp2
    have hsq_mod : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hmod]
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero (by omega)) two_ne_zero,
      Nat.cast_sub (Nat.one_le_pow 2 p hp.pos), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h1p4_ne : 1 - (p : ℝ)⁻¹ ^ 4 ≠ 0 := sub_ne_zero.mpr
    (pow_lt_one₀ (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp_gt1) (by decide)).ne'
  have hp4_ne : (p : ℝ) ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hp_gt1 (by decide)).ne'
  have hp2_1_ne : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [hdiv2]; field_simp [hp_pos.ne', h1p4_ne, hp4_ne, hp2_1_ne]; ring

/-- **Inert double-quadratic irreducible proportion lemma** (traceless form): for an odd prime `p`
and irreducible `X ^ 2 + C (PadicInt.toZMod ζ)` in `(ZMod p)[X]`, the conditional Haar proportion
of irreducible traceless monic quartics in `doubleQuadTracelessSet p ζ` is
`(2 * p ^ 2 + 1) / (2 * (p ^ 2 + 1))`. -/
theorem lemmaDoubleQUadratics_traceless {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ : ℤ_[p]}
    (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X])) :
    (padicIntPiHaar p 3
      (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p ζ)).toReal /
      (padicIntPiHaar p 3 (doubleQuadTracelessSet p ζ)).toReal =
      (2 * (p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) ^ 2 + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2_1_ne : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadTracelessSet hp2 hζ,
    padicIntPiHaar_doubleQuadTracelessSet, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  field_simp [hp_pos.ne', hp2_1_ne]

/-- **Inert double-quadratic irreducible proportion lemma**: for an odd prime `p` and irreducible
`X ^ 2 + C (PadicInt.toZMod ζ)` in `(ZMod p)[X]`, the conditional Haar proportion of irreducible
monic quartics in `doubleQuadSet p ζ` is `(2 * p ^ 2 + 1) / (2 * (p ^ 2 + 1))`. -/
theorem lemmaDoubleQUadratics {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ : ℤ_[p]}
    (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X])) :
    (padicIntPiHaar p 4 (irreducibleMonicSet p 4 ∩ doubleQuadSet p ζ)).toReal /
      (padicIntPiHaar p 4 (doubleQuadSet p ζ)).toReal =
      (2 * (p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) ^ 2 + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2_1_ne : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [padicIntPiHaar_inter_doubleQuadSet hp2 ζ, padicIntPiHaar_doubleQuadSet,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadTracelessSet hp2 hζ]
  field_simp [hp_pos.ne', hp2_1_ne]

end MainTheorems

end Papers.arxiv_2408_10534
