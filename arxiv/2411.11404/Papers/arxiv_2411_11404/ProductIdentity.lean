module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, Roberto Tauraso,
   "Arithmetic properties of MacMahon-type sums of divisors", arXiv:2411.11404,
   https://arxiv.org/abs/2411.11404, DOI: https://doi.org/10.1007/s11139-025-01097-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence
public import PaperLib.Combinatorics.Overpartition.AlmostRegular
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2411_11404.CoefficientTable

import PaperLib.NumberTheory.QSeries.QuintupleProduct
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Papers.arxiv_2411_11404.CoefficientCongruences
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# The MacMahon Product Identity, Prefactor Identifications, and Convolutions

Formalization of the product identity `\eqref{idofU}` for $U_t(a, q)$, the five prefactor
identifications for $a \in \{1, -1, 2, -2, 0\}$, the coefficient convolutions (`\eqref{idp1}`,
`\eqref{idm1}`, repaired `\eqref{idp2}`, `\eqref{idm2}`, `\eqref{id0}`), counterexamples for the
missing sign in `\eqref{idp2}`, and Section 2 arithmetic properties for $a = 1$ from
`arXiv:2411.11404`, proved using only standard Lean axioms.

## Source correspondence & errata

Corresponds to Section 1 (`\eqref{idofU}`), Section 2 (`\eqref{1_t_3n2}`, `\eqref{1_3_3n1}`), and
Sections 3–7 (`\eqref{idp1}`, `\eqref{idm1}`, `\eqref{idp2}`, `\eqref{idm2}`, `\eqref{id0}`) of
`main.tex` (`arXiv:2411.11404`). Line 432 (`\eqref{idp2}`) omits
$(-1)^k$ from the sum; counterexamples are proved at $(t, N) = (0, 1)$ and $(1, 2)$
(`erratum_idp2_missing_sign_at_zero_one`, `erratum_idp2_missing_sign_at_one_two`), and the sharp
signed identity is `macMahonCoeff_two_eq_sum`.
-/

public section

namespace Papers.arxiv_2411_11404

open PowerSeries
open scoped PowerSeries.WithPiTopology

section Helpers

private lemma invOfUnit_eq_of_mul_eq_one {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hcc : constantCoeff f = 1) (hfg : f * g = 1) : invOfUnit f 1 = g := by
  have h1 : invOfUnit f 1 * f = 1 := invOfUnit_mul f 1 (by simpa using hcc)
  rw [← mul_one (invOfUnit f 1), ← hfg, ← mul_assoc, h1, one_mul]
private lemma invOfUnit_pow {R : Type*} [CommRing R] {f : R⟦X⟧} (hcc : constantCoeff f = 1)
    (k : ℕ) : invOfUnit (f ^ k) 1 = (invOfUnit f 1) ^ k :=
  invOfUnit_eq_of_mul_eq_one (by rw [map_pow, hcc, one_pow])
    (by rw [← mul_pow, mul_invOfUnit f 1 (by simpa using hcc), one_pow])
private lemma map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hcc : constantCoeff f = 1) :
    PowerSeries.map φ (invOfUnit f 1) = invOfUnit (PowerSeries.map φ f) 1 := by
  have hcc' : constantCoeff (PowerSeries.map φ f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hcc, map_one]
  exact (invOfUnit_eq_of_mul_eq_one hcc'
    (by rw [← map_mul, mul_invOfUnit f 1 (by simpa using hcc), map_one])).symm
private lemma dvd_one_add_sub_one {R : Type*} [CommRing R] (c : R) {d m : ℕ} (hm : d + 1 ≤ m) :
    (X : R⟦X⟧) ^ (d + 1) ∣ (1 + C c * (X : R⟦X⟧) ^ m) - 1 := by
  rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _
private lemma dvd_tail_add {R : Type*} [CommRing R] (c : R) : ∀ d, ∃ B, ∀ i, B ≤ i →
    (X : R⟦X⟧) ^ (d + 1) ∣ (1 + C c * (X : R⟦X⟧) ^ (i + 1)) - 1 :=
  fun d ↦ ⟨d, fun _ hi ↦ dvd_one_add_sub_one c (by omega)⟩
private lemma dvd_tail_add_one {R : Type*} [CommRing R] {m : ℕ → ℕ} (hm : ∀ i, i + 1 ≤ m i) :
    ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ m i) - 1 := fun d ↦
  ⟨d, fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (le_trans (by omega) (hm i))⟩
private lemma dvd_tail_sub {R : Type*} [CommRing R] {m : ℕ → ℕ} (hm : ∀ i, i + 1 ≤ m i) :
    ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ m i) - 1 := fun d ↦
  ⟨d, fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by
    have := hm i; omega))⟩

end Helpers

section BProdAndBSeries

private noncomputable def bProdFactor {R : Type*} [CommRing R] (a : R) (n : ℕ) : R⟦X⟧ :=
  (1 + C a * (X : R⟦X⟧) ^ (n + 1) + X ^ (2 * (n + 1))) * (1 - X ^ (n + 1))
private lemma X_pow_succ_dvd_bProdFactor_sub_one {R : Type*} [CommRing R] (a : R) {d i : ℕ}
    (hi : d ≤ i) : (X : R⟦X⟧) ^ (d + 1) ∣ bProdFactor a i - 1 := by
  have h : bProdFactor a i - 1 = (X : R⟦X⟧) ^ (i + 1) *
      (C a - 1 + X ^ (i + 1) - C a * X ^ (i + 1) - X ^ (2 * (i + 1))) := by
    dsimp only [bProdFactor]; rw [show 2 * (i + 1) = (i + 1) + (i + 1) by omega, pow_add]; ring
  rw [h]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.succ_le_succ hi)) _

/-- Reciprocal prefactor product $\prod_{n \ge 1} (1 + a q^n + q^{2n})(1 - q^n)$ in `R⟦X⟧`. -/
@[expose] noncomputable def macMahonBProd (R : Type*) [CommRing R] (a : R) : R⟦X⟧ :=
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  ∏' n : ℕ, (1 + C a * (X : R⟦X⟧) ^ (n + 1) + X ^ (2 * (n + 1))) * (1 - X ^ (n + 1))

/-- Definitional unfolding of `macMahonBProd`. -/
theorem macMahonBProd_def (R : Type*) [CommRing R] (a : R) :
    macMahonBProd R a = let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
      ∏' n : ℕ, (1 + C a * (X : R⟦X⟧) ^ (n + 1) + X ^ (2 * (n + 1))) * (1 - X ^ (n + 1)) := rfl

private lemma macMahonBProd_eq_mk (R : Type*) [CommRing R] (a : R) :
    macMahonBProd R a = mk fun d ↦ coeff d (∏ i ∈ Finset.range d, bProdFactor a i) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  exact (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := bProdFactor a) Finset.range
    fun _ _ hi ↦ X_pow_succ_dvd_bProdFactor_sub_one a
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))).tprod_eq
private lemma coeff_macMahonBProd_eq_prod {R : Type*} [CommRing R] (a : R) {d N : ℕ}
    (hdN : d ≤ N) :
    (macMahonBProd R a).coeff d = (∏ i ∈ Finset.range N, bProdFactor a i).coeff d := by
  rw [macMahonBProd_eq_mk, coeff_mk]
  exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hdN) fun _ hi ↦
    X_pow_succ_dvd_bProdFactor_sub_one a
      (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm

/-- Infinite product convergence to `macMahonBProd R a` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_macMahonBProd (R : Type*) [CommRing R] [TopologicalSpace R] (a : R) :
    HasProd (fun n : ℕ ↦ (1 + C a * (X : R⟦X⟧) ^ (n + 1) + X ^ (2 * (n + 1))) *
      (1 - X ^ (n + 1))) (macMahonBProd R a) := by
  rw [macMahonBProd_eq_mk]; exact WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := bProdFactor a)
    Finset.range fun _ _ hi ↦ X_pow_succ_dvd_bProdFactor_sub_one a
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))

/-- `tprod` equality for `macMahonBProd R a` over any Hausdorff topological ring `R`. -/
theorem tprod_macMahonBProd (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (a : R) :
    (∏' n : ℕ, (1 + C a * (X : R⟦X⟧) ^ (n + 1) + X ^ (2 * (n + 1))) * (1 - X ^ (n + 1))) =
      macMahonBProd R a := (hasProd_macMahonBProd R a).tprod_eq

/-- Constant coefficient of `macMahonBProd R a` is `1`. -/
@[simp, grind =] theorem constantCoeff_macMahonBProd (R : Type*) [CommRing R] (a : R) :
    constantCoeff (macMahonBProd R a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_macMahonBProd_eq_prod a (le_refl 0)]; simp

/-- `macMahonBProd R a` is a unit in `R⟦X⟧`. -/
theorem isUnit_macMahonBProd (R : Type*) [CommRing R] (a : R) : IsUnit (macMahonBProd R a) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_macMahonBProd]; exact isUnit_one

/-- Ring homomorphisms commute with `macMahonBProd`. -/
theorem map_macMahonBProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    PowerSeries.map φ (macMahonBProd R a) = macMahonBProd S (φ a) := by
  refine PowerSeries.ext fun d ↦ ?_; rw [coeff_map, coeff_macMahonBProd_eq_prod a (le_refl d),
    coeff_macMahonBProd_eq_prod (φ a) (le_refl d), ← coeff_map, map_prod]
  exact congrArg (coeff d) (Finset.prod_congr rfl fun _ _ ↦ by simp [bProdFactor])

/-- Prefactor generating series $\sum_{k \ge 0} b_k(a) q^k$. -/
@[expose] noncomputable def macMahonBSeries (R : Type*) [CommRing R] (a : R) : R⟦X⟧ :=
  Ring.inverse (macMahonBProd R a)

/-- Definitional unfolding of `macMahonBSeries`. -/
theorem macMahonBSeries_def (R : Type*) [CommRing R] (a : R) :
    macMahonBSeries R a = Ring.inverse (macMahonBProd R a) := rfl

/-- Left inverse relation `macMahonBSeries R a * macMahonBProd R a = 1`. -/
@[simp] theorem macMahonBSeries_mul_macMahonBProd (R : Type*) [CommRing R] (a : R) :
    macMahonBSeries R a * macMahonBProd R a = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_macMahonBProd R a)

/-- Right inverse relation `macMahonBProd R a * macMahonBSeries R a = 1`. -/
@[simp] theorem macMahonBProd_mul_macMahonBSeries (R : Type*) [CommRing R] (a : R) :
    macMahonBProd R a * macMahonBSeries R a = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_macMahonBProd R a)

private lemma eq_macMahonBSeries_of_mul_eq_one {R : Type*} [CommRing R] {a : R} {f : R⟦X⟧}
    (h : f * macMahonBProd R a = 1) : macMahonBSeries R a = f := by
  rw [← one_mul (macMahonBSeries R a), ← h, mul_assoc, macMahonBProd_mul_macMahonBSeries, mul_one]

/-- `macMahonBSeries R a` is a unit in `R⟦X⟧`. -/
theorem isUnit_macMahonBSeries (R : Type*) [CommRing R] (a : R) : IsUnit (macMahonBSeries R a) :=
  .of_mul_eq_one_right (macMahonBProd R a) (macMahonBProd_mul_macMahonBSeries R a)

/-- Constant coefficient of `macMahonBSeries R a` is `1`. -/
@[simp, grind =] theorem constantCoeff_macMahonBSeries (R : Type*) [CommRing R] (a : R) :
    constantCoeff (macMahonBSeries R a) = 1 := by
  have h := congrArg constantCoeff (macMahonBSeries_mul_macMahonBProd R a)
  rwa [map_mul, map_one, constantCoeff_macMahonBProd, mul_one] at h

/-- Ring homomorphisms commute with `macMahonBSeries`. -/
theorem map_macMahonBSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    PowerSeries.map φ (macMahonBSeries R a) = macMahonBSeries S (φ a) :=
  (eq_macMahonBSeries_of_mul_eq_one (by
    rw [← map_macMahonBProd φ a, ← map_mul, macMahonBSeries_mul_macMahonBProd, map_one])).symm

/-- Integer prefactor coefficient $b_k(a) = [q^k] \sum_{m \ge 0} b_m(a) q^m$. -/
@[expose] noncomputable def macMahonBCoeff (a : ℤ) (k : ℕ) : ℤ := (macMahonBSeries ℤ a).coeff k

/-- Definitional unfolding of `macMahonBCoeff`. -/
theorem macMahonBCoeff_def (a : ℤ) (k : ℕ) :
    macMahonBCoeff a k = (macMahonBSeries ℤ a).coeff k := rfl

/-- Coefficient specialization of `macMahonBSeries R (a : R)` from `macMahonBCoeff a k`. -/
theorem coeff_macMahonBSeries_intCast (R : Type*) [CommRing R] (a : ℤ) (k : ℕ) :
    (macMahonBSeries R (a : R)).coeff k = (macMahonBCoeff a k : R) := by
  have h := congrArg (coeff k) (map_macMahonBSeries (Int.castRingHom R) a)
  simpa [macMahonBCoeff_def] using h.symm

end BProdAndBSeries

section ProductIdentity

open LaurentPolynomial (T)

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
private lemma le_tri_nat (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  have := two_mul_tri_nat n; rcases n with _ | m <;> [simp; nlinarith]
private lemma tri_injective : Function.Injective fun n : ℕ ↦ n * (n + 1) / 2 := fun a b hab ↦ by
  have := two_mul_tri_nat a; have := two_mul_tri_nat b; nlinarith
private lemma sqrt_tri_eq (n : ℕ) : (Nat.sqrt (8 * (n * (n + 1) / 2) + 1) - 1) / 2 = n := by
  rw [show 8 * (n * (n + 1) / 2) + 1 = (2 * n + 1) * (2 * n + 1) by
    have := two_mul_tri_nat n; linarith, Nat.sqrt_eq]; omega
private lemma int_tri_natAbs_eq_iff (k : ℤ) (n : ℕ) :
    (k * (k + 1) / 2).natAbs = n * (n + 1) / 2 ↔ k = (n : ℤ) ∨ k = -(n : ℤ) - 1 := by
  have hk0 : 0 ≤ k * (k + 1) := by rcases le_or_gt 0 k with h | h <;> nlinarith
  have hev : Even (k * (k + 1)) := by
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have h1 : 2 * ((k * (k + 1) / 2).natAbs : ℤ) = k * (k + 1) := by
    rw [Int.ofNat_natAbs_of_nonneg (Int.ediv_nonneg hk0 (by decide))]
    exact Int.two_mul_ediv_two_of_even hev
  have h2 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = n * (n + 1) := by
    exact_mod_cast two_mul_tri_nat n
  constructor
  · intro h; rcases mul_eq_zero.mp (show (k - n) * (k + n + 1) = 0 by
      linarith [show k * (k + 1) = n * (n + 1) by omega]) with hk | hk <;> omega
  · rintro (rfl | rfl); · omega
    · have : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
      omega
private lemma tri_eq_of_int_tri_natAbs_eq {k : ℤ} {m : ℕ} (h : (k * (k + 1) / 2).natAbs = m) :
    let n := (Nat.sqrt (8 * m + 1) - 1) / 2; n * (n + 1) / 2 = m := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k = r ∨ k = -(r : ℤ) - 1 := by
    rcases le_or_gt 0 k with hk | hk
    · exact ⟨k.natAbs, Or.inl (Int.natAbs_of_nonneg hk).symm⟩
    · exact ⟨(-k - 1).natAbs, Or.inr (by rw [Int.natAbs_of_nonneg (by omega)]; ring)⟩
  have htri' := ((int_tri_natAbs_eq_iff k r).mpr hr).symm.trans h
  dsimp only; rw [← htri', sqrt_tri_eq, htri']
private lemma lcoeff_add {R : Type*} [CommRing R] (f g : LaurentPolynomial R) (j : ℤ) :
    (f + g).coeff j = f.coeff j + g.coeff j := by rw [AddMonoidAlgebra.coeff_add]; rfl
private lemma lcoeff_sub {R : Type*} [CommRing R] (f g : LaurentPolynomial R) (j : ℤ) :
    (f - g).coeff j = f.coeff j - g.coeff j := by rw [AddMonoidAlgebra.coeff_sub]; rfl
private lemma lcoeff_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial R) (j : ℤ) : (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  exact s.induction (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lcoeff_add, ih]
private lemma coeff_T_eq {R : Type*} [CommRing R] (k j : ℤ) :
    (T k : LaurentPolynomial R).coeff j = if j = k then 1 else 0 := by
  rw [← mul_one (T k : LaurentPolynomial R), LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_one]; simp [sub_eq_zero]

private noncomputable def laurentAltSum (n : ℕ) : LaurentPolynomial ℤ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, LaurentPolynomial.C (Int.negOnePow k : ℤ) * T k
private lemma coeff_laurentAltSum (n : ℕ) (j : ℤ) : (laurentAltSum n).coeff j =
    if -(n : ℤ) ≤ j ∧ j ≤ n then (Int.negOnePow j : ℤ) else 0 := by
  dsimp only [laurentAltSum]; rw [lcoeff_sum]
  simp_rw [LaurentPolynomial.coeff_C_mul, coeff_T_eq, mul_ite, mul_one, mul_zero]
  by_cases hj : -(n : ℤ) ≤ j ∧ j ≤ n
  · rw [ite_eq_left hj, Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right (Ne.symm hkj))
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr hj) hnot), ite_eq_left rfl]
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h : j = k ↦ hj (h ▸ Finset.mem_Icc.mp hk)
private lemma laurentAltSum_zero : laurentAltSum 0 = 1 := by
  ext j; rw [coeff_laurentAltSum, LaurentPolynomial.coeff_one]
  split_ifs <;> [exact congrArg (fun x : ℤ ↦ (Int.negOnePow x : ℤ)) (by omega); omega; omega; rfl]
private lemma laurentAltSum_one : laurentAltSum 1 = 1 - (T 1 + T (-1)) := by
  ext j; rw [coeff_laurentAltSum, lcoeff_sub, lcoeff_add, LaurentPolynomial.coeff_one,
    coeff_T_eq, coeff_T_eq]
  rcases show j = -1 ∨ j = 0 ∨ j = 1 ∨ ¬(-1 ≤ j ∧ j ≤ 1) by omega with rfl | rfl | rfl | h <;>
    [decide; decide; decide;
      simp [h, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ -1 by omega]]
private lemma laurentAltSum_rec (n : ℕ) :
    laurentAltSum (n + 2) + (T 1 + T (-1)) * laurentAltSum (n + 1) + laurentAltSum n = 0 := by
  ext j; rw [lcoeff_add, lcoeff_add, add_mul, lcoeff_add, LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_T_mul, sub_neg_eq_add, coeff_laurentAltSum, coeff_laurentAltSum,
    coeff_laurentAltSum, coeff_laurentAltSum]; change _ = (0 : ℤ)
  have hj_add : (Int.negOnePow (j + 1) : ℤ) = -(Int.negOnePow j : ℤ) := by
    rw [Int.negOnePow_add]; simp
  have hj_sub : (Int.negOnePow (j - 1) : ℤ) = -(Int.negOnePow j : ℤ) := by
    rw [sub_eq_add_neg, Int.negOnePow_add]; simp
  split_ifs; all_goals (try rw [hj_add]); (try rw [hj_sub]); omega
private lemma one_add_T_neg_mul_laurentAltSum (n : ℕ) : (1 + T (-1)) * laurentAltSum n =
    LaurentPolynomial.C (Int.negOnePow n : ℤ) * (T (n : ℤ) + T (-(n : ℤ) - 1)) := by
  ext j; rw [add_mul, one_mul, lcoeff_add, LaurentPolynomial.coeff_T_mul, sub_neg_eq_add,
    coeff_laurentAltSum, coeff_laurentAltSum, LaurentPolynomial.coeff_C_mul, lcoeff_add,
    coeff_T_eq, coeff_T_eq]
  have hj1 : (Int.negOnePow (j + 1) : ℤ) = -(Int.negOnePow j : ℤ) := by
    rw [Int.negOnePow_add]; simp
  rcases show j = n ∨ j = -(n : ℤ) - 1 ∨ (-(n : ℤ) ≤ j ∧ j < n) ∨
      (j < -(n : ℤ) - 1 ∨ (n : ℤ) < j) by omega with rfl | rfl | ⟨h1, h2⟩ | h
  · rw [ite_eq_left ⟨by omega, le_rfl⟩, ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right (by omega)]; ring
  · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega),
      ite_eq_left rfl, show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, Int.negOnePow_neg]; ring
  · rw [ite_eq_left ⟨h1, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega),
      ite_eq_right (by omega), hj1]; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; ring

private noncomputable def polyG : (Polynomial ℤ)⟦X⟧ :=
  (1 + X) * invOfUnit (1 + C (Polynomial.X : Polynomial ℤ) * X + X ^ 2) 1
private noncomputable def polyP (n : ℕ) : Polynomial ℤ := (Int.negOnePow n : ℤ) • polyG.coeff n
private noncomputable def polyTriSeries : (Polynomial ℤ)⟦X⟧ :=
  mk fun m ↦ let n := (Nat.sqrt (8 * m + 1) - 1) / 2; if n * (n + 1) / 2 = m then polyP n else 0

private lemma map_polyG_laurent :
    let φ : Polynomial ℤ →+* LaurentPolynomial ℤ :=
      Polynomial.eval₂RingHom LaurentPolynomial.C (T 1 + T (-1))
    PowerSeries.map φ polyG = mk laurentAltSum := by
  intro φ; let t : LaurentPolynomial ℤ := T 1 + T (-1)
  have hmul : (1 + C t * (X : (LaurentPolynomial ℤ)⟦X⟧) + X ^ 2) * mk laurentAltSum = 1 + X := by
    refine PowerSeries.ext fun m ↦ ?_; rcases m with _ | _ | m
    · simp [laurentAltSum_zero]
    · simp [t, add_mul, map_add, coeff_succ_X_mul, coeff_zero_X_mul, pow_two, mul_assoc,
        laurentAltSum_zero, laurentAltSum_one]
    · rw [add_mul, add_mul, one_mul, mul_assoc, pow_two, mul_assoc, map_add, map_add, coeff_C_mul,
        coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk, map_add,
        coeff_one, coeff_X]
      simp only [show ¬m + 2 = 0 by omega, show ¬m + 2 = 1 by omega, ↓reduceIte, add_zero]
      exact laurentAltSum_rec m
  have hinv_eq : invOfUnit (1 + C t * (X : (LaurentPolynomial ℤ)⟦X⟧) + X ^ 2) 1 * (1 + X) =
      mk laurentAltSum := by
    calc invOfUnit (1 + C t * (X : (LaurentPolynomial ℤ)⟦X⟧) + X ^ 2) 1 * (1 + X)
        = (invOfUnit (1 + C t * (X : (LaurentPolynomial ℤ)⟦X⟧) + X ^ 2) 1 *
            (1 + C t * X + X ^ 2)) * mk laurentAltSum := by rw [mul_assoc, hmul]
      _ = mk laurentAltSum := by rw [invOfUnit_mul _ 1 (by simp), one_mul]
  dsimp only [polyG]; rw [map_mul, map_add, map_one, map_X, map_invOfUnit φ (by simp), map_add,
    map_add, map_one, map_mul, map_C, map_pow, map_X, show φ Polynomial.X = t from by simp [φ, t],
    mul_comm, hinv_eq]

private lemma macMahonBProd_poly_eq_polyTriSeries :
    macMahonBProd (Polynomial ℤ) Polynomial.X = polyTriSeries := by
  let _ : TopologicalSpace (LaurentPolynomial ℤ) := ⊥
  have _ : DiscreteTopology (LaurentPolynomial ℤ) := ⟨rfl⟩
  let φ : Polynomial ℤ →+* LaurentPolynomial ℤ :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (T 1 + T (-1))
  have hφ_polyP (n : ℕ) : (1 + T (-1)) * φ (polyP n) = T (n : ℤ) + T (-(n : ℤ) - 1) := by
    have hcoe : φ (polyG.coeff n) = laurentAltSum n := by
      have hc := congrArg (coeff n) map_polyG_laurent; rwa [coeff_map, coeff_mk] at hc
    have hsq : (Int.negOnePow n : ℤ) * (Int.negOnePow n : ℤ) = 1 := by
      rw [Int.coe_negOnePow_natCast, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    dsimp only [polyP]; rw [zsmul_eq_mul, map_mul, map_intCast, hcoe, mul_left_comm,
      one_add_T_neg_mul_laurentAltSum, ← mul_assoc, LaurentPolynomial.C_eq_algebraMap, eq_intCast,
      ← Int.cast_mul, hsq, Int.cast_one, one_mul]
  let u : (LaurentPolynomial ℤ)ˣ := ⟨T 1, T (-1),
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  have hu_zpow : ∀ k : ℤ, ((u ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T k := by
    rintro (n | n); · simp [u, LaurentPolynomial.T_pow]
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val,
      show ((u⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-1) from rfl,
      LaurentPolynomial.T_pow]; congr 1; rw [Int.negSucc_eq]; push_cast; ring
  let gNeg : ℕ → (LaurentPolynomial ℤ)⟦X⟧ := fun n ↦ 1 + C (T (-1) : LaurentPolynomial ℤ) * X ^ n
  let gPos : ℕ → (LaurentPolynomial ℤ)⟦X⟧ :=
    fun n ↦ 1 + C (T 1 : LaurentPolynomial ℤ) * X ^ (n + 1)
  have hshift : (∏' n : ℕ, gNeg n) = C (1 + T (-1)) * ∏' n : ℕ, gNeg (n + 1) := by
    have hp0 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := gNeg)
      (fun d ↦ Finset.range (d + 1))
      fun _ _ hi ↦ dvd_one_add_sub_one _ (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    have hp1 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := fun n ↦ gNeg (n + 1))
      Finset.range fun _ _ hi ↦ dvd_one_add_sub_one _ (by have := Finset.mem_range.not.mp hi; omega)
    refine PowerSeries.ext fun d ↦ ?_
    rw [hp0.tprod_eq, hp1.tprod_eq, coeff_mk, Finset.prod_range_succ']
    dsimp only [gNeg]; rw [pow_zero, mul_one, ← map_one C, ← map_add,
      mul_comm _ (C (1 + T (-1))), coeff_C_mul, coeff_C_mul, coeff_mk]
  have hfac_eq (n : ℕ) : gPos n * gNeg (n + 1) =
      1 + C (T 1 + T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1) + X ^ (2 * (n + 1)) := by
    have hTT : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← LaurentPolynomial.T_add]; simp
    dsimp only [gPos, gNeg]
    rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add X (n + 1) (n + 1), map_add]
    calc _ = 1 + (C (T 1) + C (T (-1))) * (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1) +
          C (T 1 * T (-1)) * (X ^ (n + 1) * X ^ (n + 1)) := by rw [map_mul]; ring
      _ = _ := by rw [hTT, map_one, one_mul]
  have hd12 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (d + 1) ∣ gPos i * gNeg (i + 1) - 1 := fun d ↦ ⟨d,
    fun i hi ↦ by
      rw [hfac_eq i, add_assoc, add_sub_cancel_left]
      exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow (X : (LaurentPolynomial ℤ)⟦X⟧)
        (by omega)) _) (pow_dvd_pow _ (by omega))⟩
  have hLHS : (∏' n : ℕ, (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1))) *
      (∏' n : ℕ, (1 + C (u : LaurentPolynomial ℤ) * X ^ (n + 1))) *
      (∏' n : ℕ, (1 + C ((u⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * X ^ n)) =
      C (1 + T (-1)) * PowerSeries.map φ (macMahonBProd (Polynomial ℤ) Polynomial.X) := by
    change (∏' n : ℕ, (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1))) * (∏' n : ℕ, gPos n) *
        (∏' n : ℕ, gNeg n) = _
    rw [hshift, show (∏' n : ℕ, (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1))) * (∏' n : ℕ, gPos n)
        * (C (1 + T (-1)) * ∏' n : ℕ, gNeg (n + 1)) = C (1 + T (-1)) * ((∏' n : ℕ, gPos n) *
          (∏' n : ℕ, gNeg (n + 1)) * ∏' n : ℕ, (1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1)))
        by ring, tprod_mul_tprod (dvd_tail_add _) (dvd_tail_add _),
      tprod_mul_tprod hd12 (dvd_tail_sub fun _ ↦ le_rfl), map_macMahonBProd φ Polynomial.X,
      show φ Polynomial.X = T 1 + T (-1) from by simp [φ],
      ← tprod_macMahonBProd (LaurentPolynomial ℤ) _]
    exact congrArg _ (tprod_congr fun n ↦ by rw [hfac_eq n])
  have heq_laurent : C (1 + T (-1) : LaurentPolynomial ℤ) *
      PowerSeries.map φ (macMahonBProd (Polynomial ℤ) Polynomial.X) =
      C (1 + T (-1)) * PowerSeries.map φ polyTriSeries := by
    rw [← hLHS, shifted_jacobi_triple_product u (q := (X : (LaurentPolynomial ℤ)⟦X⟧)) (by simp)]
    refine PowerSeries.ext fun m ↦ ?_
    change coeff m (∑' k : ℤ, shiftedJacobiTerm u (X : (LaurentPolynomial ℤ)⟦X⟧) k) = _
    rw [coeff_tsum_shiftedJacobiTerm u (by simp) m, map_sum, coeff_C_mul, coeff_map]
    dsimp only [polyTriSeries]; rw [coeff_mk]
    simp_rw [shiftedJacobiTerm_def, hu_zpow, coeff_C_mul, coeff_X_pow]
    set n := (Nat.sqrt (8 * m + 1) - 1) / 2
    by_cases htri : n * (n + 1) / 2 = m
    · rw [ite_eq_left htri, hφ_polyP n]
      have hsub : ({(n : ℤ), -(n : ℤ) - 1} : Finset ℤ) ⊆ Finset.Icc (-(m : ℤ) - 1) m := by
        intro k hk; have hn_le : n ≤ m := htri ▸ le_tri_nat n
        rw [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_Icc]
        rcases hk with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : (n : ℤ) ≠ -(n : ℤ) - 1), ← htri,
          ite_eq_left ((int_tri_natAbs_eq_iff (n : ℤ) n).mpr (Or.inl rfl)).symm,
          ite_eq_left ((int_tri_natAbs_eq_iff (-(n : ℤ) - 1) n).mpr (Or.inr rfl)).symm,
          mul_one, mul_one]
      · intro k _ hknot; have hne : m ≠ (k * (k + 1) / 2).natAbs := fun heq ↦ hknot (by
          simpa [Finset.mem_insert, Finset.mem_singleton] using (int_tri_natAbs_eq_iff k n).mp
            (by omega))
        simp [hne]
    · rw [ite_eq_right htri, map_zero, mul_zero]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [show m ≠ (k * (k + 1) / 2).natAbs from fun heq ↦
        htri (tri_eq_of_int_tri_natAbs_eq heq.symm)]
  have h1T_ne : (1 + T (-1) : LaurentPolynomial ℤ) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 0) h0
    rw [lcoeff_add, LaurentPolynomial.coeff_one, coeff_T_eq] at hc; norm_num at hc
  have hφ_inj : Function.Injective φ := by simpa [φ, Polynomial.coe_eval₂RingHom] using
    LaurentPolynomial.eval₂_C_T_add_C_mul_T_neg_add_C_injective (R := ℤ) 1 0
  exact PowerSeries.ext fun m ↦ hφ_inj (by
    have hc := congrArg (coeff m) heq_laurent; rw [coeff_C_mul, coeff_C_mul] at hc
    simpa [coeff_map] using mul_left_cancel₀ h1T_ne hc)

private lemma eval_polyP_coeff {R : Type*} [CommRing R] (a : R) (t n : ℕ) :
    (Polynomial.eval₂ (Polynomial.C.comp (Int.castRingHom R))
      (Polynomial.C a + Polynomial.X) (polyP n)).coeff t = macMahonC a t n := by
  let ψ : Polynomial ℤ →+* Polynomial R :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom R)) (Polynomial.C a + Polynomial.X)
  let D : (Polynomial R)⟦X⟧ := 1 + C (Polynomial.C a) * (X : (Polynomial R)⟦X⟧) + X ^ 2
  have hDcc : constantCoeff D = 1 := by simp [D]
  let Dinv : (Polynomial R)⟦X⟧ := invOfUnit D 1
  have hDDinv : D * Dinv = 1 := mul_invOfUnit D 1 (by simpa using hDcc)
  let Y : (Polynomial R)⟦X⟧ := C Polynomial.X * (X : (Polynomial R)⟦X⟧) * Dinv
  have hYcc : constantCoeff Y = 0 := by simp [Y]
  let G : (Polynomial R)⟦X⟧ := (1 + X) * invOfUnit
    (1 + C (Polynomial.C a + Polynomial.X) * (X : (Polynomial R)⟦X⟧) + X ^ 2) 1
  have hG_map : PowerSeries.map ψ polyG = G := by dsimp only [polyG, G]; rw [map_mul, map_add,
    map_one, map_X, map_invOfUnit ψ (by simp), map_add, map_add, map_one, map_mul, map_C,
    map_pow, map_X, show ψ Polynomial.X = Polynomial.C a + Polynomial.X from by simp [ψ]]
  have hinv_split : invOfUnit (1 + C (Polynomial.C a + Polynomial.X) *
      (X : (Polynomial R)⟦X⟧) + X ^ 2) 1 = Dinv * invOfUnit (1 + Y) 1 := by
    refine invOfUnit_eq_of_mul_eq_one (by simp) ?_
    have hDY : 1 + C (Polynomial.C a + Polynomial.X) * (X : (Polynomial R)⟦X⟧) + X ^ 2 =
        D * (1 + Y) := by
      have h0 : 1 + C (Polynomial.C a + Polynomial.X) * (X : (Polynomial R)⟦X⟧) + X ^ 2 =
          D + C Polynomial.X * X * (D * Dinv) := by dsimp only [D]; rw [hDDinv, map_add]; ring
      rw [h0]; dsimp only [Y]; ring
    rw [hDY, mul_assoc, mul_left_comm (1 + Y) Dinv, ← mul_assoc D Dinv, hDDinv, one_mul,
      mul_invOfUnit (1 + Y) 1 (by simp [hYcc])]
  let approx : (Polynomial R)⟦X⟧ := ∑ j ∈ Finset.range (n + 1), (-Y) ^ j
  have hXdvd_Y : (X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣ invOfUnit (1 + Y) 1 - approx := by
    have hmul := congrArg (invOfUnit (1 + Y) 1 * ·) (show (1 + Y) * approx = 1 - (-Y) ^ (n + 1) by
      dsimp only [approx]; rw [mul_comm, show 1 + Y = 1 - (-Y) from (sub_neg_eq_add _ _).symm,
        geom_sum_mul_neg])
    rw [← mul_assoc, invOfUnit_mul (1 + Y) 1 (by simp [hYcc]), one_mul, mul_sub, mul_one] at hmul
    rw [show invOfUnit (1 + Y) 1 - approx = invOfUnit (1 + Y) 1 * (-Y) ^ (n + 1) by
      rw [hmul]; ring, show -Y = X * -(C Polynomial.X * Dinv) by dsimp only [Y]; ring, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hG_coeff : G.coeff n = ((1 + X) * Dinv * approx).coeff n := by
    have h0 := X_pow_dvd_iff.mp (show (X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣
      G - (1 + X) * Dinv * approx by
        rw [show G - (1 + X) * Dinv * approx = ((1 + X) * Dinv) * (invOfUnit (1 + Y) 1 - approx) by
          dsimp only [G]; rw [hinv_split]; ring]; exact dvd_mul_of_dvd_right hXdvd_Y _)
      n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0
  have hψ_polyP : ψ (polyP n) = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (macMahonC a j n) * Polynomial.X ^ j := by
    have hG_n : ψ (polyG.coeff n) = G.coeff n := by
      have hc := congrArg (coeff n) hG_map; simpa [coeff_map] using hc
    dsimp only [polyP, approx]; rw [zsmul_eq_mul, map_mul, map_intCast, hG_n, hG_coeff,
      Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (1 + X) * Dinv * (-Y) ^ j = C ((-1 : Polynomial R) ^ j * Polynomial.X ^ j) *
        ((X : (Polynomial R)⟦X⟧) ^ j * (1 + X) * invOfUnit (D ^ (j + 1)) 1) := by
      dsimp only [Y]; rw [neg_pow, show (C Polynomial.X * (X : (Polynomial R)⟦X⟧) * Dinv) ^ j =
          C (Polynomial.X ^ j) * X ^ j * Dinv ^ j by rw [map_pow]; ring,
        show (-1 : (Polynomial R)⟦X⟧) ^ j = C ((-1 : Polynomial R) ^ j) by simp,
        show (1 + X) * Dinv * (C ((-1 : Polynomial R) ^ j) * (C (Polynomial.X ^ j) * X ^ j *
            Dinv ^ j)) = C ((-1 : Polynomial R) ^ j * Polynomial.X ^ j) *
            (X ^ j * (1 + X) * Dinv ^ (j + 1)) by rw [map_mul, pow_succ]; ring,
        invOfUnit_pow hDcc (j + 1)]
    have hmc : ((Int.negOnePow ((n : ℤ) - j) : ℤ) : Polynomial R) *
        ((X : (Polynomial R)⟦X⟧) ^ j * (1 + X) * invOfUnit (D ^ (j + 1)) 1).coeff n =
        Polynomial.C (macMahonC a j n) := by
      have h0 := (map_macMahonC (Polynomial.C : R →+* Polynomial R) a j n).symm
      rwa [macMahonC_def, Units.smul_def, zsmul_eq_mul] at h0
    have hsign : (Int.negOnePow (n : ℤ) : Polynomial R) * (-1 : Polynomial R) ^ j =
        (Int.negOnePow ((n : ℤ) - j) : Polynomial R) := by
      rw [show (-1 : Polynomial R) ^ j = ((Int.negOnePow (j : ℤ) : ℤ) : Polynomial R) by
          rw [Int.coe_negOnePow_natCast]; push_cast; rfl, ← Int.cast_mul, ← Units.val_mul,
        ← Int.negOnePow_add, show (n : ℤ) + j = (n : ℤ) - j + 2 * (j : ℤ) by ring,
        Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    rw [hterm, coeff_C_mul]
    calc ((Int.negOnePow n : ℤ) : Polynomial R) * (((-1 : Polynomial R) ^ j * Polynomial.X ^ j) *
            ((X : (Polynomial R)⟦X⟧) ^ j * (1 + X) * invOfUnit (D ^ (j + 1)) 1).coeff n)
        = (((Int.negOnePow n : ℤ) : Polynomial R) * (-1 : Polynomial R) ^ j) *
            ((X : (Polynomial R)⟦X⟧) ^ j * (1 + X) * invOfUnit (D ^ (j + 1)) 1).coeff n *
              Polynomial.X ^ j := by ring
      _ = Polynomial.C (macMahonC a j n) * Polynomial.X ^ j := by rw [hsign, hmc]
  change (ψ (polyP n)).coeff t = macMahonC a t n
  rw [hψ_polyP, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases ht : t ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single t (fun j _ hjt ↦ by rw [ite_eq_right (fun h ↦ hjt h.symm), mul_zero])
      (fun hnot ↦ absurd ht hnot), ite_eq_left rfl, mul_one]
  · have hlt : n < t := by rw [Finset.mem_range] at ht; omega
    rw [macMahonC_eq_zero_of_lt a hlt]; exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega), mul_zero]

/-- Denominator-free product identity
`macMahonBProd R a * macMahonSeries R a t = macMahonCSeries R a t` over any commutative ring `R`. -/
theorem macMahonBProd_mul_macMahonSeries (R : Type*) [CommRing R] (a : R) (t : ℕ) :
    macMahonBProd R a * macMahonSeries R a t = macMahonCSeries R a t := by
  let ψ : Polynomial ℤ →+* Polynomial R :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom R)) (Polynomial.C a + Polynomial.X)
  have hmap := congrArg (PowerSeries.map ψ) macMahonBProd_poly_eq_polyTriSeries
  rw [map_macMahonBProd ψ Polynomial.X,
    show ψ Polynomial.X = Polynomial.C a + Polynomial.X from by simp [ψ]] at hmap
  refine PowerSeries.ext fun k ↦ ?_
  have hc := congrArg (fun f : (Polynomial R)⟦X⟧ ↦ (f.coeff k).coeff t) hmap
  have hRHS : ((PowerSeries.map ψ polyTriSeries).coeff k).coeff t =
      (macMahonCSeries R a t).coeff k := by
    rw [coeff_map]; dsimp only [polyTriSeries]; rw [coeff_mk, coeff_macMahonCSeries]
    split_ifs with h; · rw [ite_eq_left h]; exact eval_polyP_coeff a t _
    · rw [ite_eq_right h]; simp
  have hLHS : ((macMahonBProd (Polynomial R) (Polynomial.C a + Polynomial.X)).coeff k).coeff t =
      (macMahonBProd R a * macMahonSeries R a t).coeff k := by
    rw [coeff_macMahonBProd_eq_prod (Polynomial.C a + Polynomial.X) (le_refl k)]
    have hfactor (m : ℕ) : bProdFactor (Polynomial.C a + Polynomial.X) m =
        PowerSeries.map Polynomial.C (bProdFactor a m) *
          (1 + C Polynomial.X * PowerSeries.map Polynomial.C (macMahonTerm a (m + 1))) := by
      have hterm := map_macMahonTerm Polynomial.C a (by omega : 1 ≤ m + 1)
      have hquad : (1 + C (Polynomial.C a) * (X : (Polynomial R)⟦X⟧) ^ (m + 1) +
            X ^ (2 * (m + 1))) * invOfUnit (1 + C (Polynomial.C a) *
              (X : (Polynomial R)⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1 = 1 :=
        mul_invOfUnit _ 1 (by simp)
      calc bProdFactor (Polynomial.C a + Polynomial.X) m
          = ((1 + C (Polynomial.C a) * (X : (Polynomial R)⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) +
              C Polynomial.X * X ^ (m + 1) * ((1 + C (Polynomial.C a) * (X : (Polynomial R)⟦X⟧) ^
                (m + 1) + X ^ (2 * (m + 1))) * invOfUnit (1 + C (Polynomial.C a) *
                (X : (Polynomial R)⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1)) *
                (1 - X ^ (m + 1)) := by dsimp only [bProdFactor]; rw [hquad, map_add]; ring
        _ = PowerSeries.map Polynomial.C (bProdFactor a m) *
              (1 + C Polynomial.X * PowerSeries.map Polynomial.C (macMahonTerm a (m + 1))) := by
              rw [hterm, macMahonTerm_def]; dsimp only [bProdFactor]
              rw [map_mul, map_sub, map_add, map_add, map_one, map_mul, map_C, map_pow, map_pow,
                map_X]; ring
    let bProd_k : R⟦X⟧ := ∏ m ∈ Finset.range k, bProdFactor a m
    have hprod_split : (∏ m ∈ Finset.range k, bProdFactor (Polynomial.C a + Polynomial.X) m) =
        PowerSeries.map Polynomial.C bProd_k * ∏ m ∈ Finset.Icc 1 k,
          (1 + C Polynomial.X * PowerSeries.map Polynomial.C (macMahonTerm a m)) := by
      simp_rw [hfactor]; rw [Finset.prod_mul_distrib, map_prod]; congr 1
      refine Finset.prod_nbij (· + 1)
        (fun m hm ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h) (fun m hm ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩) (fun _ _ ↦ rfl)
    have hsum_pow : (∏ m ∈ Finset.Icc 1 k,
        (1 + C Polynomial.X * PowerSeries.map Polynomial.C (macMahonTerm a m))) =
        ∑ s ∈ (Finset.Icc 1 k).powerset, C (Polynomial.X ^ s.card) *
          PowerSeries.map Polynomial.C (∏ m ∈ s, macMahonTerm a m) := by
      rw [Finset.prod_one_add]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, map_prod]
    rw [hprod_split, hsum_pow, Finset.mul_sum, map_sum]
    simp_rw [mul_left_comm (PowerSeries.map Polynomial.C bProd_k) (C (Polynomial.X ^ _)),
      ← map_mul, coeff_C_mul, coeff_map]; rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    have hterm_coeff : ∀ s ∈ (Finset.Icc 1 k).powerset,
        (Polynomial.X ^ s.card *
            Polynomial.C ((bProd_k * ∏ m ∈ s, macMahonTerm a m).coeff k)).coeff t =
          if s.card = t then (bProd_k * ∏ m ∈ s, macMahonTerm a m).coeff k else 0 := fun s _ ↦ by
      rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases h : s.card = t; · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [Finset.sum_congr rfl hterm_coeff, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
      show ∑ s ∈ (Finset.Icc 1 k).powersetCard t, (bProd_k * ∏ m ∈ s, macMahonTerm a m).coeff k =
        (bProd_k * ∑ s ∈ (Finset.Icc 1 k).powersetCard t, ∏ m ∈ s, macMahonTerm a m).coeff k by
        rw [Finset.mul_sum, map_sum], coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le := Finset.mem_antidiagonal.mp hp
    have h2 : (∑ s ∈ (Finset.Icc 1 k).powersetCard t, ∏ m ∈ s, macMahonTerm a m).coeff p.2 =
        (macMahonSeries R a t).coeff p.2 := by
      rw [map_sum, coeff_macMahonSeries]; symm
      refine Finset.sum_subset (Finset.powersetCard_mono (Finset.Icc_subset_Icc_right (by omega)))
        fun s hs hs_not ↦ ?_
      obtain ⟨m₀, hm₀, hm₀_not⟩ := Finset.not_subset.mp fun hsub ↦
        hs_not (Finset.mem_powersetCard.mpr ⟨hsub, (Finset.mem_powersetCard.mp hs).2⟩)
      have hm₀_icc := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hs).1 hm₀)
      have hm₀_gt : p.2 + 1 ≤ m₀ := by rw [Finset.mem_Icc] at hm₀_not; omega
      exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) hm₀_gt).trans
        (dvd_trans (by rw [macMahonTerm_def]; exact dvd_mul_right _ _)
          (Finset.dvd_prod_of_mem (macMahonTerm a) hm₀))) p.2 (Nat.lt_succ_self p.2)
    rw [← coeff_macMahonBProd_eq_prod a (by omega : p.1 ≤ k), h2]
  rw [← hLHS, hc, hRHS]

/-- **Main Product Identity** (`\eqref{idofU}`):
$U_t(a, q) = \left(\sum_{k \ge 0} b_k(a) q^k\right)
\left(\sum_{n \ge 0} c_n(a, t) q^{\binom{n+1}{2}}\right)$ over any commutative ring `R`. -/
theorem macMahonSeries_eq_bSeries_mul_cSeries (R : Type*) [CommRing R] (a : R) (t : ℕ) :
    macMahonSeries R a t = macMahonBSeries R a * macMahonCSeries R a t := by
  rw [← one_mul (macMahonSeries R a t), ← macMahonBSeries_mul_macMahonBProd R a, mul_assoc,
    macMahonBProd_mul_macMahonSeries]

end ProductIdentity

section PrefactorIdentifications

private lemma expand_distincts {R : Type*} [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    expand k hk (Nat.Partition.distinctsSeries R) =
      let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (k * (n + 1))) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [Nat.Partition.distinctsSeries_eq_tprod,
    expand_tprod (Nat.Partition.hasProd_distinctsSeries R).multipliable]
  exact tprod_congr fun n ↦ by rw [map_add, map_one, map_pow, expand_X, ← pow_mul]

/-- For `a = 1`, `macMahonBProd R 1 = expand 3 (NeZero.ne 3) (pentagonalSeries R)`. -/
theorem macMahonBProd_one (R : Type*) [CommRing R] :
    macMahonBProd R 1 = expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [← tprod_macMahonBProd R 1, expand_pentagonalSeries_eq_tprod]; refine tprod_congr fun n ↦ ?_
  rw [map_one, one_mul, show 3 * (n + 1) = (n + 1) + 2 * (n + 1) by omega,
    show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add, pow_add]; ring

/-- Prefactor identification for $a = 1$: $\sum_{k \ge 0} b_k(1) q^k = 1 / f_3$. -/
theorem macMahonBSeries_one (R : Type*) [CommRing R] :
    macMahonBSeries R 1 = expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries R) :=
  eq_macMahonBSeries_of_mul_eq_one (by
    rw [macMahonBProd_one, ← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one])

/-- Coefficient formula for `macMahonBCoeff 1 k`. -/
theorem macMahonBCoeff_one (k : ℕ) :
    macMahonBCoeff 1 k = if 3 ∣ k then (Fintype.card (Nat.Partition (k / 3)) : ℤ) else 0 := by
  rw [macMahonBCoeff_def, macMahonBSeries_one, coeff_expand]
  split_ifs <;> simp [Nat.Partition.coeff_partitionSeries]

/-- Eta-quotient relation for $a = -1$: `macMahonBProd R (-1) * f_2 * f_3 = f_1^2 * f_6`. -/
theorem macMahonBProd_neg_one_mul (R : Type*) [CommRing R] :
    macMahonBProd R (-1) * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hprod : macMahonBProd R (-1) * Nat.Partition.distinctsSeries R =
      expand 3 (NeZero.ne 3) (Nat.Partition.distinctsSeries R) * pentagonalSeries R := by
    rw [expand_distincts 3 (NeZero.ne 3), ← tprod_macMahonBProd R (-1),
      Nat.Partition.distinctsSeries_eq_tprod, ← WithPiTopology.tprod_one_sub_X_pow R]
    have hdB : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣
        (1 + C (-1 : R) * (X : R⟦X⟧) ^ (i + 1) + X ^ (2 * (i + 1))) * (1 - X ^ (i + 1)) - 1 :=
      fun d ↦ ⟨d, fun _ hi ↦ X_pow_succ_dvd_bProdFactor_sub_one (-1 : R) hi⟩
    rw [tprod_mul_tprod hdB (dvd_tail_add_one fun _ ↦ le_rfl),
      tprod_mul_tprod (dvd_tail_add_one fun i ↦ by omega) (dvd_tail_sub fun _ ↦ le_rfl)]
    refine tprod_congr fun n ↦ ?_
    rw [map_neg, map_one, show 3 * (n + 1) = (n + 1) + 2 * (n + 1) by omega,
      show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add, pow_add]; ring
  have hunit : IsUnit (Nat.Partition.distinctsSeries R) := by
    rw [isUnit_iff_constantCoeff, Nat.Partition.constantCoeff_distinctsSeries]; exact isUnit_one
  refine hunit.mul_right_cancel ?_
  calc macMahonBProd R (-1) * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) * Nat.Partition.distinctsSeries R
      = (macMahonBProd R (-1) * Nat.Partition.distinctsSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) := by ring
    _ = (expand 3 (NeZero.ne 3) (Nat.Partition.distinctsSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
          (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
        rw [hprod]; ring
    _ = _ := by
        rw [← map_mul, Nat.Partition.distinctsSeries_mul_pentagonalSeries,
          ← PowerSeries.expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2),
          ← Nat.Partition.distinctsSeries_mul_pentagonalSeries]; ring

/-- Prefactor identification for $a = -1$:
$\sum_{k \ge 0} b_k(-1) q^k = \frac{f_2 f_3}{f_1^2 f_6} =
\sum_{k \ge 0} \overline{B}_3(k) q^k$. -/
theorem macMahonBSeries_neg_one (R : Type*) [CommRing R] :
    macMahonBSeries R (-1) = Nat.Partition.almostRegularOverpartitionSeries 3 R := by
  refine eq_macMahonBSeries_of_mul_eq_one (((isUnit_expand_pentagonalSeries R
    (NeZero.ne 2)).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 3))).mul_right_cancel ?_)
  rw [one_mul, mul_assoc, ← mul_assoc (macMahonBProd R (-1)), macMahonBProd_neg_one_mul]
  calc Nat.Partition.almostRegularOverpartitionSeries 3 R *
        (pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R))
      = (Nat.Partition.almostRegularOverpartitionSeries 3 R *
          expand 6 (NeZero.ne 6) (pentagonalSeries R)) * pentagonalSeries R ^ 2 := by ring
    _ = _ := by
        rw [Nat.Partition.almostRegularOverpartitionSeries_three_mul_expand_six,
          mul_right_comm _ (expand 3 _ _),
          Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq, mul_comm]

/-- Coefficient formula for `macMahonBCoeff (-1) k`. -/
theorem macMahonBCoeff_neg_one (k : ℕ) :
    macMahonBCoeff (-1) k = (Nat.Partition.almostRegularOverpartitionCount 3 k : ℤ) := by
  rw [macMahonBCoeff_def, macMahonBSeries_neg_one,
    Nat.Partition.coeff_almostRegularOverpartitionSeries]

/-- Product relation for $a = 2$: `macMahonBProd R 2 * f_1 = f_2^2`. -/
theorem macMahonBProd_two_mul (R : Type*) [CommRing R] :
    macMahonBProd R 2 * pentagonalSeries R = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hprod : macMahonBProd R 2 =
      Nat.Partition.distinctsSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    rw [← tprod_macMahonBProd R 2, Nat.Partition.distinctsSeries_eq_tprod,
      expand_pentagonalSeries_eq_tprod,
      tprod_mul_tprod (dvd_tail_add_one fun _ ↦ le_rfl) (dvd_tail_sub fun i ↦ by omega)]
    exact tprod_congr fun n ↦ by
      rw [map_ofNat, show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]; ring
  rw [hprod, mul_right_comm, Nat.Partition.distinctsSeries_mul_pentagonalSeries, sq]

/-- Prefactor identification for $a = 2$:
$\sum_{k \ge 0} b_k(2) q^k = \frac{f_1}{f_2^2} = \sum_{k \ge 0} (-1)^k \mathrm{pod}(k) q^k$. -/
theorem macMahonBSeries_two (R : Type*) [CommRing R] :
    macMahonBSeries R 2 = rescale (-1) (Nat.Partition.podSeries R) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  refine eq_macMahonBSeries_of_mul_eq_one ((isUnit_pentagonalSeries R).mul_right_cancel ?_)
  rw [one_mul, mul_assoc, macMahonBProd_two_mul, sq, ← mul_assoc]
  have hpod : rescale (-1) (Nat.Partition.podSeries R) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      rescale (-1) (Nat.Partition.oddDistinctsSeries R) := by
    have h := congrArg (rescale (-1 : R))
      (Nat.Partition.podSeries_mul_expand_two_pentagonalSeries R)
    rwa [map_mul, rescale_expand, neg_one_sq, rescale_one, RingHom.id_apply] at h
  rw [hpod, ← (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq,
    tprod_one_sub_odd_mul_expand_two]

/-- Coefficient formula for `macMahonBCoeff 2 k`. -/
theorem macMahonBCoeff_two (k : ℕ) :
    macMahonBCoeff 2 k = (-1 : ℤ) ^ k * (Nat.Partition.podCount k : ℤ) := by
  rw [macMahonBCoeff_def, macMahonBSeries_two, coeff_rescale, Nat.Partition.coeff_podSeries]

/-- For `a = -2`, `macMahonBProd R (-2) = pentagonalSeries R ^ 3`. -/
theorem macMahonBProd_neg_two (R : Type*) [CommRing R] :
    macMahonBProd R (-2) = pentagonalSeries R ^ 3 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hprod : ∀ i : ℕ, bProdFactor (-2 : R) i = (1 - (X : R⟦X⟧) ^ (i + 1)) ^ 3 := fun i ↦ by
    dsimp only [bProdFactor]
    rw [map_neg, map_ofNat, show 2 * (i + 1) = (i + 1) + (i + 1) by omega, pow_add]; ring
  rw [← tprod_macMahonBProd R (-2), show (fun n : ℕ ↦ (1 + C (-2 : R) * (X : R⟦X⟧) ^ (n + 1) +
      X ^ (2 * (n + 1))) * (1 - X ^ (n + 1))) = fun n ↦ (1 - (X : R⟦X⟧) ^ (n + 1)) ^ 3 from
    funext hprod, ← WithPiTopology.tprod_one_sub_X_pow R]
  exact (WithPiTopology.hasProd_one_sub_X_pow R).multipliable.tprod_pow 3

/-- Prefactor identification for $a = -2$: $\sum_{k \ge 0} b_k(-2) q^k = 1 / f_1^3$. -/
theorem macMahonBSeries_neg_two (R : Type*) [CommRing R] :
    macMahonBSeries R (-2) = weightedPartitionSeries R (fun _ ↦ 3) :=
  eq_macMahonBSeries_of_mul_eq_one (by
    rw [macMahonBProd_neg_two, weightedPartitionSeries_const_mul_pentagonalSeries_pow])

/-- Coefficient formula for `macMahonBCoeff (-2) k`. -/
theorem macMahonBCoeff_neg_two (k : ℕ) :
    macMahonBCoeff (-2) k = (Combinatorics.weightedPartitionCount (fun _ ↦ 3) k : ℤ) := by
  rw [macMahonBCoeff_def, macMahonBSeries_neg_two, coeff_weightedPartitionSeries]

private lemma macMahonBProd_zero_eq (R : Type*) [CommRing R] : macMahonBProd R 0 =
    expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) * pentagonalSeries R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [← tprod_macMahonBProd R 0, ← WithPiTopology.tprod_one_sub_X_pow R,
    expand_distincts 2 (NeZero.ne 2),
    tprod_mul_tprod (dvd_tail_add_one fun i ↦ by omega) (dvd_tail_sub fun _ ↦ le_rfl)]
  exact tprod_congr fun n ↦ by simp

/-- Product relation for $a = 0$: `macMahonBProd R 0 * f_2 = f_1 * f_4`. -/
theorem macMahonBProd_zero_mul (R : Type*) [CommRing R] :
    macMahonBProd R 0 * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  rw [macMahonBProd_zero_eq, mul_right_comm, ← map_mul,
    Nat.Partition.distinctsSeries_mul_pentagonalSeries,
    ← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2), mul_comm]

/-- Prefactor identification for $a = 0$: $\sum_{k \ge 0} b_k(0) q^k = f_2 / (f_1 f_4)$. -/
theorem macMahonBSeries_zero (R : Type*) [CommRing R] :
    macMahonBSeries R 0 = Nat.Partition.podSeries R := by
  refine eq_macMahonBSeries_of_mul_eq_one
    ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_)
  rw [mul_right_comm, Nat.Partition.podSeries_mul_expand_two_pentagonalSeries,
    macMahonBProd_zero_eq, ← mul_assoc,
    ← Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand,
    Nat.Partition.distinctsSeries_mul_pentagonalSeries, one_mul]

/-- Coefficient formula for `macMahonBCoeff 0 k`. -/
theorem macMahonBCoeff_zero (k : ℕ) : macMahonBCoeff 0 k = (Nat.Partition.podCount k : ℤ) := by
  rw [macMahonBCoeff_def, macMahonBSeries_zero, Nat.Partition.coeff_podSeries]

end PrefactorIdentifications

section ConvolutionFormulasAndErratum

private lemma coeff_macMahonCSeries_eq_zero {R : Type*} [CommRing R] (a : R) (t : ℕ) {n : ℕ}
    (hn : ∀ m : ℕ, m * (m + 1) / 2 ≠ n) : (macMahonCSeries R a t).coeff n = 0 := by
  rw [macMahonCSeries_def, coeff_mk]; exact ite_eq_right (fun h ↦ hn _ h)

private lemma macMahonCoeff_eq_sum_filter_expand {m : ℕ} (hm : m ≠ 0) (a : ℤ) (g : ℤ⟦X⟧)
    (hg : macMahonBSeries ℤ a = expand m hm g) (t N : ℕ) :
    macMahonCoeff a t N = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ m * p.1 + p.2 * (p.2 + 1) / 2 = N), g.coeff p.1 * macMahonC a t p.2 := by
  classical
  rw [macMahonCoeff_def, macMahonSeries_eq_bSeries_mul_cSeries, hg, coeff_mul]
  let P : ℕ × ℕ → Prop := fun x ↦ m ∣ x.1 ∧ ∃ n : ℕ, n * (n + 1) / 2 = x.2
  have hfilt : (∑ x ∈ Finset.antidiagonal N,
      (expand m hm g).coeff x.1 * (macMahonCSeries ℤ a t).coeff x.2) =
      ∑ x ∈ (Finset.antidiagonal N).filter P,
        (expand m hm g).coeff x.1 * (macMahonCSeries ℤ a t).coeff x.2 := by
    refine (Finset.sum_filter_of_ne fun x _ hne ↦ ?_).symm
    by_contra hnot; apply hne; rcases not_and_or.mp hnot with hnd | hntri
    · rw [coeff_expand_of_not_dvd m hm g hnd, zero_mul]
    · push Not at hntri; rw [coeff_macMahonCSeries_eq_zero a t hntri, mul_zero]
  rw [hfilt]; symm; refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ (m * p.1, p.2 * (p.2 + 1) / 2))
    (fun _ hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2, dvd_mul_right _ _, _, rfl⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) (Prod.mk.inj h).1)
      (tri_injective (Prod.mk.inj h).2))
    ?_ (fun p _ ↦ by rw [coeff_expand_mul, coeff_macMahonCSeries_tri])
  intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx
  rcases hx with ⟨hsum, ⟨k, hk⟩, ⟨n, hn⟩⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hk_le : k ≤ N := by nlinarith
  have hn_le : n ≤ N := (le_tri_nat n).trans (by omega)
  exact ⟨(k, n), Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      by dsimp; rw [← hk, hn]; exact hsum⟩), Prod.ext hk.symm hn⟩

/-- Convolution formula `\eqref{idp1}` for $a = 1$. -/
theorem macMahonCoeff_one_eq_sum (t N : ℕ) :
    macMahonCoeff 1 t N = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ 3 * p.1 + p.2 * (p.2 + 1) / 2 = N),
      (Fintype.card (Nat.Partition p.1) : ℤ) * macMahonC 1 t p.2 := by
  simpa [Nat.Partition.coeff_partitionSeries] using macMahonCoeff_eq_sum_filter_expand
    (NeZero.ne 3) 1 (Nat.Partition.partitionSeries ℤ) (macMahonBSeries_one ℤ) t N

/-- Convolution formula `\eqref{idm1}` for $a = -1$. -/
theorem macMahonCoeff_neg_one_eq_sum (t N : ℕ) :
    macMahonCoeff (-1) t N = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = N),
      (Nat.Partition.almostRegularOverpartitionCount 3 p.1 : ℤ) * macMahonC (-1) t p.2 := by
  simpa [Nat.Partition.coeff_almostRegularOverpartitionSeries] using
    macMahonCoeff_eq_sum_filter_expand one_ne_zero (-1)
      (Nat.Partition.almostRegularOverpartitionSeries 3 ℤ)
      (by rw [macMahonBSeries_neg_one, expand_one, AlgHom.id_apply]) t N

/-- Repaired convolution formula `\eqref{idp2}` for $a = 2$. -/
theorem macMahonCoeff_two_eq_sum (t N : ℕ) :
    macMahonCoeff 2 t N = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = N),
      (-1 : ℤ) ^ p.1 * (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 t p.2 := by
  simpa [coeff_rescale, Nat.Partition.coeff_podSeries] using macMahonCoeff_eq_sum_filter_expand
    one_ne_zero 2 (rescale (-1) (Nat.Partition.podSeries ℤ))
    (by rw [macMahonBSeries_two, expand_one, AlgHom.id_apply]) t N

private lemma podCount_one : Nat.Partition.podCount 1 = 1 := by
  rw [Nat.Partition.podCount_def, show Nat.Partition.oddDistinctParts 1 = {default} by
    ext p; rw [Subsingleton.elim p default]
    simp [Nat.Partition.mem_oddDistinctParts, Nat.Partition.isOddDistinctPart_iff,
      Nat.Partition.partition_one_parts], Finset.card_singleton]

/-- Counterexample at $(t, N) = (0, 1)$ refuting the unsigned `\eqref{idp2}` on line 432 of
`main.tex` (LHS is $0$, unsigned RHS is $2$). -/
theorem erratum_idp2_missing_sign_at_zero_one :
    macMahonCoeff 2 0 1 ≠ ∑ p ∈ (Finset.range 2 ×ˢ Finset.range 2).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 1),
      (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 0 p.2 := by
  have hlhs : macMahonCoeff 2 0 1 = 0 := by
    rw [macMahonCoeff_def, macMahonSeries_zero, coeff_one]; decide
  have hfilt : (Finset.range 2 ×ˢ Finset.range 2).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 1) = {(0, 1), (1, 0)} := by decide
  rw [hlhs, hfilt, Finset.sum_pair (by decide),
    show macMahonC (2 : ℤ) 0 1 = 1 by simp [macMahonC_two],
    show macMahonC (2 : ℤ) 0 0 = 1 by simp [macMahonC_two],
    Nat.Partition.podCount_zero, podCount_one]; norm_num

/-- Counterexample at $(t, N) = (1, 2)$ refuting the unsigned `\eqref{idp2}` on line 432 of
`main.tex` even for $t \ge 1$ (LHS is $-1$, unsigned RHS is $1$). -/
theorem erratum_idp2_missing_sign_at_one_two :
    macMahonCoeff 2 1 2 ≠ ∑ p ∈ (Finset.range 3 ×ˢ Finset.range 3).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 2),
      (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 1 p.2 := by
  have hfilt : (Finset.range 3 ×ˢ Finset.range 3).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 2) = {(1, 1), (2, 0)} := by decide
  have hc0 : macMahonC (2 : ℤ) 1 0 = 0 := by simp [macMahonC_two]
  have hc1 : macMahonC (2 : ℤ) 1 1 = 1 := by simp [macMahonC_two]
  have hlhs : macMahonCoeff 2 1 2 = -1 := by
    rw [macMahonCoeff_two_eq_sum, hfilt, Finset.sum_pair (by decide), hc1, hc0, podCount_one]
    norm_num
  rw [hlhs, hfilt, Finset.sum_pair (by decide), hc1, hc0, podCount_one]; norm_num

/-- Convolution formula `\eqref{idm2}` for $a = -2$. -/
theorem macMahonCoeff_neg_two_eq_sum (t N : ℕ) :
    macMahonCoeff (-2) t N = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = N),
      (Combinatorics.weightedPartitionCount (fun _ ↦ 3) p.1 : ℤ) * macMahonC (-2) t p.2 := by
  simpa [coeff_weightedPartitionSeries] using macMahonCoeff_eq_sum_filter_expand
    one_ne_zero (-2) (weightedPartitionSeries ℤ (fun _ ↦ 3))
    (by rw [macMahonBSeries_neg_two, expand_one, AlgHom.id_apply]) t N

/-- Convolution formula `\eqref{id0}` for $a = 0$. -/
theorem macMahonCoeff_zero_eq_sum (t N : ℕ) :
    macMahonCoeff 0 t N = ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = N),
      (Nat.Partition.podCount p.1 : ℤ) * macMahonC 0 t p.2 := by
  simpa [Nat.Partition.coeff_podSeries] using macMahonCoeff_eq_sum_filter_expand one_ne_zero 0
    (Nat.Partition.podSeries ℤ) (by rw [macMahonBSeries_zero, expand_one, AlgHom.id_apply]) t N

end ConvolutionFormulasAndErratum

section SectionTwoCaseOne

private lemma tri_mod_three_of_div (n : ℕ) : (n % 3 = 0 → n * (n + 1) / 2 % 3 = 0) ∧
    (n % 3 = 1 → n * (n + 1) / 2 % 3 = 1) ∧ (n % 3 = 2 → n * (n + 1) / 2 % 3 = 0) := by
  have h2 := two_mul_tri_nat n; set q := n / 3
  have hn : n = 3 * q + n % 3 := (Nat.div_add_mod n 3).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have : 2 * (n * (n + 1) / 2) = 3 * (q * (3 * q + 1)) := by rw [h2, hn, h]; ring
    omega
  · have : 2 * (n * (n + 1) / 2) = 3 * (3 * q ^ 2 + 3 * q) + 2 := by rw [h2, hn, h]; ring
    omega
  · have : 2 * (n * (n + 1) / 2) = 3 * ((3 * q + 2) * (q + 1)) := by rw [h2, hn, h]; ring
    omega

/-- Vanishing result `\eqref{1_t_3n2}`: $MO(1, t; 3N + 2) = 0$ for all $t, N \ge 0$. -/
theorem macMahonCoeff_one_three_mul_add_two (t N : ℕ) : macMahonCoeff 1 t (3 * N + 2) = 0 := by
  rw [macMahonCoeff_one_eq_sum]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp; have hm := tri_mod_three_of_div p.2
  rcases show p.2 % 3 = 0 ∨ p.2 % 3 = 1 ∨ p.2 % 3 = 2 by omega with h | h | h <;> omega

/-- Congruence `\eqref{1_3_3n1}`: $MO(1, 3; 3N + 1) \equiv 0 \pmod{3}$ for all $N \ge 0$. -/
theorem macMahonCoeff_one_three_three_mul_add_one (N : ℕ) :
    macMahonCoeff 1 3 (3 * N + 1) ≡ 0 [ZMOD 3] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_; rw [Finset.mem_filter] at hp
  have hm := tri_mod_three_of_div p.2
  have hp2 : p.2 % 3 = 1 := by
    rcases show p.2 % 3 = 0 ∨ p.2 % 3 = 1 ∨ p.2 % 3 = 2 by omega with h | h | h <;> omega
  refine dvd_mul_of_dvd_right ?_ _; rw [show p.2 = 3 * (p.2 / 3) + 1 by omega]
  exact three_dvd_macMahonC_one_three_mul_add_one 3 (p.2 / 3) (by decide)

end SectionTwoCaseOne

end Papers.arxiv_2411_11404
