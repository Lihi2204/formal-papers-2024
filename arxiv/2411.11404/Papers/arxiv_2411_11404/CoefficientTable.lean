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

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# MacMahon-Type Divisor-Sum Generating Functions and Coefficient Tables

Formalization of the MacMahon-type generalized sum-of-divisors generating functions
$U_t(a, q) = \sum_{1 \le n_1 < \cdots < n_t} \prod_{k=1}^t q^{n_k}/(1 + a q^{n_k} + q^{2 n_k})$
and their coefficient sequences $MO(a, t; n)$ and $c_n(a, t)$ for $a \in \{1, -1, 2, -2, 0\}$.

## Main declarations

* `Papers.arxiv_2411_11404.invOfUnit_one_sub_X_pow`,
  `Papers.arxiv_2411_11404.invOfUnit_one_add_X_pow`:
  negative binomial power-series expansions $(1 \mp X)^{-(k + 1)}$.
* `Papers.arxiv_2411_11404.macMahonTerm`, `Papers.arxiv_2411_11404.macMahonSeries`,
  `Papers.arxiv_2411_11404.macMahonCoeff`:
  definition of $U_t(a, q)$ and its coefficients $MO(a, t; n)$, with `hasSum_macMahonSeries`,
  `tsum_macMahonSeries`, `map_macMahonSeries`, `macMahonSeries_zero`, and
  `coeff_macMahonSeries_neg_two_one` ($MO(-2, 1; n) = \sigma(n)$ for $n \ge 1$).
* `Papers.arxiv_2411_11404.macMahonSeries_zmod_two_neg_one`,
  `Papers.arxiv_2411_11404.macMahonSeries_zmod_two_neg_two`,
  `Papers.arxiv_2411_11404.macMahonSeries_zmod_two_zero`,
  `Papers.arxiv_2411_11404.macMahonCoeff_neg_one_modEq_one`,
  `Papers.arxiv_2411_11404.macMahonCoeff_neg_two_modEq_zero`,
  `Papers.arxiv_2411_11404.macMahonCoeff_zero_modEq_two`,
  `Papers.arxiv_2411_11404.macMahonSeries_zmod_three_neg_one`,
  `Papers.arxiv_2411_11404.macMahonSeries_zmod_three_one`,
  `Papers.arxiv_2411_11404.macMahonCoeff_neg_one_modEq_two`,
  `Papers.arxiv_2411_11404.macMahonCoeff_one_modEq_neg_two`:
  congruences modulo $2$ and $3$ across parameters $a$.
* `Papers.arxiv_2411_11404.macMahonC`, `Papers.arxiv_2411_11404.macMahonCSeries`,
  `Papers.arxiv_2411_11404.hasSum_macMahonCSeries`,
  `Papers.arxiv_2411_11404.tsum_macMahonCSeries`:
  the polynomial-expansion coefficients $c_n(a, t)$ and triangular generating series
  $\sum_{n \ge 0} c_n(a, t) q^{n(n+1)/2}$.
* `Papers.arxiv_2411_11404.macMahonC_two`,
  `Papers.arxiv_2411_11404.macMahonC_neg_two_eq_choose_add_choose`,
  `Papers.arxiv_2411_11404.mul_macMahonC_neg_two`,
  `Papers.arxiv_2411_11404.macMahonC_neg_two_eq_div`,
  `Papers.arxiv_2411_11404.macMahonC_neg_two`,
  `Papers.arxiv_2411_11404.macMahonC_zero`, `Papers.arxiv_2411_11404.macMahonC_sub_two`,
  `Papers.arxiv_2411_11404.macMahonC_one`, `Papers.arxiv_2411_11404.macMahonC_one_eq_sum_range`,
  `Papers.arxiv_2411_11404.macMahonC_one_eq_sum_div`,
  `Papers.arxiv_2411_11404.macMahonC_neg_one`,
  `Papers.arxiv_2411_11404.macMahonC_neg_one_eq_sum_range`,
  `Papers.arxiv_2411_11404.macMahonC_neg_one_eq_sum_div`:
  closed-form table formulas for $c_n(a, t)$ at $a \in \{2, -2, 0, u - 2, 1, -1\}$.

## Source correspondence

Corresponds to Sections 1–2 of `main.tex` (`arXiv:2411.11404`):

* Section 1 (`\label{defofU}`, table of $c_n(a, t)$): `macMahonTerm`,
  `macMahonSeries`, `macMahonCoeff`, `coeff_macMahonSeries_neg_two_one`, `macMahonC`,
  `macMahonCSeries`, and all five table evaluations (`macMahonC_one`, `macMahonC_neg_one`,
  `macMahonC_two`, `macMahonC_neg_two`, `macMahonC_zero`).
* Section 2: parity and modulo-$3$ equivalences.

## Formalization Notes

None in this module (the Section 6 modulus discrepancies are documented in
`Papers/arxiv_2411_11404/CoefficientCongruences.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2411_11404

open PowerSeries

section Helpers

private lemma invOfUnit_eq_of_mul_eq_one {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hcc : constantCoeff f = 1) (hfg : f * g = 1) : invOfUnit f 1 = g := by
  have h1 : invOfUnit f 1 * f = 1 := invOfUnit_mul f 1 (by simpa using hcc)
  calc
    invOfUnit f 1 = invOfUnit f 1 * (f * g) := by rw [hfg, mul_one]
    _ = (invOfUnit f 1 * f) * g := by rw [mul_assoc]
    _ = g := by rw [h1, one_mul]

private lemma invOfUnit_pow {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hcc : constantCoeff f = 1) (k : ℕ) : invOfUnit (f ^ k) 1 = (invOfUnit f 1) ^ k := by
  refine invOfUnit_eq_of_mul_eq_one (by rw [map_pow, hcc, one_pow]) ?_
  rw [← mul_pow, mul_invOfUnit f 1 (by simpa using hcc), one_pow]

private lemma map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hcc : constantCoeff f = 1) :
    PowerSeries.map φ (invOfUnit f 1) = invOfUnit (PowerSeries.map φ f) 1 := by
  have hcc' : constantCoeff (PowerSeries.map φ f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hcc,
      map_one]
  refine (invOfUnit_eq_of_mul_eq_one hcc' ?_).symm
  rw [← map_mul, mul_invOfUnit f 1 (by simpa using hcc), map_one]

private lemma constantCoeff_quad {R : Type*} [CommRing R] (a : R) {m : ℕ} (hm : m ≠ 0) :
    constantCoeff (1 + C a * (X : R⟦X⟧) ^ m + X ^ (2 * m)) = 1 := by
  have h2m : 2 * m ≠ 0 := by omega
  simp [hm, h2m]

private lemma intCast_negOnePow_smul {R : Type*} [CommRing R] (z : ℤ) (x : R) :
    Int.negOnePow z • x = ((Int.negOnePow z : ℤ) : R) * x := by
  rw [Units.smul_def, zsmul_eq_mul]

end Helpers

section NegativeBinomialSeries

variable (R : Type*) [CommRing R]

/-- The power series inverse $(1 - X)^{-(k + 1)} = \sum_{n \ge 0} \binom{n + k}{k} X^n$ over any
commutative ring `R`. -/
theorem invOfUnit_one_sub_X_pow (k : ℕ) :
    invOfUnit ((1 - (X : R⟦X⟧)) ^ (k + 1)) 1 =
      PowerSeries.mk fun n ↦ (Nat.choose (n + k) k : R) := by
  have hmul : ∀ m : ℕ, (1 - (X : R⟦X⟧)) ^ (m + 1) *
      PowerSeries.mk (fun n ↦ (Nat.choose (n + m) m : R)) = 1 := by
    intro m
    induction m with
    | zero =>
      have hmk : (PowerSeries.mk fun n ↦ (Nat.choose (n + 0) 0 : R)) = PowerSeries.mk 1 := by
        ext n; simp
      rw [zero_add, pow_one, hmk, mul_comm, mk_one_mul_one_sub_eq_one]
    | succ m ih =>
      have hstep :
          (1 - (X : R⟦X⟧)) * PowerSeries.mk (fun n ↦ (Nat.choose (n + (m + 1)) (m + 1) : R)) =
            PowerSeries.mk (fun n ↦ (Nat.choose (n + m) m : R)) := by
        ext (_ | n)
        · simp [sub_mul]
        · simp only [sub_mul, one_mul, map_sub, coeff_mk, coeff_succ_X_mul]
          have hnat : Nat.choose (n + 1 + (m + 1)) (m + 1) =
              Nat.choose (n + (m + 1)) m + Nat.choose (n + (m + 1)) (m + 1) := by
            rw [show n + 1 + (m + 1) = n + (m + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
          have hcast : (Nat.choose (n + 1 + (m + 1)) (m + 1) : R) =
              (Nat.choose (n + (m + 1)) m : R) + (Nat.choose (n + (m + 1)) (m + 1) : R) := by
            rw [hnat, Nat.cast_add]
          rw [hcast, add_sub_cancel_right, show n + (m + 1) = n + 1 + m by omega]
      calc
        (1 - (X : R⟦X⟧)) ^ (m + 2) *
            PowerSeries.mk (fun n ↦ (Nat.choose (n + (m + 1)) (m + 1) : R))
          = (1 - (X : R⟦X⟧)) ^ (m + 1) *
              ((1 - X) * PowerSeries.mk (fun n ↦ (Nat.choose (n + (m + 1)) (m + 1) : R))) := by
              rw [pow_succ, mul_assoc]
        _ = 1 := by rw [hstep, ih]
  exact invOfUnit_eq_of_mul_eq_one (by simp) (hmul k)

/-- The power series inverse $(1 + X)^{-(k + 1)} = \sum_{n \ge 0} (-1)^n \binom{n + k}{k} X^n$ over
any commutative ring `R`. -/
theorem invOfUnit_one_add_X_pow (k : ℕ) :
    invOfUnit ((1 + (X : R⟦X⟧)) ^ (k + 1)) 1 =
      PowerSeries.mk fun n ↦ (-1 : R) ^ n * (Nat.choose (n + k) k : R) := by
  have hmul : (1 + (X : R⟦X⟧)) ^ (k + 1) *
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * (Nat.choose (n + k) k : R)) = 1 := by
    have hres := congrArg (rescale (-1 : R)) (mul_invOfUnit ((1 - (X : R⟦X⟧)) ^ (k + 1)) 1
      (by simp))
    rw [map_mul, map_one, map_pow, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add,
      invOfUnit_one_sub_X_pow] at hres
    simpa [rescale_mk] using hres
  exact invOfUnit_eq_of_mul_eq_one (by simp) hmul

end NegativeBinomialSeries

section MacMahonSeries

/-- The $m$-th summand factor $q^m / (1 + a q^m + q^{2m})$ in $U_t(a, q)$. -/
noncomputable def macMahonTerm {R : Type*} [CommRing R] (a : R) (m : ℕ) : PowerSeries R :=
  X ^ m * invOfUnit (1 + C a * X ^ m + X ^ (2 * m)) 1

lemma macMahonTerm_def {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    macMahonTerm a m = X ^ m * invOfUnit (1 + C a * X ^ m + X ^ (2 * m)) 1 := rfl

lemma map_macMahonTerm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) {m : ℕ}
    (hm : 1 ≤ m) : PowerSeries.map φ (macMahonTerm a m) = macMahonTerm (φ a) m := by
  rw [macMahonTerm_def, macMahonTerm_def, map_mul, map_pow, map_X,
    map_invOfUnit φ (constantCoeff_quad a (by omega))]
  simp only [map_add, map_one, map_mul, map_C, map_pow, map_X]

private lemma X_pow_dvd_macMahonTerm {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    (X : R⟦X⟧) ^ m ∣ macMahonTerm a m := ⟨_, rfl⟩

/-- The MacMahon-type generalized sum-of-divisors generating series
$U_t(a, q) = \sum_{1 \le n_1 < \cdots < n_t} \prod_{k=1}^t q^{n_k}/(1 + a q^{n_k} + q^{2 n_k})$. -/
noncomputable def macMahonSeries (R : Type*) [CommRing R] (a : R) (t : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    ∑ s ∈ (Finset.Icc 1 n).powersetCard t, (∏ m ∈ s, macMahonTerm a m).coeff n

lemma macMahonSeries_def (R : Type*) [CommRing R] (a : R) (t : ℕ) :
    macMahonSeries R a t = PowerSeries.mk fun n ↦
      ∑ s ∈ (Finset.Icc 1 n).powersetCard t, (∏ m ∈ s, macMahonTerm a m).coeff n := rfl

@[simp, grind =]
lemma coeff_macMahonSeries (R : Type*) [CommRing R] (a : R) (t n : ℕ) :
    (macMahonSeries R a t).coeff n =
      ∑ s ∈ (Finset.Icc 1 n).powersetCard t, (∏ m ∈ s, macMahonTerm a m).coeff n :=
  coeff_mk n _

/-- The coefficient $MO(a, t; n) = [q^n] U_t(a, q)$ over $\mathbb{Z}$. -/
noncomputable def macMahonCoeff (a : ℤ) (t n : ℕ) : ℤ :=
  (macMahonSeries ℤ a t).coeff n

lemma macMahonCoeff_def (a : ℤ) (t n : ℕ) :
    macMahonCoeff a t n = (macMahonSeries ℤ a t).coeff n := rfl

/-- Ring homomorphisms commute with `macMahonSeries`. -/
theorem map_macMahonSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R)
    (t : ℕ) : PowerSeries.map φ (macMahonSeries R a t) = macMahonSeries S (φ a) t := by
  ext n
  rw [coeff_map, coeff_macMahonSeries, coeff_macMahonSeries, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← coeff_map, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hmem := (Finset.mem_powersetCard.mp hs).1 hm
  exact map_macMahonTerm φ a (Finset.mem_Icc.mp hmem).1

@[simp, grind =]
theorem macMahonSeries_zero (R : Type*) [CommRing R] (a : R) :
    macMahonSeries R a 0 = 1 := by
  ext n
  rw [coeff_macMahonSeries, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
    coeff_one]

section TopologicalU

open scoped PowerSeries.WithPiTopology

private def pnatSuccEmb : ℕ ↪ ℕ+ where
  toFun := Nat.succPNat
  inj' _ _ h := Nat.succ_inj.mp (congrArg PNat.val h)

private def pnatValEmb : ℕ+ ↪ ℕ where
  toFun := PNat.val
  inj' := PNat.coe_injective

/-- Coefficientwise convergence of $\sum_{1 \le n_1 < \cdots < n_t} \prod_{k=1}^t q^{n_k}/
(1 + a q^{n_k} + q^{2 n_k})$ to `macMahonSeries R a t` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_macMahonSeries {R : Type*} [CommRing R] [TopologicalSpace R] (a : R) (t : ℕ) :
    HasSum (fun s : {s : Finset ℕ+ // s.card = t} ↦ ∏ m ∈ s.1, macMahonTerm a (m : ℕ))
      (macMahonSeries R a t) := by
  classical
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let An : Finset ℕ+ := (Finset.range n).map pnatSuccEmb
  let Fn : Finset {s : Finset ℕ+ // s.card = t} :=
    (An.powersetCard t).subtype (fun s ↦ s.card = t)
  have hzero : ∀ s : {s : Finset ℕ+ // s.card = t}, s ∉ Fn →
      (∏ m ∈ s.1, macMahonTerm a (m : ℕ)).coeff n = 0 := by
    intro s hs
    have hnot : ¬ s.1 ⊆ An := by
      intro hsub
      exact hs (Finset.mem_subtype.mpr (Finset.mem_powersetCard.mpr ⟨hsub, s.2⟩))
    obtain ⟨m₀, hm₀, hm₀not⟩ := Finset.not_subset.mp hnot
    have hlt : n < (m₀ : ℕ) := by
      by_contra hle
      have hle' : (m₀ : ℕ) ≤ n := Nat.le_of_not_lt hle
      have hm₀_pos : 0 < (m₀ : ℕ) := m₀.pos
      apply hm₀not
      refine Finset.mem_map.mpr ⟨(m₀ : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply PNat.eq
      change ((m₀ : ℕ) - 1) + 1 = (m₀ : ℕ)
      omega
    have hsum_le : n + 1 ≤ ∑ m ∈ s.1, (m : ℕ) :=
      (Nat.succ_le_of_lt hlt).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₀)
    have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣ ∏ m ∈ s.1, macMahonTerm a (m : ℕ) := by
      refine (pow_dvd_pow (X : R⟦X⟧) hsum_le).trans ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun m _ ↦ X_pow_dvd_macMahonTerm a (m : ℕ)
    exact X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  have hsum : ∑ s ∈ Fn, (∏ m ∈ s.1, macMahonTerm a (m : ℕ)).coeff n =
      (macMahonSeries R a t).coeff n := by
    rw [coeff_macMahonSeries]
    refine Finset.sum_nbij (fun s ↦ s.1.map pnatValEmb) ?_ ?_ ?_ ?_
    · intro s hs
      have hs' := Finset.mem_powersetCard.mp (Finset.mem_subtype.mp hs)
      refine Finset.mem_powersetCard.mpr ⟨fun k hk ↦ ?_, by rw [Finset.card_map, hs'.2]⟩
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨r, hr, hr_eq⟩ := Finset.mem_map.mp (hs'.1 hm)
      have hmval : (m : ℕ) = r + 1 := congrArg PNat.val hr_eq.symm
      rw [Finset.mem_Icc]
      change 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ n
      exact ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩
    · intro a _ b _ h
      exact Subtype.ext (Finset.map_injective pnatValEmb h)
    · intro u hu
      have hu' := Finset.mem_powersetCard.mp hu
      let s0 : Finset ℕ+ := u.preimage PNat.val PNat.coe_injective.injOn
      have hmap : s0.map pnatValEmb = u := by
        ext k
        simp only [Finset.mem_map, s0, Finset.mem_preimage, pnatValEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨m, hm, rfl⟩; exact hm
        · intro hk
          have hk1 := (Finset.mem_Icc.mp (hu'.1 hk)).1
          exact ⟨⟨k, hk1⟩, hk, rfl⟩
      have hcard : s0.card = t := by
        rw [← Finset.card_map pnatValEmb, hmap, hu'.2]
      have hsub : s0 ⊆ An := by
        intro m hm
        have hmu : (m : ℕ) ∈ u := Finset.mem_preimage.mp hm
        have hm_icc := Finset.mem_Icc.mp (hu'.1 hmu)
        refine Finset.mem_map.mpr ⟨(m : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
        apply PNat.eq
        change ((m : ℕ) - 1) + 1 = (m : ℕ)
        omega
      refine ⟨⟨s0, hcard⟩, Finset.mem_subtype.mpr (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩),
        hmap⟩
    · intro s _
      rw [Finset.prod_map]
      rfl
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- `tsum` evaluation of `macMahonSeries` over Hausdorff topological rings. -/
theorem tsum_macMahonSeries {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R) (t : ℕ) :
    (∑' s : {s : Finset ℕ+ // s.card = t}, ∏ m ∈ s.1, macMahonTerm a (m : ℕ)) =
      macMahonSeries R a t :=
  (hasSum_macMahonSeries a t).tsum_eq

end TopologicalU

/-- The first MacMahon series at $a = -2$ is the divisor-sum generating function:
$MO(-2, 1; n) = \sigma(n)$ for $n \ge 1$ and $MO(-2, 1; 0) = 0$. -/
theorem coeff_macMahonSeries_neg_two_one (n : ℕ) :
    macMahonCoeff (-2) 1 n = if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : ℤ) := by
  rw [macMahonCoeff_def, coeff_macMahonSeries]
  simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
    Finset.prod_singleton]
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      (macMahonTerm (-2 : ℤ) m).coeff n = if m ∣ n then ((n / m : ℕ) : ℤ) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hm0 : m ≠ 0 := by omega
    have hpoly : (1 + C (-2 : ℤ) * (X : ℤ⟦X⟧) ^ m + X ^ (2 * m)) = (1 - X ^ m) ^ 2 := by
      rw [show (2 * m) = m + m by omega, pow_add, map_neg, map_ofNat]
      ring
    have hinv_one : invOfUnit ((1 - (X : ℤ⟦X⟧) ^ m) ^ 2) 1 =
        expand m hm0 (PowerSeries.mk fun k ↦ (k + 1 : ℤ)) := by
      refine invOfUnit_eq_of_mul_eq_one (by simp [hm0]) ?_
      have hmk : (PowerSeries.mk fun k ↦ (k + 1 : ℤ)) =
          invOfUnit ((1 - (X : ℤ⟦X⟧)) ^ (1 + 1)) 1 := by
        rw [invOfUnit_one_sub_X_pow]
        ext k
        simp
      have h1 : (1 - (X : ℤ⟦X⟧)) ^ 2 * PowerSeries.mk (fun k ↦ (k + 1 : ℤ)) = 1 := by
        rw [hmk]
        exact mul_invOfUnit _ 1 (by simp)
      have h2 := congrArg (expand m hm0) h1
      simpa [map_mul, map_pow, map_sub, map_one, expand_X] using h2
    rw [macMahonTerm_def, hpoly, hinv_one, coeff_X_pow_mul', ite_eq_left hmn, coeff_expand]
    by_cases h1 : m ∣ n - m <;> by_cases h2 : m ∣ n
    · rw [ite_eq_left h1, ite_eq_left h2]
      obtain ⟨q, hq⟩ := h1
      have hdiv : n = m * (q + 1) := by rw [Nat.mul_add, mul_one, ← hq, Nat.sub_add_cancel hmn]
      rw [hq, Nat.mul_div_cancel_left _ (by omega), coeff_mk, hdiv,
        Nat.mul_div_cancel_left _ (by omega)]
      push_cast
      ring
    · exfalso
      apply h2
      obtain ⟨q, hq⟩ := h1
      exact ⟨q + 1, by rw [Nat.mul_add, mul_one, ← hq, Nat.sub_add_cancel hmn]⟩
    · exfalso
      apply h1
      obtain ⟨q, rfl⟩ := h2
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmn; omega
      exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
    · rw [ite_eq_right h1, ite_eq_right h2]
  rw [Finset.sum_congr rfl hterm]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ite_eq_right hn0]
    have hfilter : (Finset.Icc 1 n).filter (· ∣ n) = n.divisors := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, ne_eq, hn0, not_false_eq_true,
        and_true]
      constructor
      · rintro ⟨_, hd⟩; exact hd
      · intro hd
        exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, hn0⟩),
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd⟩, hd⟩
    rw [← Finset.sum_filter, hfilter, ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum]
    simp

private lemma macMahonCoeff_modEq_of_cast_eq {a b : ℤ} {p : ℕ}
    (h : (a : ZMod p) = (b : ZMod p)) (t n : ℕ) :
    macMahonCoeff a t n ≡ macMahonCoeff b t n [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, macMahonCoeff_def, macMahonCoeff_def]
  have h1 := congrArg (coeff n) (map_macMahonSeries (Int.castRingHom (ZMod p)) a t)
  have h2 := congrArg (coeff n) (map_macMahonSeries (Int.castRingHom (ZMod p)) b t)
  simp only [coeff_map, Int.coe_castRingHom] at h1 h2
  rw [h1, h2, h]

/-- Parity equivalence $U_t(-1, q) \equiv U_t(1, q) \pmod 2$. -/
theorem macMahonSeries_zmod_two_neg_one (t : ℕ) :
    macMahonSeries (ZMod 2) (-1) t = macMahonSeries (ZMod 2) 1 t := by
  rw [show (-1 : ZMod 2) = 1 by decide]

/-- Parity equivalence $U_t(-2, q) \equiv U_t(0, q) \pmod 2$. -/
theorem macMahonSeries_zmod_two_neg_two (t : ℕ) :
    macMahonSeries (ZMod 2) (-2) t = macMahonSeries (ZMod 2) 0 t := by
  rw [show (-2 : ZMod 2) = 0 by decide]

/-- Parity equivalence $U_t(0, q) \equiv U_t(2, q) \pmod 2$. -/
theorem macMahonSeries_zmod_two_zero (t : ℕ) :
    macMahonSeries (ZMod 2) 0 t = macMahonSeries (ZMod 2) 2 t := by
  rw [show (0 : ZMod 2) = 2 by decide]

/-- Coefficient parity congruence $MO(-1, t; n) \equiv MO(1, t; n) \pmod 2$. -/
theorem macMahonCoeff_neg_one_modEq_one (t n : ℕ) :
    macMahonCoeff (-1) t n ≡ macMahonCoeff 1 t n [ZMOD 2] :=
  macMahonCoeff_modEq_of_cast_eq (by decide) t n

/-- Coefficient parity congruence $MO(-2, t; n) \equiv MO(0, t; n) \pmod 2$. -/
theorem macMahonCoeff_neg_two_modEq_zero (t n : ℕ) :
    macMahonCoeff (-2) t n ≡ macMahonCoeff 0 t n [ZMOD 2] :=
  macMahonCoeff_modEq_of_cast_eq (by decide) t n

/-- Coefficient parity congruence $MO(0, t; n) \equiv MO(2, t; n) \pmod 2$. -/
theorem macMahonCoeff_zero_modEq_two (t n : ℕ) :
    macMahonCoeff 0 t n ≡ macMahonCoeff 2 t n [ZMOD 2] :=
  macMahonCoeff_modEq_of_cast_eq (by decide) t n

/-- Modulo-$3$ equivalence $U_t(-1, q) \equiv U_t(2, q) \pmod 3$. -/
theorem macMahonSeries_zmod_three_neg_one (t : ℕ) :
    macMahonSeries (ZMod 3) (-1) t = macMahonSeries (ZMod 3) 2 t := by
  rw [show (-1 : ZMod 3) = 2 by decide]

/-- Modulo-$3$ equivalence $U_t(1, q) \equiv U_t(-2, q) \pmod 3$. -/
theorem macMahonSeries_zmod_three_one (t : ℕ) :
    macMahonSeries (ZMod 3) 1 t = macMahonSeries (ZMod 3) (-2) t := by
  rw [show (1 : ZMod 3) = -2 by decide]

/-- Coefficient modulo-$3$ congruence $MO(-1, t; n) \equiv MO(2, t; n) \pmod 3$. -/
theorem macMahonCoeff_neg_one_modEq_two (t n : ℕ) :
    macMahonCoeff (-1) t n ≡ macMahonCoeff 2 t n [ZMOD 3] :=
  macMahonCoeff_modEq_of_cast_eq (by decide) t n

/-- Coefficient modulo-$3$ congruence $MO(1, t; n) \equiv MO(-2, t; n) \pmod 3$. -/
theorem macMahonCoeff_one_modEq_neg_two (t n : ℕ) :
    macMahonCoeff 1 t n ≡ macMahonCoeff (-2) t n [ZMOD 3] :=
  macMahonCoeff_modEq_of_cast_eq (by decide) t n

end MacMahonSeries

section MacMahonCDef

/-- The coefficient $c_n(a, t) = (-1)^{n - t} [z^n] \frac{z^t (1 + z)}{(1 + a z + z^2)^{t + 1}}$. -/
noncomputable def macMahonC {R : Type*} [CommRing R] (a : R) (t n : ℕ) : R :=
  Int.negOnePow ((n : ℤ) - t) •
    ((X : R⟦X⟧) ^ t * (1 + X) * invOfUnit ((1 + C a * X + X ^ 2) ^ (t + 1)) 1).coeff n

lemma macMahonC_def {R : Type*} [CommRing R] (a : R) (t n : ℕ) :
    macMahonC a t n = Int.negOnePow ((n : ℤ) - t) •
      ((X : R⟦X⟧) ^ t * (1 + X) * invOfUnit ((1 + C a * X + X ^ 2) ^ (t + 1)) 1).coeff n := rfl

/-- Ring homomorphisms commute with `macMahonC`. -/
theorem map_macMahonC {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) (t n : ℕ) :
    φ (macMahonC a t n) = macMahonC (φ a) t n := by
  have hcc : constantCoeff ((1 + C a * (X : R⟦X⟧) + X ^ 2) ^ (t + 1)) = 1 := by simp
  rw [macMahonC_def, macMahonC_def, intCast_negOnePow_smul, intCast_negOnePow_smul, map_mul,
    map_intCast, ← coeff_map]
  congr 2; simp only [map_mul, map_pow, map_add, map_one, map_C, map_X, map_invOfUnit φ hcc]

/-- Vanishing of $c_n(a, t)$ for $n < t$. -/
theorem macMahonC_eq_zero_of_lt {R : Type*} [CommRing R] (a : R) {t n : ℕ} (h : n < t) :
    macMahonC a t n = 0 := by
  rw [macMahonC_def, mul_assoc, coeff_X_pow_mul']; simp [not_le.mpr h]
/-- Diagonal value $c_t(a, t) = 1$ over any commutative ring. -/
theorem macMahonC_self {R : Type*} [CommRing R] (a : R) (t : ℕ) : macMahonC a t t = 1 := by
  rw [macMahonC_def, sub_self, Int.negOnePow_zero, one_smul, mul_assoc, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, tsub_self, coeff_zero_eq_constantCoeff_apply, map_mul,
    map_add, map_one, constantCoeff_X, add_zero, one_mul, constantCoeff_invOfUnit, inv_one,
    Units.val_one]
/-- The triangular generating series $\sum_{n \ge 0} c_n(a, t) q^{n(n+1)/2}$. -/
noncomputable def macMahonCSeries (R : Type*) [CommRing R] (a : R) (t : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    let k := (Nat.sqrt (8 * n + 1) - 1) / 2
    if k * (k + 1) / 2 = n then macMahonC a t k else 0

lemma macMahonCSeries_def (R : Type*) [CommRing R] (a : R) (t : ℕ) :
    macMahonCSeries R a t = PowerSeries.mk fun n ↦
      let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then macMahonC a t k else 0 := rfl

lemma coeff_macMahonCSeries (R : Type*) [CommRing R] (a : R) (t n : ℕ) :
    (macMahonCSeries R a t).coeff n =
      let k := (Nat.sqrt (8 * n + 1) - 1) / 2
      if k * (k + 1) / 2 = n then macMahonC a t k else 0 :=
  coeff_mk n _

private lemma two_mul_tri_nat (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma sqrt_tri_eq (m : ℕ) : (Nat.sqrt (8 * (m * (m + 1) / 2) + 1) - 1) / 2 = m := by
  have h8 : 8 * (m * (m + 1) / 2) + 1 = (2 * m + 1) * (2 * m + 1) := by
    have := two_mul_tri_nat m
    linarith
  rw [h8, Nat.sqrt_eq]
  omega

private lemma tri_injective : Function.Injective fun m : ℕ ↦ m * (m + 1) / 2 := by
  intro a b hab
  have ha := two_mul_tri_nat a
  have hb := two_mul_tri_nat b
  nlinarith

@[simp, grind =]
lemma coeff_macMahonCSeries_tri (R : Type*) [CommRing R] (a : R) (t m : ℕ) :
    (macMahonCSeries R a t).coeff (m * (m + 1) / 2) = macMahonC a t m := by
  rw [coeff_macMahonCSeries]
  dsimp only
  rw [sqrt_tri_eq]
  simp

lemma coeff_macMahonCSeries_eq_ite_exists (R : Type*) [CommRing R]
    [DecidablePred fun n : ℕ ↦ ∃ m, m * (m + 1) / 2 = n] (a : R) (t n : ℕ) :
    (macMahonCSeries R a t).coeff n =
      if ∃ m, m * (m + 1) / 2 = n then macMahonC a t ((Nat.sqrt (8 * n + 1) - 1) / 2) else 0 := by
  rw [coeff_macMahonCSeries]
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨_, h1⟩ h2
  · obtain ⟨m, hm⟩ := h2
    rw [← hm, sqrt_tri_eq] at h1
    exact absurd rfl h1
  · rfl

/-- Ring homomorphisms commute with `macMahonCSeries`. -/
theorem map_macMahonCSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R)
    (t : ℕ) : PowerSeries.map φ (macMahonCSeries R a t) = macMahonCSeries S (φ a) t := by
  ext n
  rw [coeff_map, coeff_macMahonCSeries, coeff_macMahonCSeries]
  dsimp only
  split_ifs <;> simp [map_macMahonC]

section TopologicalC

open scoped PowerSeries.WithPiTopology

/-- Series convergence of $\sum_{m \ge 0} c_m(a, t) q^{m(m+1)/2}$ to `macMahonCSeries R a t` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_macMahonCSeries {R : Type*} [CommRing R] [TopologicalSpace R] (a : R) (t : ℕ) :
    HasSum (fun m : ℕ ↦ C (macMahonC a t m) * (X : R⟦X⟧) ^ (m * (m + 1) / 2))
      (macMahonCSeries R a t) := by
  have hmain : HasSum ((fun n ↦ C ((macMahonCSeries R a t).coeff n) * (X : R⟦X⟧) ^ n) ∘
      (fun m : ℕ ↦ m * (m + 1) / 2)) (macMahonCSeries R a t) := by
    rw [tri_injective.hasSum_iff fun n hn ↦ by
      have hne : ((Nat.sqrt (8 * n + 1) - 1) / 2) * ((Nat.sqrt (8 * n + 1) - 1) / 2 + 1) / 2 ≠
          n := fun h ↦ hn ⟨_, h⟩
      simp [coeff_macMahonCSeries, hne]]
    simpa [monomial_eq_C_mul_X_pow] using (macMahonCSeries R a t).hasSum_of_monomials_self
  refine hmain.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, coeff_macMahonCSeries_tri]

/-- `tsum` evaluation of `macMahonCSeries` over Hausdorff topological rings. -/
theorem tsum_macMahonCSeries {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R) (t : ℕ) :
    (∑' m : ℕ, C (macMahonC a t m) * (X : R⟦X⟧) ^ (m * (m + 1) / 2)) = macMahonCSeries R a t :=
  (hasSum_macMahonCSeries a t).tsum_eq

end TopologicalC

end MacMahonCDef

section TableFormulas

variable {R : Type*} [CommRing R]

/-- Table evaluation for $a = 2$: $c_n(2, t) = \binom{n + t}{2t}$ over any commutative ring. -/
theorem macMahonC_two (t n : ℕ) : macMahonC (2 : R) t n = (Nat.choose (n + t) (2 * t) : R) := by
  rw [macMahonC_def]
  have hden : (1 + C (2 : R) * (X : R⟦X⟧) + X ^ 2) ^ (t + 1) = (1 + X) ^ (2 * t + 2) := by
    have hsq : 1 + C (2 : R) * (X : R⟦X⟧) + X ^ 2 = (1 + X) ^ 2 := by
      simp only [map_ofNat]
      ring
    rw [hsq, ← pow_mul, show 2 * (t + 1) = 2 * t + 2 by omega]
  have hinv : (1 + (X : R⟦X⟧)) * invOfUnit ((1 + X) ^ (2 * t + 2)) 1 =
      invOfUnit ((1 + X) ^ (2 * t + 1)) 1 := by
    refine (invOfUnit_eq_of_mul_eq_one (by simp) ?_).symm
    calc
      (1 + (X : R⟦X⟧)) ^ (2 * t + 1) * ((1 + X) * invOfUnit ((1 + X) ^ (2 * t + 2)) 1)
        = (1 + X) ^ (2 * t + 2) * invOfUnit ((1 + X) ^ (2 * t + 2)) 1 := by
            rw [← mul_assoc, ← pow_succ]
      _ = 1 := mul_invOfUnit _ 1 (by simp)
  rw [hden, mul_assoc, hinv, invOfUnit_one_add_X_pow, coeff_X_pow_mul']
  split_ifs with htn
  · rw [coeff_mk, intCast_negOnePow_smul]
    have hpow : ((Int.negOnePow ((n : ℤ) - t) : ℤ) : R) = (-1 : R) ^ (n - t) := by
      rw [show (n : ℤ) - t = ((n - t : ℕ) : ℤ) by omega, Int.cast_negOnePow_natCast]
    rw [hpow, ← mul_assoc, ← pow_add, show (n - t) + (n - t) = 2 * (n - t) by omega, pow_mul,
      neg_one_sq, one_pow, one_mul, show n - t + 2 * t = n + t by omega]
  · rw [smul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Table evaluation for $a = -2$: $c_n(-2, t) = (-1)^{n + t} (\binom{n + t + 1}{2t + 1} +
\binom{n + t}{2t + 1})$ over any commutative ring. -/
theorem macMahonC_neg_two_eq_choose_add_choose (t n : ℕ) :
    macMahonC (-2 : R) t n = Int.negOnePow ((n : ℤ) + t) •
      ((Nat.choose (n + t + 1) (2 * t + 1) + Nat.choose (n + t) (2 * t + 1) : ℕ) : R) := by
  rw [macMahonC_def]
  have hsign : Int.negOnePow ((n : ℤ) - t) = Int.negOnePow ((n : ℤ) + t) := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨-t, by ring⟩
  rw [hsign]
  congr 1
  have hden : (1 + C (-2 : R) * (X : R⟦X⟧) + X ^ 2) ^ (t + 1) = (1 - X) ^ (2 * t + 2) := by
    have hsq : 1 + C (-2 : R) * (X : R⟦X⟧) + X ^ 2 = (1 - X) ^ 2 := by
      simp only [map_neg, map_ofNat]
      ring
    rw [hsq, ← pow_mul, show 2 * (t + 1) = 2 * t + 2 by omega]
  have hsplit : (X : R⟦X⟧) ^ t * (1 + X) * invOfUnit ((1 - X) ^ (2 * t + 2)) 1 =
      X ^ t * invOfUnit ((1 - X) ^ (2 * t + 2)) 1 +
        X ^ (t + 1) * invOfUnit ((1 - X) ^ (2 * t + 2)) 1 := by
    rw [pow_succ']
    ring
  rw [hden, hsplit, map_add, invOfUnit_one_sub_X_pow R (2 * t + 1), coeff_X_pow_mul',
    coeff_X_pow_mul']
  rcases lt_trichotomy n t with hlt | rfl | hgt
  · have h1 : ¬ t ≤ n := by omega
    have h2 : ¬ t + 1 ≤ n := by omega
    rw [ite_eq_right h1, ite_eq_right h2, add_zero, Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega), add_zero, Nat.cast_zero]
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), add_zero, tsub_self, coeff_mk, zero_add,
      show n + n + 1 = 2 * n + 1 by omega, Nat.choose_self,
      Nat.choose_eq_zero_of_lt (by omega : n + n < 2 * n + 1), add_zero, Nat.cast_one]
  · have hle1 : t ≤ n := by omega
    have hle2 : t + 1 ≤ n := by omega
    rw [ite_eq_left hle1, ite_eq_left hle2, coeff_mk, coeff_mk,
      show n - t + (2 * t + 1) = n + t + 1 by omega,
      show n - (t + 1) + (2 * t + 1) = n + t by omega, Nat.cast_add]

/-- Binomial identity $(2t + 1)(\binom{n + t + 1}{2t + 1} + \binom{n + t}{2t + 1}) =
(2n + 1)\binom{n + t}{2t}$. -/
theorem two_mul_add_one_mul_choose_add_choose (t n : ℕ) :
    (2 * t + 1) * (Nat.choose (n + t + 1) (2 * t + 1) + Nat.choose (n + t) (2 * t + 1)) =
      (2 * n + 1) * Nat.choose (n + t) (2 * t) := by
  rcases lt_or_ge n t with hlt | hle
  · simp [Nat.choose_eq_zero_of_lt (by omega : n + t + 1 < 2 * t + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + t < 2 * t + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + t < 2 * t)]
  · have h1 : (n + t + 1) * Nat.choose (n + t) (2 * t) =
        Nat.choose (n + t + 1) (2 * t + 1) * (2 * t + 1) :=
      Nat.add_one_mul_choose_eq (n + t) (2 * t)
    have h2 : Nat.choose (n + t) (2 * t + 1) * (2 * t + 1) =
        Nat.choose (n + t) (2 * t) * (n - t) := by
      simpa [show n + t - 2 * t = n - t by omega] using Nat.choose_succ_right_eq (n + t) (2 * t)
    calc
      (2 * t + 1) * (Nat.choose (n + t + 1) (2 * t + 1) + Nat.choose (n + t) (2 * t + 1))
        = Nat.choose (n + t + 1) (2 * t + 1) * (2 * t + 1) +
            Nat.choose (n + t) (2 * t + 1) * (2 * t + 1) := by ring
      _ = (n + t + 1) * Nat.choose (n + t) (2 * t) + Nat.choose (n + t) (2 * t) * (n - t) := by
            rw [h1, h2]
      _ = ((n + t + 1) + (n - t)) * Nat.choose (n + t) (2 * t) := by ring
      _ = (2 * n + 1) * Nat.choose (n + t) (2 * t) := by
            rw [show (n + t + 1) + (n - t) = 2 * n + 1 by omega]

/-- Divisibility $(2t + 1) \mid (2n + 1)\binom{n + t}{2t}$. -/
theorem two_mul_add_one_dvd_mul_choose (t n : ℕ) :
    (2 * t + 1) ∣ (2 * n + 1) * Nat.choose (n + t) (2 * t) :=
  ⟨Nat.choose (n + t + 1) (2 * t + 1) + Nat.choose (n + t) (2 * t + 1),
    (two_mul_add_one_mul_choose_add_choose t n).symm⟩

/-- Cleared-denominator identity for $c_n(-2, t)$ over $\mathbb{Z}$. -/
theorem mul_macMahonC_neg_two (t n : ℕ) :
    (2 * t + 1 : ℤ) * macMahonC (-2 : ℤ) t n =
      Int.negOnePow ((n : ℤ) + t) * ((2 * n + 1 : ℤ) * (Nat.choose (n + t) (2 * t) : ℤ)) := by
  rw [macMahonC_neg_two_eq_choose_add_choose, Units.smul_def, zsmul_eq_mul]
  have hz : ((2 * t + 1 : ℕ) : ℤ) * ((Nat.choose (n + t + 1) (2 * t + 1) +
      Nat.choose (n + t) (2 * t + 1) : ℕ) : ℤ) =
      ((2 * n + 1 : ℕ) : ℤ) * (Nat.choose (n + t) (2 * t) : ℤ) := by
    exact_mod_cast two_mul_add_one_mul_choose_add_choose t n
  push_cast at hz ⊢
  linear_combination (Int.negOnePow ((n : ℤ) + t) : ℤ) * hz

/-- Exact integer division formula for $c_n(-2, t)$. -/
theorem macMahonC_neg_two_eq_div (t n : ℕ) :
    macMahonC (-2 : ℤ) t n = Int.negOnePow ((n : ℤ) + t) *
      (((2 * n + 1) * Nat.choose (n + t) (2 * t) / (2 * t + 1) : ℕ) : ℤ) := by
  rw [macMahonC_neg_two_eq_choose_add_choose, Units.smul_def, zsmul_eq_mul, Int.cast_id,
    ← two_mul_add_one_mul_choose_add_choose t n, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- Sum-of-binomials formula for $c_n(-2, t)$ over $\mathbb{Z}$. -/
theorem macMahonC_neg_two (t n : ℕ) :
    macMahonC (-2 : ℤ) t n = Int.negOnePow ((n : ℤ) + t) *
      ((Nat.choose (n + t + 1) (2 * t + 1) + Nat.choose (n + t) (2 * t + 1) : ℕ) : ℤ) := by
  rw [macMahonC_neg_two_eq_choose_add_choose, Units.smul_def, zsmul_eq_mul, Int.cast_id]

/-- Table evaluation for $a = 0$: $c_n(0, t) = (-1)^{n + \lfloor (n + t)/2 \rfloor}
\binom{\lfloor (n + t)/2 \rfloor}{t}$ over any commutative ring. -/
theorem macMahonC_zero (t n : ℕ) :
    macMahonC (0 : R) t n =
      Int.negOnePow ((n : ℤ) + ((n + t) / 2 : ℕ)) • (Nat.choose ((n + t) / 2) t : R) := by
  rw [macMahonC_def]
  have hden : (1 + C (0 : R) * (X : R⟦X⟧) + X ^ 2) ^ (t + 1) =
      expand 2 (NeZero.ne 2) ((1 + X) ^ (t + 1)) := by
    simp [map_pow, map_add, map_one, expand_X]
  let g : R⟦X⟧ := PowerSeries.mk fun k ↦ (-1 : R) ^ k * (Nat.choose (k + t) t : R)
  have hinv : invOfUnit ((1 + C (0 : R) * (X : R⟦X⟧) + X ^ 2) ^ (t + 1)) 1 =
      expand 2 (NeZero.ne 2) g := by
    rw [hden]
    refine invOfUnit_eq_of_mul_eq_one (by simp) ?_
    rw [show g = invOfUnit ((1 + (X : R⟦X⟧)) ^ (t + 1)) 1 from (invOfUnit_one_add_X_pow R t).symm,
      ← map_mul, mul_invOfUnit _ 1 (by simp), map_one]
  have hsplit : (X : R⟦X⟧) ^ t * (1 + X) * expand 2 (NeZero.ne 2) g =
      X ^ t * expand 2 (NeZero.ne 2) g + X ^ (t + 1) * expand 2 (NeZero.ne 2) g := by
    rw [pow_succ']
    ring
  rw [hinv, hsplit, map_add, coeff_X_pow_mul', coeff_X_pow_mul']
  rcases lt_or_ge n t with hlt | hle
  · have h1 : ¬ t ≤ n := by omega
    have h2 : ¬ t + 1 ≤ n := by omega
    rw [ite_eq_right h1, ite_eq_right h2, add_zero, smul_zero,
      Nat.choose_eq_zero_of_lt (by omega : (n + t) / 2 < t), Nat.cast_zero, smul_zero]
  · rcases Nat.even_or_odd (n - t) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : k = (n - t) / 2 := by omega
      have hnt_div : (n + t) / 2 = k + t := by omega
      have hn_eq : n = 2 * k + t := by omega
      have heven : Even ((n : ℤ) - t) := ⟨k, by omega⟩
      rw [ite_eq_left hle, coeff_expand]
      have hdvd : 2 ∣ n - t := ⟨k, by omega⟩
      rw [ite_eq_left hdvd, ← hk_eq, coeff_mk, hnt_div]
      have h2nd : (if t + 1 ≤ n then
          (expand 2 (NeZero.ne 2) g).coeff (n - (t + 1)) else 0) = 0 := by
        split_ifs with h1
        · rw [coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ n - (t + 1))]
        · rfl
      rw [h2nd, add_zero, Int.negOnePow_even _ heven, one_smul, intCast_negOnePow_smul,
        show (n : ℤ) + (k + t : ℕ) = (k : ℤ) + 2 * (k + t : ℕ) by omega]
      have hsign : (Int.negOnePow ((k : ℤ) + 2 * (k + t : ℕ)) : ℤ) = (-1 : ℤ) ^ k := by
        rw [Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, Int.coe_negOnePow_natCast]
      rw [hsign]; push_cast; rfl
    · have hk1 : t + 1 ≤ n := by omega
      have hdvd1 : ¬ 2 ∣ n - t := by omega
      have hdvd2 : 2 ∣ n - (t + 1) := ⟨k, by omega⟩
      have hnt_div : (n + t) / 2 = k + t := by omega
      have hn_eq : n = 2 * k + 1 + t := by omega
      have hodd : Odd ((n : ℤ) - t) := ⟨k, by omega⟩
      rw [ite_eq_left hle, ite_eq_left hk1, coeff_expand_of_not_dvd _ _ _ hdvd1, zero_add,
        coeff_expand, ite_eq_left hdvd2, show (n - (t + 1)) / 2 = k by omega, coeff_mk, hnt_div,
        Int.negOnePow_odd _ hodd, Units.neg_smul, one_smul, intCast_negOnePow_smul]
      have hsign : (Int.negOnePow ((n : ℤ) + (k + t : ℕ)) : ℤ) = -((-1 : ℤ) ^ k) := by
        have : (n : ℤ) + (k + t : ℕ) = (k + 1 : ℕ) + 2 * (k + t : ℕ) := by omega
        rw [this, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, Int.coe_negOnePow_natCast,
          pow_succ']; ring
      rw [hsign]; push_cast; ring

/-- Unified $u$-expansion for $c_n(u - 2, t)$ over any commutative ring `R`. -/
theorem macMahonC_sub_two (u : R) (t n : ℕ) :
    macMahonC (u - 2 : R) t n =
      ∑ k ∈ Finset.Icc t n, Int.negOnePow ((n : ℤ) + k) •
        (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
          (Nat.choose k t : R) * u ^ (k - t)) := by
  let Z : R⟦X⟧ := invOfUnit ((1 - (X : R⟦X⟧)) ^ 2) 1
  have hZmul : (1 - (X : R⟦X⟧)) ^ 2 * Z = 1 := mul_invOfUnit _ 1 (by simp)
  let Y : R⟦X⟧ := C u * X * Z
  have hYcc : constantCoeff Y = 0 := by simp [Y]
  have hYsub : HasSubst Y := HasSubst.of_constantCoeff_zero' hYcc
  let g : R⟦X⟧ := invOfUnit ((1 + (X : R⟦X⟧)) ^ (t + 1)) 1
  have hg : (1 + (X : R⟦X⟧)) ^ (t + 1) * g = 1 := mul_invOfUnit _ 1 (by simp)
  have hYg : (1 + Y) ^ (t + 1) * (PowerSeries.subst Y g : R⟦X⟧) = 1 := by
    have h1 := congrArg (substAlgHom hYsub) hg
    simp only [map_mul, map_pow, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h1
    exact h1
  have hfactor : 1 + C (u - 2 : R) * (X : R⟦X⟧) + X ^ 2 = (1 - X) ^ 2 * (1 + Y) := by
    calc
      1 + C (u - 2 : R) * (X : R⟦X⟧) + X ^ 2
        = (1 - X) ^ 2 + C u * X := by rw [map_sub, map_ofNat]; ring
      _ = (1 - X) ^ 2 * 1 + C u * X * 1 := by rw [mul_one, mul_one]
      _ = (1 - X) ^ 2 * 1 + C u * X * ((1 - X) ^ 2 * Z) := by rw [hZmul]
      _ = (1 - X) ^ 2 * (1 + Y) := by simp only [Y]; ring
  have hinv_den : invOfUnit ((1 + C (u - 2 : R) * (X : R⟦X⟧) + X ^ 2) ^ (t + 1)) 1 =
      Z ^ (t + 1) * (PowerSeries.subst Y g : R⟦X⟧) := by
    refine invOfUnit_eq_of_mul_eq_one (by simp) ?_
    rw [hfactor, mul_pow]
    calc
      ((1 - (X : R⟦X⟧)) ^ 2) ^ (t + 1) * (1 + Y) ^ (t + 1) *
          (Z ^ (t + 1) * (subst Y g : R⟦X⟧))
        = (((1 - X) ^ 2 * Z) ^ (t + 1)) * ((1 + Y) ^ (t + 1) * (subst Y g : R⟦X⟧)) := by
            rw [mul_pow]; ring
      _ = 1 := by rw [hZmul, hYg, one_pow, mul_one]
  let A : R⟦X⟧ := (X : R⟦X⟧) ^ t * (1 + X) * Z ^ (t + 1)
  have hprod_eq : (X : R⟦X⟧) ^ t * (1 + X) *
      invOfUnit ((1 + C (u - 2 : R) * X + X ^ 2) ^ (t + 1)) 1 =
      A * (PowerSeries.subst Y g : R⟦X⟧) := by
    rw [hinv_den]
    simp only [A, mul_assoc]
  have hcoeff_subst : (A * (PowerSeries.subst Y g : R⟦X⟧)).coeff n =
      ∑ j ∈ Finset.range (n + 1), g.coeff j * (A * Y ^ j).coeff n := by
    rw [coeff_mul]
    have htrunc : ∀ p ∈ Finset.antidiagonal n,
        A.coeff p.1 * PowerSeries.coeff p.2 (PowerSeries.subst Y g : R⟦X⟧) =
          A.coeff p.1 * ∑ j ∈ Finset.range (n + 1), g.coeff j * (Y ^ j).coeff p.2 := by
      intro p hp
      congr 1
      rw [coeff_subst' hYsub]
      refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hj_gt : p.2 < j := by have := Finset.mem_antidiagonal.mp hp; omega
      have hXdvd : (X : R⟦X⟧) ^ (p.2 + 1) ∣ Y ^ j := by
        refine (pow_dvd_pow (X : R⟦X⟧) hj_gt).trans ?_
        rw [show Y ^ j = X ^ j * (C u * Z) ^ j by simp only [Y]; ring]
        exact dvd_mul_right _ _
      have h0 := X_pow_dvd_iff.mp hXdvd p.2 (Nat.lt_succ_self p.2)
      simp only [Function.mem_support, ne_eq, smul_eq_mul] at hj
      exact hj (by rw [h0, mul_zero])
    rw [Finset.sum_congr rfl htrunc]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hterm : ∀ j ∈ Finset.range (n + 1),
      g.coeff j * (A * Y ^ j).coeff n = Int.negOnePow (j : ℤ) •
        ((Nat.choose (j + t) t : R) * u ^ j *
          ((Nat.choose (n + (t + j) + 1) (2 * (t + j) + 1) +
            Nat.choose (n + (t + j)) (2 * (t + j) + 1) : ℕ) : R)) := by
    intro j _
    have hg_j : g.coeff j = (-1 : R) ^ j * (Nat.choose (j + t) t : R) := by
      simp only [g, invOfUnit_one_add_X_pow, coeff_mk]
    have hZ_pow : ∀ m : ℕ, Z ^ m = invOfUnit ((1 - (X : R⟦X⟧)) ^ (2 * m)) 1 := fun m ↦ by
      rw [pow_mul, ← invOfUnit_pow (by simp) m]
    have hAY : A * Y ^ j = C (u ^ j) * ((X : R⟦X⟧) ^ (t + j) * (1 + X) *
        invOfUnit ((1 - X) ^ (2 * (t + j) + 2)) 1) := by
      calc
        A * Y ^ j = (X : R⟦X⟧) ^ t * (1 + X) * Z ^ (t + 1) * (C u * X * Z) ^ j := rfl
        _ = (C u) ^ j * ((X ^ t * X ^ j) * (1 + X) * (Z ^ (t + 1) * Z ^ j)) := by ring
        _ = C (u ^ j) * ((X : R⟦X⟧) ^ (t + j) * (1 + X) *
              invOfUnit ((1 - X) ^ (2 * (t + j) + 2)) 1) := by
            rw [map_pow, ← pow_add, ← pow_add, hZ_pow (t + 1 + j),
              show 2 * (t + 1 + j) = 2 * (t + j) + 2 by omega]
    have hneg2 := macMahonC_neg_two_eq_choose_add_choose (R := R) (t + j) n
    rw [macMahonC_def, show (1 + C (-2 : R) * (X : R⟦X⟧) + X ^ 2) ^ (t + j + 1) =
        (1 - X) ^ (2 * (t + j) + 2) by
          have : 1 + C (-2 : R) * (X : R⟦X⟧) + X ^ 2 = (1 - X) ^ 2 := by
            simp only [map_neg, map_ofNat]; ring
          rw [this, ← pow_mul]; ring_nf] at hneg2
    push_cast at hneg2
    have hcoeff_neg2 :
        ((X : R⟦X⟧) ^ (t + j) * (1 + X) * invOfUnit ((1 - X) ^ (2 * (t + j) + 2)) 1).coeff n =
          (Int.negOnePow ((n : ℤ) - (t + j : ℕ)) * Int.negOnePow ((n : ℤ) + (t + j : ℕ))) •
            ((Nat.choose (n + (t + j) + 1) (2 * (t + j) + 1) +
              Nat.choose (n + (t + j)) (2 * (t + j) + 1) : ℕ) : R) := by
      have hsm := congrArg (fun x ↦ Int.negOnePow ((n : ℤ) - (t + j : ℕ)) • x) hneg2
      have hev : Even (((n : ℤ) - (t + j : ℕ)) + ((n : ℤ) - (↑t + ↑j))) :=
        ⟨(n : ℤ) - t - j, by push_cast; ring⟩
      rw [smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ hev, one_smul] at hsm
      push_cast at hsm; rw [hsm, smul_smul]; push_cast; rfl
    have hsign_cancel :
        Int.negOnePow ((n : ℤ) - (t + j : ℕ)) * Int.negOnePow ((n : ℤ) + (t + j : ℕ)) = 1 := by
      rw [← Int.negOnePow_add, Int.negOnePow_even _ ⟨n, by ring⟩]
    rw [hsign_cancel, one_smul] at hcoeff_neg2
    rw [hg_j, hAY, coeff_C_mul, hcoeff_neg2, intCast_negOnePow_smul, Int.cast_negOnePow_natCast]
    ring
  rw [macMahonC_def, hprod_eq, hcoeff_subst, Finset.sum_congr rfl hterm, Finset.smul_sum]
  rcases lt_or_ge n t with hlt | hle
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : n + (t + j) + 1 < 2 * (t + j) + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + (t + j) < 2 * (t + j) + 1)]
    simp
  · have hsplit :
        Finset.range (n + 1) = Finset.range (n - t + 1) ∪ Finset.Ico (n - t + 1) (n + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (n - t + 1)) (Finset.Ico (n - t + 1) (n + 1)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hzero_tail : ∀ j ∈ Finset.Ico (n - t + 1) (n + 1),
        (Int.negOnePow ((n : ℤ) - t) * Int.negOnePow (j : ℤ)) •
          ((Nat.choose (j + t) t : R) * u ^ j *
            ((Nat.choose (n + (t + j) + 1) (2 * (t + j) + 1) +
              Nat.choose (n + (t + j)) (2 * (t + j) + 1) : ℕ) : R)) = 0 := by
      intro j hj; rw [Finset.mem_Ico] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega : n + (t + j) + 1 < 2 * (t + j) + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + (t + j) < 2 * (t + j) + 1)]
      simp
    simp_rw [smul_smul]
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hzero_tail, add_zero]
    refine Finset.sum_nbij' (fun j ↦ t + j) (fun k ↦ k - t)
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun j _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun j _ ↦ ?_)
    have hsign : Int.negOnePow ((n : ℤ) - t) * Int.negOnePow (j : ℤ) =
        Int.negOnePow ((n : ℤ) + (t + j : ℕ)) := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨-t, by push_cast; ring⟩
    rw [hsign, show t + j - t = j by omega, show j + t = t + j by omega]
    congr 1; ring

/-- Binomial identity $(n + k + 1)(\binom{n + k + 1}{2k + 1} + \binom{n + k}{2k + 1}) =
(2n + 1)\binom{n + k + 1}{2k + 1}$. -/
theorem add_one_mul_choose_add_choose (k n : ℕ) :
    (n + k + 1) * (Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1)) =
      (2 * n + 1) * Nat.choose (n + k + 1) (2 * k + 1) := by
  rcases lt_or_ge n k with hlt | hle
  · simp [Nat.choose_eq_zero_of_lt (by omega : n + k + 1 < 2 * k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + k < 2 * k + 1)]
  · have h := Nat.choose_mul_succ_eq (n + k) (2 * k + 1)
    rw [show n + k + 1 - (2 * k + 1) = n - k by omega] at h
    calc
      (n + k + 1) * (Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1))
        = (n + k + 1) * Nat.choose (n + k + 1) (2 * k + 1) +
            Nat.choose (n + k) (2 * k + 1) * (n + k + 1) := by ring
      _ = ((n + k + 1) + (n - k)) * Nat.choose (n + k + 1) (2 * k + 1) := by rw [h]; ring
      _ = (2 * n + 1) * Nat.choose (n + k + 1) (2 * k + 1) := by
            rw [show (n + k + 1) + (n - k) = 2 * n + 1 by omega]

/-- Divisibility $(n + k + 1) \mid (2n + 1)\binom{n + k + 1}{2k + 1}$. -/
theorem add_one_dvd_mul_choose (k n : ℕ) :
    (n + k + 1) ∣ (2 * n + 1) * Nat.choose (n + k + 1) (2 * k + 1) :=
  ⟨Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1),
    (add_one_mul_choose_add_choose k n).symm⟩

private lemma sum_Icc_choose_eq_range (f : ℕ → R) (t n : ℕ) :
    ∑ k ∈ Finset.Icc t n, f k * (Nat.choose k t : R) =
      ∑ k ∈ Finset.range (n + 1), f k * (Nat.choose k t : R) := by
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    fun k hk hnot ↦ ?_
  have hlt : k < t := by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot; omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- Table evaluation for $a = 1$ (sum over `Finset.Icc t n`) over any commutative ring. -/
theorem macMahonC_one (t n : ℕ) :
    macMahonC (1 : R) t n =
      ∑ k ∈ Finset.Icc t n, Int.negOnePow ((n : ℤ) + k) •
        (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
          (Nat.choose k t : R) * (3 : R) ^ (k - t)) := by
  simpa [show (3 - 2 : R) = 1 by norm_num] using macMahonC_sub_two (3 : R) t n

/-- Table evaluation for $a = 1$ (sum over `0..n`) over any commutative ring. -/
theorem macMahonC_one_eq_sum_range (t n : ℕ) :
    macMahonC (1 : R) t n =
      ∑ k ∈ Finset.range (n + 1), Int.negOnePow ((n : ℤ) + k) •
        (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
          (Nat.choose k t : R) * (3 : R) ^ (k - t)) := by
  rw [macMahonC_one]
  have h1 : ∀ k : ℕ, Int.negOnePow ((n : ℤ) + k) •
      (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
        (Nat.choose k t : R) * (3 : R) ^ (k - t)) =
      (Int.negOnePow ((n : ℤ) + k) •
        (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
          (3 : R) ^ (k - t))) * (Nat.choose k t : R) := fun k ↦ by
    simp only [intCast_negOnePow_smul]; ring
  simp_rw [h1]
  exact sum_Icc_choose_eq_range (R := R) _ t n

/-- Table evaluation for $a = 1$ using the exact integer quotient form over $\mathbb{Z}$. -/
theorem macMahonC_one_eq_sum_div (t n : ℕ) :
    macMahonC (1 : ℤ) t n =
      ∑ k ∈ Finset.range (n + 1), Int.negOnePow ((n : ℤ) + k) *
        ((((2 * n + 1) * Nat.choose (n + k + 1) (2 * k + 1) / (n + k + 1) : ℕ) : ℤ) *
          (Nat.choose k t : ℤ) * (3 : ℤ) ^ (k - t)) := by
  rw [macMahonC_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, ← add_one_mul_choose_add_choose k n,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- Table evaluation for $a = -1$ (sum over `Finset.Icc t n`) over any commutative ring. -/
theorem macMahonC_neg_one (t n : ℕ) :
    macMahonC (-1 : R) t n =
      ∑ k ∈ Finset.Icc t n, Int.negOnePow ((n : ℤ) + k) •
        (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
          (Nat.choose k t : R)) := by
  simpa [show (1 - 2 : R) = -1 by norm_num] using macMahonC_sub_two (1 : R) t n

/-- Table evaluation for $a = -1$ (sum over `0..n`) over any commutative ring. -/
theorem macMahonC_neg_one_eq_sum_range (t n : ℕ) :
    macMahonC (-1 : R) t n =
      ∑ k ∈ Finset.range (n + 1), Int.negOnePow ((n : ℤ) + k) •
        (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
          (Nat.choose k t : R)) := by
  rw [macMahonC_neg_one]
  have h1 : ∀ k : ℕ, Int.negOnePow ((n : ℤ) + k) •
      (((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R) *
        (Nat.choose k t : R)) =
      (Int.negOnePow ((n : ℤ) + k) •
        ((Nat.choose (n + k + 1) (2 * k + 1) + Nat.choose (n + k) (2 * k + 1) : ℕ) : R)) *
        (Nat.choose k t : R) := fun k ↦ by simp only [intCast_negOnePow_smul]; ring
  simp_rw [h1]; exact sum_Icc_choose_eq_range (R := R) _ t n

/-- Table evaluation for $a = -1$ using the exact integer quotient form over $\mathbb{Z}$. -/
theorem macMahonC_neg_one_eq_sum_div (t n : ℕ) :
    macMahonC (-1 : ℤ) t n =
      ∑ k ∈ Finset.range (n + 1), Int.negOnePow ((n : ℤ) + k) *
        ((((2 * n + 1) * Nat.choose (n + k + 1) (2 * k + 1) / (n + k + 1) : ℕ) : ℤ) *
          (Nat.choose k t : ℤ)) := by
  rw [macMahonC_neg_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, ← add_one_mul_choose_add_choose k n,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

end TableFormulas

end Papers.arxiv_2411_11404
