module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Carlson, Brian Hopkins, James A.
   Sellers, "Enumeration modulo 4 of overpartitions wherein only even parts can be overlined",
   arXiv:2411.03077, https://arxiv.org/abs/2411.03077, DOI:
   https://doi.org/10.47443/dml.2024.130. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2411_03077.Defs

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Generating-Function Proof of Enumeration Modulo 4 for Even-Part Overpartitions

Formalization of the prime-power binomial power-series congruence, formal $q$-series manipulations
for $d_2(n)$ under $q \mapsto -q$, the modulo-$4$ pentagonal generating-series congruence, and the
generating-function proof of the modulo-$4$ characterization of $d_2(n)$, proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2411_03077.prime_pow_dvd_one_sub_X_pow_prime_pow_sub`,
  `Papers.arxiv_2411_03077.one_sub_X_pow_prime_pow_zmod`,
  `Papers.arxiv_2411_03077.coeff_one_sub_X_pow_prime_pow_int_modEq`:
  prime-power binomial congruences $(1 - X^k)^{p^\ell} \equiv (1 - X^{pk})^{p^{\ell - 1}}
  \pmod{p^\ell}$ over arbitrary commutative rings, over $\mathbb{Z} / p^\ell \mathbb{Z}$, and
  coefficientwise in $\mathbb{Z}$ for all primes $p$ and positive integers $k, \ell$.
- `Papers.arxiv_2411_03077.hasProd_rescale_neg_one_evenOverpartitionSeries`,
  `rescale_neg_one_evenOverpartitionSeries_mul_expand_two_mul_oddDistincts`,
  `rescale_neg_one_evenOverpartitionSeries_mul_expand_two_sq_mul_distincts`,
  `Papers.arxiv_2411_03077.rescale_neg_one_evenOverpartitionSeries_mul_expand_two_pow_four`:
  denominator-free and infinite-product $q$-series identities for $\sum_{n \ge 0} d_2(n) (-X)^n$
  over arbitrary commutative rings.
- `Papers.arxiv_2411_03077.expand_two_pentagonalSeries_pow_four_zmod_four`,
  `Papers.arxiv_2411_03077.rescale_neg_one_evenOverpartitionSeries_zmod_four`,
  `Papers.arxiv_2411_03077.hasProd_rescale_neg_one_evenOverpartitionSeries_zmod_four`,
  `Papers.arxiv_2411_03077.hasSum_rescale_neg_one_evenOverpartitionSeries_omega_zmod_four`,
  `Papers.arxiv_2411_03077.rescale_neg_one_evenOverpartitionSeries_eq_tsum_omega_zmod_four`,
  `Papers.arxiv_2411_03077.neg_one_pow_mul_evenOverpartitionCount_modEq_four`,
  `Papers.arxiv_2411_03077.neg_one_pow_omega_mul_evenOverpartitionCount_modEq_four`:
  modulo-$4$ reduction to Euler's pentagonal series and generalized pentagonal expansion.
- `Papers.arxiv_2411_03077.evenOverpartitionCount_mod_four_of_not_omega`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_omega_four_mul_mod_four`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_omega_four_mul_add_one_mod_four`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_omega_four_mul_add_two_mod_four`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_omega_four_mul_add_three_mod_four`,
  `Papers.arxiv_2411_03077.not_exists_omega_zero_three_and_one_two`,
  `Papers.arxiv_2411_03077.exists_omega_iff_zero_three_or_one_two`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_mod_four_via_genFun`,
  `Papers.arxiv_2411_03077.evenOverpartitionCount_zmod_four_via_genFun`:
  complete modulo-$4$ characterization of $d_2(n)$ proved via generating functions.

## Source correspondence

Source file: `main.tex` (arXiv:2411.03077v1):

- §4 `\eqref{bin}` (lines 365–368): `prime_pow_dvd_one_sub_X_pow_prime_pow_sub`,
  `one_sub_X_pow_prime_pow_zmod`, and `coeff_one_sub_X_pow_prime_pow_int_modEq`.
- §4 (lines 371–379): `hasProd_rescale_neg_one_evenOverpartitionSeries` (line 373),
  `rescale_neg_one_evenOverpartitionSeries_mul_expand_two_mul_oddDistincts` (line 374),
  `rescale_neg_one_evenOverpartitionSeries_mul_expand_two_sq_mul_distincts` (line 375),
  `rescale_neg_one_evenOverpartitionSeries_mul_expand_two_pow_four` (line 376),
  `expand_two_pentagonalSeries_pow_four_zmod_four`,
  `rescale_neg_one_evenOverpartitionSeries_zmod_four`, and
  `hasProd_rescale_neg_one_evenOverpartitionSeries_zmod_four` (line 377).
- §4 `\eqref{neggf}` (lines 380–382):
  `hasSum_rescale_neg_one_evenOverpartitionSeries_omega_zmod_four`,
  `rescale_neg_one_evenOverpartitionSeries_eq_tsum_omega_zmod_four`,
  `neg_one_pow_mul_evenOverpartitionCount_modEq_four`, and
  `neg_one_pow_omega_mul_evenOverpartitionCount_modEq_four`.
- §1 Theorem 2 (`\label{d2mod4}`, lines 151–159) and §4 first proof of Theorem 2 (lines 383–409):
  `evenOverpartitionCount_mod_four_of_not_omega` (line 383),
  `evenOverpartitionCount_omega_four_mul_mod_four` (lines 386–390),
  `evenOverpartitionCount_omega_four_mul_add_one_mod_four` (lines 392–396),
  `evenOverpartitionCount_omega_four_mul_add_two_mod_four` (lines 398–402),
  `evenOverpartitionCount_omega_four_mul_add_three_mod_four` (lines 404–408),
  `evenOverpartitionCount_mod_four_via_genFun`, and
  `evenOverpartitionCount_zmod_four_via_genFun`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2411_03077

/-! ### Prime-Power Binomial Congruence -/

private theorem prime_dvd_one_sub_pow_sub {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a : R) : (p : R) ∣ (1 - a) ^ p - (1 - a ^ p) := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact ⟨a ^ 2 - a, by push_cast; ring⟩
  · obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp (1 : R) (-a)
    rw [sub_eq_add_neg 1 a, hc, one_pow, hp_odd.neg_pow]
    exact ⟨-(a * c), by ring⟩

private theorem prime_pow_succ_dvd_pow_sub_pow {R : Type*} [CommRing R] {p r : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) {A B : R} (h : (p : R) ^ r ∣ A - B) :
    (p : R) ^ (r + 1) ∣ A ^ p - B ^ p := by
  have h1 : (p : R) ^ (r + 1) ∣ (A - B) ^ p := by
    have hpow : (p : R) ^ (r * p) ∣ (A - B) ^ p := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd h p
    have hle : r + 1 ≤ r * p := by
      have hp2 := hp.two_le
      nlinarith
    exact (pow_dvd_pow (p : R) hle).trans hpow
  have h2 : (p : R) ^ (r + 1) ∣ (p : R) * (A - B) := by
    rw [pow_succ']
    exact mul_dvd_mul_left (p : R) h
  simpa only [sub_add_cancel] using Nat.Prime.dvd_add_pow_sub_pow_of_dvd (A - B) B hp h1 h2

private theorem prime_pow_dvd_one_sub_pow_prime_pow_sub_aux {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (a : R) :
    ∀ m : ℕ, (p : R) ^ (m + 1) ∣ (1 - a) ^ (p ^ (m + 1)) - (1 - a ^ p) ^ (p ^ m)
  | 0 => by simpa using prime_dvd_one_sub_pow_sub hp a
  | m + 1 => by
    have hih := prime_pow_dvd_one_sub_pow_prime_pow_sub_aux hp a m
    have hstep := prime_pow_succ_dvd_pow_sub_pow hp (Nat.succ_le_succ (Nat.zero_le m)) hih
    simpa only [← pow_mul, ← pow_succ] using hstep

/-- Over any commutative ring `R`, for every prime `p` and positive integers `k` and `ℓ`,
`(p : R⟦X⟧) ^ ℓ` divides `(1 - X ^ k) ^ (p ^ ℓ) - (1 - X ^ (p * k)) ^ (p ^ (ℓ - 1))`. -/
theorem prime_pow_dvd_one_sub_X_pow_prime_pow_sub {R : Type*} [CommRing R] {p k ℓ : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (p : R⟦X⟧) ^ ℓ ∣
      (1 - PowerSeries.X ^ k) ^ (p ^ ℓ) - (1 - PowerSeries.X ^ (p * k)) ^ (p ^ (ℓ - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hbase := prime_pow_dvd_one_sub_pow_prime_pow_sub_aux hp (PowerSeries.X : R⟦X⟧) m
  have hexp := map_dvd (PowerSeries.expand k hk0) hbase
  simpa only [map_pow, map_natCast, map_sub, map_one, PowerSeries.expand_X, ← pow_mul,
    mul_comm k p, Nat.add_sub_cancel] using hexp

/-- Prime-power binomial congruence in `(ZMod (p ^ ℓ))⟦X⟧`: for a prime `p` and positive integers
`k` and `ℓ`, `(1 - X ^ k) ^ (p ^ ℓ) = (1 - X ^ (p * k)) ^ (p ^ (ℓ - 1))`. -/
theorem one_sub_X_pow_prime_pow_zmod {p k ℓ : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (1 - PowerSeries.X ^ k : (ZMod (p ^ ℓ))⟦X⟧) ^ (p ^ ℓ) =
      (1 - PowerSeries.X ^ (p * k)) ^ (p ^ (ℓ - 1)) := by
  have hdvd := prime_pow_dvd_one_sub_X_pow_prime_pow_sub (R := ZMod (p ^ ℓ)) hp hk hℓ
  have hzero : ((p : (ZMod (p ^ ℓ))⟦X⟧) ^ ℓ) = 0 := by
    rw [← Nat.cast_pow, ← map_natCast PowerSeries.C, ZMod.natCast_self, map_zero]
  rw [hzero, zero_dvd_iff, sub_eq_zero] at hdvd
  exact hdvd

/-- Coefficientwise integer congruence for `(1 - X ^ k) ^ (p ^ ℓ)` and
`(1 - X ^ (p * k)) ^ (p ^ (ℓ - 1))` modulo `p ^ ℓ`, for any prime `p` and positive integers
`k` and `ℓ`. -/
theorem coeff_one_sub_X_pow_prime_pow_int_modEq {p k ℓ : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) (n : ℕ) :
    ((1 - PowerSeries.X ^ k : ℤ⟦X⟧) ^ (p ^ ℓ)).coeff n ≡
      ((1 - PowerSeries.X ^ (p * k) : ℤ⟦X⟧) ^ (p ^ (ℓ - 1))).coeff n [ZMOD (p : ℤ) ^ ℓ] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  have hmap :
      PowerSeries.map (Int.castRingHom (ZMod (p ^ ℓ)))
          ((1 - PowerSeries.X ^ k : ℤ⟦X⟧) ^ (p ^ ℓ)) =
        PowerSeries.map (Int.castRingHom (ZMod (p ^ ℓ)))
          ((1 - PowerSeries.X ^ (p * k) : ℤ⟦X⟧) ^ (p ^ (ℓ - 1))) := by
    simpa only [map_pow, map_sub, map_one, PowerSeries.map_X] using
      one_sub_X_pow_prime_pow_zmod hp hk hℓ
  simpa only [PowerSeries.coeff_map, Int.coe_castRingHom] using
    congrArg (PowerSeries.coeff n) hmap

/-! ### Generating-Function Manipulations Under $X \mapsto -X$ -/

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem rescale_neg_one_X {R : Type*} [CommRing R] :
    PowerSeries.rescale (-1 : R) (PowerSeries.X : R⟦X⟧) = -PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_X]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [hn]

private theorem rescale_neg_one_one_add_X_pow_even {R : Type*} [CommRing R] (i : ℕ) :
    PowerSeries.rescale (-1 : R) (1 + PowerSeries.X ^ (2 * (i + 1)) : R⟦X⟧) =
      1 + PowerSeries.X ^ (2 * (i + 1)) := by
  rw [map_add, map_one, map_pow, rescale_neg_one_X, pow_mul, neg_sq, ← pow_mul]

private theorem rescale_neg_one_ringInverse_one_sub_X_pow {R : Type*} [CommRing R] (i : ℕ) :
    PowerSeries.rescale (-1 : R) (Ring.inverse (1 - PowerSeries.X ^ (i + 1) : R⟦X⟧)) =
      Ring.inverse (1 - (-PowerSeries.X) ^ (i + 1)) := by
  symm
  refine eq_ringInverse_of_mul_eq_one ?_
  have hu : IsUnit (1 - PowerSeries.X ^ (i + 1) : R⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hmul :
      PowerSeries.rescale (-1 : R)
        (Ring.inverse (1 - PowerSeries.X ^ (i + 1) : R⟦X⟧) * (1 - PowerSeries.X ^ (i + 1))) =
        1 := by
    rw [Ring.inverse_mul_cancel _ hu, map_one]
  simpa only [map_mul, map_sub, map_one, map_pow, rescale_neg_one_X] using hmul

/-- Infinite product representation of `rescale (-1) (evenOverpartitionSeries R)` obtained by
substituting `X ↦ -X` into the infinite product for `evenOverpartitionSeries R`. -/
theorem hasProd_rescale_neg_one_evenOverpartitionSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasProd
      (fun i : ℕ ↦
        (1 + PowerSeries.X ^ (2 * (i + 1)) : R⟦X⟧) *
          Ring.inverse (1 - (-PowerSeries.X) ^ (i + 1)))
      (PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R)) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hr := PowerSeries.hasProd_rescale (hasProd_evenOverpartitionSeries R) (-1 : R)
  have hcongr :
      HasProd
        (fun i : ℕ ↦
          (1 + PowerSeries.X ^ (2 * (i + 1)) : R⟦X⟧) *
            Ring.inverse (1 - (-PowerSeries.X) ^ (i + 1)))
        (PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R)) :=
    hr.congr_fun fun i ↦ by
      rw [map_mul, rescale_neg_one_one_add_X_pow_even,
        rescale_neg_one_ringInverse_one_sub_X_pow]
  exact eventually_coeff_of_hasProd_discrete hcongr d

private theorem rescale_neg_one_evenOverpartitionSeries_eq_mul (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        PowerSeries.rescale (-1 : R) (Nat.Partition.partitionSeries R) := by
  rw [evenOverpartitionSeries_eq_expand_distincts_mul_partition, map_mul,
    PowerSeries.rescale_expand, neg_one_sq, PowerSeries.rescale_one, RingHom.id_apply]

private theorem rescale_neg_one_partitionSeries_mul_oddDistincts_mul_expand_two
    (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (Nat.Partition.partitionSeries R) *
        (Nat.Partition.oddDistinctsSeries R *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) = 1 := by
  rw [Nat.Partition.oddDistinctsSeries_mul_expand_two_pentagonalSeries, ← map_mul,
    Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]

private theorem expand_two_distincts_mul_expand_two_pentagonal (R : Type*) [CommRing R] :
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) := by
  rw [← map_mul, Nat.Partition.distinctsSeries_mul_pentagonalSeries,
    ← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]

/-- Denominator-free identity expressing the parity splitting of `(1 - (-X)^i)` in the generating
series `rescale (-1) (evenOverpartitionSeries R)`. -/
theorem rescale_neg_one_evenOverpartitionSeries_mul_expand_two_mul_oddDistincts
    (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
          Nat.Partition.oddDistinctsSeries R) =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
  calc PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
          (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
            Nat.Partition.oddDistinctsSeries R)
      = PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
          (PowerSeries.rescale (-1 : R) (Nat.Partition.partitionSeries R) *
            (Nat.Partition.oddDistinctsSeries R *
              PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R))) := by
          rw [rescale_neg_one_evenOverpartitionSeries_eq_mul]; ring
    _ = PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
          rw [rescale_neg_one_partitionSeries_mul_oddDistincts_mul_expand_two, mul_one]

/-- Intermediate denominator-free generating-series identity multiplying numerator and denominator
by `(1 - X^{2i}) (1 + X^{2i})`. -/
theorem rescale_neg_one_evenOverpartitionSeries_mul_expand_two_sq_mul_distincts
    (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 *
          Nat.Partition.distinctsSeries R) =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
  calc PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
          (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 *
            Nat.Partition.distinctsSeries R)
      = (PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
            (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
              Nat.Partition.oddDistinctsSeries R)) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
          nth_rw 1 [Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand]
          ring
    _ = PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
          rw [rescale_neg_one_evenOverpartitionSeries_mul_expand_two_mul_oddDistincts,
            expand_two_distincts_mul_expand_two_pentagonal]

/-- Exact denominator-free generating-series identity over any commutative ring `R`:
`rescale (-1) (evenOverpartitionSeries R) * expand 2 (pentagonalSeries R) ^ 4 =
expand 4 (pentagonalSeries R) ^ 2 * pentagonalSeries R`. -/
theorem rescale_neg_one_evenOverpartitionSeries_mul_expand_two_pow_four
    (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 4 =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) ^ 2 *
        PowerSeries.pentagonalSeries R := by
  have hE2 :
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) =
        Nat.Partition.distinctsSeries R * PowerSeries.pentagonalSeries R :=
    (Nat.Partition.distinctsSeries_mul_pentagonalSeries R).symm
  calc PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 4
      = (PowerSeries.rescale (-1 : R) (evenOverpartitionSeries R) *
            (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 *
              Nat.Partition.distinctsSeries R)) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
          PowerSeries.pentagonalSeries R := by
          rw [show PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 4 =
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 *
              PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
              PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) by ring]
          nth_rw 3 [hE2]
          ring
    _ = PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) *
          (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) *
          PowerSeries.pentagonalSeries R := by
          rw [rescale_neg_one_evenOverpartitionSeries_mul_expand_two_sq_mul_distincts]
          ring
    _ = PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) ^ 2 *
          PowerSeries.pentagonalSeries R := by
          rw [expand_two_distincts_mul_expand_two_pentagonal, sq]

/-! ### Modulo-4 Pentagonal Generating-Series Congruence -/

/-- Over `ZMod 4`, the fourth power of `expand 2 (pentagonalSeries (ZMod 4))` equals the square of
`expand 4 (pentagonalSeries (ZMod 4))`. -/
theorem expand_two_pentagonalSeries_pow_four_zmod_four :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 4)) ^ 4 =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (ZMod 4)) ^ 2 := by
  have h2 :
      HasProd (fun i : ℕ ↦ (1 - PowerSeries.X ^ (2 * (i + 1)) : (ZMod 4)⟦X⟧))
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 4))) :=
    (PowerSeries.hasProd_expand_comp
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 4)) 2 (NeZero.ne 2)).congr_fun
        fun i ↦ by simp [← pow_mul]
  have h4 :
      HasProd (fun i : ℕ ↦ (1 - PowerSeries.X ^ (4 * (i + 1)) : (ZMod 4)⟦X⟧))
        (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (ZMod 4))) :=
    (PowerSeries.hasProd_expand_comp
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 4)) 4 (NeZero.ne 4)).congr_fun
        fun i ↦ by simp [← pow_mul]
  have h2_pow4 :
      HasProd (fun i : ℕ ↦ (1 - PowerSeries.X ^ (2 * (i + 1)) : (ZMod 4)⟦X⟧) ^ 4)
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 4)) ^ 4) := by
    simpa only [show ∀ x : (ZMod 4)⟦X⟧, (x * x) * (x * x) = x ^ 4 from fun _ ↦ by ring] using
      (h2.mul h2).mul (h2.mul h2)
  have h4_pow2 :
      HasProd (fun i : ℕ ↦ (1 - PowerSeries.X ^ (4 * (i + 1)) : (ZMod 4)⟦X⟧) ^ 2)
        (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (ZMod 4)) ^ 2) := by
    simpa only [sq] using h4.mul h4
  refine h2_pow4.unique (h4_pow2.congr_fun fun i ↦ ?_)
  have hbin :
      (1 - PowerSeries.X ^ (2 * (i + 1)) : (ZMod 4)⟦X⟧) ^ 4 =
        (1 - PowerSeries.X ^ (2 * (2 * (i + 1)))) ^ 2 :=
    one_sub_X_pow_prime_pow_zmod (p := 2) (k := 2 * (i + 1)) (ℓ := 2)
      Nat.prime_two (by omega) (by decide)
  rwa [show 2 * (2 * (i + 1)) = 4 * (i + 1) by ring] at hbin

/-- Modulo-4 generating-series identity in `(ZMod 4)⟦X⟧`:
`rescale (-1) (evenOverpartitionSeries (ZMod 4)) = pentagonalSeries (ZMod 4)`. -/
theorem rescale_neg_one_evenOverpartitionSeries_zmod_four :
    PowerSeries.rescale (-1 : ZMod 4) (evenOverpartitionSeries (ZMod 4)) =
      PowerSeries.pentagonalSeries (ZMod 4) := by
  have hid := rescale_neg_one_evenOverpartitionSeries_mul_expand_two_pow_four (ZMod 4)
  rw [← expand_two_pentagonalSeries_pow_four_zmod_four, mul_comm _ (PowerSeries.pentagonalSeries _)]
    at hid
  have hpent : IsUnit (PowerSeries.pentagonalSeries (ZMod 4)) :=
    .of_mul_eq_one _ (Nat.Partition.pentagonalSeries_mul_partitionSeries (ZMod 4))
  have hu :
      IsUnit (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 4)) ^ 4) :=
    IsUnit.pow 4 ((PowerSeries.expand 2 (NeZero.ne 2)).toRingHom.isUnit_map hpent)
  exact hu.mul_right_cancel hid

/-- Over `ZMod 4`, `rescale (-1) (evenOverpartitionSeries (ZMod 4))` equals the Euler infinite
product `∏_{i ≥ 0} (1 - X^{i + 1})`. -/
theorem hasProd_rescale_neg_one_evenOverpartitionSeries_zmod_four :
    HasProd (fun i : ℕ ↦ (1 - PowerSeries.X ^ (i + 1) : (ZMod 4)⟦X⟧))
      (PowerSeries.rescale (-1 : ZMod 4) (evenOverpartitionSeries (ZMod 4))) := by
  rw [rescale_neg_one_evenOverpartitionSeries_zmod_four]
  exact PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 4)

/-- Infinite-sum form in `(ZMod 4)⟦X⟧`: `rescale (-1) (evenOverpartitionSeries (ZMod 4))` has sum
`∑_{j ∈ ℤ} (-1)^j X^{\omega_j}` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_rescale_neg_one_evenOverpartitionSeries_omega_zmod_four :
    HasSum (fun j : ℤ ↦ (j.negOnePow : (ZMod 4)⟦X⟧) * PowerSeries.X ^ omega j)
      (PowerSeries.rescale (-1 : ZMod 4) (evenOverpartitionSeries (ZMod 4))) := by
  rw [rescale_neg_one_evenOverpartitionSeries_zmod_four]
  have hsum := (Equiv.neg ℤ).hasSum_iff.mpr
    (PowerSeries.WithPiTopology.hasSum_pentagonalSeries (ZMod 4))
  refine hsum.congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, Int.negOnePow_neg, ← omega_eq_pentagonal_neg]

/-- Modulo-4 generalized pentagonal series expansion in `(ZMod 4)⟦X⟧`:
`rescale (-1) (evenOverpartitionSeries (ZMod 4)) = ∑' j : ℤ, (-1)^j X^{\omega_j}`. -/
theorem rescale_neg_one_evenOverpartitionSeries_eq_tsum_omega_zmod_four :
    PowerSeries.rescale (-1 : ZMod 4) (evenOverpartitionSeries (ZMod 4)) =
      ∑' j : ℤ, (j.negOnePow : (ZMod 4)⟦X⟧) * PowerSeries.X ^ omega j :=
  hasSum_rescale_neg_one_evenOverpartitionSeries_omega_zmod_four.tsum_eq.symm

private theorem intCast_coeff_pentagonalSeries (R : Type*) [CommRing R] (n : ℕ) :
    (((PowerSeries.pentagonalSeries ℤ).coeff n : ℤ) : R) =
      (PowerSeries.pentagonalSeries R).coeff n := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero R hn, Int.cast_zero]

/-- Coefficientwise modulo-4 congruence between `(-1)^n * d_2(n)` and the `n`-th coefficient of
Euler's pentagonal series over `ℤ`. -/
theorem neg_one_pow_mul_evenOverpartitionCount_modEq_four (n : ℕ) :
    (-1 : ℤ) ^ n * (evenOverpartitionCount n : ℤ) ≡
      (PowerSeries.pentagonalSeries ℤ).coeff n [ZMOD 4] := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  have hcoeff :=
    congrArg (PowerSeries.coeff n) rescale_neg_one_evenOverpartitionSeries_zmod_four
  rw [PowerSeries.coeff_rescale, coeff_evenOverpartitionSeries,
    ← intCast_coeff_pentagonalSeries (ZMod 4) n] at hcoeff
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] using
    hcoeff

/-- Specialization of the modulo-4 pentagonal congruence at a generalized pentagonal number
`omega m`: `(-1)^{\omega_m} d_2(\omega_m) ≡ (-1)^m (mod 4)`. -/
theorem neg_one_pow_omega_mul_evenOverpartitionCount_modEq_four (m : ℤ) :
    (-1 : ℤ) ^ omega m * (evenOverpartitionCount (omega m) : ℤ) ≡
      (m.negOnePow : ℤ) [ZMOD 4] := by
  have h := neg_one_pow_mul_evenOverpartitionCount_modEq_four (omega m)
  rw [omega_eq_pentagonal_neg, PowerSeries.coeff_pentagonalSeries_pentagonal,
    Int.negOnePow_neg] at h
  rwa [← omega_eq_pentagonal_neg] at h

/-! ### Generating-Function Proof of Enumeration Modulo 4 -/

/-- If `n` is not a generalized pentagonal number `omega m`, then `d_2(n) ≡ 0 (mod 4)`. -/
theorem evenOverpartitionCount_mod_four_of_not_omega {n : ℕ} (hn : ¬ ∃ m : ℤ, n = omega m) :
    evenOverpartitionCount n % 4 = 0 := by
  have hnot_pent : n ∉ Set.range pentagonal := by
    rw [← range_omega_eq_range_pentagonal]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩
  have hmod := neg_one_pow_mul_evenOverpartitionCount_modEq_four n
  rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot_pent] at hmod
  have hmul := hmod.mul_left ((-1 : ℤ) ^ n)
  rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow,
    one_mul, mul_zero] at hmul
  rw [Int.ModEq] at hmul
  omega

/-- At generalized pentagonal numbers of index `4 * k`, `d_2(\omega_{4k}) % 4 = 1`. -/
theorem evenOverpartitionCount_omega_four_mul_mod_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k)) % 4 = 1 := by
  have hmod := neg_one_pow_omega_mul_evenOverpartitionCount_modEq_four (4 * k)
  rw [(even_omega_four_mul k).neg_one_pow, one_mul,
    Int.negOnePow_even (4 * k) ⟨2 * k, by ring⟩, Units.val_one] at hmod
  rw [Int.ModEq] at hmod
  omega

/-- At generalized pentagonal numbers of index `4 * k + 1`, `d_2(\omega_{4k + 1}) % 4 = 3`. -/
theorem evenOverpartitionCount_omega_four_mul_add_one_mod_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k + 1)) % 4 = 3 := by
  have hmod := neg_one_pow_omega_mul_evenOverpartitionCount_modEq_four (4 * k + 1)
  rw [(even_omega_four_mul_add_one k).neg_one_pow, one_mul,
    Int.negOnePow_odd (4 * k + 1) ⟨2 * k, by ring⟩, Units.val_neg, Units.val_one] at hmod
  rw [Int.ModEq] at hmod
  omega

/-- At generalized pentagonal numbers of index `4 * k + 2`, `d_2(\omega_{4k + 2}) % 4 = 3`. -/
theorem evenOverpartitionCount_omega_four_mul_add_two_mod_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k + 2)) % 4 = 3 := by
  have hmod := neg_one_pow_omega_mul_evenOverpartitionCount_modEq_four (4 * k + 2)
  rw [(odd_omega_four_mul_add_two k).neg_one_pow,
    Int.negOnePow_even (4 * k + 2) ⟨2 * k + 1, by ring⟩, Units.val_one] at hmod
  have hneg := hmod.mul_left (-1 : ℤ)
  rw [← mul_assoc, neg_mul_neg, one_mul, mul_one] at hneg
  rw [Int.ModEq] at hneg
  omega

/-- At generalized pentagonal numbers of index `4 * k + 3`, `d_2(\omega_{4k + 3}) % 4 = 1`. -/
theorem evenOverpartitionCount_omega_four_mul_add_three_mod_four (k : ℤ) :
    evenOverpartitionCount (omega (4 * k + 3)) % 4 = 1 := by
  have hmod := neg_one_pow_omega_mul_evenOverpartitionCount_modEq_four (4 * k + 3)
  rw [(odd_omega_four_mul_add_three k).neg_one_pow,
    Int.negOnePow_odd (4 * k + 3) ⟨2 * k + 1, by ring⟩, Units.val_neg, Units.val_one] at hmod
  have hneg := hmod.mul_left (-1 : ℤ)
  rw [← mul_assoc, neg_mul_neg, one_mul] at hneg
  rw [Int.ModEq] at hneg
  omega

/-- Mutual exclusivity of the generalized pentagonal residue classes `m ≡ 0, 3 (mod 4)` and
`m ≡ 1, 2 (mod 4)`. -/
theorem not_exists_omega_zero_three_and_one_two (n : ℕ) :
    ¬ ((∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3)) ∧
       (∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2))) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h
  · have heq := omega_injective h; omega
  · have heq := omega_injective h; omega
  · have heq := omega_injective h; omega
  · have heq := omega_injective h; omega

/-- A natural number `n` is a generalized pentagonal number `omega m` if and only if it belongs to
either the `0, 3 (mod 4)` index family or the `1, 2 (mod 4)` index family. -/
theorem exists_omega_iff_zero_three_or_one_two (n : ℕ) :
    (∃ m : ℤ, n = omega m) ↔
      (∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3)) ∨
        (∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2)) := by
  constructor
  · rintro ⟨m, rfl⟩
    have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · exact Or.inl ⟨m / 4, Or.inl (congrArg omega (by omega))⟩
    · exact Or.inr ⟨m / 4, Or.inl (congrArg omega (by omega))⟩
    · exact Or.inr ⟨m / 4, Or.inr (congrArg omega (by omega))⟩
    · exact Or.inl ⟨m / 4, Or.inr (congrArg omega (by omega))⟩
  · rintro (⟨k, rfl | rfl⟩ | ⟨k, rfl | rfl⟩)
    · exact ⟨4 * k, rfl⟩
    · exact ⟨4 * k + 3, rfl⟩
    · exact ⟨4 * k + 1, rfl⟩
    · exact ⟨4 * k + 2, rfl⟩

/-- Complete modulo-4 characterization of `evenOverpartitionCount n` proved via generating
functions: `d_2(n) % 4` equals `1` if `n = \omega_{4k}` or `n = \omega_{4k + 3}`, `3` if
`n = \omega_{4k + 1}` or `n = \omega_{4k + 2}`, and `0` otherwise. -/
theorem evenOverpartitionCount_mod_four_via_genFun (n : ℕ) :
    evenOverpartitionCount n % 4 =
      if ∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3) then 1
      else if ∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2) then 3
      else 0 := by
  split_ifs with h1 h2
  · obtain ⟨k, rfl | rfl⟩ := h1
    · exact evenOverpartitionCount_omega_four_mul_mod_four k
    · exact evenOverpartitionCount_omega_four_mul_add_three_mod_four k
  · obtain ⟨k, rfl | rfl⟩ := h2
    · exact evenOverpartitionCount_omega_four_mul_add_one_mod_four k
    · exact evenOverpartitionCount_omega_four_mul_add_two_mod_four k
  · refine evenOverpartitionCount_mod_four_of_not_omega fun hm ↦ ?_
    exact (exists_omega_iff_zero_three_or_one_two n).mp hm |>.elim h1 h2

/-- Generating-function characterization of `(evenOverpartitionCount n : ZMod 4)` in `ZMod 4`. -/
theorem evenOverpartitionCount_zmod_four_via_genFun (n : ℕ) :
    (evenOverpartitionCount n : ZMod 4) =
      if ∃ k : ℤ, n = omega (4 * k) ∨ n = omega (4 * k + 3) then 1
      else if ∃ k : ℤ, n = omega (4 * k + 1) ∨ n = omega (4 * k + 2) then 3
      else 0 := by
  rw [← ZMod.natCast_mod (evenOverpartitionCount n) 4,
    evenOverpartitionCount_mod_four_via_genFun n]
  split_ifs <;> rfl

end Papers.arxiv_2411_03077
