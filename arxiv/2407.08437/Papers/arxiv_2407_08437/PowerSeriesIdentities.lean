module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2407_08437.Defs
public import Papers.arxiv_2407_08437.QSeriesIdentities
public import Papers.arxiv_2407_08437.QSeriesTrig
public import Papers.arxiv_2407_08437.ThetaGenFun
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Variable-Swap Equivalence, Quintuple Product Identity, and Power Series Identities

This module establishes the bivariate variable-swap isomorphism `coeffSwap` between
`(R⟦q⟧)⟦Y⟧` and `(R⟦Y⟧)⟦q⟧` and proves `Lemma \ref{jacobi_plus}` (2) via the Quintuple Product
Identity in Amdeberhan, Ono, and Singh (`arXiv:2407.08437`).

## Main declarations

- `Papers.arxiv_2407_08437.coeffSwap`: continuous involutive ring equivalence
  `(R⟦X⟧)⟦X⟧ ≃+* (R⟦X⟧)⟦X⟧` exchanging the inner and outer formal variables.
- `Papers.arxiv_2407_08437.jacobi_plus_two_pentagonal`,
  `Papers.arxiv_2407_08437.jacobi_plus_two`: `Lemma \ref{jacobi_plus}` (2) over any
  commutative $\mathbb{Q}$-algebra $R$ with a Hausdorff topology.

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 3.3:
  `Lemma \ref{jacobi_plus}` (2) (lines 515–561).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries
open scoped PowerSeries.WithPiTopology

section CoeffSwap

variable (R : Type*) [CommRing R]

/-- Ring equivalence `(R⟦X⟧)⟦X⟧ ≃+* (R⟦X⟧)⟦X⟧` swapping the inner and outer power-series
variables by transposing coefficients `(i, j) ↦ (j, i)`. -/
noncomputable def coeffSwap : (R⟦X⟧)⟦X⟧ ≃+* (R⟦X⟧)⟦X⟧ where
  toFun f := mk fun i ↦ mk fun j ↦ coeff i (coeff j f)
  invFun f := mk fun i ↦ mk fun j ↦ coeff i (coeff j f)
  left_inv f := by ext j i; simp
  right_inv f := by ext j i; simp
  map_mul' f g := by
    ext i j
    simp only [coeff_mk, coeff_mul, map_sum]
    exact Finset.sum_comm
  map_add' f g := by ext i j; simp

theorem coeffSwap_def (f : (R⟦X⟧)⟦X⟧) :
    coeffSwap R f = mk fun i ↦ mk fun j ↦ coeff i (coeff j f) := by
  rw [coeffSwap]; rfl

@[simp]
theorem coeff_coeff_coeffSwap (f : (R⟦X⟧)⟦X⟧) (i j : ℕ) :
    coeff j (coeff i (coeffSwap R f)) = coeff i (coeff j f) := by
  simp [coeffSwap_def]

@[simp]
theorem coeffSwap_coeffSwap (f : (R⟦X⟧)⟦X⟧) :
    coeffSwap R (coeffSwap R f) = f := by
  ext j i; simp

@[simp]
theorem coeffSwap_symm : (coeffSwap R).symm = coeffSwap R := by
  ext f j i; simp [coeffSwap]

@[simp]
theorem coeffSwap_C (g : R⟦X⟧) :
    coeffSwap R (C g) = PowerSeries.map C g := by
  ext i j
  rw [coeff_coeff_coeffSwap, coeff_map, coeff_C]
  split_ifs with hj
  · subst hj; simp
  · simp [coeff_C, hj]

@[simp]
theorem coeffSwap_map_C (f : R⟦X⟧) :
    coeffSwap R (PowerSeries.map C f) = C f := by
  rw [← coeffSwap_C, coeffSwap_coeffSwap]

@[simp]
theorem coeffSwap_X :
    coeffSwap R (X : (R⟦X⟧)⟦X⟧) = C (X : R⟦X⟧) := by
  ext i j
  rw [coeff_coeff_coeffSwap, coeff_X, coeff_C]
  split_ifs with hj hi hi
  · subst hj hi; simp
  · rw [coeff_one, ite_eq_right hi, map_zero]
  · rw [map_zero, coeff_X, ite_eq_right hj]
  · simp

theorem coeffSwap_C_X :
    coeffSwap R (C (X : R⟦X⟧)) = (X : (R⟦X⟧)⟦X⟧) := by
  rw [← coeffSwap_X, coeffSwap_coeffSwap]

/-- `coeffSwap R` is continuous in the iterated coefficientwise topology. -/
theorem continuous_coeffSwap [TopologicalSpace R] : Continuous (coeffSwap R) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro i
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro j
  have hcont : Continuous fun g : (R⟦X⟧)⟦X⟧ ↦ coeff i (coeff j g) :=
    (WithPiTopology.continuous_coeff R i).comp (WithPiTopology.continuous_coeff (R⟦X⟧) j)
  simpa only [coeff_coeff_coeffSwap] using hcont.continuousAt.tendsto

theorem coeffSwap_hasProd [TopologicalSpace R] {ι : Type*} {f : ι → (R⟦X⟧)⟦X⟧}
    {L : (R⟦X⟧)⟦X⟧} (hf : HasProd f L) :
    HasProd (fun n ↦ coeffSwap R (f n)) (coeffSwap R L) :=
  hf.map (coeffSwap R).toRingHom.toMonoidHom (continuous_coeffSwap R)

theorem coeffSwap_tprod [TopologicalSpace R] [T2Space R] {ι : Type*} {f : ι → (R⟦X⟧)⟦X⟧}
    (hf : Multipliable f) :
    coeffSwap R (∏' n, f n) = ∏' n, coeffSwap R (f n) :=
  (coeffSwap_hasProd R hf.hasProd).tprod_eq.symm

theorem coeffSwap_hasSum [TopologicalSpace R] {ι : Type*} {f : ι → (R⟦X⟧)⟦X⟧}
    {L : (R⟦X⟧)⟦X⟧} (hf : HasSum f L) :
    HasSum (fun n ↦ coeffSwap R (f n)) (coeffSwap R L) :=
  hf.map (coeffSwap R).toRingHom.toAddMonoidHom (continuous_coeffSwap R)

theorem coeffSwap_tsum [TopologicalSpace R] [T2Space R] {ι : Type*} {f : ι → (R⟦X⟧)⟦X⟧}
    (hf : Summable f) :
    coeffSwap R (∑' n, f n) = ∑' n, coeffSwap R (f n) :=
  (coeffSwap_hasSum R hf.hasSum).tsum_eq.symm

end CoeffSwap

section QuintupleAndJacobiPlusTwo

private lemma expI_pow_nat (c : ℤ) (k : ℕ) : expI c ^ k = expI (c * (k : ℤ)) := by
  induction k with
  | zero => simp [expI_zero]
  | succ k ih =>
    rw [pow_succ, ih, expI_mul_expI]
    exact congrArg expI (by push_cast; ring)

private lemma jacobiTerm_expI_one (k : ℤ) :
    QAnalogue.jacobiTerm (C (expI 2) * (X : (ℂ⟦X⟧)⟦X⟧)) (C (expI (-2))) k =
      C (expI (2 * k)) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (k * (k + 1) / 2).toNat := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, mul_pow, ← map_pow, ← map_pow,
      expI_pow_nat, expI_pow_nat, mul_assoc, mul_comm ((X : (ℂ⟦X⟧)⟦X⟧) ^ _), ← mul_assoc,
      ← map_mul, expI_mul_expI]
    have hexp_diff : ((n * (n + 1) / 2 : ℕ) : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
      rcases n with _ | m
      · simp
      · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
        have h1 : (m + 1) * (m + 2) / 2 = t + m + 1 := by
          rw [show (m + 1) * (m + 2) = 2 * (t + m + 1) by linarith,
            Nat.mul_div_right _ (by decide)]
        have h2 : (m + 1) * m / 2 = t := by
          rw [show (m + 1) * m = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
        rw [Nat.add_sub_cancel, h1, h2]
        push_cast; ring
    have htoNat : ((n : ℤ) * ((n : ℤ) + 1) / 2).toNat = n * (n + 1) / 2 := by
      rw [show (n : ℤ) * ((n : ℤ) + 1) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← Int.natCast_ediv, Int.toNat_natCast]
    rw [htoNat]
    refine congrArg (fun k ↦ C (expI k) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (n * (n + 1) / 2)) ?_
    linear_combination 2 * hexp_diff
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, mul_pow, ← map_pow, ← map_pow, expI_pow_nat, expI_pow_nat,
      mul_assoc, mul_comm ((X : (ℂ⟦X⟧)⟦X⟧) ^ _), ← mul_assoc, ← map_mul, expI_mul_expI]
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self n
    have h1 : n * (n + 1) / 2 = t := by
      rw [show n * (n + 1) = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
    have h2 : (n + 1) * (n + 2) / 2 = t + n + 1 := by
      rw [show (n + 1) * (n + 2) = 2 * (t + n + 1) by linarith, Nat.mul_div_right _ (by decide)]
    have htoNat : (Int.negSucc n * (Int.negSucc n + 1) / 2).toNat = n * (n + 1) / 2 := by
      rw [Int.negSucc_eq, show -((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) = ((n * (n + 1) : ℕ) : ℤ) by
          push_cast; ring,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← Int.natCast_ediv, Int.toNat_natCast]
    rw [htoNat]
    refine congrArg (fun k ↦ C (expI k) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (n * (n + 1) / 2)) ?_
    have hz1 : ((n * (n + 1) / 2 : ℕ) : ℤ) = (t : ℤ) := by exact_mod_cast h1
    have hz2 : (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = (t : ℤ) + n + 1 := by exact_mod_cast h2
    rw [hz1, hz2, Int.negSucc_eq]
    ring

private lemma jacobiTerm_expI_two (m : ℤ) :
    QAnalogue.jacobiTerm (-C (expI 4) * (X : (ℂ⟦X⟧)⟦X⟧))
        (-C (expI (-4)) * (X : (ℂ⟦X⟧)⟦X⟧)) m =
      C (m.negOnePow • expI (4 * m)) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (m.natAbs ^ 2) := by
  have hneg : QAnalogue.jacobiTerm (-C (expI 4) * (X : (ℂ⟦X⟧)⟦X⟧))
        (-C (expI (-4)) * (X : (ℂ⟦X⟧)⟦X⟧)) m =
      (-1 : (ℂ⟦X⟧)⟦X⟧) ^ m.natAbs *
        QAnalogue.jacobiTerm (C (expI 4) * (X : (ℂ⟦X⟧)⟦X⟧))
          (C (expI (-4)) * (X : (ℂ⟦X⟧)⟦X⟧)) m := by
    rw [neg_mul, neg_mul, QAnalogue.jacobiTerm_neg_neg]
  have hpow1 : (-1 : (ℂ⟦X⟧)⟦X⟧) ^ m.natAbs = C ((m.negOnePow : ℤ) : ℂ⟦X⟧) := by
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hev : Even (2 * k).natAbs := Nat.even_iff.mpr (by omega)
      rw [Int.negOnePow_two_mul, Units.val_one, Int.cast_one, map_one, hev.neg_one_pow]
    · have hodd : Odd (2 * k + 1).natAbs := Nat.odd_iff.mpr (by omega)
      rw [Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        map_neg, map_one, hodd.neg_one_pow]
  rw [hneg, hpow1]
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, mul_pow, mul_pow,
      ← map_pow, ← map_pow, expI_pow_nat, expI_pow_nat]
    have hsq : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
      rcases n with _ | k
      · rfl
      · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
        have h1 : (k + 1) * (k + 2) / 2 = t + k + 1 := by
          rw [show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith,
            Nat.mul_div_right _ (by decide)]
        have h2 : (k + 1) * k / 2 = t := by
          rw [show (k + 1) * k = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
        rw [Nat.add_sub_cancel, h1, h2]; nlinarith
    have hdiff : ((n * (n + 1) / 2 : ℕ) : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
      rcases n with _ | k
      · simp
      · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
        have h1 : (k + 1) * (k + 2) / 2 = t + k + 1 := by
          rw [show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith,
            Nat.mul_div_right _ (by decide)]
        have h2 : (k + 1) * k / 2 = t := by
          rw [show (k + 1) * k = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
        rw [Nat.add_sub_cancel, h1, h2]; push_cast; ring
    rw [show C (expI (4 * (n * (n + 1) / 2 : ℕ))) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (n * (n + 1) / 2) *
        (C (expI (-4 * (n * (n - 1) / 2 : ℕ))) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (n * (n - 1) / 2)) =
      C (expI (4 * (n * (n + 1) / 2 : ℕ)) * expI (-4 * (n * (n - 1) / 2 : ℕ))) *
        (X : (ℂ⟦X⟧)⟦X⟧) ^ (n * (n + 1) / 2 + n * (n - 1) / 2) by
      rw [map_mul, pow_add]; ring,
      expI_mul_expI, hsq, ← mul_assoc, ← map_mul, Units.smul_def, zsmul_eq_mul]
    refine congrArg (fun k ↦ C ((n : ℤ).negOnePow * expI k) *
      (X : (ℂ⟦X⟧)⟦X⟧) ^ n ^ 2) ?_
    linear_combination 4 * hdiff
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, mul_pow, mul_pow,
      ← map_pow, ← map_pow, expI_pow_nat, expI_pow_nat]
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self n
    have h1 : n * (n + 1) / 2 = t := by
      rw [show n * (n + 1) = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
    have h2 : (n + 1) * (n + 2) / 2 = t + n + 1 := by
      rw [show (n + 1) * (n + 2) = 2 * (t + n + 1) by linarith, Nat.mul_div_right _ (by decide)]
    have hsq : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 := by rw [h1, h2]; nlinarith
    rw [show C (expI (4 * (n * (n + 1) / 2 : ℕ))) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (n * (n + 1) / 2) *
        (C (expI (-4 * ((n + 1) * (n + 2) / 2 : ℕ))) *
          (X : (ℂ⟦X⟧)⟦X⟧) ^ ((n + 1) * (n + 2) / 2)) =
      C (expI (4 * (n * (n + 1) / 2 : ℕ)) * expI (-4 * ((n + 1) * (n + 2) / 2 : ℕ))) *
        (X : (ℂ⟦X⟧)⟦X⟧) ^ (n * (n + 1) / 2 + (n + 1) * (n + 2) / 2) by
      rw [map_mul, pow_add]; ring,
      expI_mul_expI, hsq, ← mul_assoc, ← map_mul, Units.smul_def, zsmul_eq_mul]
    refine congrArg (fun k ↦ C ((Int.negSucc n).negOnePow * expI k) *
      (X : (ℂ⟦X⟧)⟦X⟧) ^ (n + 1) ^ 2) ?_
    have hz1 : ((n * (n + 1) / 2 : ℕ) : ℤ) = (t : ℤ) := by exact_mod_cast h1
    have hz2 : (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = (t : ℤ) + n + 1 := by exact_mod_cast h2
    rw [hz1, hz2, Int.negSucc_eq]
    ring

private lemma abs_le_of_tri_le {k : ℤ} {d : ℕ} (hk : (k * (k + 1) / 2).toNat ≤ d) :
    k.natAbs ≤ 2 * d + 1 := by
  have h0 : 0 ≤ k * (k + 1) / 2 := by
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
      rcases le_or_gt 0 m with h | h <;> nlinarith
    · rw [hm, show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
      rcases le_or_gt 0 m with h | h <;> nlinarith
  have hle : k * (k + 1) / 2 ≤ d := by omega
  have hmul : k * (k + 1) ≤ 2 * (d : ℤ) + 1 := by omega
  rcases le_or_gt 0 k with hpos | hneg
  · have : k ≤ 2 * (d : ℤ) + 1 := by nlinarith
    omega
  · have : -(2 * (d : ℤ) + 1) ≤ k := by nlinarith
    omega

private lemma abs_le_pentagonal_neg (j : ℤ) : j.natAbs ≤ pentagonal (-j) := by
  have hp := two_mul_natCast_pentagonal_neg j
  rcases le_or_gt 0 j with hpos | hneg
  · rcases eq_or_lt_of_le hpos with rfl | hgt
    · simp
    · zify; rw [abs_of_nonneg hpos]; nlinarith
  · zify; rw [abs_of_neg hneg]; nlinarith

private lemma coeff_expand_two_pentagonalSeries {S : Type*} [CommRing S] (r d : ℕ) (hr : r ≤ d) :
    coeff r (expand 2 (NeZero.ne 2) (pentagonalSeries S)) =
      ∑ j ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2),
        if 2 * pentagonal (-j) = r then (j.negOnePow : S) else 0 := by
  have hsum : ∀ j : ℤ, 2 * pentagonal (-j) = r →
      j ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2) := by
    intro j hj
    have hle : j.natAbs ≤ pentagonal (-j) := abs_le_pentagonal_neg j
    rw [Finset.mem_Icc]; omega
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, coeff_expand_mul]
    by_cases hk : k ∈ Set.range pentagonal
    · obtain ⟨j₀, hj₀⟩ := hk
      have hmem : -j₀ ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2) :=
        hsum (-j₀) (by rw [neg_neg, hj₀, two_mul])
      rw [← hj₀, coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single (-j₀)]
      · simp [hj₀]
      · intro j _ hne
        split_ifs with heq
        · exfalso; apply hne
          have hinj := pentagonal_injective (show pentagonal (-j) = pentagonal j₀ by omega)
          omega
        · rfl
      · intro hnot; exact absurd hmem hnot
    · rw [coeff_pentagonalSeries_eq_zero S hk]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with heq
      · exact absurd ⟨-j, by omega⟩ hk
      · rfl
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right]; omega

private lemma split_Icc_mod_three {M₀ : Type*} [AddCommMonoid M₀] (M : ℕ) (f : ℤ → M₀) :
    (∑ r ∈ Finset.Icc (-(3 * (M : ℤ) + 1)) (3 * (M : ℤ) + 1), f r) =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) M, (f (3 * n) + f (3 * n + 1) + f (-3 * n - 1)) := by
  let S := Finset.Icc (-(M : ℤ)) M
  let S0 := S.image fun n : ℤ ↦ 3 * n
  let S1 := S.image fun n : ℤ ↦ 3 * n + 1
  let S2 := S.image fun n : ℤ ↦ -3 * n - 1
  have h01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨b, _, hb⟩; omega
  have h02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]; intro x hx0 hx2
    rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩; omega
  have h12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩; omega
  have hunion : Finset.Icc (-(3 * (M : ℤ) + 1)) (3 * (M : ℤ) + 1) = S0 ∪ S1 ∪ S2 := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, S0, S1, S2, S]
    constructor
    · intro hr
      have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · left; left; exact ⟨r / 3, ⟨by omega, by omega⟩, by omega⟩
      · left; right; exact ⟨r / 3, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨-(r / 3 + 1), ⟨by omega, by omega⟩, by omega⟩
    · rintro ((⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩) <;> omega
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
    Finset.sum_union h01,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private lemma mul_succ_nonneg_int (x : ℤ) : 0 ≤ x * (x + 1) := by
  rcases le_or_gt 0 x with hx | hx <;> nlinarith

private lemma mod_three_one_cancel {n : ℤ} {d : ℕ} (c : ℂ⟦X⟧) :
    (∑ m ∈ (Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
        (fun m : ℤ ↦ ((3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) / 2).toNat +
          m.natAbs ^ 2 = d),
      m.negOnePow • c) = 0 := by
  set F := (Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
    (fun m : ℤ ↦ ((3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) / 2).toNat +
      m.natAbs ^ 2 = d)
  have hinv_mem : ∀ m ∈ F, 2 * n + 1 - m ∈ F := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    have hq : ((3 * n + 1 - 2 * (2 * n + 1 - m)) *
          (3 * n + 1 - 2 * (2 * n + 1 - m) + 1) / 2).toNat + (2 * n + 1 - m).natAbs ^ 2 =
        ((3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) / 2).toNat + m.natAbs ^ 2 := by
      have h0a : 0 ≤ (3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) :=
        mul_succ_nonneg_int _
      have h0b : 0 ≤ (3 * n + 1 - 2 * (2 * n + 1 - m)) *
          (3 * n + 1 - 2 * (2 * n + 1 - m) + 1) :=
        mul_succ_nonneg_int _
      have hid : (3 * n + 1 - 2 * (2 * n + 1 - m)) *
          (3 * n + 1 - 2 * (2 * n + 1 - m) + 1) + 2 * (2 * n + 1 - m) ^ 2 =
          (3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) + 2 * m ^ 2 := by ring
      have ha : ((3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) / 2 : ℤ) * 2 =
          (3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) := by
        rcases Int.even_or_odd (3 * n + 1 - 2 * m) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht, show (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) by ring,
            Int.mul_ediv_cancel_left _ (by decide)]; ring
        · rw [ht, show (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) by ring,
            Int.mul_ediv_cancel_left _ (by decide)]; ring
      have hb : ((3 * n + 1 - 2 * (2 * n + 1 - m)) *
          (3 * n + 1 - 2 * (2 * n + 1 - m) + 1) / 2 : ℤ) * 2 =
          (3 * n + 1 - 2 * (2 * n + 1 - m)) *
            (3 * n + 1 - 2 * (2 * n + 1 - m) + 1) := by
        rcases Int.even_or_odd (3 * n + 1 - 2 * (2 * n + 1 - m)) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht, show (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) by ring,
            Int.mul_ediv_cancel_left _ (by decide)]; ring
        · rw [ht, show (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) by ring,
            Int.mul_ediv_cancel_left _ (by decide)]; ring
      zify
      have ha0 : 0 ≤ (3 * n + 1 - 2 * m) * (3 * n + 1 - 2 * m + 1) / 2 :=
        Int.ediv_nonneg h0a (by decide)
      have hb0 : 0 ≤ (3 * n + 1 - 2 * (2 * n + 1 - m)) *
          (3 * n + 1 - 2 * (2 * n + 1 - m) + 1) / 2 :=
        Int.ediv_nonneg h0b (by decide)
      rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, sq_abs, sq_abs]
      linarith
    have hdm : ((2 * n + 1 - m).natAbs : ℕ) ^ 2 ≤ d := by
      have := hm.2; omega
    have hbd : 2 * n + 1 - m ∈ Finset.Icc (-(d : ℤ) - 1) (d + 1) := by
      rw [Finset.mem_Icc]
      have hle : (2 * n + 1 - m).natAbs ≤ d + 1 := by
        by_contra hgt; push Not at hgt
        have : (d + 1) ^ 2 < (2 * n + 1 - m).natAbs ^ 2 := by
          exact Nat.pow_lt_pow_left (by omega) (by decide)
        nlinarith
      omega
    exact ⟨hbd, hq.trans hm.2⟩
  have hneg_sum : (∑ m ∈ F, m.negOnePow • c) = -∑ m ∈ F, m.negOnePow • c := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ 2 * n + 1 - m) hinv_mem
      (fun a _ b _ h ↦ by omega)
      (fun b hb ↦ ⟨2 * n + 1 - b, hinv_mem b hb, by omega⟩)
      (fun m _ ↦ ?_)
    rw [show (2 * n + 1 - m).negOnePow = -m.negOnePow by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_two_mul_add_one,
        Int.negOnePow_neg]; simp,
      Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, Units.val_neg, Int.cast_neg]
    ring
  have h2 : (2 : ℂ⟦X⟧) * ∑ m ∈ F, m.negOnePow • c = 0 := by
    rw [two_mul]; nth_rw 2 [hneg_sum]; exact add_neg_cancel _
  refine (mul_eq_zero.mp h2).resolve_left ?_
  intro h0; have h' := congrArg constantCoeff h0; rw [map_ofNat, map_zero] at h'; norm_num at h'

private lemma mod_three_zero_exp {n j : ℤ} :
    (((3 * n - 2 * (n - j)) * (3 * n - 2 * (n - j) + 1) / 2).toNat + (n - j).natAbs ^ 2 : ℕ) =
      2 * pentagonal (-j) + pentagonal (-n) := by
  have hpj := two_mul_natCast_pentagonal_neg j
  have hpn := two_mul_natCast_pentagonal_neg n
  have hk0 : 0 ≤ (n + 2 * j) * (n + 2 * j + 1) := mul_succ_nonneg_int _
  have hk2 : ((n + 2 * j) * (n + 2 * j + 1) / 2 : ℤ) * 2 = (n + 2 * j) * (n + 2 * j + 1) := by
    rcases Int.even_or_odd (n + 2 * j) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, show (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]; ring
    · rw [ht, show (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]; ring
  zify
  rw [show 3 * n - 2 * (n - j) = n + 2 * j by ring,
    Int.toNat_of_nonneg (Int.ediv_nonneg hk0 (by decide)), sq_abs]
  linarith

private lemma mod_three_two_exp {n j : ℤ} :
    ((((-3 * n - 1) - 2 * (-n + j)) * ((-3 * n - 1) - 2 * (-n + j) + 1) / 2).toNat +
        (-n + j).natAbs ^ 2 : ℕ) =
      2 * pentagonal (-j) + pentagonal (-n) := by
  have hpj := two_mul_natCast_pentagonal_neg j
  have hpn := two_mul_natCast_pentagonal_neg n
  have hk0 : 0 ≤ (-n - 2 * j - 1) * (-n - 2 * j) := by
    rw [show (-n - 2 * j - 1) * (-n - 2 * j) = (-n - 2 * j - 1) * ((-n - 2 * j - 1) + 1) by ring]
    exact mul_succ_nonneg_int _
  have hk2 : ((-n - 2 * j - 1) * (-n - 2 * j) / 2 : ℤ) * 2 = (-n - 2 * j - 1) * (-n - 2 * j) := by
    rcases Int.even_or_odd (-n - 2 * j - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, show (t + t) * (-n - 2 * j) = 2 * (t * (2 * t + 1)) by
        have : -n - 2 * j = t + t + 1 := by omega
        rw [this]; ring,
        Int.mul_ediv_cancel_left _ (by decide)]; ring
    · rw [ht, show (2 * t + 1) * (-n - 2 * j) = 2 * ((2 * t + 1) * (t + 1)) by
        have : -n - 2 * j = 2 * t + 2 := by omega
        rw [this]; ring,
        Int.mul_ediv_cancel_left _ (by decide)]; ring
  zify
  rw [show -3 * n - 1 - 2 * (-n + j) = -n - 2 * j - 1 by ring,
    show -n - 2 * j - 1 + 1 = -n - 2 * j by ring,
    Int.toNat_of_nonneg (Int.ediv_nonneg hk0 (by decide)), sq_abs]
  linarith

private lemma quintuple_product_identity_complex :
    (1 + C (expI (-2))) *
      (∏' j : ℕ, (1 - (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
        (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) =
    ∑' n : ℤ, C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
      (X : (ℂ⟦X⟧)⟦X⟧) ^ pentagonal (-n) := by
  set A := (ℂ⟦X⟧)⟦X⟧
  have h12 : expI 2 * expI (-2) = 1 := by rw [expI_mul_expI, add_neg_cancel, expI_zero]
  have hP1 := jtp_unit_shift ℂ (ε₁ := 1) (ε₂ := 1) (one_mul 1) h12
  simp only [one_smul] at hP1
  have hP2 := PowerSeries.jacobi_triple_product (R := ℂ⟦X⟧)
    (a := -C (expI 4) * (X : A)) (b := -C (expI (-4)) * (X : A)) (by simp) (by simp)
  have hP12 := congrArg₂ (· * ·) hP1 hP2
  have hprod_side :
      ((∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
        (∏' j : ℕ, (1 + C (expI 2) * (X : A) ^ (j + 1))) *
        (∏' j : ℕ, (1 + C (expI (-2)) * (X : A) ^ j))) *
      ((∏' j : ℕ, (1 - (-C (expI 4) * (X : A) * (-C (expI (-4)) * (X : A))) ^ (j + 1))) *
        (∏' j : ℕ, (1 + (-C (expI 4) * (X : A)) *
          (-C (expI 4) * (X : A) * (-C (expI (-4)) * (X : A))) ^ j)) *
        (∏' j : ℕ, (1 + (-C (expI (-4)) * (X : A)) *
          (-C (expI 4) * (X : A) * (-C (expI (-4)) * (X : A))) ^ j))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ℂ⟦X⟧)) *
        ((1 + C (expI (-2))) *
          (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
            (X : A) ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : A) ^ (2 * j + 1) +
            (X : A) ^ (2 * (2 * j + 1))))) := by
    have hab : -C (expI 4) * (X : A) * (-C (expI (-4)) * (X : A)) = (X : A) ^ 2 := by
      calc -C (expI 4) * (X : A) * (-C (expI (-4)) * (X : A))
          = C (expI 4 * expI (-4)) * (X : A) ^ 2 := by rw [map_mul]; ring
        _ = (X : A) ^ 2 := by rw [expI_mul_expI, add_neg_cancel, expI_zero, map_one, one_mul]
    have hsplit : (∏' j : ℕ, (1 + C (expI (-2)) * (X : A) ^ j)) =
        (1 + C (expI (-2))) * ∏' j : ℕ, (1 + C (expI (-2)) * (X : A) ^ (j + 1)) := by
      rw [tprod_succ_mul (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [add_sub_cancel_left]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (X : A) (by omega)) _⟩), pow_zero, mul_one]
    have hE2 : (∏' j : ℕ, (1 - ((X : A) ^ 2) ^ (j + 1))) =
        expand 2 (NeZero.ne 2) (pentagonalSeries (ℂ⟦X⟧)) := by
      rw [expand_pentagonalSeries_eq_tprod]
      congr 1; funext j; rw [← pow_mul]
    have hcos2 :
        (∏' j : ℕ, (1 + C (expI 2) * (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C (expI (-2)) * (X : A) ^ (j + 1))) =
        ∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
          (X : A) ^ (2 * (j + 1))) := by
      rw [PowerSeries.tprod_mul_tprod
        (by simpa only [one_mul] using dvd_one_add_C_mul_X_pow (fun _ ↦ expI 2) one_ne_zero)
        (by simpa only [one_mul] using dvd_one_add_C_mul_X_pow (fun _ ↦ expI (-2)) one_ne_zero)]
      congr 1; funext j
      rw [one_add_C_expI_mul_one_add_C_expI_neg 2 ((X : A) ^ (j + 1)), ← pow_mul,
        mul_comm (j + 1) 2, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, cosScaledInt_natCast]
    have hcos4 :
        (∏' j : ℕ, (1 + (-C (expI 4) * (X : A)) * ((X : A) ^ 2) ^ j)) *
          (∏' j : ℕ, (1 + (-C (expI (-4)) * (X : A)) * ((X : A) ^ 2) ^ j)) =
        ∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : A) ^ (2 * j + 1) +
          (X : A) ^ (2 * (2 * j + 1))) := by
      have hf1 : (∏' j : ℕ, (1 + (-C (expI 4) * (X : A)) * ((X : A) ^ 2) ^ j)) =
          ∏' j : ℕ, (1 - C (expI 4) * (X : A) ^ (2 * j + 1)) := by
        congr 1; funext j; rw [← pow_mul]; ring
      have hf2 : (∏' j : ℕ, (1 + (-C (expI (-4)) * (X : A)) * ((X : A) ^ 2) ^ j)) =
          ∏' j : ℕ, (1 - C (expI (-4)) * (X : A) ^ (2 * j + 1)) := by
        congr 1; funext j; rw [← pow_mul]; ring
      rw [hf1, hf2, PowerSeries.tprod_mul_tprod
        (dvd_one_sub_C_mul_X_pow (fun _ ↦ expI 4) (NeZero.ne 2))
        (dvd_one_sub_C_mul_X_pow (fun _ ↦ expI (-4)) (NeZero.ne 2))]
      congr 1; funext j
      rw [one_sub_C_expI_mul_one_sub_C_expI_neg 4 ((X : A) ^ (2 * j + 1)), ← pow_mul,
        mul_comm (2 * j + 1) 2, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, cosScaledInt_natCast]
    rw [hab, hsplit, hE2]
    calc ((∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C (expI 2) * (X : A) ^ (j + 1))) *
          ((1 + C (expI (-2))) * ∏' j : ℕ, (1 + C (expI (-2)) * (X : A) ^ (j + 1)))) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries (ℂ⟦X⟧)) *
            (∏' j : ℕ, (1 + (-C (expI 4) * (X : A)) * ((X : A) ^ 2) ^ j)) *
            (∏' j : ℕ, (1 + (-C (expI (-4)) * (X : A)) * ((X : A) ^ 2) ^ j)))
        = expand 2 (NeZero.ne 2) (pentagonalSeries (ℂ⟦X⟧)) *
            ((1 + C (expI (-2))) * (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
              ((∏' j : ℕ, (1 + C (expI 2) * (X : A) ^ (j + 1))) *
                (∏' j : ℕ, (1 + C (expI (-2)) * (X : A) ^ (j + 1)))) *
              ((∏' j : ℕ, (1 + (-C (expI 4) * (X : A)) * ((X : A) ^ 2) ^ j)) *
                (∏' j : ℕ, (1 + (-C (expI (-4)) * (X : A)) * ((X : A) ^ 2) ^ j)))) := by ring
      _ = _ := by rw [hcos2, hcos4]
  have hsum_side :
      (∑' k : ℤ, QAnalogue.jacobiTerm (C (expI 2) * (X : A)) (C (expI (-2))) k) *
        (∑' m : ℤ, QAnalogue.jacobiTerm (-C (expI 4) * (X : A)) (-C (expI (-4)) * (X : A)) m) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ℂ⟦X⟧)) *
        ∑' n : ℤ, C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
          (X : A) ^ pentagonal (-n) := by
    simp_rw [jacobiTerm_expI_one, jacobiTerm_expI_two]
    refine PowerSeries.ext fun d ↦ ?_
    set M : ℕ := 2 * d + 2
    have hcoeff_S1 : ∀ r ≤ d,
        coeff r (∑' k : ℤ, C (expI (2 * k)) * (X : A) ^ (k * (k + 1) / 2).toNat) =
        ∑ k ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2),
          if (k * (k + 1) / 2).toNat = r then expI (2 * k) else 0 := by
      intro r hr
      have hhs : HasSum
          (fun k : ℤ ↦ C (expI (2 * k)) * (X : A) ^ (k * (k + 1) / 2).toNat)
          (mk fun s ↦ ∑ k ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
            if (k * (k + 1) / 2).toNat = s then expI (2 * k) else 0) := by
        rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := ℂ⟦X⟧)]
        intro s
        have hsum_eq :
            (∑ k ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
              if (k * (k + 1) / 2).toNat = s then expI (2 * k) else 0) =
            ∑ k ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
              coeff s (C (expI (2 * k)) * (X : A) ^ (k * (k + 1) / 2).toNat) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
        rw [coeff_mk, hsum_eq]
        refine hasSum_sum_of_ne_finset_zero (α := ℂ⟦X⟧) (L := SummationFilter.unconditional _)
          fun k hk ↦ ?_
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rw [coeff_C_mul_X_pow, ite_eq_right]
        intro heq
        have hle := abs_le_of_tri_le (k := k) (d := s) heq.symm.le
        omega
      rw [hhs.tsum_eq, coeff_mk]
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦ ?_
      rw [ite_eq_right]; intro heq
      have hle := abs_le_of_tri_le (k := k) (d := r) heq.le
      rw [Finset.mem_Icc] at hk; omega
    have hcoeff_S2 : ∀ r ≤ d,
        coeff r (∑' m : ℤ, C (m.negOnePow • expI (4 * m)) * (X : A) ^ (m.natAbs ^ 2)) =
        ∑ m ∈ Finset.Icc (-(d : ℤ) - 1) (d + 1),
          if m.natAbs ^ 2 = r then m.negOnePow • expI (4 * m) else 0 := by
      intro r hr
      have hhs : HasSum
          (fun m : ℤ ↦ C (m.negOnePow • expI (4 * m)) * (X : A) ^ (m.natAbs ^ 2))
          (mk fun s ↦ ∑ m ∈ Finset.Icc (-(s : ℤ) - 1) (s + 1),
            if m.natAbs ^ 2 = s then m.negOnePow • expI (4 * m) else 0) := by
        rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := ℂ⟦X⟧)]
        intro s
        have hsum_eq :
            (∑ m ∈ Finset.Icc (-(s : ℤ) - 1) (s + 1),
              if m.natAbs ^ 2 = s then m.negOnePow • expI (4 * m) else 0) =
            ∑ m ∈ Finset.Icc (-(s : ℤ) - 1) (s + 1),
              coeff s (C (m.negOnePow • expI (4 * m)) * (X : A) ^ (m.natAbs ^ 2)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
        rw [coeff_mk, hsum_eq]
        refine hasSum_sum_of_ne_finset_zero (α := ℂ⟦X⟧) (L := SummationFilter.unconditional _)
          fun m hm ↦ ?_
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
        rw [coeff_C_mul_X_pow, ite_eq_right]
        intro heq
        have hle : m.natAbs ≤ s + 1 := by nlinarith
        omega
      rw [hhs.tsum_eq, coeff_mk]
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm ↦ ?_
      rw [ite_eq_right]; intro heq
      have hsq : m.natAbs ^ 2 ≤ r := heq.le
      have hle : m.natAbs ≤ r + 1 := by nlinarith
      rw [Finset.mem_Icc] at hm; omega
    have hcoeff_R : ∀ r ≤ d,
        coeff r (∑' n : ℤ, C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
          (X : A) ^ pentagonal (-n)) =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
          if pentagonal (-n) = r then n.negOnePow • (expI (6 * n) + expI (-6 * n - 2)) else 0 := by
      intro r hr
      have hhs : HasSum
          (fun n : ℤ ↦ C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
            (X : A) ^ pentagonal (-n))
          (mk fun s ↦ ∑ n ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
            if pentagonal (-n) = s then
              n.negOnePow • (expI (6 * n) + expI (-6 * n - 2)) else 0) := by
        rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := ℂ⟦X⟧)]
        intro s
        have hsum_eq :
            (∑ n ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
              if pentagonal (-n) = s then
                n.negOnePow • (expI (6 * n) + expI (-6 * n - 2)) else 0) =
            ∑ n ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
              coeff s (C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
                (X : A) ^ pentagonal (-n)) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
        rw [coeff_mk, hsum_eq]
        refine hasSum_sum_of_ne_finset_zero (α := ℂ⟦X⟧) (L := SummationFilter.unconditional _)
          fun n hn ↦ ?_
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        rw [coeff_C_mul_X_pow, ite_eq_right]
        intro heq
        have hle := abs_le_pentagonal_neg n
        omega
      rw [hhs.tsum_eq, coeff_mk]
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hn ↦ ?_
      rw [ite_eq_right]; intro heq
      have hle := abs_le_pentagonal_neg n
      rw [Finset.mem_Icc] at hn; omega
    have hL :
        coeff d ((∑' k : ℤ, C (expI (2 * k)) * (X : A) ^ (k * (k + 1) / 2).toNat) *
          (∑' m : ℤ, C (m.negOnePow • expI (4 * m)) * (X : A) ^ (m.natAbs ^ 2))) =
        ∑ km ∈ (Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2) ×ˢ
              Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
            (fun km : ℤ × ℤ ↦ (km.1 * (km.1 + 1) / 2).toNat + km.2.natAbs ^ 2 = d),
          km.2.negOnePow • expI (2 * (km.1 + 2 * km.2)) := by
      rw [coeff_mul]
      have hcongr :
          ∑ p ∈ Finset.antidiagonal d,
            coeff p.1 (∑' k : ℤ, C (expI (2 * k)) * (X : A) ^ (k * (k + 1) / 2).toNat) *
            coeff p.2 (∑' m : ℤ, C (m.negOnePow • expI (4 * m)) * (X : A) ^ (m.natAbs ^ 2)) =
          ∑ p ∈ Finset.antidiagonal d,
            ∑ km ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2) ×ˢ
              Finset.Icc (-(d : ℤ) - 1) (d + 1),
              if (km.1 * (km.1 + 1) / 2).toNat = p.1 ∧ km.2.natAbs ^ 2 = p.2 then
                km.2.negOnePow • expI (2 * (km.1 + 2 * km.2)) else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [hcoeff_S1 p.1 (by omega), hcoeff_S2 p.2 (by omega), Finset.sum_mul_sum,
          ← Finset.sum_product']
        refine Finset.sum_congr rfl fun km _ ↦ ?_
        by_cases h1 : (km.1 * (km.1 + 1) / 2).toNat = p.1
        · by_cases h2 : km.2.natAbs ^ 2 = p.2
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩,
              Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
              mul_left_comm (expI (2 * km.1)), expI_mul_expI]
            congr 2; ring
          · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h ↦ h2 h.2)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 h.1)]
      have hL_aux :
          (∑ km ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2) ×ˢ
              Finset.Icc (-(d : ℤ) - 1) (d + 1),
            ∑ p ∈ Finset.antidiagonal d,
              if (km.1 * (km.1 + 1) / 2).toNat = p.1 ∧ km.2.natAbs ^ 2 = p.2 then
                km.2.negOnePow • expI (2 * (km.1 + 2 * km.2)) else 0) =
          ∑ km ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2) ×ˢ
              Finset.Icc (-(d : ℤ) - 1) (d + 1),
            if (km.1 * (km.1 + 1) / 2).toNat + km.2.natAbs ^ 2 = d then
              km.2.negOnePow • expI (2 * (km.1 + 2 * km.2)) else 0 := by
        refine Finset.sum_congr rfl fun km _ ↦ ?_
        by_cases hsum : (km.1 * (km.1 + 1) / 2).toNat + km.2.natAbs ^ 2 = d
        · rw [ite_eq_left hsum, Finset.sum_eq_single
            ((km.1 * (km.1 + 1) / 2).toNat, km.2.natAbs ^ 2)]
          · simp
          · intro p _ hne; rw [ite_eq_right]; rintro ⟨h1, h2⟩
            apply hne; ext <;> [exact h1.symm; exact h2.symm]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_antidiagonal]; exact hsum
        · rw [ite_eq_right hsum]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [ite_eq_right]; rintro ⟨h1, h2⟩
          rw [Finset.mem_antidiagonal] at hp; exact hsum (by omega)
      rw [hcongr, Finset.sum_comm, hL_aux, Finset.sum_filter]
    have hR :
        coeff d (expand 2 (NeZero.ne 2) (pentagonalSeries (ℂ⟦X⟧)) *
          ∑' n : ℤ, C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
            (X : A) ^ pentagonal (-n)) =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
          ∑ j ∈ (Finset.Icc (-(M : ℤ)) M).filter
              (fun j : ℤ ↦ 2 * pentagonal (-j) + pentagonal (-n) = d),
            (n.negOnePow * j.negOnePow) • (expI (6 * n) + expI (-6 * n - 2)) := by
      rw [coeff_mul]
      have hcongr :
          ∑ p ∈ Finset.antidiagonal d,
            coeff p.1 (expand 2 (NeZero.ne 2) (pentagonalSeries (ℂ⟦X⟧))) *
            coeff p.2 (∑' n : ℤ, C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
              (X : A) ^ pentagonal (-n)) =
          ∑ p ∈ Finset.antidiagonal d,
            ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
              ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
                if 2 * pentagonal (-j) = p.1 ∧ pentagonal (-n) = p.2 then
                  (n.negOnePow * j.negOnePow) • (expI (6 * n) + expI (-6 * n - 2)) else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [coeff_expand_two_pentagonalSeries p.1 d (by omega), hcoeff_R p.2 (by omega),
          Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : 2 * pentagonal (-j) = p.1
        · by_cases h2 : pentagonal (-n) = p.2
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩,
              Units.smul_def, Units.smul_def, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul,
              Int.cast_mul]; ring
          · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h ↦ h2 h.2)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 h.1)]
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
      have hR_aux :
          (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
            ∑ p ∈ Finset.antidiagonal d,
              if 2 * pentagonal (-j) = p.1 ∧ pentagonal (-n) = p.2 then
                (n.negOnePow * j.negOnePow) • (expI (6 * n) + expI (-6 * n - 2)) else 0) =
          ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
            if 2 * pentagonal (-j) + pentagonal (-n) = d then
              (n.negOnePow * j.negOnePow) • (expI (6 * n) + expI (-6 * n - 2)) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hsum : 2 * pentagonal (-j) + pentagonal (-n) = d
        · rw [ite_eq_left hsum, Finset.sum_eq_single (2 * pentagonal (-j), pentagonal (-n))]
          · simp
          · intro p _ hne; rw [ite_eq_right]; rintro ⟨h1, h2⟩
            apply hne; ext <;> [exact h1.symm; exact h2.symm]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_antidiagonal]; exact hsum
        · rw [ite_eq_right hsum]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [ite_eq_right]; rintro ⟨h1, h2⟩
          rw [Finset.mem_antidiagonal] at hp; exact hsum (by omega)
      rw [hR_aux, Finset.sum_filter]
    rw [hL, hR]
    set Fkm := (Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2) ×ˢ
        Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
      (fun km : ℤ × ℤ ↦ (km.1 * (km.1 + 1) / 2).toNat + km.2.natAbs ^ 2 = d)
    set Frm := (Finset.Icc (-(3 * (M : ℤ) + 1)) (3 * (M : ℤ) + 1) ×ˢ
        Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
      (fun rm : ℤ × ℤ ↦
        ((rm.1 - 2 * rm.2) * (rm.1 - 2 * rm.2 + 1) / 2).toNat + rm.2.natAbs ^ 2 = d)
    have hbij_rm :
        (∑ km ∈ Fkm, km.2.negOnePow • expI (2 * (km.1 + 2 * km.2))) =
        ∑ rm ∈ Frm, rm.2.negOnePow • expI (2 * rm.1) := by
      refine Finset.sum_nbij' (fun km ↦ (km.1 + 2 * km.2, km.2))
        (fun rm ↦ (rm.1 - 2 * rm.2, rm.2)) ?_ ?_ ?_ ?_ ?_
      · intro km hkm
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Fkm, Frm] at hkm ⊢
        have hk := abs_le_of_tri_le (k := km.1) (d := d) (by omega)
        have hm : km.2.natAbs ≤ d + 1 := by nlinarith
        refine ⟨⟨⟨?_, ?_⟩, hkm.1.2⟩, ?_⟩
        · dsimp only [M]; omega
        · dsimp only [M]; omega
        · simpa [add_sub_cancel_right] using hkm.2
      · intro rm hrm
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Fkm, Frm] at hrm ⊢
        have hk := abs_le_of_tri_le (k := rm.1 - 2 * rm.2) (d := d) (by omega)
        exact ⟨⟨⟨by omega, by omega⟩, hrm.1.2⟩, hrm.2⟩
      · intro km _; ext <;> [dsimp only; rfl]; omega
      · intro rm _; ext <;> [dsimp only; rfl]; omega
      · intro km _; rfl
    have hsplit_r :
        (∑ rm ∈ Frm, rm.2.negOnePow • expI (2 * rm.1)) =
        ∑ r ∈ Finset.Icc (-(3 * (M : ℤ) + 1)) (3 * (M : ℤ) + 1),
          ∑ m ∈ (Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
            (fun m : ℤ ↦ ((r - 2 * m) * (r - 2 * m + 1) / 2).toNat + m.natAbs ^ 2 = d),
            m.negOnePow • expI (2 * r) := by
      dsimp only [Frm]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hbij_rm, hsplit_r, split_Icc_mod_three]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [mod_three_one_cancel (expI (2 * (3 * n + 1))), add_zero]
    have h0 :
        (∑ m ∈ (Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
            (fun m : ℤ ↦ ((3 * n - 2 * m) * (3 * n - 2 * m + 1) / 2).toNat +
              m.natAbs ^ 2 = d),
          m.negOnePow • expI (2 * (3 * n))) =
        ∑ j ∈ (Finset.Icc (-(M : ℤ)) M).filter
            (fun j : ℤ ↦ 2 * pentagonal (-j) + pentagonal (-n) = d),
          (n.negOnePow * j.negOnePow) • expI (6 * n) := by
      refine Finset.sum_nbij' (fun m ↦ n - m) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        have hexp : 2 * pentagonal (-(n - m)) + pentagonal (-n) = d := by
          rw [← mod_three_zero_exp (n := n) (j := n - m), sub_sub_cancel]
          exact hm.2
        have hle := abs_le_pentagonal_neg (n - m)
        rw [Finset.mem_Icc]
        exact ⟨⟨by dsimp only [M]; omega, by dsimp only [M]; omega⟩, hexp⟩
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        have hexp : ((3 * n - 2 * (n - j)) * (3 * n - 2 * (n - j) + 1) / 2).toNat +
            (n - j).natAbs ^ 2 = d :=
          mod_three_zero_exp.trans hj.2
        have hm_le : (n - j).natAbs ≤ d + 1 := by nlinarith
        rw [Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hexp⟩
      · intro m _; omega
      · intro j _; omega
      · intro m _
        rw [show 2 * (3 * n) = 6 * n by ring,
          show n.negOnePow * (n - m).negOnePow = m.negOnePow by
            rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, ← mul_assoc,
              ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, one_mul]]
    have h2 :
        (∑ m ∈ (Finset.Icc (-(d : ℤ) - 1) (d + 1)).filter
            (fun m : ℤ ↦ ((-3 * n - 1 - 2 * m) * (-3 * n - 1 - 2 * m + 1) / 2).toNat +
              m.natAbs ^ 2 = d),
          m.negOnePow • expI (2 * (-3 * n - 1))) =
        ∑ j ∈ (Finset.Icc (-(M : ℤ)) M).filter
            (fun j : ℤ ↦ 2 * pentagonal (-j) + pentagonal (-n) = d),
          (n.negOnePow * j.negOnePow) • expI (-6 * n - 2) := by
      refine Finset.sum_nbij' (fun m ↦ n + m) (fun j ↦ -n + j) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        have hexp : 2 * pentagonal (-(n + m)) + pentagonal (-n) = d := by
          rw [← mod_three_two_exp (n := n) (j := n + m), show -n + (n + m) = m by ring]
          exact hm.2
        have hle := abs_le_pentagonal_neg (n + m)
        rw [Finset.mem_Icc]
        exact ⟨⟨by dsimp only [M]; omega, by dsimp only [M]; omega⟩, hexp⟩
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        have hexp : ((-3 * n - 1 - 2 * (-n + j)) * (-3 * n - 1 - 2 * (-n + j) + 1) / 2).toNat +
            (-n + j).natAbs ^ 2 = d :=
          mod_three_two_exp.trans hj.2
        have hm_le : (-n + j).natAbs ≤ d + 1 := by nlinarith
        rw [Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hexp⟩
      · intro m _; omega
      · intro j _; omega
      · intro m _
        rw [show 2 * (-3 * n - 1) = -6 * n - 2 by ring,
          show n.negOnePow * (n + m).negOnePow = m.negOnePow by
            rw [Int.negOnePow_add, ← mul_assoc, ← Int.negOnePow_add, ← two_mul,
              Int.negOnePow_two_mul, one_mul]]
    rw [h0, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_add]
  rw [hprod_side, hsum_side] at hP12
  exact (PowerSeries.isUnit_expand_pentagonalSeries (ℂ⟦X⟧) (NeZero.ne 2)).mul_left_cancel hP12

private lemma jacobi_plus_two_complex :
    (∑' k : ℤ, C (k.negOnePow • cosScaledInt ℂ (6 * k + 1)) *
      (X : (ℂ⟦X⟧)⟦X⟧) ^ pentagonal (-k)) =
    C (cosScaled ℂ 1) *
      (∏' j : ℕ, (1 - (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
        (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) := by
  set A := (ℂ⟦X⟧)⟦X⟧
  have hqpi := congrArg (fun F : A ↦ C (expI 1) * F) quintuple_product_identity_complex
  have hlhs :
      C (expI 1) *
        ((1 + C (expI (-2))) *
          (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
            (X : A) ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : A) ^ (2 * j + 1) +
            (X : A) ^ (2 * (2 * j + 1))))) =
      C (C (2 : ℂ)) * (C (cosScaled ℂ 1) *
        (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
        (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
          (X : A) ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : A) ^ (2 * j + 1) +
          (X : A) ^ (2 * (2 * j + 1))))) := by
    have hcos1 : C (expI 1) * (1 + C (expI (-2))) = C (C (2 : ℂ)) * C (cosScaled ℂ 1) := by
      rw [mul_add, mul_one, ← map_mul, expI_mul_expI, show (1 : ℤ) + (-2) = -1 by norm_num,
        ← map_add, expI_add_expI_neg 1, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
        cosScaledInt_natCast, ← map_ofNat (C : ℂ →+* ℂ⟦X⟧) 2, map_mul]
    calc C (expI 1) *
          ((1 + C (expI (-2))) * (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
            (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
              (X : A) ^ (2 * (j + 1)))) *
            (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : A) ^ (2 * j + 1) +
              (X : A) ^ (2 * (2 * j + 1)))))
        = (C (expI 1) * (1 + C (expI (-2)))) * (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
            (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
              (X : A) ^ (2 * (j + 1)))) *
            (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : A) ^ (2 * j + 1) +
              (X : A) ^ (2 * (2 * j + 1)))) := by ring
      _ = _ := by rw [hcos1]; ring
  have hrhs :
      C (expI 1) *
        (∑' n : ℤ, C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
          (X : A) ^ pentagonal (-n)) =
      C (C (2 : ℂ)) *
        (∑' k : ℤ, C (k.negOnePow • cosScaledInt ℂ (6 * k + 1)) * (X : A) ^ pentagonal (-k)) := by
    refine PowerSeries.ext fun d ↦ ?_
    have hsum1 : HasSum
        (fun n : ℤ ↦ C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
          (X : A) ^ pentagonal (-n))
        (mk fun r ↦ ∑ n ∈ Finset.Icc (-(2 * (r : ℤ) + 2)) (2 * (r : ℤ) + 2),
          if pentagonal (-n) = r then n.negOnePow • (expI (6 * n) + expI (-6 * n - 2)) else 0) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := ℂ⟦X⟧)]
      intro r
      have hsum_eq :
          (∑ n ∈ Finset.Icc (-(2 * (r : ℤ) + 2)) (2 * (r : ℤ) + 2),
            if pentagonal (-n) = r then
              n.negOnePow • (expI (6 * n) + expI (-6 * n - 2)) else 0) =
          ∑ n ∈ Finset.Icc (-(2 * (r : ℤ) + 2)) (2 * (r : ℤ) + 2),
            coeff r (C (n.negOnePow • (expI (6 * n) + expI (-6 * n - 2))) *
              (X : A) ^ pentagonal (-n)) :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
      rw [coeff_mk, hsum_eq]
      refine hasSum_sum_of_ne_finset_zero (α := ℂ⟦X⟧) (L := SummationFilter.unconditional _)
        fun n hn ↦ ?_
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro heq
      have hle := abs_le_pentagonal_neg n
      omega
    have hsum2 : HasSum
        (fun k : ℤ ↦ C (k.negOnePow • cosScaledInt ℂ (6 * k + 1)) * (X : A) ^ pentagonal (-k))
        (mk fun r ↦ ∑ k ∈ Finset.Icc (-(2 * (r : ℤ) + 2)) (2 * (r : ℤ) + 2),
          if pentagonal (-k) = r then k.negOnePow • cosScaledInt ℂ (6 * k + 1) else 0) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := ℂ⟦X⟧)]
      intro r
      have hsum_eq :
          (∑ k ∈ Finset.Icc (-(2 * (r : ℤ) + 2)) (2 * (r : ℤ) + 2),
            if pentagonal (-k) = r then k.negOnePow • cosScaledInt ℂ (6 * k + 1) else 0) =
          ∑ k ∈ Finset.Icc (-(2 * (r : ℤ) + 2)) (2 * (r : ℤ) + 2),
            coeff r (C (k.negOnePow • cosScaledInt ℂ (6 * k + 1)) * (X : A) ^ pentagonal (-k)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
      rw [coeff_mk, hsum_eq]
      refine hasSum_sum_of_ne_finset_zero (α := ℂ⟦X⟧) (L := SummationFilter.unconditional _)
        fun k hk ↦ ?_
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro heq
      have hle := abs_le_pentagonal_neg k
      omega
    rw [hsum1.tsum_eq, hsum2.tsum_eq, coeff_C_mul, coeff_C_mul, coeff_mk, coeff_mk,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
        mul_left_comm (expI 1), mul_add (expI 1), expI_mul_expI, expI_mul_expI,
        show (1 : ℤ) + 6 * k = 6 * k + 1 by ring,
        show (1 : ℤ) + (-6 * k - 2) = -(6 * k + 1) by ring, expI_add_expI_neg (6 * k + 1),
        ← map_ofNat (C : ℂ →+* ℂ⟦X⟧) 2]
      ring
    · simp
  rw [hlhs, hrhs] at hqpi
  ext d m
  have hdm := congrArg (fun F : A ↦ coeff m (coeff d F)) hqpi
  rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul] at hdm
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hdm.symm

private lemma coeff_tsum_pent (S : Type*) [CommRing S] [Algebra ℚ S]
    [TopologicalSpace (S⟦X⟧)] [T2Space (S⟦X⟧)] (r : ℕ) :
    coeff r (∑' k : ℤ, C (k.negOnePow • cosScaledInt S (6 * k + 1)) *
      (X : (S⟦X⟧)⟦X⟧) ^ pentagonal (-k)) =
    ∑ k ∈ Finset.Icc (-(2 * (r : ℤ) + 2)) (2 * (r : ℤ) + 2),
      if pentagonal (-k) = r then k.negOnePow • cosScaledInt S (6 * k + 1) else 0 := by
  have hhs : HasSum
      (fun k : ℤ ↦ C (k.negOnePow • cosScaledInt S (6 * k + 1)) *
        (X : (S⟦X⟧)⟦X⟧) ^ pentagonal (-k))
      (mk fun s ↦ ∑ k ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
        if pentagonal (-k) = s then k.negOnePow • cosScaledInt S (6 * k + 1) else 0) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := S⟦X⟧)]
    intro s
    have hsum_eq :
        (∑ k ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
          if pentagonal (-k) = s then k.negOnePow • cosScaledInt S (6 * k + 1) else 0) =
        ∑ k ∈ Finset.Icc (-(2 * (s : ℤ) + 2)) (2 * (s : ℤ) + 2),
          coeff s (C (k.negOnePow • cosScaledInt S (6 * k + 1)) *
            (X : (S⟦X⟧)⟦X⟧) ^ pentagonal (-k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [coeff_mk, hsum_eq]
    refine hasSum_sum_of_ne_finset_zero (α := S⟦X⟧) (L := SummationFilter.unconditional _)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro heq
    have hle := abs_le_pentagonal_neg k
    omega
  rw [hhs.tsum_eq, coeff_mk]

/-- **Lemma 3.2 (2) (pentagonal cosine form)**:
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k+1)/2} \cos((6k+1)Y) =
\cos Y \cdot \prod_{j \ge 1} (1 - q^j)(1 + 2\cos(2Y)q^j + q^{2j})(1 - 2\cos(4Y)q^{2j-1} + q^{4j-2})$
in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem jacobi_plus_two_pentagonal (R : Type*) [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] [T2Space R] :
    (∑' k : ℤ, C (k.negOnePow • cosScaledInt R (6 * k + 1)) *
      (X : (R⟦X⟧)⟦X⟧) ^ pentagonal (-k)) =
    C (cosScaled R 1) *
      (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 - C (2 * cosScaled R 4) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) := by
  have hdvd_1 : ∀ (S : Type) [CommRing S],
      ∀ r, ∃ B, ∀ i, B ≤ i → X ^ (r + 1) ∣ (1 - (X : (S⟦X⟧)⟦X⟧) ^ (i + 1)) - 1 := by
    intro S _ r
    refine ⟨r + 1, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : (S⟦X⟧)⟦X⟧) (by omega))
  have hdvd_cos2 : ∀ (S : Type) [CommRing S] [Algebra ℚ S],
      ∀ r, ∃ B, ∀ i, B ≤ i →
        X ^ (r + 1) ∣ (1 + C (2 * cosScaled S 2) * (X : (S⟦X⟧)⟦X⟧) ^ (i + 1) +
          (X : (S⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 := by
    intro S _ _ r
    refine ⟨r + 1, fun i hi ↦ ?_⟩
    rw [show (1 + C (2 * cosScaled S 2) * (X : (S⟦X⟧)⟦X⟧) ^ (i + 1) +
        (X : (S⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 =
      (X : (S⟦X⟧)⟦X⟧) ^ (i + 1) * (C (2 * cosScaled S 2) + (X : (S⟦X⟧)⟦X⟧) ^ (i + 1)) by
        rw [two_mul (i + 1), pow_add]; ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (X : (S⟦X⟧)⟦X⟧) (by omega)) _
  have hdvd_cos4 : ∀ (S : Type) [CommRing S] [Algebra ℚ S],
      ∀ r, ∃ B, ∀ i, B ≤ i →
        X ^ (r + 1) ∣ (1 - C (2 * cosScaled S 4) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * i + 1) +
          (X : (S⟦X⟧)⟦X⟧) ^ (2 * (2 * i + 1))) - 1 := by
    intro S _ _ r
    refine ⟨r + 1, fun i hi ↦ ?_⟩
    rw [show (1 - C (2 * cosScaled S 4) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * i + 1) +
        (X : (S⟦X⟧)⟦X⟧) ^ (2 * (2 * i + 1))) - 1 =
      (X : (S⟦X⟧)⟦X⟧) ^ (2 * i + 1) *
        (-C (2 * cosScaled S 4) + (X : (S⟦X⟧)⟦X⟧) ^ (2 * i + 1)) by
        rw [two_mul (2 * i + 1), pow_add]; ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (X : (S⟦X⟧)⟦X⟧) (by omega)) _
  have hQ :
      (∑' k : ℤ, C (k.negOnePow • cosScaledInt ℚ (6 * k + 1)) *
        (X : (ℚ⟦X⟧)⟦X⟧) ^ pentagonal (-k)) =
      C (cosScaled ℚ 1) *
        (∏' j : ℕ, (1 - (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1))) *
        (∏' j : ℕ, (1 + C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1) +
          (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - C (2 * cosScaled ℚ 4) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
          (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) := by
    refine map_C_map_C_injective_rat_complex ?_
    have hC_eq := jacobi_plus_two_complex
    refine PowerSeries.ext fun d ↦ ?_
    have h1 := congrArg (coeff d) hC_eq
    have hC_lhs :
        coeff d (∑' k : ℤ, C (k.negOnePow • cosScaledInt ℂ (6 * k + 1)) *
          (X : (ℂ⟦X⟧)⟦X⟧) ^ pentagonal (-k)) =
        ∑ k ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2),
          if pentagonal (-k) = d then k.negOnePow • cosScaledInt ℂ (6 * k + 1) else 0 :=
      coeff_tsum_pent ℂ d
    rw [hC_lhs] at h1
    rw [PowerSeries.coeff_map, coeff_tsum_pent ℚ d, map_sum]
    have hsum_eq :
        (∑ k ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2),
          PowerSeries.map (algebraMap ℚ ℂ)
            (if pentagonal (-k) = d then k.negOnePow • cosScaledInt ℚ (6 * k + 1) else 0)) =
        ∑ k ∈ Finset.Icc (-(2 * (d : ℤ) + 2)) (2 * (d : ℤ) + 2),
          if pentagonal (-k) = d then k.negOnePow • cosScaledInt ℂ (6 * k + 1) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with heq
      · have hC : PowerSeries.map (algebraMap ℚ ℂ) (cosScaledInt ℚ (6 * k + 1)) =
            cosScaledInt ℂ (6 * k + 1) := by
          have := congrArg (coeff 0) (map_C_cosScaledInt (algebraMap ℚ ℂ) (6 * k + 1))
          simpa using this
        rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, hC]
      · simp
    have hpushC :
        PowerSeries.map (PowerSeries.map (algebraMap ℚ ℂ))
          (C (cosScaled ℚ 1) *
            (∏' j : ℕ, (1 - (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1))) *
            (∏' j : ℕ, (1 + C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1) +
              (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
            (∏' j : ℕ, (1 - C (2 * cosScaled ℚ 4) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
              (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1))))) =
        C (cosScaled ℂ 1) *
          (∏' j : ℕ, (1 - (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1) +
            (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
            (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) := by
      have hfactor2 :
          (∏' i : ℕ, PowerSeries.map (PowerSeries.map (algebraMap ℚ ℂ))
            (1 + C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
              (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) =
          ∏' j : ℕ, (1 + C (2 * cosScaled ℂ 2) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1) +
            (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (j + 1))) := by
        congr 1; funext j
        have hcos : PowerSeries.map (algebraMap ℚ ℂ) (cosScaled ℚ 2) = cosScaled ℂ 2 := by
          have := congrArg (coeff 0) (map_C_cosScaled (algebraMap ℚ ℂ) 2)
          simpa using this
        rw [map_add, map_add, map_one, map_mul, map_pow, map_pow, PowerSeries.map_X,
          map_C, map_mul, map_ofNat (PowerSeries.map (algebraMap ℚ ℂ)) 2, hcos]
      have hfactor4 :
          (∏' i : ℕ, PowerSeries.map (PowerSeries.map (algebraMap ℚ ℂ))
            (1 - C (2 * cosScaled ℚ 4) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * i + 1) +
              (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (2 * i + 1)))) =
          ∏' j : ℕ, (1 - C (2 * cosScaled ℂ 4) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
            (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1))) := by
        congr 1; funext j
        have hcos : PowerSeries.map (algebraMap ℚ ℂ) (cosScaled ℚ 4) = cosScaled ℂ 4 := by
          have := congrArg (coeff 0) (map_C_cosScaled (algebraMap ℚ ℂ) 4)
          simpa using this
        rw [map_add, map_sub, map_one, map_mul, map_pow, map_pow, PowerSeries.map_X,
          map_C, map_mul, map_ofNat (PowerSeries.map (algebraMap ℚ ℂ)) 2, hcos]
      rw [map_mul, map_mul, map_mul, map_C_cosScaled,
        map_tprod_of_X_pow_dvd (algebraMap ℚ ℂ) (hdvd_1 ℚ),
        map_tprod_of_X_pow_dvd (algebraMap ℚ ℂ) (hdvd_cos2 ℚ),
        map_tprod_of_X_pow_dvd (algebraMap ℚ ℂ) (hdvd_cos4 ℚ)]
      simp only [map_sub, map_one, map_pow, PowerSeries.map_X, hfactor2, hfactor4]
    rw [hsum_eq, h1, ← hpushC]
  let Ψ := PowerSeries.map (PowerSeries.map (algebraMap ℚ R))
  have hpush := congrArg Ψ hQ
  have hmap_tprod_top : ∀ {f : ℕ → (ℚ⟦X⟧)⟦X⟧},
      (∀ r, ∃ B, ∀ i, B ≤ i → X ^ (r + 1) ∣ f i - 1) →
      Ψ (∏' i : ℕ, f i) = ∏' i : ℕ, Ψ (f i) := by
    intro f hf
    refine PowerSeries.ext fun r ↦ ?_
    choose B hB using hf
    have hfin1 : HasProd f (mk fun k ↦ coeff k (∏ i ∈ Finset.range (B k), f i)) :=
      WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B k))
        fun k i hi ↦ hB k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    have hfR : ∀ k i, B k ≤ i → X ^ (k + 1) ∣ Ψ (f i) - 1 := by
      intro k i hi; obtain ⟨q, hq⟩ := hB k i hi; refine ⟨Ψ q, ?_⟩
      have hq' := congrArg Ψ hq
      simp only [Ψ, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X] at hq'
      exact hq'
    have hfin2 : HasProd (fun i ↦ Ψ (f i))
        (mk fun k ↦ coeff k (∏ i ∈ Finset.range (B k), Ψ (f i))) :=
      WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B k))
        fun k i hi ↦ hfR k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    rw [hfin1.tprod_eq, hfin2.tprod_eq, coeff_map, coeff_mk, coeff_mk, ← map_prod Ψ, coeff_map]
  have hX : Ψ (X : (ℚ⟦X⟧)⟦X⟧) = (X : (R⟦X⟧)⟦X⟧) := PowerSeries.map_X _
  have hfactor2R :
      (∏' i : ℕ, Ψ (1 + C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
        (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) =
      ∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1))) := by
    congr 1; funext j
    have hcos : PowerSeries.map (algebraMap ℚ R) (cosScaled ℚ 2) = cosScaled R 2 := by
      have := congrArg (coeff 0) (map_C_cosScaled (algebraMap ℚ R) 2)
      simpa using this
    rw [show Ψ = PowerSeries.map (PowerSeries.map (algebraMap ℚ R)) from rfl,
      map_add, map_add, map_one, map_mul, map_pow, map_pow, PowerSeries.map_X,
      map_C, map_mul, map_ofNat (PowerSeries.map (algebraMap ℚ R)) 2, hcos]
  have hfactor4R :
      (∏' i : ℕ, Ψ (1 - C (2 * cosScaled ℚ 4) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * i + 1) +
        (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (2 * i + 1)))) =
      ∏' j : ℕ, (1 - C (2 * cosScaled R 4) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1))) := by
    congr 1; funext j
    have hcos : PowerSeries.map (algebraMap ℚ R) (cosScaled ℚ 4) = cosScaled R 4 := by
      have := congrArg (coeff 0) (map_C_cosScaled (algebraMap ℚ R) 4)
      simpa using this
    rw [show Ψ = PowerSeries.map (PowerSeries.map (algebraMap ℚ R)) from rfl,
      map_add, map_sub, map_one, map_mul, map_pow, map_pow, PowerSeries.map_X,
      map_C, map_mul, map_ofNat (PowerSeries.map (algebraMap ℚ R)) 2, hcos]
  dsimp only [Ψ] at hpush
  rw [map_mul, map_mul, map_mul, map_C_cosScaled, hmap_tprod_top (hdvd_1 ℚ),
    hmap_tprod_top (hdvd_cos2 ℚ), hmap_tprod_top (hdvd_cos4 ℚ)] at hpush
  simp only [map_sub, map_one, map_pow, hX] at hpush
  rw [show (∏' i : ℕ, PowerSeries.map (PowerSeries.map (algebraMap ℚ R))
      (1 + C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
        (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) =
    (∏' i : ℕ, Ψ (1 + C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
      (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) from rfl,
    show (∏' i : ℕ, PowerSeries.map (PowerSeries.map (algebraMap ℚ R))
      (1 - C (2 * cosScaled ℚ 4) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * i + 1) +
        (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (2 * i + 1)))) =
    (∏' i : ℕ, Ψ (1 - C (2 * cosScaled ℚ 4) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * i + 1) +
      (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (2 * i + 1)))) from rfl,
    hfactor2R, hfactor4R] at hpush
  refine PowerSeries.ext fun d ↦ ?_
  have hd := congrArg (coeff d) hpush
  rw [coeff_map, coeff_tsum_pent ℚ d] at hd
  rw [← hd, coeff_tsum_pent R d, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with heq
  · have hC : PowerSeries.map (algebraMap ℚ R) (cosScaledInt ℚ (6 * k + 1)) =
        cosScaledInt R (6 * k + 1) := by
      have := congrArg (coeff 0) (map_C_cosScaledInt (algebraMap ℚ R) (6 * k + 1))
      simpa using this
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, hC]
  · simp

/-- **Lemma 3.2 (2)** (`Lemma \ref{jacobi_plus}` (2) of Amdeberhan–Ono–Singh):
$\frac{1}{2} \sum_{n \in \mathbb{Z}} \chi_{12}(n) q^{(n^2-1)/24} \cos(nY) =
\cos Y \cdot \prod_{j \ge 1} (1 - q^j)(1 + 2\cos(2Y)q^j + q^{2j})(1 - 2\cos(4Y)q^{2j-1} + q^{4j-2})$
in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem jacobi_plus_two (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [T2Space R] :
    C (C (algebraMap ℚ R (1 / 2 : ℚ))) *
      ∑' n : ℤ, C ((TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n) *
        (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 24).toNat =
    C (cosScaled R 1) *
      (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 - C (2 * cosScaled R 4) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) := by
  rw [half_tsum_kronecker_twelve_cos R]
  exact jacobi_plus_two_pentagonal R

end QuintupleAndJacobiPlusTwo

end Papers.arxiv_2407_08437

end
