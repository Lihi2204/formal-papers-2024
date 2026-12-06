module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121v2, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2409_06121.MexFibers

/-!
# Formal Power Series Generating Functions and Fiber Expansions

Ordinary generating series in `R⟦X⟧` (under `PowerSeries.WithPiTopology`) for the restricted
overpartition minimal-excludant classes, arithmetic mex sums, and prefix-restricted overpartition
counts of Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma (*"On new minimal excludants of
overpartitions related to some $q$-series of Ramanujan"*, `arXiv:2409.06121v2`):

1. Generating series `restrictedOmexSeries`, `restrictedOmoexSeries`, `restrictedTildeOmexSeries`,
   `restrictedTildeOmoexSeries`, `sigmaOmexSeries`, `sigmaOmoexSeries`,
   `sigmaRestrictedOmexSeries`, `sigmaRestrictedOmoexSeries`, `sigmaRestrictedHalfOmoexSeries`,
   `noOverlinePrefixSeries`, and `noOddOverlinePrefixSeries` over arbitrary commutative semirings.
2. Product factorizations `noOverlinePrefixSeries_eq_overpartitionSeries_mul_invOfUnit` and
   `noOddOverlinePrefixSeries_eq_oddOverpartitionSeries_mul_invOfUnit` expressing prefix counts via
   `QAnalogue.qPochhammer`.
3. Fiber-sum generating series representations (`restrictedOmexSeries_eq_tsum`,
   `restrictedOmoexSeries_eq_tsum`, `restrictedTildeOmexSeries_eq_tsum`,
   `restrictedTildeOmoexSeries_eq_tsum`, `sigmaRestrictedOmexSeries_eq_tsum`,
   `sigmaRestrictedHalfOmoexSeries_eq_tsum`).

## Main declarations

- Generating series: `restrictedOmexSeries`, `restrictedOmoexSeries`, `restrictedTildeOmexSeries`,
  `restrictedTildeOmoexSeries`, `sigmaOmexSeries`, `sigmaOmoexSeries`,
  `sigmaRestrictedOmexSeries`, `sigmaRestrictedOmoexSeries`, `sigmaRestrictedHalfOmoexSeries`,
  `noOverlinePrefixSeries`, `noOddOverlinePrefixSeries`.
- Prefix & fiber expansions: `noOverlinePrefixSeries_eq_overpartitionSeries_mul_invOfUnit`,
  `noOddOverlinePrefixSeries_eq_oddOverpartitionSeries_mul_invOfUnit`,
  `restrictedOmexSeries_eq_tsum`, `restrictedOmoexSeries_eq_tsum`,
  `restrictedTildeOmexSeries_eq_tsum`, `restrictedTildeOmoexSeries_eq_tsum`,
  `sigmaRestrictedOmexSeries_eq_tsum`, `sigmaRestrictedHalfOmoexSeries_eq_tsum`.

## Source correspondence

- Section 1.1--1.2 generating functions (`\overline{M}(q)`, `\overline{M}_o(q)`, `\widetilde{M}(q)`,
  `\widetilde{M}_o(q)`, `\sigma\overline{M}(q)`, `\sigma\overline{M}_o(q)`):
  `restrictedOmexSeries`, `restrictedOmoexSeries`, `restrictedTildeOmexSeries`,
  `restrictedTildeOmoexSeries`, `sigmaOmexSeries`, `sigmaOmoexSeries`,
  `sigmaRestrictedOmexSeries`, `sigmaRestrictedHalfOmoexSeries`.
- Section 3.1--3.5 fiber generating functions:
  `restrictedOmexSeries_eq_tsum`, `restrictedOmoexSeries_eq_tsum`,
  `restrictedTildeOmexSeries_eq_tsum`, `restrictedTildeOmoexSeries_eq_tsum`,
  `sigmaRestrictedOmexSeries_eq_tsum`, `sigmaRestrictedHalfOmoexSeries_eq_tsum`.

## Formalization Notes

- Section 1.2 defines `\sigma\mathrm{omex}(n)` and `\sigma\mathrm{omoex}(n)` over unrestricted
  overpartitions, whereas Sections 3.4--3.5 expand `sigmaRestrictedOmexSeries` and
  `sigmaRestrictedHalfOmoexSeries`.
-/

public section

namespace Papers.arxiv_2409_06121

open Nat.Partition
open PowerSeries (C X invOfUnit)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Private Power Series Helpers -/

private lemma two_mul_tri_gs (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma le_tri_gs (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have := two_mul_tri_gs k; rcases k with _ | _ <;> [simp; nlinarith]

private lemma dvd_smul_of_dvd_gs {R : Type*} [CommRing R] {c : R} {a b : R⟦X⟧}
    (h : a ∣ b) : a ∣ c • b := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨c • k, (mul_smul_comm c a k).symm⟩

private lemma cc_qPochhammer_of_cc_zero_gs {R : Type*} [CommRing R] {a q : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (k : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer a q k) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [ha]

private lemma hasSum_of_X_pow_dvd_gs {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧} (B : ℕ → ℕ)
    (hsupp : ∀ d m, B d ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f m)
    (heq : ∀ d, PowerSeries.coeff d (∑ m ∈ Finset.range (B d), f m) = PowerSeries.coeff d g) :
    HasSum f g := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

private lemma summable_of_X_pow_dvd_gs {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hsupp : ∀ d, ∃ B, ∀ m, B ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f m) :
    Summable f := by
  choose B hB using hsupp
  refine ⟨PowerSeries.mk fun d ↦ PowerSeries.coeff d (∑ m ∈ Finset.range (B d), f m), ?_⟩
  refine hasSum_of_X_pow_dvd_gs B hB fun d ↦ ?_
  rw [PowerSeries.coeff_mk]

/-! ### Generating Series for Overpartition Minimal Excludants -/

section GeneratingSeries

/-- Ordinary generating series `\overline{M}(q) = \sum_{n \ge 0} \overline{m}(n) X^n` of
restricted overpartitions for `omex`. -/
@[expose] noncomputable def restrictedOmexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (restrictedOmexCount n : R)

lemma restrictedOmexSeries_def (R : Type*) [Semiring R] :
    restrictedOmexSeries R = PowerSeries.mk fun n ↦ (restrictedOmexCount n : R) := rfl

@[simp, grind =]
lemma coeff_restrictedOmexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (restrictedOmexSeries R).coeff n = (restrictedOmexCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma map_restrictedOmexSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (restrictedOmexSeries R) = restrictedOmexSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\overline{M}_o(q) = \sum_{n \ge 0} \overline{m}_o(n) X^n` of
restricted odd overpartitions for `omoex`. -/
@[expose] noncomputable def restrictedOmoexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (restrictedOmoexCount n : R)

lemma restrictedOmoexSeries_def (R : Type*) [Semiring R] :
    restrictedOmoexSeries R = PowerSeries.mk fun n ↦ (restrictedOmoexCount n : R) := rfl

@[simp, grind =]
lemma coeff_restrictedOmoexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (restrictedOmoexSeries R).coeff n = (restrictedOmoexCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma map_restrictedOmoexSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (restrictedOmoexSeries R) = restrictedOmoexSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\widetilde{M}(q) = \sum_{n \ge 0} \widetilde{m}(n) X^n` of
restricted overpartitions for `tildeOmex`. -/
@[expose] noncomputable def restrictedTildeOmexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (restrictedTildeOmexCount n : R)

lemma restrictedTildeOmexSeries_def (R : Type*) [Semiring R] :
    restrictedTildeOmexSeries R = PowerSeries.mk fun n ↦ (restrictedTildeOmexCount n : R) := rfl

@[simp, grind =]
lemma coeff_restrictedTildeOmexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (restrictedTildeOmexSeries R).coeff n = (restrictedTildeOmexCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma constantCoeff_restrictedTildeOmexSeries (R : Type*) [Semiring R] :
    (restrictedTildeOmexSeries R).constantCoeff = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
lemma map_restrictedTildeOmexSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (restrictedTildeOmexSeries R) = restrictedTildeOmexSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\widetilde{M}_o(q) = \sum_{n \ge 0} \widetilde{m}_o(n) X^n` of
restricted odd overpartitions for `tildeOmoex`. -/
@[expose] noncomputable def restrictedTildeOmoexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (restrictedTildeOmoexCount n : R)

lemma restrictedTildeOmoexSeries_def (R : Type*) [Semiring R] :
    restrictedTildeOmoexSeries R = PowerSeries.mk fun n ↦ (restrictedTildeOmoexCount n : R) := rfl

@[simp, grind =]
lemma coeff_restrictedTildeOmoexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (restrictedTildeOmoexSeries R).coeff n = (restrictedTildeOmoexCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma constantCoeff_restrictedTildeOmoexSeries (R : Type*) [Semiring R] :
    (restrictedTildeOmoexSeries R).constantCoeff = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
lemma map_restrictedTildeOmoexSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (restrictedTildeOmoexSeries R) = restrictedTildeOmoexSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\sum_{n \ge 0} \sigma\mathrm{omex}(n) X^n` of the unrestricted
Section 1.2 arithmetic mex sum. -/
@[expose] noncomputable def sigmaOmexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sigmaOmex n : R)

lemma sigmaOmexSeries_def (R : Type*) [Semiring R] :
    sigmaOmexSeries R = PowerSeries.mk fun n ↦ (sigmaOmex n : R) := rfl

@[simp, grind =]
lemma coeff_sigmaOmexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (sigmaOmexSeries R).coeff n = (sigmaOmex n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma constantCoeff_sigmaOmexSeries (R : Type*) [Semiring R] :
    (sigmaOmexSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Ordinary generating series `\sum_{n \ge 0} \sigma\mathrm{omoex}(n) X^n` of the unrestricted
Section 1.2 arithmetic odd mex sum. -/
@[expose] noncomputable def sigmaOmoexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sigmaOmoex n : R)

lemma sigmaOmoexSeries_def (R : Type*) [Semiring R] :
    sigmaOmoexSeries R = PowerSeries.mk fun n ↦ (sigmaOmoex n : R) := rfl

@[simp, grind =]
lemma coeff_sigmaOmoexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (sigmaOmoexSeries R).coeff n = (sigmaOmoex n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma constantCoeff_sigmaOmoexSeries (R : Type*) [Semiring R] :
    (sigmaOmoexSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Ordinary generating series `\sigma\overline{M}(q) = \sum_{n \ge 0} \mathrm{sigmaRestrictedOmex}
(n) X^n` analyzed in Section 3.4. -/
@[expose] noncomputable def sigmaRestrictedOmexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sigmaRestrictedOmex n : R)

lemma sigmaRestrictedOmexSeries_def (R : Type*) [Semiring R] :
    sigmaRestrictedOmexSeries R = PowerSeries.mk fun n ↦ (sigmaRestrictedOmex n : R) := rfl

@[simp, grind =]
lemma coeff_sigmaRestrictedOmexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (sigmaRestrictedOmexSeries R).coeff n = (sigmaRestrictedOmex n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma map_sigmaRestrictedOmexSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (sigmaRestrictedOmexSeries R) = sigmaRestrictedOmexSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `\sum_{n \ge 0} \mathrm{sigmaRestrictedOmoex}(n) X^n`. -/
@[expose] noncomputable def sigmaRestrictedOmoexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sigmaRestrictedOmoex n : R)

lemma sigmaRestrictedOmoexSeries_def (R : Type*) [Semiring R] :
    sigmaRestrictedOmoexSeries R = PowerSeries.mk fun n ↦ (sigmaRestrictedOmoex n : R) := rfl

@[simp, grind =]
lemma coeff_sigmaRestrictedOmoexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (sigmaRestrictedOmoexSeries R).coeff n = (sigmaRestrictedOmoex n : R) :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating series `\sigma\overline{M}_o(q) = \sum_{n \ge 0}
\mathrm{sigmaRestrictedHalfOmoex}(n) X^n` analyzed in Section 3.5. -/
@[expose] noncomputable def sigmaRestrictedHalfOmoexSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sigmaRestrictedHalfOmoex n : R)

lemma sigmaRestrictedHalfOmoexSeries_def (R : Type*) [Semiring R] :
    sigmaRestrictedHalfOmoexSeries R =
      PowerSeries.mk fun n ↦ (sigmaRestrictedHalfOmoex n : R) := rfl

@[simp, grind =]
lemma coeff_sigmaRestrictedHalfOmoexSeries (R : Type*) [Semiring R] (n : ℕ) :
    (sigmaRestrictedHalfOmoexSeries R).coeff n = (sigmaRestrictedHalfOmoex n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma map_sigmaRestrictedHalfOmoexSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (sigmaRestrictedHalfOmoexSeries R) = sigmaRestrictedHalfOmoexSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Generating-series form of `two_mul_sigmaRestrictedHalfOmoex`. -/
theorem two_mul_sigmaRestrictedHalfOmoexSeries (R : Type*) [Semiring R] :
    2 * sigmaRestrictedHalfOmoexSeries R =
      sigmaRestrictedOmoexSeries R + restrictedOmoexSeries R := by
  ext n
  rw [two_mul, map_add, map_add, coeff_sigmaRestrictedHalfOmoexSeries,
    coeff_sigmaRestrictedOmoexSeries, coeff_restrictedOmoexSeries, ← Nat.cast_add, ← Nat.cast_add,
    ← two_mul, two_mul_sigmaRestrictedHalfOmoex]

/-- Ordinary generating series `P_k(q) = \sum_{n \ge 0} \mathrm{noOverlinePrefixCount}\ k\ n\ X^n`.
-/
@[expose] noncomputable def noOverlinePrefixSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (noOverlinePrefixCount k n : R)

lemma noOverlinePrefixSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    noOverlinePrefixSeries R k = PowerSeries.mk fun n ↦ (noOverlinePrefixCount k n : R) := rfl

@[simp, grind =]
lemma coeff_noOverlinePrefixSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (noOverlinePrefixSeries R k).coeff n = (noOverlinePrefixCount k n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma noOverlinePrefixSeries_zero (R : Type*) [Semiring R] :
    noOverlinePrefixSeries R 0 = overpartitionSeries R := by
  ext n; simp

/-- Ordinary generating series `Q_k(q) = \sum_{n \ge 0} \mathrm{noOddOverlinePrefixCount}\ k\ n\
X^n`. -/
@[expose] noncomputable def noOddOverlinePrefixSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (noOddOverlinePrefixCount k n : R)

lemma noOddOverlinePrefixSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    noOddOverlinePrefixSeries R k = PowerSeries.mk fun n ↦ (noOddOverlinePrefixCount k n : R) := rfl

@[simp, grind =]
lemma coeff_noOddOverlinePrefixSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (noOddOverlinePrefixSeries R k).coeff n = (noOddOverlinePrefixCount k n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
lemma noOddOverlinePrefixSeries_zero (R : Type*) [Semiring R] :
    noOddOverlinePrefixSeries R 0 = oddOverpartitionSeries R := by
  ext n; simp

end GeneratingSeries

/-! ### Prefix Product Factorizations and Fiber Generating Series -/

section PrefixAndFiberSeries
variable {R : Type*} [CommRing R]

private lemma coeff_X_pow_mul_series {d : ℕ} (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((X : R⟦X⟧) ^ d * f) =
      if d ≤ n then PowerSeries.coeff (n - d) f else 0 := by
  by_cases hdn : d ≤ n
  · rw [ite_eq_left hdn, PowerSeries.coeff_X_pow_mul']
    simp [hdn]
  · rw [ite_eq_right hdn, PowerSeries.coeff_X_pow_mul']
    simp [hdn]

/-- Recurrence step `P_k(q) = (1 + X^{k+1}) P_{k+1}(q)`. -/
theorem noOverlinePrefixSeries_eq_one_add_X_pow_mul (k : ℕ) :
    noOverlinePrefixSeries R k =
      (1 + (X : R⟦X⟧) ^ (k + 1)) * noOverlinePrefixSeries R (k + 1) := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_noOverlinePrefixSeries, coeff_noOverlinePrefixSeries,
    coeff_X_pow_mul_series, coeff_noOverlinePrefixSeries, noOverlinePrefixCount_eq_add,
    Nat.cast_add]
  split_ifs <;> simp

/-- Product representation `P_k(q) = \overline{P}(q) / (-q)_k` in `R⟦X⟧`. -/
theorem noOverlinePrefixSeries_eq_overpartitionSeries_mul_invOfUnit (k : ℕ) :
    noOverlinePrefixSeries R k =
      overpartitionSeries R * invOfUnit (QAnalogue.qPochhammer (-X) X k) 1 := by
  have hprod : QAnalogue.qPochhammer (-X) X k * noOverlinePrefixSeries R k =
      overpartitionSeries R := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [QAnalogue.qPochhammer_succ_right, mul_assoc, neg_mul, sub_neg_eq_add, ← pow_succ',
        ← noOverlinePrefixSeries_eq_one_add_X_pow_mul, ih]
  have hcc : PowerSeries.constantCoeff (QAnalogue.qPochhammer (-X : R⟦X⟧) X k) = 1 :=
    cc_qPochhammer_of_cc_zero_gs (by simp) k
  rw [← hprod, mul_comm (QAnalogue.qPochhammer (-X) X k), mul_assoc,
    PowerSeries.mul_invOfUnit (QAnalogue.qPochhammer (-X : R⟦X⟧) X k) 1 hcc, mul_one]

/-- Recurrence step `Q_k(q) = (1 + X^{2k+1}) Q_{k+1}(q)`. -/
theorem noOddOverlinePrefixSeries_eq_one_add_X_pow_mul (k : ℕ) :
    noOddOverlinePrefixSeries R k =
      (1 + (X : R⟦X⟧) ^ (2 * k + 1)) * noOddOverlinePrefixSeries R (k + 1) := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_noOddOverlinePrefixSeries, coeff_noOddOverlinePrefixSeries,
    coeff_X_pow_mul_series, coeff_noOddOverlinePrefixSeries, noOddOverlinePrefixCount_eq_add,
    Nat.cast_add]
  split_ifs <;> simp

/-- Product representation `Q_k(q) = \overline{P}_o(q) / (-q; q^2)_k` in `R⟦X⟧`. -/
theorem noOddOverlinePrefixSeries_eq_oddOverpartitionSeries_mul_invOfUnit (k : ℕ) :
    noOddOverlinePrefixSeries R k =
      oddOverpartitionSeries R * invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) k) 1 := by
  have hprod : QAnalogue.qPochhammer (-X) (X ^ 2) k * noOddOverlinePrefixSeries R k =
      oddOverpartitionSeries R := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [QAnalogue.qPochhammer_succ_right, mul_assoc, neg_mul, sub_neg_eq_add, ← pow_mul,
        ← pow_succ', ← noOddOverlinePrefixSeries_eq_one_add_X_pow_mul, ih]
  have hcc : PowerSeries.constantCoeff (QAnalogue.qPochhammer (-X : R⟦X⟧) (X ^ 2) k) = 1 :=
    cc_qPochhammer_of_cc_zero_gs (by simp) k
  rw [← hprod, mul_comm (QAnalogue.qPochhammer (-X) (X ^ 2) k), mul_assoc,
    PowerSeries.mul_invOfUnit (QAnalogue.qPochhammer (-X : R⟦X⟧) (X ^ 2) k) 1 hcc, mul_one]

/-- Fiber generating series for `restrictedOmexFiberCount (m + 1) n`. -/
lemma restrictedOmexFiberSeries_eq (m : ℕ) :
    (PowerSeries.mk fun n ↦ (restrictedOmexFiberCount (m + 1) n : R)) =
      overpartitionSeries R * ((X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 - X ^ (m + 1)) *
        invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) := by
  have hfib : (PowerSeries.mk fun n ↦ (restrictedOmexFiberCount (m + 1) n : R)) =
      (X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 - X ^ (m + 1)) * noOverlinePrefixSeries R (m + 1) := by
    ext n
    have hrec := congrArg (Nat.cast (R := R))
      (restrictedOmexFiberCount_add_eq (m := m + 1) (Nat.succ_pos m) n)
    simp only [Nat.add_sub_cancel, Nat.cast_add] at hrec
    have hpow : (X : R⟦X⟧) ^ ((m + 1) * m / 2) * X ^ (m + 1) * noOverlinePrefixSeries R (m + 1) =
        (X : R⟦X⟧) ^ ((m + 1) * m / 2 + (m + 1)) * noOverlinePrefixSeries R (m + 1) := by
      rw [← pow_add]
    rw [PowerSeries.coeff_mk, mul_sub, mul_one, sub_mul, map_sub, hpow,
      coeff_X_pow_mul_series, coeff_X_pow_mul_series, coeff_noOverlinePrefixSeries,
      coeff_noOverlinePrefixSeries]
    rw [eq_sub_iff_add_eq]
    convert hrec using 2 <;> split_ifs <;> simp only [Nat.cast_zero]
  rw [hfib, noOverlinePrefixSeries_eq_overpartitionSeries_mul_invOfUnit]
  ring

/-- Fiber generating series for `restrictedOmoexFiberCount k n`. -/
lemma restrictedOmoexFiberSeries_eq (k : ℕ) :
    (PowerSeries.mk fun n ↦ (restrictedOmoexFiberCount k n : R)) =
      oddOverpartitionSeries R * ((X : R⟦X⟧) ^ (k ^ 2) * (1 - X ^ (2 * k + 1)) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) := by
  have hfib : (PowerSeries.mk fun n ↦ (restrictedOmoexFiberCount k n : R)) =
      (X : R⟦X⟧) ^ (k ^ 2) * (1 - X ^ (2 * k + 1)) * noOddOverlinePrefixSeries R (k + 1) := by
    ext n
    have hrec := congrArg (Nat.cast (R := R)) (restrictedOmoexFiberCount_add_eq k n)
    simp only [Nat.cast_add] at hrec
    have hexp : k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 := by ring
    have hpow : (X : R⟦X⟧) ^ (k ^ 2) * X ^ (2 * k + 1) * noOddOverlinePrefixSeries R (k + 1) =
        (X : R⟦X⟧) ^ (k + 1) ^ 2 * noOddOverlinePrefixSeries R (k + 1) := by
      rw [← pow_add, hexp]
    rw [PowerSeries.coeff_mk, mul_sub, mul_one, sub_mul, map_sub, hpow,
      coeff_X_pow_mul_series, coeff_X_pow_mul_series, coeff_noOddOverlinePrefixSeries,
      coeff_noOddOverlinePrefixSeries]
    rw [eq_sub_iff_add_eq]
    convert hrec using 2 <;> split_ifs <;> simp only [Nat.cast_zero]
  rw [hfib, noOddOverlinePrefixSeries_eq_oddOverpartitionSeries_mul_invOfUnit]
  ring

/-- Fiber generating series for `restrictedTildeOmexFiberCount (m + 1) n`. -/
lemma restrictedTildeOmexFiberSeries_eq (m : ℕ) :
    (PowerSeries.mk fun n ↦ (restrictedTildeOmexFiberCount (m + 1) n : R)) =
      overpartitionSeries R * ((X : R⟦X⟧) ^ ((m + 1) ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) := by
  have hfib : (PowerSeries.mk fun n ↦ (restrictedTildeOmexFiberCount (m + 1) n : R)) =
      (X : R⟦X⟧) ^ ((m + 1) ^ 2) * noOverlinePrefixSeries R (m + 1) := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_X_pow_mul_series, coeff_noOverlinePrefixSeries,
      restrictedTildeOmexFiberCount_eq (Nat.succ_pos m)]
    split_ifs <;> simp only [Nat.cast_zero]
  rw [hfib, noOverlinePrefixSeries_eq_overpartitionSeries_mul_invOfUnit]
  ring

/-- Fiber generating series for `restrictedTildeOmoexFiberCount k n`. -/
lemma restrictedTildeOmoexFiberSeries_eq (k : ℕ) :
    (PowerSeries.mk fun n ↦ (restrictedTildeOmoexFiberCount k n : R)) =
      X * oddOverpartitionSeries R * ((X : R⟦X⟧) ^ (2 * k ^ 2 + 2 * k) *
        invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) := by
  have hfib : (PowerSeries.mk fun n ↦ (restrictedTildeOmoexFiberCount k n : R)) =
      (X : R⟦X⟧) ^ (2 * k ^ 2 + 2 * k + 1) * noOddOverlinePrefixSeries R (k + 1) := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_X_pow_mul_series, coeff_noOddOverlinePrefixSeries,
      restrictedTildeOmoexFiberCount_eq]
    split_ifs <;> simp only [Nat.cast_zero]
  rw [hfib, noOddOverlinePrefixSeries_eq_oddOverpartitionSeries_mul_invOfUnit, pow_succ']
  ring

variable [TopologicalSpace R] [T2Space R]

private lemma series_eq_mul_tsum_of_fibers {P : R⟦X⟧} {fib : ℕ → ℕ → ℕ} {t : ℕ → R⟦X⟧}
    {w : ℕ → R} {seq : ℕ → ℕ}
    (hseq : ∀ n : ℕ, (seq n : R) = ∑ m ∈ Finset.range (n + 1), w m * (fib m n : R))
    (hfib : ∀ m : ℕ, (PowerSeries.mk fun n ↦ (fib m n : R)) = P * t m)
    (hvan : ∀ d m : ℕ, d < m → fib m d = 0)
    (hdvd : ∀ d m : ℕ, d + 1 ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ w m • t m) :
    (PowerSeries.mk fun n ↦ (seq n : R)) = P * ∑' m : ℕ, w m • t m := by
  have hsum : HasSum (fun m : ℕ ↦ w m • t m) (∑' m : ℕ, w m • t m) :=
    (summable_of_X_pow_dvd_gs fun d ↦ ⟨d + 1, hdvd d⟩).hasSum
  have hmul : HasSum (fun m : ℕ ↦ P * (w m • t m)) (P * ∑' m : ℕ, w m • t m) := by
    refine hasSum_of_X_pow_dvd_gs (fun d ↦ d + 1)
      (fun d m hm ↦ dvd_mul_of_dvd_right (hdvd d m hm) P) fun d ↦ ?_
    rw [← Finset.mul_sum, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ d := by rw [Finset.mem_antidiagonal] at hp; omega
    congr 1
    have h0 : PowerSeries.coeff p.2 ((∑ m ∈ Finset.range (d + 1), w m • t m) -
        ∑' m : ℕ, w m • t m) = 0 := by
      rw [map_sub, map_sum, ← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp
        hsum p.2).tsum_eq]
      refine sub_eq_zero.mpr (tsum_eq_sum fun m hm ↦ ?_).symm
      exact PowerSeries.X_pow_dvd_iff.mp
        (hdvd d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) p.2 (by omega)
    rwa [map_sub, sub_eq_zero] at h0
  refine ((hasSum_of_X_pow_dvd_gs (fun d ↦ d + 1) (fun d m hm ↦ ?_) fun d ↦ ?_).unique hmul)
  · rw [mul_smul_comm, ← hfib m]
    exact PowerSeries.X_pow_dvd_iff.mpr fun e he ↦ by
      rw [map_smul, PowerSeries.coeff_mk, hvan e m (by omega), Nat.cast_zero, smul_zero]
  · rw [PowerSeries.coeff_mk, hseq d, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm, ← hfib m, map_smul, PowerSeries.coeff_mk, smul_eq_mul]

/-- Series identity `\overline{M}(q) = \overline{P}(q) \sum_{m=1}^{\infty}
\frac{q^{m(m-1)/2}(1 - q^m)}{(-q)_m}` (Section 3.4, `z = 1`). -/
theorem restrictedOmexSeries_eq_tsum :
    restrictedOmexSeries R =
      overpartitionSeries R *
        ∑' m : ℕ, (X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 - X ^ (m + 1)) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1 := by
  rw [restrictedOmexSeries_def]
  simpa only [one_smul] using series_eq_mul_tsum_of_fibers
    (P := overpartitionSeries R)
    (fib := fun m n ↦ restrictedOmexFiberCount (m + 1) n)
    (t := fun m ↦ (X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 - X ^ (m + 1)) *
      invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)
    (w := fun _ ↦ (1 : R))
    (seq := restrictedOmexCount)
    (fun n ↦ by
      rw [restrictedOmexCount_eq_sum_range, Finset.sum_range_succ',
        restrictedOmexFiberCount_zero_left, add_zero, Nat.cast_sum]
      simp)
    restrictedOmexFiberSeries_eq
    (fun d m hm ↦ restrictedOmexFiberCount_eq_zero_of_gt (by omega))
    (fun d m hm ↦ by
      rw [one_smul]
      have htri : d + 1 ≤ (m + 1) * m / 2 := by
        have := le_tri_gs m
        have heq : (m + 1) * m / 2 = m * (m + 1) / 2 := by rw [Nat.mul_comm]
        omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ htri) _) _)

/-- Series identity `\overline{M}_o(q) = \overline{P}_o(q) \sum_{n=1}^{\infty}
\frac{q^{(n-1)^2}(1 - q^{2n-1})}{(-q; q^2)_n}` (Section 3.1). -/
theorem restrictedOmoexSeries_eq_tsum :
    restrictedOmoexSeries R =
      oddOverpartitionSeries R *
        ∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) * (1 - X ^ (2 * k + 1)) *
          invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1 := by
  rw [restrictedOmoexSeries_def]
  simpa only [one_smul] using series_eq_mul_tsum_of_fibers
    (P := oddOverpartitionSeries R)
    (fib := restrictedOmoexFiberCount)
    (t := fun k ↦ (X : R⟦X⟧) ^ (k ^ 2) * (1 - X ^ (2 * k + 1)) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)
    (w := fun _ ↦ (1 : R))
    (seq := restrictedOmoexCount)
    (fun n ↦ by rw [restrictedOmoexCount_eq_sum_range, Nat.cast_sum]; simp)
    restrictedOmoexFiberSeries_eq
    (fun d k hk ↦ restrictedOmoexFiberCount_eq_zero_of_lt (by nlinarith))
    (fun d k hk ↦ by
      rw [one_smul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _)

/-- Series identity `\widetilde{M}(q) = \overline{P}(q) \sum_{n=1}^{\infty}
\frac{q^{n^2}}{(-q)_n}` (Section 3.2). -/
theorem restrictedTildeOmexSeries_eq_tsum :
    restrictedTildeOmexSeries R =
      overpartitionSeries R *
        ∑' m : ℕ, (X : R⟦X⟧) ^ ((m + 1) ^ 2) *
          invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1 := by
  rw [restrictedTildeOmexSeries_def]
  simpa only [one_smul] using series_eq_mul_tsum_of_fibers
    (P := overpartitionSeries R)
    (fib := fun m n ↦ restrictedTildeOmexFiberCount (m + 1) n)
    (t := fun m ↦ (X : R⟦X⟧) ^ ((m + 1) ^ 2) *
      invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)
    (w := fun _ ↦ (1 : R))
    (seq := restrictedTildeOmexCount)
    (fun n ↦ by
      rw [restrictedTildeOmexCount_eq_sum_range, Finset.sum_range_succ',
        restrictedTildeOmexFiberCount_zero_left, add_zero, Nat.cast_sum]
      simp)
    restrictedTildeOmexFiberSeries_eq
    (fun d m hm ↦ by
      rw [restrictedTildeOmexFiberCount_eq (Nat.succ_pos m), ite_eq_right (by nlinarith)])
    (fun d m hm ↦ by
      rw [one_smul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _)

/-- Series identity `\widetilde{M}_o(q) = q \overline{P}_o(q) \sum_{n=0}^{\infty}
\frac{q^{2n^2 + 2n}}{(-q; q^2)_{n+1}}` (Section 3.3). -/
theorem restrictedTildeOmoexSeries_eq_tsum :
    restrictedTildeOmoexSeries R =
      X * oddOverpartitionSeries R *
        ∑' k : ℕ, (X : R⟦X⟧) ^ (2 * k ^ 2 + 2 * k) *
          invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1 := by
  rw [restrictedTildeOmoexSeries_def]
  simpa only [one_smul] using series_eq_mul_tsum_of_fibers
    (P := X * oddOverpartitionSeries R)
    (fib := restrictedTildeOmoexFiberCount)
    (t := fun k ↦ (X : R⟦X⟧) ^ (2 * k ^ 2 + 2 * k) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)
    (w := fun _ ↦ (1 : R))
    (seq := restrictedTildeOmoexCount)
    (fun n ↦ by rw [restrictedTildeOmoexCount_eq_sum_range, Nat.cast_sum]; simp)
    restrictedTildeOmoexFiberSeries_eq
    (fun d k hk ↦ by
      rw [restrictedTildeOmoexFiberCount_eq, ite_eq_right (by nlinarith)])
    (fun d k hk ↦ by
      rw [one_smul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _)

/-- Series identity `\sigma\overline{M}(q) = \overline{P}(q) \sum_{n=1}^{\infty}
\frac{n q^{n(n-1)/2}(1 - q^n)}{(-q)_n}` (Section 3.4). -/
theorem sigmaRestrictedOmexSeries_eq_tsum :
    sigmaRestrictedOmexSeries R =
      overpartitionSeries R *
        ∑' m : ℕ, ((m + 1 : ℕ) : R) •
          ((X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 - X ^ (m + 1)) *
            invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1) := by
  rw [sigmaRestrictedOmexSeries_def]
  exact series_eq_mul_tsum_of_fibers
    (P := overpartitionSeries R)
    (fib := fun m n ↦ restrictedOmexFiberCount (m + 1) n)
    (t := fun m ↦ (X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 - X ^ (m + 1)) *
      invOfUnit (QAnalogue.qPochhammer (-X) X (m + 1)) 1)
    (w := fun m ↦ ((m + 1 : ℕ) : R))
    (seq := sigmaRestrictedOmex)
    (fun n ↦ by
      rw [sigmaRestrictedOmex_eq_sum_range, Finset.sum_range_succ', zero_mul, add_zero,
        Nat.cast_sum]
      simp)
    restrictedOmexFiberSeries_eq
    (fun d m hm ↦ restrictedOmexFiberCount_eq_zero_of_gt (by omega))
    (fun d m hm ↦ by
      have htri : d + 1 ≤ (m + 1) * m / 2 := by
        have := le_tri_gs m
        have heq : (m + 1) * m / 2 = m * (m + 1) / 2 := by rw [Nat.mul_comm]
        omega
      exact dvd_smul_of_dvd_gs
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ htri) _) _))

/-- Series identity `\sigma\overline{M}_o(q) = \overline{P}_o(q) \sum_{n=1}^{\infty}
\frac{n q^{(n-1)^2}(1 - q^{2n-1})}{(-q; q^2)_n}` (Section 3.5). -/
theorem sigmaRestrictedHalfOmoexSeries_eq_tsum :
    sigmaRestrictedHalfOmoexSeries R =
      oddOverpartitionSeries R *
        ∑' k : ℕ, ((k + 1 : ℕ) : R) •
          ((X : R⟦X⟧) ^ (k ^ 2) * (1 - X ^ (2 * k + 1)) *
            invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1) := by
  rw [sigmaRestrictedHalfOmoexSeries_def]
  exact series_eq_mul_tsum_of_fibers
    (P := oddOverpartitionSeries R)
    (fib := restrictedOmoexFiberCount)
    (t := fun k ↦ (X : R⟦X⟧) ^ (k ^ 2) * (1 - X ^ (2 * k + 1)) *
      invOfUnit (QAnalogue.qPochhammer (-X) (X ^ 2) (k + 1)) 1)
    (w := fun k ↦ ((k + 1 : ℕ) : R))
    (seq := sigmaRestrictedHalfOmoex)
    (fun n ↦ by rw [sigmaRestrictedHalfOmoex_eq_sum_range, Nat.cast_sum]; simp)
    restrictedOmoexFiberSeries_eq
    (fun d k hk ↦ restrictedOmoexFiberCount_eq_zero_of_lt (by nlinarith))
    (fun d k hk ↦ dvd_smul_of_dvd_gs
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _))

end PrefixAndFiberSeries

end Papers.arxiv_2409_06121
