module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Usman Mushrraf, "Perfect Hermitian rank-metric codes", arXiv:2409.16753 (v1),
https://arxiv.org/abs/2409.16753v1. Original paper copyright (c) 2025 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2409_16753.Defs
public import Papers.arxiv_2409_16753.PerfectCodes

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2409_16753.SphereBounds
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Packing Density of Hermitian Rank-Metric Codes (`arXiv:2409.16753`)

This module formalizes all results of Section 4 from Usman Mushrraf,
*"Perfect Hermitian rank-metric codes"* (`arXiv:2409.16753v1`), analyzing the packing density of
Hermitian rank-metric codes `C ⊆ H_n(q^2)`:

1. **Packing density (Definition 4.1)**:
   `packingDensity C = |C| * B_t / q ^ (n ^ 2)` where `t = (d(C) - 1) / 2`, along with
   `0 ≤ packingDensity C ≤ 1` and `packingDensity C = 1 ↔ IsPerfectCode C`.
2. **Packing density bounds ( and general upper-bound remark)**:
   for a Hermitian rank-metric code `C` with `t = (d - 1) / 2`:
   * general upper bounds (`packingDensity_le_of_odd`, `packingDensity_le_of_even`) and MRD
     specializations (`IsHermitianMRD.packingDensity_le_of_odd`,
     `IsHermitianMRD.packingDensity_le_of_even`),
   * MRD lower bounds: `q ^ (-t^2 - t) ≤ packingDensity C` for odd `d = 2 * t + 1`
     (`IsHermitianMRD.le_packingDensity_of_odd`) and `q ^ (-n - t^2 - t) ≤ packingDensity C` for
     even `d = 2 * t + 2` (`IsHermitianMRD.le_packingDensity_of_even`).
3. **Explicit small-distance upper bounds**: for arbitrary Hermitian
   rank-metric codes `C ⊆ H_n(q^2)` with `d ∈ {2, 3, 4, 5, 6}`, explicit upper bounds on
   `packingDensity C` (`packingDensity_le_of_minRankDist_eq_two` through
   `packingDensity_le_of_minRankDist_eq_six`).
4. **Asymptotic packing density limits (Proposition 4.4 & `d = 3` limit)**: as `n_i → ∞`,
   * for even `d`, `packingDensity (C i) → 0` (`tendsto_packingDensity_zero_of_even`),
   * for odd `d` MRD families, any limit `L` satisfies `q ^ (-t^2 - t) ≤ L ≤ q ^ (-t^2 + t + 3)`
     (`packingDensity_limit_bounds_of_odd`),
   * for MRD codes with `d = 3`, `packingDensity (C i) → 1 / (q + 1)`
     (`tendsto_packingDensity_of_d_eq_three`).
5. **Concrete MRD constructions and joint-hypothesis witnesses**:
   * `zeroDiagHermitianCode σ n`: for every `n ≥ 2` and every finite quadratic field extension, an
     explicit `n * (n - 1)`-dimensional Hermitian MRD code of minimum distance `2`, yielding an
     infinite even-distance MRD family whose packing density converges to `0`
     (`exists_mrd_family_even_tendsto_zero`),
   * `exists_hermitianCode_mrd_fin_three`: an explicit `3`-dimensional Hermitian MRD code of odd
     minimum distance `3` (`t = 1`) in `H_3(4)` over `GaloisField 2 2`,
   * `exists_mrd_family_odd_limit`: an infinite odd-distance MRD family witnessing
     `packingDensity_limit_bounds_of_odd`.

## Main declarations

* `Papers.arxiv_2409_16753.packingDensity`, `Papers.arxiv_2409_16753.packingDensity_def`,
  `Papers.arxiv_2409_16753.packingDensity_nonneg`,
  `Papers.arxiv_2409_16753.packingDensity_le_one`,
  `Papers.arxiv_2409_16753.packingDensity_eq_one_iff`: packing density definition and basic
  bounds.
* `Papers.arxiv_2409_16753.packingDensity_le_of_odd`,
  `Papers.arxiv_2409_16753.packingDensity_le_of_even`,
  `Papers.arxiv_2409_16753.IsHermitianMRD.packingDensity_le_of_odd`,
  `Papers.arxiv_2409_16753.IsHermitianMRD.packingDensity_le_of_even`,
  `Papers.arxiv_2409_16753.IsHermitianMRD.le_packingDensity_of_odd`,
  `Papers.arxiv_2409_16753.IsHermitianMRD.le_packingDensity_of_even`: general upper bounds and
  two-sided MRD packing density bounds.
* `Papers.arxiv_2409_16753.packingDensity_le_of_minRankDist_eq_two`,
  `Papers.arxiv_2409_16753.packingDensity_le_of_minRankDist_eq_three`,
  `Papers.arxiv_2409_16753.packingDensity_le_of_minRankDist_eq_four`,
  `Papers.arxiv_2409_16753.packingDensity_le_of_minRankDist_eq_five`,
  `Papers.arxiv_2409_16753.packingDensity_le_of_minRankDist_eq_six`: explicit small-distance
  upper bounds.
* `Papers.arxiv_2409_16753.tendsto_packingDensity_zero_of_even`,
  `Papers.arxiv_2409_16753.packingDensity_limit_bounds_of_odd`,
  `Papers.arxiv_2409_16753.tendsto_packingDensity_of_d_eq_three`: asymptotic behavior as
  `n_i → ∞`.
* `Papers.arxiv_2409_16753.zeroDiagHermitianCode`,
  `Papers.arxiv_2409_16753.isHermitianMRD_zeroDiagHermitianCode`,
  `Papers.arxiv_2409_16753.exists_mrd_family_even_tendsto_zero`,
  `Papers.arxiv_2409_16753.exists_mrd_family_odd_limit`,
  `Papers.arxiv_2409_16753.exists_hermitianCode_mrd_fin_three`: concrete MRD families and
  non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2409.16753v1`, Section 4):
  * Definition 4.1 (lines 321–324): `packingDensity`, `packingDensity_def`.
  * Proposition 4.2 (, lines 326–338) & general upper-bound remark (lines
    348–349): `packingDensity_le_of_odd`, `packingDensity_le_of_even`,
    `IsHermitianMRD.packingDensity_le_of_odd`, `IsHermitianMRD.packingDensity_le_of_even`,
    `IsHermitianMRD.le_packingDensity_of_odd`, `IsHermitianMRD.le_packingDensity_of_even`.
  * Proposition 4.3 (, lines 350–362):
    `packingDensity_le_of_minRankDist_eq_two`, `packingDensity_le_of_minRankDist_eq_three`,
    `packingDensity_le_of_minRankDist_eq_four`, `packingDensity_le_of_minRankDist_eq_five`,
    `packingDensity_le_of_minRankDist_eq_six`.
  * Asymptotic `d = 3` remark (lines 364, 379): `tendsto_packingDensity_of_d_eq_three`.
  * Even-distance limit remark (line 364) & Proposition 4.4 (lines 366–374):
    `tendsto_packingDensity_zero_of_even`, `packingDensity_limit_bounds_of_odd`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16753

open scoped Matrix BigOperators

section PackingDensityDefs

variable {E : Type*} [Field E]

/-- The **packing density** of a Hermitian rank-metric code `C ⊆ H_n(q^2)` is
`D(C) = |C| * B_t / q ^ (n ^ 2)`, where `t = (d(C) - 1) / 2`. -/
noncomputable def packingDensity [Finite E] {σ : E →+* E} {n : ℕ}
    (C : HermitianCode σ n) : ℝ :=
  (Nat.card C : ℝ) * (ballCard σ n ((minRankDist C - 1) / 2) : ℝ) /
    (Matrix.fixedFieldCard σ : ℝ) ^ (n ^ 2)

/-- Definitional unfolding of `packingDensity`. -/
@[simp, grind =]
theorem packingDensity_def [Finite E] {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) :
    packingDensity C =
      (Nat.card C : ℝ) * (ballCard σ n ((minRankDist C - 1) / 2) : ℝ) /
        (Matrix.fixedFieldCard σ : ℝ) ^ (n ^ 2) :=
  rfl

/-- Packing density is always nonnegative. -/
theorem packingDensity_nonneg [Finite E] {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) :
    0 ≤ packingDensity C := by
  rw [packingDensity_def]
  positivity

/-- Packing density is at most `1` by the sphere-packing bound. -/
theorem packingDensity_le_one [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (C : HermitianCode σ n) :
    packingDensity C ≤ 1 := by
  have hq : (2 : ℝ) ≤ Matrix.fixedFieldCard σ := by
    exact_mod_cast @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  have hden : (0 : ℝ) < (Matrix.fixedFieldCard σ : ℝ) ^ (n ^ 2) := by positivity
  rw [packingDensity_def, div_le_one hden]
  exact_mod_cast spherePacking_bound C

/-- Packing density equals `1` if and only if `C` is a perfect code. -/
theorem packingDensity_eq_one_iff [Finite E] {σ : E →+* E}
    {n : ℕ} (C : HermitianCode σ n) :
    packingDensity C = 1 ↔ IsPerfectCode C := by
  have hq : (2 : ℝ) ≤ Matrix.fixedFieldCard σ := by
    exact_mod_cast @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  have hden : (Matrix.fixedFieldCard σ : ℝ) ^ (n ^ 2) ≠ 0 := by positivity
  rw [packingDensity_def, div_eq_one_iff_eq hden, isPerfectCode_iff]
  exact_mod_cast Iff.rfl

end PackingDensityDefs

section MRDPackingBounds

variable {E : Type*} [Field E]

private lemma pow_mul_pow_div_pow_eq_zpow {q : ℝ} (hq : q ≠ 0) (a b c : ℕ) (k : ℤ)
    (hk : (a : ℤ) + (b : ℤ) - (c : ℤ) = k) :
    q ^ a * q ^ b / q ^ c = q ^ k := by
  rw [← zpow_natCast q a, ← zpow_natCast q b, ← zpow_natCast q c,
    ← zpow_add₀ hq, ← zpow_sub₀ hq, hk]

private lemma two_le_fixedFieldCard_real [Finite E] {σ : E →+* E} :
    (2 : ℝ) ≤ (Matrix.fixedFieldCard σ : ℝ) :=
  Nat.cast_le.mpr (@FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ)

private lemma general_packingDensity_le [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n d eBall : ℕ} {k : ℤ}
    {C : HermitianCode σ n} (hd : minRankDist C = d)
    (hball : ballCard σ n ((d - 1) / 2) ≤ Matrix.fixedFieldCard σ ^ eBall)
    (hk : ((n * (n - d + 1) : ℕ) : ℤ) + (eBall : ℤ) - ((n ^ 2 : ℕ) : ℤ) = k) :
    packingDensity C ≤ (Matrix.fixedFieldCard σ : ℝ) ^ k := by
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) two_le_fixedFieldCard_real
  have hcard : (Nat.card C : ℝ) ≤ q ^ (n * (n - d + 1)) := by
    have hnat := hd ▸ natCard_le_pow_mul_sub_add_one C
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hballR : (ballCard σ n ((d - 1) / 2) : ℝ) ≤ q ^ eBall := by
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr hball
  calc packingDensity C
      = (Nat.card C : ℝ) * (ballCard σ n ((d - 1) / 2) : ℝ) / q ^ (n ^ 2) := by
          rw [packingDensity_def, hd]
    _ ≤ q ^ (n * (n - d + 1)) * q ^ eBall / q ^ (n ^ 2) := by gcongr
    _ = q ^ k := pow_mul_pow_div_pow_eq_zpow hq_pos.ne' _ _ _ _ hk

private lemma mrd_le_packingDensity [Finite E] {σ : E →+* E}
    {n d eBall : ℕ} {k : ℤ}
    {C : HermitianCode σ n} (hMRD : IsHermitianMRD C) (hd : minRankDist C = d)
    (hball : Matrix.fixedFieldCard σ ^ eBall ≤ ballCard σ n ((d - 1) / 2))
    (hk : ((n * (n - d + 1) : ℕ) : ℤ) + (eBall : ℤ) - ((n ^ 2 : ℕ) : ℤ) = k) :
    (Matrix.fixedFieldCard σ : ℝ) ^ k ≤ packingDensity C := by
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) two_le_fixedFieldCard_real
  have hfin : Module.finrank (σ.eqLocusField (RingHom.id E)) C = n * (n - d + 1) := by
    rw [← hd]
    exact (isHermitianMRD_iff C).mp hMRD
  have hcard : (Nat.card C : ℝ) = q ^ (n * (n - d + 1)) := by
    rw [natCard_hermitianCode, hfin]
    push_cast
    rfl
  have hballR : q ^ eBall ≤ (ballCard σ n ((d - 1) / 2) : ℝ) := by
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr hball
  calc q ^ k
      = q ^ (n * (n - d + 1)) * q ^ eBall / q ^ (n ^ 2) :=
          (pow_mul_pow_div_pow_eq_zpow hq_pos.ne' _ _ _ _ hk).symm
    _ ≤ (Nat.card C : ℝ) * (ballCard σ n ((d - 1) / 2) : ℝ) / q ^ (n ^ 2) := by
          rw [hcard]
          gcongr
    _ = packingDensity C := by
          rw [packingDensity_def, hd]

private lemma mrd_distance_le {σ : E →+* E} {n d : ℕ}
    {C : HermitianCode σ n} (hd : minRankDist C = d) (hd1 : 1 ≤ d) : d ≤ n := by
  have hC : C ≠ ⊥ := by
    rintro rfl
    simp only [minRankDist_bot] at hd
    omega
  exact hd ▸ minRankDist_le_of_ne_bot hC

/-- General packing density upper bound for odd-distance Hermitian rank-metric codes (`main.tex`,
lines 348–349): for every `C ⊆ H_n(q^2)` with `minRankDist C = 2 * t + 1`,
`packingDensity C ≤ q ^ (-t^2 + t + 3)`. -/
theorem packingDensity_le_of_odd [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n t : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = 2 * t + 1) :
    packingDensity C ≤ (Matrix.fixedFieldCard σ : ℝ) ^ (-(t : ℤ) ^ 2 + t + 3) := by
  have hdn : 2 * t + 1 ≤ n := mrd_distance_le hd (by omega)
  have ht_le : t ≤ n := by omega
  have ht_eq : (2 * t + 1 - 1) / 2 = t := by omega
  refine general_packingDensity_le hd (ht_eq ▸ ballCard_le_pow ht_le) ?_
  rw [ht_eq]
  zify [hdn, show t ≤ 2 * n by omega]
  ring

/-- General packing density upper bound for even-distance Hermitian rank-metric codes (`main.tex`,
lines 348–349): for every `C ⊆ H_n(q^2)` with `minRankDist C = 2 * t + 2`,
`packingDensity C ≤ q ^ (-n - t^2 + t + 3)`. -/
theorem packingDensity_le_of_even [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n t : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = 2 * t + 2) :
    packingDensity C ≤ (Matrix.fixedFieldCard σ : ℝ) ^ (-(n : ℤ) - (t : ℤ) ^ 2 + t + 3) := by
  have hdn : 2 * t + 2 ≤ n := mrd_distance_le hd (by omega)
  have ht_le : t ≤ n := by omega
  have ht_eq : (2 * t + 2 - 1) / 2 = t := by omega
  refine general_packingDensity_le hd (ht_eq ▸ ballCard_le_pow ht_le) ?_
  rw [ht_eq]
  zify [hdn, show t ≤ 2 * n by omega]
  ring

/-- Packing density upper bound for odd-distance Hermitian MRD codes: if `C ⊆ H_n(q^2)` is a
Hermitian MRD code with minimum distance `d = 2 * t + 1`, then
`packingDensity C ≤ q ^ (-t^2 + t + 3)`. -/
theorem IsHermitianMRD.packingDensity_le_of_odd [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n t : ℕ} {C : HermitianCode σ n}
    (_hMRD : IsHermitianMRD C) (hd : minRankDist C = 2 * t + 1) :
    packingDensity C ≤ (Matrix.fixedFieldCard σ : ℝ) ^ (-(t : ℤ) ^ 2 + t + 3) :=
  Papers.arxiv_2409_16753.packingDensity_le_of_odd hd

/-- Packing density upper bound for even-distance Hermitian MRD codes: if `C ⊆ H_n(q^2)` is a
Hermitian MRD code with minimum distance `d = 2 * t + 2`, then
`packingDensity C ≤ q ^ (-n - t^2 + t + 3)`. -/
theorem IsHermitianMRD.packingDensity_le_of_even [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n t : ℕ} {C : HermitianCode σ n}
    (_hMRD : IsHermitianMRD C) (hd : minRankDist C = 2 * t + 2) :
    packingDensity C ≤ (Matrix.fixedFieldCard σ : ℝ) ^ (-(n : ℤ) - (t : ℤ) ^ 2 + t + 3) :=
  Papers.arxiv_2409_16753.packingDensity_le_of_even hd

/-- Packing density lower bound for odd-distance Hermitian MRD codes: if `C ⊆ H_n(q^2)` is a
Hermitian MRD code with minimum distance `d = 2 * t + 1`, then
`q ^ (-t^2 - t) ≤ packingDensity C`. -/
theorem IsHermitianMRD.le_packingDensity_of_odd [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n t : ℕ} {C : HermitianCode σ n}
    (hMRD : IsHermitianMRD C) (hd : minRankDist C = 2 * t + 1) :
    (Matrix.fixedFieldCard σ : ℝ) ^ (-(t : ℤ) ^ 2 - t) ≤ packingDensity C := by
  have hdn : 2 * t + 1 ≤ n := mrd_distance_le hd (by omega)
  have ht_le : t ≤ n := by omega
  have ht_eq : (2 * t + 1 - 1) / 2 = t := by omega
  refine mrd_le_packingDensity hMRD hd (ht_eq ▸ pow_le_ballCard ht_le) ?_
  rw [ht_eq]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [CharP.cast_eq_zero, mul_zero, sub_zero, zero_add]
    zify [show 1 ≤ n by omega]
    ring
  · zify [hdn, show t ≤ 2 * n by omega, show t + 1 ≤ 2 * n by omega,
      show 1 ≤ 2 * n - t by omega]
    ring

/-- Packing density lower bound for even-distance Hermitian MRD codes: if `C ⊆ H_n(q^2)` is a
Hermitian MRD code with minimum distance `d = 2 * t + 2`, then
`q ^ (-n - t^2 - t) ≤ packingDensity C`. -/
theorem IsHermitianMRD.le_packingDensity_of_even [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n t : ℕ} {C : HermitianCode σ n}
    (hMRD : IsHermitianMRD C) (hd : minRankDist C = 2 * t + 2) :
    (Matrix.fixedFieldCard σ : ℝ) ^ (-(n : ℤ) - (t : ℤ) ^ 2 - t) ≤ packingDensity C := by
  have hdn : 2 * t + 2 ≤ n := mrd_distance_le hd (by omega)
  have ht_le : t ≤ n := by omega
  have ht_eq : (2 * t + 2 - 1) / 2 = t := by omega
  refine mrd_le_packingDensity hMRD hd (ht_eq ▸ pow_le_ballCard ht_le) ?_
  rw [ht_eq]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [CharP.cast_eq_zero, mul_zero, zero_add, sub_zero]
    zify [hdn]
    ring
  · zify [hdn, show t ≤ 2 * n by omega, show t + 1 ≤ 2 * n by omega,
      show 1 ≤ 2 * n - t by omega]
    ring

end MRDPackingBounds

section SmallDistanceBounds

variable {E : Type*} [Field E]

private lemma ballCard_one_real [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n : ℕ} (hn : 1 ≤ n) :
    (ballCard σ n 1 : ℝ) =
      1 + ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n) - 1) / ((Matrix.fixedFieldCard σ : ℝ) + 1) := by
  have h := congr_arg (Rat.cast (K := ℝ)) (ballCard_one_rat (σ := σ) hn)
  simpa using h

private lemma ballCard_two_real [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n : ℕ} (hn : 2 ≤ n) :
    (ballCard σ n 2 : ℝ) =
      1 + ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n) - 1) / ((Matrix.fixedFieldCard σ : ℝ) + 1) +
        (Matrix.fixedFieldCard σ : ℝ) * ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n) - 1) *
          ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n - 2) - 1) /
          (((Matrix.fixedFieldCard σ : ℝ) + 1) * ((Matrix.fixedFieldCard σ : ℝ) ^ 2 - 1)) := by
  have h := congr_arg (Rat.cast (K := ℝ)) (ballCard_two_rat (σ := σ) hn)
  simpa using h

private lemma card_div_pow_sq_le_zpow [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n d : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = d) (hdn : d ≤ n) :
    (Nat.card C : ℝ) / (Matrix.fixedFieldCard σ : ℝ) ^ (n ^ 2) ≤
      (Matrix.fixedFieldCard σ : ℝ) ^ (-((d : ℤ) - 1) * (n : ℤ)) := by
  have hq_nat : 2 ≤ Matrix.fixedFieldCard σ :=
    @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq_nat
  have hq_pos : 0 < q := by linarith
  have hfin : Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤ n * (n - d + 1) := by
    rw [← hd]
    exact finrank_le_mul_sub_add_one C
  have hcard : (Nat.card C : ℝ) ≤ q ^ (n * (n - d + 1)) := by
    rw [natCard_hermitianCode]
    have hpow : Matrix.fixedFieldCard σ ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤
        Matrix.fixedFieldCard σ ^ (n * (n - d + 1)) :=
      Nat.pow_le_pow_right (by omega) hfin
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr hpow
  have hexp : ((n * (n - d + 1) : ℕ) : ℤ) - ((n ^ 2 : ℕ) : ℤ) =
      -((d : ℤ) - 1) * (n : ℤ) := by
    zify [hdn]
    ring
  calc (Nat.card C : ℝ) / q ^ (n ^ 2)
      ≤ q ^ (n * (n - d + 1)) / q ^ (n ^ 2) := by gcongr
    _ = q ^ (-((d : ℤ) - 1) * (n : ℤ)) := by
          rw [← zpow_natCast q (n * (n - d + 1)), ← zpow_natCast q (n ^ 2),
            ← zpow_sub₀ hq_pos.ne', hexp]

/-- Explicit packing density upper bound for `d = 2`: if `minRankDist C = 2`, then
`packingDensity C ≤ 1 / q ^ n`. -/
theorem packingDensity_le_of_minRankDist_eq_two [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = 2) :
    packingDensity C ≤ 1 / (Matrix.fixedFieldCard σ : ℝ) ^ n := by
  have hdn : 2 ≤ n := mrd_distance_le hd (by decide)
  have ht : (minRankDist C - 1) / 2 = 0 := by omega
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq : (2 : ℝ) ≤ q := two_le_fixedFieldCard_real
  have hq_pos : 0 < q := by linarith
  have hratio : (Nat.card C : ℝ) / q ^ (n ^ 2) ≤ q ^ (-(n : ℤ)) := by
    have h := card_div_pow_sq_le_zpow hd hdn
    simp only [Nat.cast_ofNat] at h
    rw [show -((2 : ℤ) - 1) * (n : ℤ) = -(n : ℤ) by ring] at h
    exact h
  rw [zpow_neg, zpow_natCast, inv_eq_one_div] at hratio
  simpa [packingDensity_def, ht, ballCard_zero, mul_div_assoc] using hratio

/-- Explicit packing density upper bound for `d = 3`: if `minRankDist C = 3`, then
`packingDensity C ≤ (q ^ (-2 * n + 1) + 1) / (q + 1)`. -/
theorem packingDensity_le_of_minRankDist_eq_three [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = 3) :
    packingDensity C ≤
      ((Matrix.fixedFieldCard σ : ℝ) ^ (-2 * (n : ℤ) + 1) + 1) /
        ((Matrix.fixedFieldCard σ : ℝ) + 1) := by
  have hdn : 3 ≤ n := mrd_distance_le hd (by decide)
  have ht : (minRankDist C - 1) / 2 = 1 := by omega
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq : (2 : ℝ) ≤ q := two_le_fixedFieldCard_real
  have hq_pos : 0 < q := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hratio : (Nat.card C : ℝ) / q ^ (n ^ 2) ≤ q ^ (-2 * (n : ℤ)) := by
    have h := card_div_pow_sq_le_zpow hd hdn
    simp only [Nat.cast_ofNat] at h
    rw [show -((3 : ℤ) - 1) * (n : ℤ) = -2 * (n : ℤ) by ring] at h
    exact h
  have hball : (ballCard σ n 1 : ℝ) = 1 + (q ^ (2 * n) - 1) / (q + 1) :=
    ballCard_one_real (by omega : 1 ≤ n)
  have hz1 : q ^ (-2 * (n : ℤ)) * q ^ (2 * n) = 1 := by
    rw [← zpow_natCast q (2 * n), ← zpow_add₀ hq_pos.ne']
    simp
  have hz2 : q ^ (-2 * (n : ℤ)) * q = q ^ (-2 * (n : ℤ) + 1) := by
    rw [zpow_add₀ hq_pos.ne', zpow_one]
  calc packingDensity C
      = ((Nat.card C : ℝ) / q ^ (n ^ 2)) * (ballCard σ n 1 : ℝ) := by
          rw [packingDensity_def, ht]
          ring
    _ ≤ q ^ (-2 * (n : ℤ)) * (ballCard σ n 1 : ℝ) := by gcongr
    _ = q ^ (-2 * (n : ℤ)) * (1 + (q ^ (2 * n) - 1) / (q + 1)) := by rw [hball]
    _ = (q ^ (-2 * (n : ℤ) + 1) + 1) / (q + 1) := by
          field_simp [hq1]
          linear_combination hz1 + hz2

/-- Explicit packing density upper bound for `d = 4`: if `minRankDist C = 4`, then
`packingDensity C ≤ (q ^ (-3 * n + 1) + q ^ (-n)) / (q + 1)`. -/
theorem packingDensity_le_of_minRankDist_eq_four [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = 4) :
    packingDensity C ≤
      ((Matrix.fixedFieldCard σ : ℝ) ^ (-3 * (n : ℤ) + 1) +
        (Matrix.fixedFieldCard σ : ℝ) ^ (-(n : ℤ))) /
        ((Matrix.fixedFieldCard σ : ℝ) + 1) := by
  have hdn : 4 ≤ n := mrd_distance_le hd (by decide)
  have ht : (minRankDist C - 1) / 2 = 1 := by omega
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq : (2 : ℝ) ≤ q := two_le_fixedFieldCard_real
  have hq_pos : 0 < q := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hratio : (Nat.card C : ℝ) / q ^ (n ^ 2) ≤ q ^ (-3 * (n : ℤ)) := by
    have h := card_div_pow_sq_le_zpow hd hdn
    simp only [Nat.cast_ofNat] at h
    rw [show -((4 : ℤ) - 1) * (n : ℤ) = -3 * (n : ℤ) by ring] at h
    exact h
  have hball : (ballCard σ n 1 : ℝ) = 1 + (q ^ (2 * n) - 1) / (q + 1) :=
    ballCard_one_real (by omega : 1 ≤ n)
  have hz1 : q ^ (-3 * (n : ℤ)) * q ^ (2 * n) = q ^ (-(n : ℤ)) := by
    rw [← zpow_natCast q (2 * n), ← zpow_add₀ hq_pos.ne']
    congr 1
    push_cast
    ring
  have hz2 : q ^ (-3 * (n : ℤ)) * q = q ^ (-3 * (n : ℤ) + 1) := by
    rw [zpow_add₀ hq_pos.ne', zpow_one]
  calc packingDensity C
      = ((Nat.card C : ℝ) / q ^ (n ^ 2)) * (ballCard σ n 1 : ℝ) := by
          rw [packingDensity_def, ht]
          ring
    _ ≤ q ^ (-3 * (n : ℤ)) * (ballCard σ n 1 : ℝ) := by gcongr
    _ = q ^ (-3 * (n : ℤ)) * (1 + (q ^ (2 * n) - 1) / (q + 1)) := by rw [hball]
    _ = (q ^ (-3 * (n : ℤ) + 1) + q ^ (-(n : ℤ))) / (q + 1) := by
          field_simp [hq1]
          linear_combination hz1 + hz2

/-- Explicit packing density upper bound for `d = 5`: if `minRankDist C = 5`, then
`packingDensity C ≤ q ^ (-4 * n) * B_2`, where
`B_2 = 1 + (q^(2n) - 1) / (q + 1) + q * (q^(2n) - 1) * (q^(2n - 2) - 1) / ((q + 1) * (q^2 - 1))`.
-/
theorem packingDensity_le_of_minRankDist_eq_five [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = 5) :
    packingDensity C ≤
      (Matrix.fixedFieldCard σ : ℝ) ^ (-4 * (n : ℤ)) *
        (1 + ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n) - 1) /
            ((Matrix.fixedFieldCard σ : ℝ) + 1) +
          (Matrix.fixedFieldCard σ : ℝ) *
            ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n) - 1) *
            ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n - 2) - 1) /
            (((Matrix.fixedFieldCard σ : ℝ) + 1) *
              ((Matrix.fixedFieldCard σ : ℝ) ^ 2 - 1))) := by
  have hdn : 5 ≤ n := mrd_distance_le hd (by decide)
  have ht : (minRankDist C - 1) / 2 = 2 := by omega
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hratio : (Nat.card C : ℝ) / q ^ (n ^ 2) ≤ q ^ (-4 * (n : ℤ)) := by
    have h := card_div_pow_sq_le_zpow hd hdn
    simp only [Nat.cast_ofNat] at h
    rw [show -((5 : ℤ) - 1) * (n : ℤ) = -4 * (n : ℤ) by ring] at h
    exact h
  have hball : (ballCard σ n 2 : ℝ) =
      1 + (q ^ (2 * n) - 1) / (q + 1) +
        q * (q ^ (2 * n) - 1) * (q ^ (2 * n - 2) - 1) / ((q + 1) * (q ^ 2 - 1)) :=
    ballCard_two_real (by omega : 2 ≤ n)
  calc packingDensity C
      = ((Nat.card C : ℝ) / q ^ (n ^ 2)) * (ballCard σ n 2 : ℝ) := by
          rw [packingDensity_def, ht]
          ring
    _ ≤ q ^ (-4 * (n : ℤ)) * (ballCard σ n 2 : ℝ) := by gcongr
    _ = q ^ (-4 * (n : ℤ)) * (1 + (q ^ (2 * n) - 1) / (q + 1) +
          q * (q ^ (2 * n) - 1) * (q ^ (2 * n - 2) - 1) / ((q + 1) * (q ^ 2 - 1))) := by
          rw [hball]

/-- Explicit packing density upper bound for `d = 6`: if `minRankDist C = 6`, then
`packingDensity C ≤ q ^ (-5 * n) * B_2`, where
`B_2 = 1 + (q^(2n) - 1) / (q + 1) + q * (q^(2n) - 1) * (q^(2n - 2) - 1) / ((q + 1) * (q^2 - 1))`.
-/
theorem packingDensity_le_of_minRankDist_eq_six [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (hd : minRankDist C = 6) :
    packingDensity C ≤
      (Matrix.fixedFieldCard σ : ℝ) ^ (-5 * (n : ℤ)) *
        (1 + ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n) - 1) /
            ((Matrix.fixedFieldCard σ : ℝ) + 1) +
          (Matrix.fixedFieldCard σ : ℝ) *
            ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n) - 1) *
            ((Matrix.fixedFieldCard σ : ℝ) ^ (2 * n - 2) - 1) /
            (((Matrix.fixedFieldCard σ : ℝ) + 1) *
              ((Matrix.fixedFieldCard σ : ℝ) ^ 2 - 1))) := by
  have hdn : 6 ≤ n := mrd_distance_le hd (by decide)
  have ht : (minRankDist C - 1) / 2 = 2 := by omega
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hratio : (Nat.card C : ℝ) / q ^ (n ^ 2) ≤ q ^ (-5 * (n : ℤ)) := by
    have h := card_div_pow_sq_le_zpow hd hdn
    simp only [Nat.cast_ofNat] at h
    rw [show -((6 : ℤ) - 1) * (n : ℤ) = -5 * (n : ℤ) by ring] at h
    exact h
  have hball : (ballCard σ n 2 : ℝ) =
      1 + (q ^ (2 * n) - 1) / (q + 1) +
        q * (q ^ (2 * n) - 1) * (q ^ (2 * n - 2) - 1) / ((q + 1) * (q ^ 2 - 1)) :=
    ballCard_two_real (by omega : 2 ≤ n)
  calc packingDensity C
      = ((Nat.card C : ℝ) / q ^ (n ^ 2)) * (ballCard σ n 2 : ℝ) := by
          rw [packingDensity_def, ht]
          ring
    _ ≤ q ^ (-5 * (n : ℤ)) * (ballCard σ n 2 : ℝ) := by gcongr
    _ = q ^ (-5 * (n : ℤ)) * (1 + (q ^ (2 * n) - 1) / (q + 1) +
          q * (q ^ (2 * n) - 1) * (q ^ (2 * n - 2) - 1) / ((q + 1) * (q ^ 2 - 1))) := by
          rw [hball]

end SmallDistanceBounds

section AsymptoticPackingDensity

variable {E : Type*} [Field E]

/-- Asymptotic packing density limit for even minimum distance (`main.tex`, lines 364, 369): for
any family of Hermitian rank-metric codes `C i ⊆ H_{n i}(q^2)` (in particular any MRD family) with
fixed even minimum distance `d` and `n i → ∞`, `packingDensity (C i)` converges to `0`. -/
theorem tendsto_packingDensity_zero_of_even [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (C : ∀ i, HermitianCode σ (n i))
    {d : ℕ} (hd : ∀ i, minRankDist (C i) = d) (hd_even : Even d) :
    Filter.Tendsto (fun i ↦ packingDensity (C i)) Filter.atTop (nhds 0) := by
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq : (2 : ℝ) ≤ q := two_le_fixedFieldCard_real
  have hq_pos : 0 < q := by linarith
  have hq_inv_nonneg : 0 ≤ q⁻¹ := by positivity
  have hq_inv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpow_lim : Filter.Tendsto (fun i ↦ q⁻¹ ^ n i) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_inv_nonneg hq_inv_lt).comp hn
  rcases eq_or_ne d 0 with rfl | hd0
  · have hbound : ∀ᶠ i in Filter.atTop, packingDensity (C i) ≤ q⁻¹ ^ n i := by
      filter_upwards [hn.eventually_ge_atTop 1] with i _
      have hCi_bot : C i = ⊥ := by
        by_contra hne
        have h1 := one_le_minRankDist_of_ne_bot hne
        have h0 := hd i
        omega
      rw [hCi_bot, packingDensity_def, natCard_hermitianCode, finrank_bot, pow_zero,
        minRankDist_bot, Nat.zero_sub, Nat.zero_div, ballCard_zero, Nat.cast_one, mul_one,
        one_div, ← inv_pow]
      exact pow_le_pow_of_le_one hq_inv_nonneg hq_inv_lt.le (Nat.le_self_pow two_ne_zero (n i))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
      (Filter.Eventually.of_forall fun i ↦ packingDensity_nonneg (C i)) hbound
  · obtain ⟨k, rfl⟩ := hd_even
    obtain ⟨t, ht_eq⟩ : ∃ t, k + k = 2 * t + 2 := ⟨k - 1, by omega⟩
    have hd' : ∀ i, minRankDist (C i) = 2 * t + 2 := fun i ↦ (hd i).trans ht_eq
    have hlim_rhs : Filter.Tendsto (fun i ↦ q ^ (-(t : ℤ) ^ 2 + t + 3) * q⁻¹ ^ n i)
        Filter.atTop (nhds 0) := by
      simpa using hpow_lim.const_mul (q ^ (-(t : ℤ) ^ 2 + t + 3))
    have hbound : ∀ i, packingDensity (C i) ≤ q ^ (-(t : ℤ) ^ 2 + t + 3) * q⁻¹ ^ n i := by
      intro i
      have hle := packingDensity_le_of_even (hd' i)
      have hexp : -(n i : ℤ) - (t : ℤ) ^ 2 + t + 3 =
          (-(t : ℤ) ^ 2 + t + 3) + -(n i : ℤ) := by ring
      have hrhs : q ^ (-(n i : ℤ) - (t : ℤ) ^ 2 + t + 3) =
          q ^ (-(t : ℤ) ^ 2 + t + 3) * q⁻¹ ^ n i := by
        rw [hexp, zpow_add₀ hq_pos.ne', zpow_neg, zpow_natCast, inv_pow]
      exact hrhs ▸ hle
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Filter.Eventually.of_forall fun i ↦ packingDensity_nonneg (C i))
      (Filter.Eventually.of_forall hbound)

/-- Asymptotic packing density bounds for odd minimum distance: for a family of Hermitian MRD
codes `C i ⊆ H_{n i}(q^2)` with fixed odd minimum distance `d` and `t = (d - 1) / 2`, if
`packingDensity (C i)` converges to `L`, then `q ^ (-t^2 - t) ≤ L ≤ q ^ (-t^2 + t + 3)`. -/
theorem packingDensity_limit_bounds_of_odd [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ → ℕ}
    (C : ∀ i, HermitianCode σ (n i)) (hMRD : ∀ i, IsHermitianMRD (C i))
    {d : ℕ} (hd : ∀ i, minRankDist (C i) = d) (hd_odd : Odd d) {L : ℝ}
    (hlim : Filter.Tendsto (fun i ↦ packingDensity (C i)) Filter.atTop (nhds L)) :
    (Matrix.fixedFieldCard σ : ℝ) ^ (-(((d - 1) / 2 : ℕ) : ℤ) ^ 2 - ((d - 1) / 2 : ℕ)) ≤ L ∧
      L ≤ (Matrix.fixedFieldCard σ : ℝ) ^
        (-(((d - 1) / 2 : ℕ) : ℤ) ^ 2 + ((d - 1) / 2 : ℕ) + 3) := by
  obtain ⟨t, rfl⟩ := hd_odd
  have ht_eq : (2 * t + 1 - 1) / 2 = t := by omega
  rw [ht_eq]
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun i ↦
      IsHermitianMRD.le_packingDensity_of_odd (hMRD i) (hd i))
  · exact le_of_tendsto hlim (Filter.Eventually.of_forall fun i ↦
      IsHermitianMRD.packingDensity_le_of_odd (hMRD i) (hd i))

/-- **Asymptotic packing density for `d = 3`**: for a family of Hermitian MRD codes
`C i ⊆ H_{n i}(q^2)` with minimum distance `d = 3` and `n i → ∞`, the packing density
`packingDensity (C i)` converges to `1 / (q + 1)`. -/
theorem tendsto_packingDensity_of_d_eq_three [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (C : ∀ i, HermitianCode σ (n i)) (hMRD : ∀ i, IsHermitianMRD (C i))
    (hd : ∀ i, minRankDist (C i) = 3) :
    Filter.Tendsto (fun i ↦ packingDensity (C i)) Filter.atTop
      (nhds (1 / ((Matrix.fixedFieldCard σ : ℝ) + 1))) := by
  set q : ℝ := (Matrix.fixedFieldCard σ : ℝ)
  have hq : (2 : ℝ) ≤ q := two_le_fixedFieldCard_real
  have hq_pos : 0 < q := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hn2 : Filter.Tendsto (fun i ↦ 2 * n i) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      (Filter.tendsto_atTop_atTop.mp hn b).imp fun N hN i hi ↦ by have := hN i hi; omega
  have hpow_lim : Filter.Tendsto (fun i ↦ q⁻¹ ^ (2 * n i)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).comp hn2
  have hlim_eq : Filter.Tendsto (fun i ↦ (q * q⁻¹ ^ (2 * n i) + 1) / (q + 1))
      Filter.atTop (nhds (1 / (q + 1))) := by
    have hnum : Filter.Tendsto (fun i ↦ q * q⁻¹ ^ (2 * n i) + 1) Filter.atTop (nhds (q * 0 + 1)) :=
      (hpow_lim.const_mul q).add tendsto_const_nhds
    simpa using hnum.div_const (q + 1)
  have heq : ∀ i, packingDensity (C i) = (q * q⁻¹ ^ (2 * n i) + 1) / (q + 1) := by
    intro i
    have hCi : C i ≠ ⊥ := by
      intro hbot
      have h0 := hd i
      rw [hbot, minRankDist_bot] at h0
      omega
    have hni : 3 ≤ n i := hd i ▸ minRankDist_le_of_ne_bot hCi
    have ht : (minRankDist (C i) - 1) / 2 = 1 := by
      rw [hd i]
    have hfin : Module.finrank (σ.eqLocusField (RingHom.id E)) (C i) = n i * (n i - 2) := by
      have h := (isHermitianMRD_iff (C i)).mp (hMRD i)
      rw [hd i, show n i - 3 + 1 = n i - 2 by omega] at h
      exact h
    have hcard : (Nat.card (C i) : ℝ) = q ^ (n i * (n i - 2)) := by
      rw [natCard_hermitianCode, hfin]
      push_cast
      rfl
    have hball : (ballCard σ (n i) 1 : ℝ) = 1 + (q ^ (2 * n i) - 1) / (q + 1) :=
      ballCard_one_real (by omega : 1 ≤ n i)
    have hsplit : n i ^ 2 = n i * (n i - 2) + 2 * n i := by
      zify [show 2 ≤ n i by omega]
      ring
    have hq_split : q ^ (n i ^ 2) = q ^ (n i * (n i - 2)) * q ^ (2 * n i) := by
      rw [hsplit, pow_add]
    have hpow_ne : q ^ (n i * (n i - 2)) ≠ 0 := by positivity
    have hq2n_ne : q ^ (2 * n i) ≠ 0 := by positivity
    rw [packingDensity_def, ht, hcard, hball, hq_split]
    rw [inv_pow]
    field_simp [hq1, hpow_ne, hq2n_ne]
    ring
  exact hlim_eq.congr fun i ↦ (heq i).symm

end AsymptoticPackingDensity

section MRDFamiliesAndWitnesses

variable {E : Type*} [Field E]

/-- The `K`-linear subspace of zero-diagonal `σ`-Hermitian matrices in `H_n(q^2)`. For `n ≥ 2`,
this forms a universal family of Hermitian MRD codes of minimum rank distance `2`. -/
def zeroDiagHermitianCode (σ : E →+* E) (n : ℕ) : HermitianCode σ n where
  carrier := {A : Matrix.hermitianSubmodule σ (Fin n) | ∀ i : Fin n, A.1 i i = 0}
  add_mem' ha hb i := by simp [ha i, hb i]
  zero_mem' _ := rfl
  smul_mem' _ _ ha i := by simp [ha i]

/-- Membership characterization for `zeroDiagHermitianCode`. -/
@[simp, grind =]
theorem mem_zeroDiagHermitianCode_iff {σ : E →+* E} {n : ℕ}
    (A : Matrix.hermitianSubmodule σ (Fin n)) :
    A ∈ zeroDiagHermitianCode σ n ↔ ∀ i : Fin n, A.1 i i = 0 :=
  Iff.rfl

/-- The `K`-dimension of `zeroDiagHermitianCode σ n` is `n * (n - 1)`. -/
theorem finrank_zeroDiagHermitianCode {σ : E →+* E} (hσ : Function.Involutive σ)
    (hne : σ ≠ RingHom.id E) (n : ℕ) :
    Module.finrank (σ.eqLocusField (RingHom.id E)) (zeroDiagHermitianCode σ n) =
      n * (n - 1) := by
  let K := σ.eqLocusField (RingHom.id E)
  let _ : Algebra.IsQuadraticExtension K E := RingHom.isQuadraticExtension_eqLocusField hσ hne
  let _ : Module.Finite K (Matrix.hermitianSubmodule σ (Fin n)) :=
    Module.Finite.equiv (hermitianSubmoduleLinearEquiv σ hσ n).symm
  let diagMap : Matrix.hermitianSubmodule σ (Fin n) →ₗ[K] (Fin n → K) :=
    { toFun := fun A i ↦ ⟨A.1 i i, RingHom.mem_eqLocusField.mpr (A.2.apply i i)⟩
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; simp [Subfield.smul_def] }
  have hker : LinearMap.ker diagMap = zeroDiagHermitianCode σ n := by
    ext A
    rw [LinearMap.mem_ker, mem_zeroDiagHermitianCode_iff, funext_iff]
    simp [diagMap, Subtype.ext_iff]
  have hsurj : Function.Surjective diagMap := by
    intro d
    refine ⟨⟨Matrix.diagonal fun i ↦ (d i : E), Matrix.IsSigmaHermitian.ext fun i j ↦ ?_⟩, ?_⟩
    · by_cases hij : j = i
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact RingHom.mem_eqLocusField.mp (d j).2
      · simp [hij, Ne.symm hij]
    · ext i
      simp [diagMap]
  have hrange : Module.finrank K (LinearMap.range diagMap) = n := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker diagMap
  rw [hrange, hker, finrank_hermitianSubmodule hσ hne n, sq] at hrn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hrn
  · zify [hn] at hrn ⊢
    linarith

private lemma two_le_rank_of_mem_zeroDiagHermitianCode {σ : E →+* E} {n : ℕ}
    {A : Matrix.hermitianSubmodule σ (Fin n)} (hA : A ∈ zeroDiagHermitianCode σ n) (hA0 : A ≠ 0) :
    2 ≤ A.1.rank := by
  have hne_mat : A.1 ≠ 0 := fun h ↦ hA0 (Subtype.ext h)
  obtain ⟨i, j, hij_nz⟩ : ∃ i j : Fin n, A.1 i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_mat (Matrix.ext hall)
  have hij : i ≠ j := fun heq ↦ hij_nz (heq ▸ hA i)
  let emb : Fin 2 ↪ Fin n :=
    { toFun := fun a ↦ if a = 0 then i else j
      inj' := fun a b hab ↦ by
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · exact ha.trans hb.symm
        · simp only [ha, hb, ↓reduceIte] at hab
          exact absurd hab hij
        · simp only [ha, hb, ↓reduceIte] at hab
          exact absurd hab.symm hij
        · have ha1 : a = 1 := Fin.ext (by omega)
          have hb1 : b = 1 := Fin.ext (by omega)
          exact ha1.trans hb1.symm }
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨emb, emb, ?_⟩
  rw [Matrix.det_fin_two]
  change A.1 i i * A.1 j j - A.1 i j * A.1 j i ≠ 0
  rw [hA i, hA j, mul_zero, zero_sub, neg_ne_zero, ← A.2.apply j i]
  exact mul_ne_zero hij_nz ((map_ne_zero σ).mpr hij_nz)

/-- For `2 ≤ n` over a finite quadratic field extension, `zeroDiagHermitianCode σ n` has minimum
rank distance `2`. -/
theorem minRankDist_zeroDiagHermitianCode [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (hn : 2 ≤ n) :
    minRankDist (zeroDiagHermitianCode σ n) = 2 := by
  have hfin := finrank_zeroDiagHermitianCode hσ.involutive hσ.ne_id n
  have hne_bot : zeroDiagHermitianCode σ n ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    have hge : 2 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 1 ≤ n - 1)
    omega
  obtain ⟨A, hA, hA0, hr⟩ := exists_eq_minRankDist_of_ne_bot hne_bot
  have hge2 : 2 ≤ minRankDist (zeroDiagHermitianCode σ n) :=
    hr ▸ two_le_rank_of_mem_zeroDiagHermitianCode hA hA0
  have hdn : minRankDist (zeroDiagHermitianCode σ n) ≤ n := minRankDist_le_of_ne_bot hne_bot
  have hsing := finrank_le_mul_sub_add_one (zeroDiagHermitianCode σ n)
  rw [hfin] at hsing
  by_contra hne2
  have hge3 : 3 ≤ minRankDist (zeroDiagHermitianCode σ n) := by omega
  have hlt : n * (n - minRankDist (zeroDiagHermitianCode σ n) + 1) < n * (n - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- For `2 ≤ n`, `zeroDiagHermitianCode σ n` is a Hermitian MRD code (`d = 2`,
`dim_K = n * (n - 1)`). -/
theorem isHermitianMRD_zeroDiagHermitianCode [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (hn : 2 ≤ n) :
    IsHermitianMRD (zeroDiagHermitianCode σ n) := by
  rw [isHermitianMRD_iff, finrank_zeroDiagHermitianCode hσ.involutive hσ.ne_id n,
    minRankDist_zeroDiagHermitianCode hn]
  congr 1
  omega

/-- Joint-hypothesis non-vacuity witness for even-distance MRD asymptotics: over every finite
quadratic field extension, `C i := zeroDiagHermitianCode σ (i + 2)` forms an infinite family of
Hermitian MRD codes of even minimum distance `2` with `n_i = i + 2 → ∞` and
`packingDensity (C i) → 0`. -/
theorem exists_mrd_family_even_tendsto_zero [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] :
    ∃ (n : ℕ → ℕ) (C : ∀ i, HermitianCode σ (n i)),
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
        (∀ i, IsHermitianMRD (C i)) ∧
        (∀ i, minRankDist (C i) = 2) ∧
        Filter.Tendsto (fun i ↦ packingDensity (C i)) Filter.atTop (nhds 0) := by
  refine ⟨fun i ↦ i + 2, fun i ↦ zeroDiagHermitianCode σ (i + 2),
    Filter.tendsto_add_atTop_nat 2,
    fun i ↦ isHermitianMRD_zeroDiagHermitianCode (Nat.le_add_left 2 i),
    fun i ↦ minRankDist_zeroDiagHermitianCode (Nat.le_add_left 2 i), ?_⟩
  exact tendsto_packingDensity_zero_of_even (Filter.tendsto_add_atTop_nat 2)
    (fun i ↦ zeroDiagHermitianCode σ (i + 2))
    (fun i ↦ minRankDist_zeroDiagHermitianCode (Nat.le_add_left 2 i)) even_two

/-- Joint-hypothesis non-vacuity witness for odd-distance MRD asymptotics: over every finite
quadratic field extension, `C i := ⊤` on `n_i = i + 1` forms an infinite family of Hermitian MRD
codes of odd minimum distance `1` whose packing density converges to `1`. -/
theorem exists_mrd_family_odd_limit [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] :
    ∃ (n : ℕ → ℕ) (C : ∀ i, HermitianCode σ (n i)),
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
        (∀ i, IsHermitianMRD (C i)) ∧
        (∀ i, minRankDist (C i) = 1) ∧
        Filter.Tendsto (fun i ↦ packingDensity (C i)) Filter.atTop (nhds 1) := by
  refine ⟨fun i ↦ i + 1, fun i ↦ (⊤ : HermitianCode σ (i + 1)),
    Filter.tendsto_add_atTop_nat 1,
    fun i ↦ isHermitianMRD_top hσ.involutive hσ.ne_id (i + 1),
    fun i ↦ minRankDist_top_of_pos σ (Nat.succ_pos i), ?_⟩
  have heq : (fun i ↦ packingDensity (⊤ : HermitianCode σ (i + 1))) = fun _ ↦ (1 : ℝ) := by
    ext i
    exact (packingDensity_eq_one_iff _).mpr (isPerfectCode_top (i + 1))
  rw [heq]
  exact tendsto_const_nhds

@[elab_as_elim]
private lemma fin3_cases {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1)
    (h2 : motive 2) (i : Fin 3) : motive i := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private def row3 {R : Type*} (a b c : R) : Fin 3 → R :=
  fun j ↦ if j = 0 then a else if j = 1 then b else c

private def mat3 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i ↦
    if i = 0 then row3 a00 a01 a02
    else if i = 1 then row3 a10 a11 a12
    else row3 a20 a21 a22

private lemma isSigmaHermitian_mat3 {R : Type*} [Semiring R] (σ : R →+* R)
    {x y z u v w : R} (hx : σ x = x) (hv : σ v = v) (hw : σ w = w)
    (hy : σ y = y) (hz : σ z = z) (hu : σ u = u) :
    (mat3 x z y z v u y u w).IsSigmaHermitian σ := by
  refine Matrix.IsSigmaHermitian.ext fun i j ↦ ?_
  refine fin3_cases ?_ ?_ ?_ i <;> refine fin3_cases ?_ ?_ ?_ j
  · exact hx
  · exact hz
  · exact hy
  · exact hz
  · exact hv
  · exact hu
  · exact hy
  · exact hu
  · exact hw

private lemma det_mat3 {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det =
      a00 * a11 * a22 - a00 * a12 * a21 -
        a01 * a10 * a22 + a01 * a12 * a20 +
        a02 * a10 * a21 - a02 * a11 * a20 := by
  rw [Matrix.det_fin_three]
  rfl

private lemma det_mrd3_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (hchar2 : (1 : R) + 1 = 0) {x y z : R}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hnot : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    (mat3 x z y z y (x + z) y (x + z) (y + z)).det ≠ 0 := by
  rw [det_mat3]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact absurd ⟨rfl, rfl, rfl⟩ hnot
  all_goals simp [hchar2]

private lemma exists_hermitianCode_mrd_fin_three_of_card_four [Finite E]
    (hE : Nat.card E = 4) {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ) :
    ∃ C : HermitianCode σ 3,
      Module.finrank (σ.eqLocusField (RingHom.id E)) C = 3 ∧
        minRankDist C = 3 ∧ IsHermitianMRD C ∧ ¬ IsPerfectCode C := by
  classical
  let K := σ.eqLocusField (RingHom.id E)
  have hK_card : Nat.card K = 2 := by
    have hsq := hσ.natCard_eq_natCard_eqLocusField_sq
    rw [hE] at hsq
    have hq_gt : 1 < Nat.card K :=
      @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
    nlinarith
  let _ : Fintype K := Fintype.ofFinite K
  have hK_cases : ∀ x : K, x = 0 ∨ x = 1 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hcard_u : Fintype.card Kˣ = 1 := by
        rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
      have hsub : Subsingleton Kˣ := Fintype.card_le_one_iff_subsingleton.mp hcard_u.le
      exact congr_arg Units.val (Subsingleton.elim (Units.mk0 x hx) 1)
  have hchar2 : (1 : E) + 1 = 0 := by
    rcases hK_cases (1 + 1 : K) with h | h
    · exact congr_arg Subtype.val h
    · simp at h
  let M₀ : Matrix.hermitianSubmodule σ (Fin 3) :=
    ⟨mat3 1 0 0 0 0 1 0 1 0,
      isSigmaHermitian_mat3 σ (map_one σ) (map_zero σ) (map_zero σ)
        (map_zero σ) (map_zero σ) (map_one σ)⟩
  let M₁ : Matrix.hermitianSubmodule σ (Fin 3) :=
    ⟨mat3 0 0 1 0 1 0 1 0 1,
      isSigmaHermitian_mat3 σ (map_zero σ) (map_one σ) (map_one σ)
        (map_one σ) (map_zero σ) (map_zero σ)⟩
  let M₂ : Matrix.hermitianSubmodule σ (Fin 3) :=
    ⟨mat3 0 1 0 1 0 1 0 1 1,
      isSigmaHermitian_mat3 σ (map_zero σ) (map_zero σ) (map_one σ)
        (map_zero σ) (map_one σ) (map_one σ)⟩
  let v : Fin 3 → Matrix.hermitianSubmodule σ (Fin 3) := ![M₀, M₁, M₂]
  have hcomb : ∀ a b c : K, (a • M₀ + b • M₁ + c • M₂).1 =
      mat3 (a : E) (c : E) (b : E)
        (c : E) (b : E) ((a : E) + (c : E))
        (b : E) ((a : E) + (c : E)) ((b : E) + (c : E)) := by
    intro a b c
    refine Matrix.ext fun i j ↦ ?_
    refine fin3_cases ?_ ?_ ?_ i <;> refine fin3_cases ?_ ?_ ?_ j
    all_goals
      change (a : E) * (M₀.1 _ _) + (b : E) * (M₁.1 _ _) + (c : E) * (M₂.1 _ _) = _
      simp [M₀, M₁, M₂, mat3, row3]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have hmat : (c 0 • M₀ + c 1 • M₁ + c 2 • M₂).1 = 0 := congr_arg Subtype.val hc
    rw [hcomb (c 0) (c 1) (c 2)] at hmat
    have hc0 : c 0 = 0 := Subtype.ext (congr_fun (congr_fun hmat 0) 0)
    have hc1 : c 1 = 0 := Subtype.ext (congr_fun (congr_fun hmat 0) 2)
    have hc2 : c 2 = 0 := Subtype.ext (congr_fun (congr_fun hmat 0) 1)
    exact fin3_cases hc0 hc1 hc2
  let C : HermitianCode σ 3 := Submodule.span K (Set.range v)
  have hfin : Module.finrank K C = 3 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hrank_nz : ∀ A ∈ C, A ≠ 0 → A.1.rank = 3 := by
    intro A hA hA0
    rw [Submodule.mem_span_range_iff_exists_fun] at hA
    obtain ⟨c, rfl⟩ := hA
    rw [Fin.sum_univ_three] at hA0 ⊢
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons] at hA0 ⊢
    have hdet : (c 0 • M₀ + c 1 • M₁ + c 2 • M₂).1.det ≠ 0 := by
      rw [hcomb (c 0) (c 1) (c 2)]
      refine det_mrd3_ne_zero hchar2
        ((hK_cases (c 0)).imp (congr_arg Subtype.val) (congr_arg Subtype.val))
        ((hK_cases (c 1)).imp (congr_arg Subtype.val) (congr_arg Subtype.val))
        ((hK_cases (c 2)).imp (congr_arg Subtype.val) (congr_arg Subtype.val)) ?_
      rintro ⟨h0, h1, h2⟩
      apply hA0
      rw [show c 0 = 0 from Subtype.ext h0, show c 1 = 0 from Subtype.ext h1,
        show c 2 = 0 from Subtype.ext h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    exact absurd hfin (by decide)
  have hd : minRankDist C = 3 := by
    obtain ⟨A, hA, hA0, hr⟩ := exists_eq_minRankDist_of_ne_bot hC_ne
    exact hr.symm.trans (hrank_nz A hA hA0)
  have hmrd : IsHermitianMRD C := by
    rw [isHermitianMRD_iff, hfin, hd]
  have hnot_perf : ¬ IsPerfectCode C :=
    not_isPerfectCode_of_t_eq_one (by rw [hd])
  exact ⟨C, hfin, hd, hmrd, hnot_perf⟩

/-- Concrete odd-distance (`d = 3`, `t = 1`) Hermitian MRD witness over `E = GaloisField 2 2`
(`q = 2`) at `n = 3`: there exists a `3`-dimensional Hermitian MRD code `C ⊆ H_3(4)` with
`minRankDist C = 3` and `¬ IsPerfectCode C`. -/
theorem exists_hermitianCode_mrd_fin_three :
    let E := GaloisField 2 2
    let σ := iterateFrobenius E 2 1
    ∃ C : HermitianCode σ 3,
      Module.finrank (σ.eqLocusField (RingHom.id E)) C = 3 ∧
        minRankDist C = 3 ∧ IsHermitianMRD C ∧ ¬ IsPerfectCode C :=
  exists_hermitianCode_mrd_fin_three_of_card_four (E := GaloisField 2 2)
    ((GaloisField.card 2 2 two_ne_zero).trans (by norm_num))
    FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two

end MRDFamiliesAndWitnesses

end Papers.arxiv_2409_16753
