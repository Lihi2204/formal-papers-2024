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

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2407_08437.Defs
public import Papers.arxiv_2407_08437.ThetaGenFun
public import Papers.arxiv_2407_08437.QSeriesTrig
public import Papers.arxiv_2407_08437.QSeriesIdentities
public import Papers.arxiv_2407_08437.PowerSeriesIdentities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite Product Representations for Generating Functions of $U_{2t}(q)$ and $V_{2t}(q)$

This module proves `Theorem \ref{PowerSeriesIdentities}` (1)–(2) of Amdeberhan, Ono, and Singh
(`arXiv:2407.08437`), rewriting the generating functions of $U_{2t}(q)$ and $V_{2t}(q)$ in both
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$ and
$(R\llbracket q \rrbracket)\llbracket Y \rrbracket$, together with cleared-denominator product
identities and `constantCoeff` specializations.

## Main declarations

- `Papers.arxiv_2407_08437.invOneSubXPow_eq_ringInverse`,
  `Papers.arxiv_2407_08437.ringInverse_one_add_X_pow_eq`:
  `Ring.inverse` bridge for $1 - X^m$ and $1 + X^m$ in $A\llbracket X \rrbracket$.
- `Papers.arxiv_2407_08437.tprod_one_sub_X_pow_cube_mul_coeffSwap_uGenSeriesR`,
  `Papers.arxiv_2407_08437.tprod_one_sub_X_pow_mul_coeffSwap_vGenSeriesR`:
  bivariate variable-swapped forms of `Theorem \ref{GenFunctionRamanujan}` (1)–(2).
- `Papers.arxiv_2407_08437.powerSeriesIdentities_one`,
  `Papers.arxiv_2407_08437.powerSeriesIdentities_one_y`,
  `Papers.arxiv_2407_08437.powerSeriesIdentities_two`,
  `Papers.arxiv_2407_08437.powerSeriesIdentities_two_split`,
  `Papers.arxiv_2407_08437.powerSeriesIdentities_two_y`:
  `Theorem \ref{PowerSeriesIdentities}` (1)–(2) over any commutative $\mathbb{Q}$-algebra $R$
  with a Hausdorff topology.
- `Papers.arxiv_2407_08437.tprod_one_sub_sq_mul_uProd`,
  `Papers.arxiv_2407_08437.tprod_one_add_sq_mul_vProd_one`,
  `Papers.arxiv_2407_08437.tprod_one_sub_odd_sq_mul_vProd_two`:
  cleared-denominator identities for logarithmic differentiation.

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 3.3:
  `Theorem \ref{PowerSeriesIdentities}` (lines 568–608).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries PaperLib PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

section RingInverseBridge

variable (A : Type*) [Ring A]

private noncomputable def oneSubXPowUnit {m : ℕ} (hm : m ≠ 0) : (A⟦X⟧)ˣ where
  val := 1 - (X : A⟦X⟧) ^ m
  inv := invOneSubXPow A m
  val_inv := one_sub_X_pow_mul_invOneSubXPow hm
  inv_val := mul_one_sub_X_pow_invOneSubXPow hm

/-- For $m \neq 0$, $1 - X^m$ is a unit in $A\llbracket X \rrbracket$. -/
theorem isUnit_one_sub_X_pow {m : ℕ} (hm : m ≠ 0) : IsUnit (1 - (X : A⟦X⟧) ^ m) :=
  ⟨oneSubXPowUnit A hm, rfl⟩

/-- For $m \neq 0$, `PowerSeries.invOneSubXPow A m` equals `Ring.inverse (1 - X ^ m)`. -/
theorem invOneSubXPow_eq_ringInverse {m : ℕ} (hm : m ≠ 0) :
    invOneSubXPow A m = Ring.inverse (1 - (X : A⟦X⟧) ^ m) :=
  (Ring.inverse_unit (oneSubXPowUnit A hm)).symm

/-- For $m \neq 0$, `(PowerSeries.invOneSubXPow A m) ^ 2` equals
`Ring.inverse ((1 - X ^ m) ^ 2)`. -/
theorem invOneSubXPow_sq_eq_ringInverse {m : ℕ} (hm : m ≠ 0) :
    invOneSubXPow A m ^ 2 = Ring.inverse ((1 - (X : A⟦X⟧) ^ m) ^ 2) := by
  rw [invOneSubXPow_eq_ringInverse A hm, Ring.inverse_pow]

private theorem one_sub_X_pow_mul_ringInverse {m : ℕ} (hm : m ≠ 0) :
    (1 - (X : A⟦X⟧) ^ m) * Ring.inverse (1 - (X : A⟦X⟧) ^ m) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_one_sub_X_pow A hm)

private theorem mul_one_sub_X_pow_ringInverse {m : ℕ} (hm : m ≠ 0) :
    Ring.inverse (1 - (X : A⟦X⟧) ^ m) * (1 - (X : A⟦X⟧) ^ m) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_one_sub_X_pow A hm)

private theorem one_sub_X_pow_sq_mul_ringInverse {m : ℕ} (hm : m ≠ 0) :
    (1 - (X : A⟦X⟧) ^ m) ^ 2 * Ring.inverse ((1 - (X : A⟦X⟧) ^ m) ^ 2) = 1 :=
  Ring.mul_inverse_cancel _ ((isUnit_one_sub_X_pow A hm).pow 2)

/-- For $m \neq 0$, $1 + X^m$ is a unit in $A\llbracket X \rrbracket$. -/
theorem isUnit_one_add_X_pow {m : ℕ} (hm : m ≠ 0) : IsUnit (1 + (X : A⟦X⟧) ^ m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_pow, constantCoeff_X,
    zero_pow hm, add_zero]
  exact isUnit_one

private theorem one_add_X_pow_mul_ringInverse {m : ℕ} (hm : m ≠ 0) :
    (1 + (X : A⟦X⟧) ^ m) * Ring.inverse (1 + (X : A⟦X⟧) ^ m) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_one_add_X_pow A hm)

private theorem mul_one_add_X_pow_ringInverse {m : ℕ} (hm : m ≠ 0) :
    Ring.inverse (1 + (X : A⟦X⟧) ^ m) * (1 + (X : A⟦X⟧) ^ m) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_one_add_X_pow A hm)

private theorem one_add_X_pow_sq_mul_ringInverse {m : ℕ} (hm : m ≠ 0) :
    (1 + (X : A⟦X⟧) ^ m) ^ 2 * Ring.inverse ((1 + (X : A⟦X⟧) ^ m) ^ 2) = 1 :=
  Ring.mul_inverse_cancel _ ((isUnit_one_add_X_pow A hm).pow 2)

/-- For $m \neq 0$, $\mathrm{Ring.inverse}(1 + X^m) = (1 - X^m) \cdot (1 - X^{2m})^{-1}$. -/
theorem ringInverse_one_add_X_pow_eq {m : ℕ} (hm : m ≠ 0) :
    Ring.inverse (1 + (X : A⟦X⟧) ^ m) = (1 - (X : A⟦X⟧) ^ m) * invOneSubXPow A (2 * m) := by
  have hm2 : 2 * m ≠ 0 := by omega
  have hdiff : (1 + (X : A⟦X⟧) ^ m) * (1 - (X : A⟦X⟧) ^ m) = 1 - (X : A⟦X⟧) ^ (2 * m) := by
    rw [add_mul, one_mul, mul_sub, mul_one, ← pow_add, ← two_mul]; abel
  have hmul : (1 + (X : A⟦X⟧) ^ m) * ((1 - (X : A⟦X⟧) ^ m) * invOneSubXPow A (2 * m)) = 1 := by
    rw [← mul_assoc, hdiff, one_sub_X_pow_mul_invOneSubXPow hm2]
  exact (isUnit_one_add_X_pow A hm).mul_left_cancel
    ((one_add_X_pow_mul_ringInverse A hm).trans hmul.symm)

end RingInverseBridge

section SwapHelpers

theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp [coeff_pentagonalSeries_pentagonal]
  · simp [coeff_pentagonalSeries_eq_zero, hn]

theorem map_C_tprod_one_sub_X_pow (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    PowerSeries.map (C : R →+* R⟦X⟧) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (n + 1)) := by
  rw [WithPiTopology.tprod_one_sub_X_pow, map_pentagonalSeries,
    WithPiTopology.tprod_one_sub_X_pow]

private theorem map_C_tprod_one_sub_X_pow_cube (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    PowerSeries.map (C : R →+* R⟦X⟧) ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) ^ 3) =
      (∏' n : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (n + 1))) ^ 3 := by
  rw [map_pow, map_C_tprod_one_sub_X_pow]

theorem constantCoeff_coeffSwap (R : Type*) [CommRing R] (f : (R⟦X⟧)⟦X⟧) :
    constantCoeff (coeffSwap R f) = PowerSeries.map constantCoeff f := by
  refine PowerSeries.ext fun j ↦ ?_
  rw [← coeff_zero_eq_constantCoeff, coeff_coeff_coeffSwap, coeff_map,
    coeff_zero_eq_constantCoeff]

theorem map_constantCoeff_coeffSwap (R : Type*) [CommRing R] (f : (R⟦X⟧)⟦X⟧) :
    PowerSeries.map constantCoeff (coeffSwap R f) = constantCoeff f := by
  rw [← coeffSwap_coeffSwap R f, constantCoeff_coeffSwap, coeffSwap_coeffSwap]

theorem coeffSwap_C_sin_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    coeffSwap R (C (sinScaled R 1)) = PowerSeries.sin (R⟦X⟧) := by
  rw [coeffSwap_C, sinScaled_one]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, PowerSeries.sin, PowerSeries.sin, coeff_mk, coeff_mk]
  split_ifs
  · exact map_zero C
  · exact (PowerSeries.algebraMap_apply (R := ℚ) (A := R)).symm

theorem coeffSwap_C_cos_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    coeffSwap R (C (cosScaled R 1)) = PowerSeries.cos (R⟦X⟧) := by
  rw [coeffSwap_C, cosScaled_one]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, PowerSeries.cos, PowerSeries.cos, coeff_mk, coeff_mk]
  split_ifs
  · exact (PowerSeries.algebraMap_apply (R := ℚ) (A := R)).symm
  · exact map_zero C

private lemma map_tprod_eq_tprod_map {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B] (φ : A →+* B)
    {f : ℕ → A⟦X⟧} (hf : ∀ d, ∃ B₀, ∀ i, B₀ ≤ i → X ^ (d + 1) ∣ f i - 1) :
    PowerSeries.map φ (∏' i : ℕ, f i) = ∏' i : ℕ, PowerSeries.map φ (f i) := by
  refine PowerSeries.ext fun d ↦ ?_
  choose B₀ hB₀ using hf
  have hfin1 : HasProd f (mk fun k ↦ coeff k (∏ i ∈ Finset.range (B₀ k), f i)) :=
    WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B₀ k)) fun k i hi ↦
      hB₀ k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  have hfB : ∀ k i, B₀ k ≤ i → X ^ (k + 1) ∣ PowerSeries.map φ (f i) - 1 := fun k i hi ↦ by
    obtain ⟨q, hq⟩ := hB₀ k i hi
    exact ⟨PowerSeries.map φ q, by
      simpa only [map_sub, map_one, map_mul, map_pow, PowerSeries.map_X] using
        congrArg (PowerSeries.map φ) hq⟩
  have hfin2 : HasProd (fun i ↦ PowerSeries.map φ (f i))
      (mk fun k ↦ coeff k (∏ i ∈ Finset.range (B₀ k), PowerSeries.map φ (f i))) :=
    WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B₀ k)) fun k i hi ↦
      hfB k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [hfin1.tprod_eq, hfin2.tprod_eq, coeff_map, coeff_mk, coeff_mk, ← map_prod, coeff_map]

private lemma constantCoeff_tprod_eq_one {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] {f : ℕ → A⟦X⟧}
    (hf : ∀ d, ∃ B₀, ∀ i, B₀ ≤ i → X ^ (d + 1) ∣ f i - 1)
    (hc : ∀ i, constantCoeff (f i) = 1) :
    constantCoeff (∏' i : ℕ, f i) = 1 := by
  choose B₀ hB₀ using hf
  have hfin : HasProd f (mk fun k ↦ coeff k (∏ i ∈ Finset.range (B₀ k), f i)) :=
    WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B₀ k)) fun k i hi ↦
      hB₀ k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [hfin.tprod_eq, ← coeff_zero_eq_constantCoeff, coeff_mk, coeff_zero_eq_constantCoeff,
    map_prod]
  exact Finset.prod_eq_one fun i _ ↦ hc i

end SwapHelpers

section SwappedGenFuns

variable (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [T2Space R]

private lemma tri_le_self_loc (m : ℕ) : m ≤ m * (m + 1) / 2 := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  have h : m * (m + 1) / 2 = t := by rw [ht, ← two_mul, Nat.mul_div_right _ (by decide)]
  rcases m with _ | m <;> [simp; nlinarith]

private lemma natAbs_le_pentagonal_neg (k : ℤ) : k.natAbs ≤ pentagonal (-k) := by
  have hp := two_mul_natCast_pentagonal_neg k
  cases k with
  | ofNat m =>
    rcases m with _ | m
    · simp
    · rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]; rw [Int.ofNat_eq_natCast] at hp
      have : (0 : ℤ) ≤ m := Int.natCast_nonneg m; zify at hp ⊢; nlinarith
  | negSucc m =>
    rw [Int.natAbs_negSucc]; have : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    zify; rw [Int.negSucc_eq] at hp ⊢; nlinarith

private lemma coeff_tsum_C_mul_X_pow {ι A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    (c : ι → A) (e : ι → ℕ) (S : ℕ → Finset ι) (hS : ∀ r i, i ∉ S r → r < e i) (d : ℕ) :
    coeff d (∑' i : ι, C (c i) * (X : A⟦X⟧) ^ e i) =
      ∑ i ∈ S d, if e i = d then c i else 0 := by
  have hhs : HasSum (fun i : ι ↦ C (c i) * (X : A⟦X⟧) ^ e i)
      (mk fun r ↦ ∑ i ∈ S r, if e i = r then c i else 0) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := A)]; intro r
    have hsum_eq : (∑ i ∈ S r, if e i = r then c i else 0) =
        ∑ i ∈ S r, coeff r (C (c i) * (X : A⟦X⟧) ^ e i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [coeff_mk, hsum_eq]
    refine hasSum_sum_of_ne_finset_zero (α := A) (L := SummationFilter.unconditional _)
      fun i hi ↦ ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]; exact (hS r i hi).ne
  rw [hhs.tsum_eq, coeff_mk]

omit [Algebra ℚ R] [TopologicalSpace R] [T2Space R] in
private lemma coeff_jacobiOddMomentSeries_eq_sum (n d : ℕ) :
    coeff d (jacobiOddMomentSeries R n) =
      ∑ r ∈ Finset.range (d + 1),
        if r * (r + 1) / 2 = d then (-1 : R) ^ r * (2 * (r : R) + 1) ^ (2 * n + 1) else 0 := by
  by_cases hm : ∃ k : ℕ, k * (k + 1) / 2 = d
  · obtain ⟨k, hk⟩ := hm
    rw [← hk, coeff_jacobiOddMomentSeries_tri, Finset.sum_eq_single k]
    · simp [hk]
    · intro r _ hne
      rw [ite_eq_right]
      intro hr
      apply hne
      have h1 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
      have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      nlinarith
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (tri_le_self_loc k))) hnot
  · push Not at hm
    rw [coeff_jacobiOddMomentSeries_eq_zero R n hm]
    symm
    exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (hm r)

/-- Variable-swapped form of `Theorem \ref{GenFunctionRamanujan}` (1) in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$:
$(q; q)_\infty^3 \, \mathrm{coeffSwap}(uGenSeriesR) =
\sin Y \cdot (q; q)_\infty \prod_{j \ge 1} (1 - 2\cos(2Y) q^j + q^{2j})$. -/
theorem tprod_one_sub_X_pow_cube_mul_coeffSwap_uGenSeriesR :
    (∏' n : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (n + 1))) ^ 3 * coeffSwap R (uGenSeriesR R) =
      C (sinScaled R 1) *
        (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) *
        (∏' j : ℕ, (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
          (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) := by
  have hU := congrArg (coeffSwap R) (genFunctionRamanujan_U R)
  rw [map_mul, coeffSwap_C, map_C_tprod_one_sub_X_pow_cube] at hU
  rw [hU, ← jacobi_plus_one R, half_tsum_kronecker_neg_four_sin R]
  ext d m
  rw [coeff_coeff_coeffSwap, coeff_mk,
    coeff_tsum_C_mul_X_pow (fun r ↦ (-1 : R) ^ r • sinScaled R (2 * r + 1))
      (fun r ↦ r * (r + 1) / 2) (fun k ↦ Finset.range (k + 1))
      (fun k r hr ↦ by rw [Finset.mem_range, not_lt] at hr; have := tri_le_self_loc r; omega) d,
    map_sum]
  split_ifs with hm
  · have hm_not_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    have hm_two : 2 * (m / 2) + 1 = m := by obtain ⟨t, rfl⟩ := hm; omega
    have hneg : (-1 : R⟦X⟧) ^ (m / 2) = C ((-1 : R) ^ (m / 2)) := by
      rw [← map_one C, ← map_neg, ← map_pow]
    rw [hneg, ← map_mul, coeff_C_mul, coeff_jacobiOddMomentSeries_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · rw [coeff_smul, smul_eq_mul, sinScaled_def, coeff_rescale, PowerSeries.sin, coeff_mk,
        ite_eq_right hm_not_even, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one,
        hm_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    · simp
  · have hm_even : Even m := Nat.not_odd_iff_even.mp hm
    rw [map_zero]; symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs
    · rw [coeff_smul, smul_eq_mul, sinScaled_def, coeff_rescale, PowerSeries.sin, coeff_mk,
        ite_eq_left hm_even, mul_zero, mul_zero]
    · exact map_zero (coeff m)

/-- Variable-swapped form of `Theorem \ref{GenFunctionRamanujan}` (2) in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$:
$(q; q)_\infty \, \mathrm{coeffSwap}(vGenSeriesR) =
\cos Y \cdot (q; q)_\infty \prod_{j \ge 1} (1 + 2\cos(2Y) q^j + q^{2j})
(1 - 2\cos(4Y) q^{2j-1} + q^{4j-2})$. -/
theorem tprod_one_sub_X_pow_mul_coeffSwap_vGenSeriesR :
    (∏' n : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (n + 1))) * coeffSwap R (vGenSeriesR R) =
      C (cosScaled R 1) *
        (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) *
        (∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
          (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - C (2 * cosScaled R 4) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
          (X : (R⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) := by
  have hV := congrArg (coeffSwap R) (genFunctionRamanujan_V R)
  rw [map_mul, coeffSwap_C, map_C_tprod_one_sub_X_pow] at hV
  rw [hV, ← jacobi_plus_two R, half_tsum_kronecker_twelve_cos R]
  ext d m
  rw [coeff_coeff_coeffSwap, coeff_mk,
    coeff_tsum_C_mul_X_pow (fun k : ℤ ↦ k.negOnePow • cosScaledInt R (6 * k + 1))
      (fun k ↦ pentagonal (-k)) (fun r ↦ Finset.Icc (-(r : ℤ)) (r : ℤ))
      (fun r k hk ↦ by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        have := natAbs_le_pentagonal_neg k; omega) d,
    map_sum]
  split_ifs with hm
  · have hm_two : 2 * (m / 2) = m := by obtain ⟨t, rfl⟩ := hm; omega
    have hneg : (-1 : R⟦X⟧) ^ (m / 2) = C ((-1 : R) ^ (m / 2)) := by
      rw [← map_one C, ← map_neg, ← map_pow]
    rw [hneg, mul_assoc, ← mul_assoc (C _), ← map_mul, coeff_C_mul, ramanujanVNum_def, coeff_mk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* R⟦X⟧), coeff_C_mul,
        cosScaledInt_def, coeff_rescale, PowerSeries.cos, coeff_mk, ite_eq_left hm,
        div_eq_mul_inv, map_mul, map_pow, map_neg, map_one, hm_two]
      ring
    · simp
  · rw [map_zero]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs
    · rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* R⟦X⟧), coeff_C_mul,
        cosScaledInt_def, coeff_rescale, PowerSeries.cos, coeff_mk, ite_eq_right hm, mul_zero,
        mul_zero]
    · exact map_zero (coeff m)

end SwappedGenFuns

section PowerSeriesIdentitiesTheorem

private lemma dvd_sq_of_dvd {A : Type*} [CommRing A] {f : ℕ → A⟦X⟧}
    (hf : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) (d : ℕ) :
    ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i ^ 2 - 1 := by
  obtain ⟨B, hB⟩ := hf d
  exact ⟨B, fun i hi ↦ by
    rw [show f i ^ 2 - 1 = (f i - 1) * (f i + 1) by ring]
    exact dvd_mul_of_dvd_left (hB i hi) _⟩

private lemma dvd_one_sub_X_pow_loc (A : Type*) [CommRing A] (e : ℕ → ℕ) (he : ∀ i, i < e i)
    (d : ℕ) : ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ (1 - (X : A⟦X⟧) ^ e i) - 1 :=
  ⟨d + 1, fun i hi ↦ by
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by have := he i; omega))⟩

private lemma dvd_one_add_X_pow_loc (A : Type*) [CommRing A] (e : ℕ → ℕ) (he : ∀ i, i < e i)
    (d : ℕ) : ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ (1 + (X : A⟦X⟧) ^ e i) - 1 :=
  ⟨d + 1, fun i hi ↦ by
    rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by have := he i; omega)⟩

private lemma dvd_one_add_C_mul_X_pow_mul {A : Type*} [CommRing A] (c : A)
    (g : ℕ → A⟦X⟧) (e : ℕ → ℕ) (he : ∀ i, i < e i) (d : ℕ) :
    ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ (1 + C c * (X : A⟦X⟧) ^ e i * g i) - 1 :=
  ⟨d + 1, fun i hi ↦ by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by have := he i; omega)) _) _⟩

private lemma dvd_one_sub_C_mul_X_pow_mul {A : Type*} [CommRing A] (c : A)
    (g : ℕ → A⟦X⟧) (e : ℕ → ℕ) (he : ∀ i, i < e i) (d : ℕ) :
    ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ (1 - C c * (X : A⟦X⟧) ^ e i * g i) - 1 :=
  ⟨d + 1, fun i hi ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by have := he i; omega)) _) _)⟩

private lemma tprod_sq_of_dvd {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f : ℕ → A⟦X⟧} (hf : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) :
    (∏' j : ℕ, f j) ^ 2 = ∏' j : ℕ, f j ^ 2 := by
  rw [sq, PowerSeries.tprod_mul_tprod hf hf]; congr 1; funext j; rw [sq]

section SqProducts

variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

theorem tprod_one_sub_X_pow_sq :
    (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) ^ 2 =
      ∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2 :=
  tprod_sq_of_dvd (dvd_one_sub_X_pow_loc (R⟦X⟧) (fun i ↦ i + 1) fun i ↦ Nat.lt_succ_self i)

theorem tprod_one_add_X_pow_sq :
    (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) ^ 2 =
      ∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2 :=
  tprod_sq_of_dvd (dvd_one_add_X_pow_loc (R⟦X⟧) (fun i ↦ i + 1) fun i ↦ Nat.lt_succ_self i)

theorem tprod_one_sub_X_pow_odd_sq :
    (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1))) ^ 2 =
      ∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2 :=
  tprod_sq_of_dvd (dvd_one_sub_X_pow_loc (R⟦X⟧) (fun i ↦ 2 * i + 1) fun i ↦ by omega)

end SqProducts

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma dvd_uProd_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i →
      (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣
        (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) ^ 2)) - 1 :=
  dvd_one_add_C_mul_X_pow_mul (4 * sinScaled R 1 ^ 2) _
    (fun i ↦ i + 1) (fun i ↦ Nat.lt_succ_self i) d

private lemma dvd_vProd_one_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i →
      (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣
        (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) *
          Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) ^ 2)) - 1 :=
  dvd_one_sub_C_mul_X_pow_mul (4 * sinScaled R 1 ^ 2) _
    (fun i ↦ i + 1) (fun i ↦ Nat.lt_succ_self i) d

private lemma dvd_vProd_two_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i →
      (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣
        (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * i + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * i + 1)) ^ 2)) - 1 :=
  dvd_one_add_C_mul_X_pow_mul (4 * sinScaled R 2 ^ 2) _
    (fun i ↦ 2 * i + 1) (fun i ↦ by omega) d

private lemma dvd_vProd_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i →
      (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣
        ((1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) *
            Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) ^ 2)) *
          (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * i + 1) *
            Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * i + 1)) ^ 2))) - 1 := by
  obtain ⟨B₁, hB₁⟩ := dvd_vProd_one_factor R d
  obtain ⟨B₂, hB₂⟩ := dvd_vProd_two_factor R d
  refine ⟨max B₁ B₂, fun i hi ↦ ?_⟩
  rw [show ∀ a b : (R⟦X⟧)⟦X⟧, a * b - 1 = (a - 1) * b + (b - 1) by intro a b; ring]
  exact dvd_add (dvd_mul_of_dvd_left (hB₁ i (le_trans (le_max_left _ _) hi)) _)
    (hB₂ i (le_trans (le_max_right _ _) hi))

variable [TopologicalSpace R] [T2Space R]

/-- Cleared-denominator identity for the $U_{2t}(q)$ infinite product in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem tprod_one_sub_sq_mul_uProd :
    (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2) *
      (∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) =
    ∏' j : ℕ, (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
      (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1))) := by
  rw [PowerSeries.tprod_mul_tprod
    (dvd_sq_of_dvd (dvd_one_sub_X_pow_loc (R⟦X⟧) (fun i ↦ i + 1) fun i ↦ Nat.lt_succ_self i))
    (dvd_uProd_factor R)]
  congr 1; funext j
  rw [mul_add, mul_one, mul_left_comm ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2),
    one_sub_X_pow_sq_mul_ringInverse (R⟦X⟧) (Nat.succ_ne_zero j), mul_one,
    ← one_sub_two_cos_two_mul_add_sq R (j + 1)]

/-- Cleared-denominator identity for the first factor of the $V_{2t}(q)$ infinite product in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem tprod_one_add_sq_mul_vProd_one :
    (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2) *
      (∏' j : ℕ, (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) =
    ∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
      (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1))) := by
  rw [PowerSeries.tprod_mul_tprod
    (dvd_sq_of_dvd (dvd_one_add_X_pow_loc (R⟦X⟧) (fun i ↦ i + 1) fun i ↦ Nat.lt_succ_self i))
    (dvd_vProd_one_factor R)]
  congr 1; funext j
  rw [mul_sub, mul_one, mul_left_comm ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2),
    one_add_X_pow_sq_mul_ringInverse (R⟦X⟧) (Nat.succ_ne_zero j), mul_one,
    ← one_add_two_cos_two_mul_add_sq R (j + 1)]

/-- Cleared-denominator identity for the second factor of the $V_{2t}(q)$ infinite product in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem tprod_one_sub_odd_sq_mul_vProd_two :
    (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2) *
      (∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))) =
    ∏' j : ℕ, (1 - C (2 * cosScaled R 4) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
      (X : (R⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1))) := by
  rw [PowerSeries.tprod_mul_tprod
    (dvd_sq_of_dvd (dvd_one_sub_X_pow_loc (R⟦X⟧) (fun i ↦ 2 * i + 1) fun i ↦ by omega))
    (dvd_vProd_two_factor R)]
  congr 1; funext j
  rw [mul_add, mul_one, mul_left_comm ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2),
    one_sub_X_pow_sq_mul_ringInverse (R⟦X⟧) (Nat.succ_ne_zero (2 * j)), mul_one,
    ← one_sub_two_cos_four_mul_add_sq R j]

/-- **Theorem 1.3 (1)** (`Theorem \ref{PowerSeriesIdentities}` (1) of Amdeberhan–Ono–Singh,
in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$):
$\sum_{t \ge 0} (-1)^t U_{2t}(q) \frac{Y^{2t+1}}{(2t+1)!} =
\sin Y \cdot \prod_{j \ge 1} \left[1 + \frac{4\sin^2(Y) q^j}{(1 - q^j)^2}\right]$. -/
theorem powerSeriesIdentities_one :
    coeffSwap R (uGenSeriesR R) =
      C (sinScaled R 1) *
        ∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) := by
  let P : (R⟦X⟧)⟦X⟧ := ∏' n : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (n + 1))
  let U : (R⟦X⟧)⟦X⟧ := ∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
    Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))
  have hP : IsUnit P := by
    dsimp only [P]; rw [WithPiTopology.tprod_one_sub_X_pow]; exact isUnit_pentagonalSeries (R⟦X⟧)
  have h := tprod_one_sub_X_pow_cube_mul_coeffSwap_uGenSeriesR R
  rw [← tprod_one_sub_sq_mul_uProd R, ← tprod_one_sub_X_pow_sq R] at h
  change P ^ 3 * coeffSwap R (uGenSeriesR R) = C (sinScaled R 1) * P * (P ^ 2 * U) at h
  have hmul : P ^ 3 * coeffSwap R (uGenSeriesR R) = P ^ 3 * (C (sinScaled R 1) * U) := by
    rw [h]; ring
  exact (hP.pow 3).mul_left_cancel hmul

/-- **Theorem 1.3 (1)** (`Theorem \ref{PowerSeriesIdentities}` (1), in
$(R\llbracket q \rrbracket)\llbracket Y \rrbracket$). -/
theorem powerSeriesIdentities_one_y :
    uGenSeriesR R =
      PowerSeries.sin (R⟦X⟧) *
        coeffSwap R
          (∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
            Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) := by
  have h := congrArg (coeffSwap R) (powerSeriesIdentities_one R)
  rwa [coeffSwap_coeffSwap, map_mul, coeffSwap_C_sin_one] at h

/-- **Theorem 1.3 (2)** (split product form, in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$). -/
theorem powerSeriesIdentities_two_split :
    coeffSwap R (vGenSeriesR R) =
      C (cosScaled R 1) *
        ((∏' j : ℕ, (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
          Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) *
        (∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2)))) := by
  let P : (R⟦X⟧)⟦X⟧ := ∏' n : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (n + 1))
  let A₁ : (R⟦X⟧)⟦X⟧ := ∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))
  let A₂ : (R⟦X⟧)⟦X⟧ := ∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1))
  let V₁ : (R⟦X⟧)⟦X⟧ := ∏' j : ℕ, (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
    Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))
  let V₂ : (R⟦X⟧)⟦X⟧ :=
    ∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
      Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))
  have hP : IsUnit P := by
    dsimp only [P]; rw [WithPiTopology.tprod_one_sub_X_pow]; exact isUnit_pentagonalSeries (R⟦X⟧)
  have h := tprod_one_sub_X_pow_mul_coeffSwap_vGenSeriesR R
  have hcancel : coeffSwap R (vGenSeriesR R) =
      C (cosScaled R 1) *
        (∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
          (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - C (2 * cosScaled R 4) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
          (X : (R⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)))) := by
    refine hP.mul_left_cancel ?_
    change P * coeffSwap R (vGenSeriesR R) = C (cosScaled R 1) * P * _ * _ at h
    rw [h]; ring
  have h1 := tprod_one_add_sq_mul_vProd_one R
  have h2 := tprod_one_sub_odd_sq_mul_vProd_two R
  rw [← tprod_one_add_X_pow_sq R] at h1
  rw [← tprod_one_sub_X_pow_odd_sq R] at h2
  change A₁ ^ 2 * V₁ = _ at h1
  change A₂ ^ 2 * V₂ = _ at h2
  have hEuler : A₁ * A₂ = 1 := PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd
  rw [hcancel, ← h1, ← h2]
  calc C (cosScaled R 1) * (A₁ ^ 2 * V₁) * (A₂ ^ 2 * V₂)
      = C (cosScaled R 1) * ((A₁ * A₂) ^ 2 * (V₁ * V₂)) := by ring
    _ = C (cosScaled R 1) * (V₁ * V₂) := by rw [hEuler, one_pow, one_mul]

/-- **Theorem 1.3 (2)** (`Theorem \ref{PowerSeriesIdentities}` (2) of Amdeberhan–Ono–Singh,
in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$):
$\sum_{t \ge 0} (-1)^t V_{2t}(q) \frac{Y^{2t}}{(2t)!} =
\cos Y \cdot \prod_{j \ge 1} \left[1 - \frac{4\sin^2(Y) q^j}{(1 + q^j)^2}\right]
\left[1 + \frac{4\sin^2(2Y) q^{2j-1}}{(1 - q^{2j-1})^2}\right]$. -/
theorem powerSeriesIdentities_two :
    coeffSwap R (vGenSeriesR R) =
      C (cosScaled R 1) *
        ∏' j : ℕ,
          (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
            Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) *
          (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
            Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2)) := by
  rw [powerSeriesIdentities_two_split R,
    PowerSeries.tprod_mul_tprod (dvd_vProd_one_factor R) (dvd_vProd_two_factor R)]

/-- **Theorem 1.3 (2)** (`Theorem \ref{PowerSeriesIdentities}` (2), in
$(R\llbracket q \rrbracket)\llbracket Y \rrbracket$). -/
theorem powerSeriesIdentities_two_y :
    vGenSeriesR R =
      PowerSeries.cos (R⟦X⟧) *
        coeffSwap R
          (∏' j : ℕ,
            (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
              Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) *
            (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
              Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))) := by
  have h := congrArg (coeffSwap R) (powerSeriesIdentities_two R)
  rwa [coeffSwap_coeffSwap, map_mul, coeffSwap_C_cos_one] at h

end PowerSeriesIdentitiesTheorem

section ConstantCoeffSpecializations

variable (R : Type*) [CommRing R] [Algebra ℚ R]

theorem map_constantCoeff_uProdFactor (j : ℕ) :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) = 1 := by simp [-sinScaled_one]

theorem map_constantCoeff_vProdOneFactor (j : ℕ) :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) = 1 := by simp [-sinScaled_one]

theorem map_constantCoeff_vProdTwoFactor (j : ℕ) :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2)) = 1 := by simp

theorem map_constantCoeff_vProdFactor (j : ℕ) :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      ((1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
          Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) *
        (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))) = 1 := by
  rw [map_mul, map_constantCoeff_vProdOneFactor, map_constantCoeff_vProdTwoFactor, one_mul]

section Topological

variable [TopologicalSpace R] [T2Space R]

theorem map_constantCoeff_uProd :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      (∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) = 1 := by
  rw [map_tprod_eq_tprod_map constantCoeff (dvd_uProd_factor R)]
  simp only [map_constantCoeff_uProdFactor, tprod_one]

theorem map_constantCoeff_vProdOne :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      (∏' j : ℕ, (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) = 1 := by
  rw [map_tprod_eq_tprod_map constantCoeff (dvd_vProd_one_factor R)]
  simp only [map_constantCoeff_vProdOneFactor, tprod_one]

theorem map_constantCoeff_vProdTwo :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      (∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))) = 1 := by
  rw [map_tprod_eq_tprod_map constantCoeff (dvd_vProd_two_factor R)]
  simp only [map_constantCoeff_vProdTwoFactor, tprod_one]

theorem map_constantCoeff_vProd :
    PowerSeries.map (constantCoeff : R⟦X⟧ →+* R)
      (∏' j : ℕ,
        (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
          Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) *
        (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))) = 1 := by
  rw [map_tprod_eq_tprod_map constantCoeff (dvd_vProd_factor R)]
  simp only [map_constantCoeff_vProdFactor, tprod_one]

theorem constantCoeff_coeffSwap_uProd :
    constantCoeff (coeffSwap R
      (∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)))) = 1 := by
  rw [constantCoeff_coeffSwap, map_constantCoeff_uProd]

theorem constantCoeff_coeffSwap_vProd :
    constantCoeff (coeffSwap R
      (∏' j : ℕ,
        (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
          Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) *
        (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2)))) = 1 := by
  rw [constantCoeff_coeffSwap, map_constantCoeff_vProd]

theorem constantCoeff_uProd :
    constantCoeff
      (∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) = 1 :=
  constantCoeff_tprod_eq_one (dvd_uProd_factor R) fun _ ↦ by simp

theorem constantCoeff_vProdOne :
    constantCoeff
      (∏' j : ℕ, (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))) = 1 :=
  constantCoeff_tprod_eq_one (dvd_vProd_one_factor R) fun _ ↦ by simp

theorem constantCoeff_vProdTwo :
    constantCoeff
      (∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))) = 1 :=
  constantCoeff_tprod_eq_one (dvd_vProd_two_factor R) fun _ ↦ by simp

theorem constantCoeff_vProd :
    constantCoeff
      (∏' j : ℕ,
        (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
          Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) *
        (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))) = 1 :=
  constantCoeff_tprod_eq_one (dvd_vProd_factor R) fun _ ↦ by simp

end Topological

end ConstantCoeffSpecializations

end Papers.arxiv_2407_08437

end
