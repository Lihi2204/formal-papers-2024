module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Ureña, "Activation functions
   enabling the addition of neurons and layers without altering outcomes", arXiv:2410.12625,
   https://arxiv.org/abs/2410.12625, DOI: https://doi.org/10.1016/j.cam.2025.116730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Subdivision.CardinalBSpline
public import PaperLib.NumericalAnalysis.Approximation.Subdivision.Laurent
public import Papers.arxiv_2410_12625.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spline Activation Functions and Backpropagation Derivatives

This module formalizes Section 3.1 and the spline activation benchmarks of
Section 1 of *Activation functions enabling the addition of neurons and layers without altering
outcomes* (`arXiv:2410.12625`), proved under standard Lean axioms:

1. **Definition 9 (`splineActivation`)**: the degree-`d` spline activation function
   $\sigma_{B^d}(t) = -\frac{1}{2} + \sum_{m=0}^{\infty} \phi_{B^d}(t + \frac{d}{2} - m)$
   associated to `BSpline.cardinal d`.
2. **Theorem 10**: support clipping and finite truncation on $[-d/2, d/2]$, $C^{d-1}$ regularity,
   odd symmetry, two-scale refinability with binomial mask $2^{-d} \binom{d}{l}$ and monotonicity,
   summing the identity on $[-(B - d + 1)/2, (B - d + 1)/2]$, truncated-power closed form,
   unit-box moving-average and convolution recurrence, and derivative
   $\sigma_{B^d}'(t) = \phi_{B^{d-1}}(t + d/2) \ge 0$.
3. **Section 1 benchmarks & Proposition 11**: closed piecewise formulas (`splineActivation_one_eq`,
   `splineActivation_two_eq`), refinement equations, two-term identity-summing relation for
   $\sigma_{B^2}$, and backpropagation derivatives (`deriv_splineActivation_one_eq_boxWindow`,
   `deriv_splineActivation_two_eq_sqrt`) expressed in terms of the output value.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`):
- Section 1 (`\eqref{eq_sigma:bsplines}`, `\eqref{eq_introduction_refinable}`,
  `\eqref{eq_sigmaB2_sums_identity}`): `splineActivation_one_eq`, `splineActivation_two_eq`,
  `splineActivation_one_refinable`, `splineActivation_two_refinable`,
  `splineActivation_two_sums_identity`.
- Section 3.1: `splineActivation`, `splineActivation_eq_neg_half_of_le`
  through `splineActivation_deriv_nonneg`, and `hasDerivAt_splineActivation_one_of_ne` through
  `deriv_splineActivation_two_cases`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12625

open scoped LaurentPolynomial
open Finset MeasureTheory PaperLib

/-! ### Definition 9: Spline Activation Functions -/

/-- Degree-`d` spline activation function
`σ_{B^d}(t) = -(1 / 2) + ∑' m : ℕ, BSpline.cardinal d (t + d / 2 - m)` associated to the
cardinal B-spline `BSpline.cardinal d`. -/
noncomputable def splineActivation (d : ℕ) : ℝ → ℝ :=
  associatedActivation d (BSpline.cardinal d)

/-- Definitional formula for `splineActivation d`. -/
theorem splineActivation_def (d : ℕ) :
    splineActivation d = associatedActivation d (BSpline.cardinal d) := rfl

@[simp, grind =]
theorem splineActivation_apply (d : ℕ) (t : ℝ) :
    splineActivation d t = associatedActivation d (BSpline.cardinal d) t := rfl

/-! ### Theorem 10(a)–(b): Support, Truncation, Difference, Smoothness, and Symmetry -/

private lemma summable_cardinal_shift (d : ℕ) (t : ℝ) :
    Summable (fun m : ℕ ↦ BSpline.cardinal d (t + (d : ℝ) / 2 - (m : ℕ))) := by
  refine summable_of_ne_finset_zero (s := Finset.range (d + ⌈|t|⌉₊ + 2)) fun m hm ↦ ?_
  have hle := le_abs_self t; have hceil := Nat.le_ceil |t|
  have hm' : ((d + ⌈|t|⌉₊ + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hm)
  push_cast at hm'; exact BSpline.cardinal_eq_zero_of_lt_zero d (by linarith)

private lemma splineActivation_eq_sum_of_bound (d : ℕ) (t : ℝ) {M : ℕ}
    (hM : t + (d : ℝ) / 2 - (M : ℝ) < 0) :
    splineActivation d t =
      -(1 / 2) + ∑ m ∈ Finset.range M, BSpline.cardinal d (t + (d : ℝ) / 2 - (m : ℕ)) := by
  simp only [splineActivation_apply, associatedActivation_apply]; congr 1
  refine tsum_eq_sum fun m hm ↦ BSpline.cardinal_eq_zero_of_lt_zero d ?_
  have hm' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hm)
  linarith

private lemma splineActivation_sub_sub_one (d : ℕ) (t : ℝ) :
    splineActivation d t - splineActivation d (t - 1) = BSpline.cardinal d (t + (d : ℝ) / 2) := by
  have hsum := (summable_cardinal_shift d t).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hsum
  have hshift : (∑' i : ℕ, BSpline.cardinal d (t + (d : ℝ) / 2 - ((i : ℝ) + 1))) =
      ∑' i : ℕ, BSpline.cardinal d ((t - 1) + (d : ℝ) / 2 - (i : ℕ)) :=
    tsum_congr fun i ↦ by congr 1; ring
  simp only [splineActivation_apply, associatedActivation_apply]; linarith

/-- For `1 ≤ d`, `splineActivation d t = -(1 / 2)` whenever `t ≤ -(d / 2)`. -/
theorem splineActivation_eq_neg_half_of_le {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : t ≤ -((d : ℝ) / 2)) : splineActivation d t = -(1 / 2) := by
  simp only [splineActivation_apply, associatedActivation_apply]
  rw [(tsum_congr fun m ↦ BSpline.cardinal_eq_zero_of_le_zero hd
    (by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)).trans tsum_zero, add_zero]

/-- For `1 ≤ d`, `splineActivation d t = 1 / 2` whenever `d / 2 ≤ t`. -/
theorem splineActivation_eq_half_of_ge {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : (d : ℝ) / 2 ≤ t) : splineActivation d t = 1 / 2 := by
  have htsum_int := BSpline.tsum_cardinal_sub_int d (t + (d : ℝ) / 2)
  have hpos : (∑' m : ℕ, BSpline.cardinal d (t + (d : ℝ) / 2 - (m : ℕ))) =
      ∑' i : ℤ, BSpline.cardinal d (t + (d : ℝ) / 2 - (i : ℝ)) := by
    symm; refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ (m.1 : ℤ))
      (fun _ _ h ↦ Subtype.ext (Nat.cast_injective h)) (fun i hi ↦ ?_) (fun _ ↦ by simp)
    rw [Function.mem_support] at hi; by_contra hnot
    simp only [Set.mem_range, Subtype.exists, Function.mem_support, not_exists] at hnot
    rcases lt_or_ge i 0 with hlt | hge
    · have hle : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      exact hi (BSpline.cardinal_eq_zero_of_ge hd (by linarith))
    · have hcast : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hge
      exact hnot i.toNat (by rwa [hcast]) (Int.toNat_of_nonneg hge)
  simp only [splineActivation_apply, associatedActivation_apply]; linarith

/-- For `1 ≤ d` and `-(d / 2) ≤ t ≤ d / 2`, the defining series for `splineActivation d t`
truncates to the first `d` terms `0 ≤ m < d`. -/
theorem splineActivation_eq_sum_range {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht1 : -((d : ℝ) / 2) ≤ t) (ht2 : t ≤ (d : ℝ) / 2) :
    splineActivation d t =
      -(1 / 2) + ∑ m ∈ Finset.range d, BSpline.cardinal d (t + (d : ℝ) / 2 - (m : ℕ)) := by
  have _ := ht1; simp only [splineActivation_apply, associatedActivation_apply]; congr 1
  refine tsum_eq_sum fun m hm ↦ BSpline.cardinal_eq_zero_of_le_zero hd ?_
  have hm' : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hm)
  linarith

/-- For `1 ≤ d`, `splineActivation d` is of class $C^{d-1}$ on `ℝ`. -/
theorem splineActivation_contDiff {d : ℕ} (hd : 1 ≤ d) :
    ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) (splineActivation d) := by
  rw [contDiff_iff_contDiffAt]; intro t; let M : ℕ := d + ⌈|t|⌉₊ + 3
  have hlocal : ∀ u ∈ Set.Iio (t + 1), splineActivation d u =
      -(1 / 2) + ∑ m ∈ Finset.range M, BSpline.cardinal d (u + (d : ℝ) / 2 - (m : ℕ)) := by
    intro u hu; have hle := le_abs_self t; have hceil := Nat.le_ceil |t|; rw [Set.mem_Iio] at hu
    have hM : (M : ℝ) = (d : ℝ) + (⌈|t|⌉₊ : ℝ) + 3 := by dsimp [M]; push_cast; ring
    exact splineActivation_eq_sum_of_bound d u (by linarith)
  exact (contDiff_const.add (ContDiff.sum fun _ _ ↦ (BSpline.contDiff_cardinal hd).comp
    ((contDiff_id.add contDiff_const).sub contDiff_const))).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : t < t + 1)) hlocal)

private lemma splineActivation_neg_of_nonneg_of_band {d : ℕ} (hd : 1 ≤ d) :
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ((d : ℝ) - (n : ℝ)) / 2 ≤ t →
      splineActivation d (-t) = -splineActivation d t
  | 0, t, _, ht => by
    rw [splineActivation_eq_neg_half_of_le hd (by linarith),
      splineActivation_eq_half_of_ge hd (by simpa using ht)]
  | n + 1, t, ht0, ht => by
    have hih := splineActivation_neg_of_nonneg_of_band hd n (t + 1) (by linarith)
      (by push_cast at ht; linarith)
    have hd1 := splineActivation_sub_sub_one d (t + 1)
    have hd2 := splineActivation_sub_sub_one d (-t)
    have hsymm := BSpline.cardinal_sub_symm hd (t + 1 + (d : ℝ) / 2)
    rw [show t + 1 - 1 = t by ring] at hd1; rw [show -t - 1 = -(t + 1) by ring] at hd2
    rw [show (d : ℝ) + 1 - (t + 1 + (d : ℝ) / 2) = -t + (d : ℝ) / 2 by ring] at hsymm; linarith

/-- For `1 ≤ d`, `splineActivation d` is odd-symmetric:
`splineActivation d (-t) = -splineActivation d t` for all `t : ℝ`. -/
theorem splineActivation_neg {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    splineActivation d (-t) = -splineActivation d t := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact splineActivation_neg_of_nonneg_of_band hd d t ht0
      (by rw [sub_self, zero_div]; exact ht0)
  · have hpos := splineActivation_neg_of_nonneg_of_band hd d (-t) (by linarith)
      (by rw [sub_self, zero_div]; linarith)
    rw [neg_neg] at hpos; linarith

/-! ### Theorem 10(c)–(g): Refinability, Identity-Summing, Truncated Powers, and Derivatives -/

private lemma coeff_two_inv_pow_mul_one_add_T_pow (d n : ℕ) (k : ℤ) :
    (_root_.LaurentPolynomial.C ((2 : ℝ)⁻¹ ^ d) * (1 + _root_.LaurentPolynomial.T 1) ^ n).coeff k =
      if 0 ≤ k ∧ k ≤ (n : ℤ) then (2 : ℝ) ^ (-(d : ℤ)) * (n.choose k.toNat : ℝ) else 0 := by
  have hexp :
      (_root_.LaurentPolynomial.C ((2 : ℝ)⁻¹ ^ d) * (1 + _root_.LaurentPolynomial.T 1) ^ n) =
      ∑ j ∈ Finset.range (n + 1),
        AddMonoidAlgebra.single (j : ℤ) ((2 : ℝ)⁻¹ ^ d * (n.choose j : ℝ)) := by
    rw [add_comm 1 (_root_.LaurentPolynomial.T 1), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, _root_.LaurentPolynomial.T_pow, mul_one,
      ← map_natCast _root_.LaurentPolynomial.C, _root_.LaurentPolynomial.T_mul, ← mul_assoc,
      ← map_mul, _root_.LaurentPolynomial.single_eq_C_mul_T]
  rw [hexp, AddMonoidAlgebra.coeff_sum]
  change (∑ j ∈ Finset.range (n + 1),
    Finsupp.single (j : ℤ) ((2 : ℝ)⁻¹ ^ d * (n.choose j : ℝ))) k = _
  have hsum : ∀ s : Finset ℕ,
      (∑ j ∈ s, Finsupp.single (j : ℤ) ((2 : ℝ)⁻¹ ^ d * (n.choose j : ℝ))) k =
        ∑ j ∈ s, Finsupp.single (j : ℤ) ((2 : ℝ)⁻¹ ^ d * (n.choose j : ℝ)) k := by
    intro s; induction s using Finset.induction_on <;> simp [*]
  rw [hsum]; by_cases hk : 0 ≤ k ∧ k ≤ (n : ℤ)
  · rw [ite_eq_left hk, Finset.sum_eq_single k.toNat
      (fun _ _ _ ↦ Finsupp.single_eq_of_ne (by omega))
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      Int.toNat_of_nonneg hk.1, Finsupp.single_eq_same, zpow_neg, zpow_natCast, inv_pow]
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro j hj; rw [Finset.mem_range] at hj; exact Finsupp.single_eq_of_ne (by omega)

private lemma sum_fiber_cardinal {α : Type*} (s : Finset α) (f : α → ℕ)
    (c : α → ℝ) (N : ℕ) (hf : ∀ x ∈ s, f x < N) (d : ℕ) (u : ℝ) :
    (∑ x ∈ s, c x * BSpline.cardinal d (u - ((f x : ℕ) : ℝ))) =
      ∑ i ∈ Finset.range N,
        (∑ x ∈ s, if f x = i then c x else 0) * BSpline.cardinal d (u - (i : ℝ)) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_eq_single (f x) (fun _ _ hne ↦ ite_eq_right (Ne.symm hne))
    (fun hnot ↦ absurd (Finset.mem_range.mpr (hf x hx)) hnot), ite_eq_left rfl]

private lemma tsum_heaviside_mul_eq_sum_range (f : ℤ → ℝ) (N : ℕ)
    (hf : ∀ m : ℤ, (N : ℤ) ≤ m → f m = 0) :
    (∑' m : ℤ, Subdivision.heavisideSeq (R := ℝ) m * f m) =
      ∑ m ∈ Finset.range N, f (m : ℤ) := by
  rw [tsum_eq_sum (s := (Finset.range N).image (fun m : ℕ ↦ (m : ℤ))),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  · exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Subdivision.heavisideSeq_of_nonneg (Int.natCast_nonneg m), one_mul]
  · intro m hm; simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hm
    rcases lt_or_ge m 0 with hlt | hge
    · rw [Subdivision.heavisideSeq_of_neg hlt, zero_mul]
    · have hge' : N ≤ m.toNat := by
        by_contra hlt; exact hm m.toNat (not_le.mp hlt) (Int.toNat_of_nonneg hge)
      rw [hf m (by omega), mul_zero]

/-- For every `d : ℕ`, `splineActivation d` is refinable with `A = d + 1`, shift `τ = d / 2`, and
binomial coefficients `a_l = 2 ^ (-d) * d.choose l`. -/
theorem splineActivation_isRefinableWith (d : ℕ) :
    IsRefinableWith (splineActivation d) (d + 1) ((d : ℝ) / 2)
      (fun l : Fin (d + 1) ↦ (2 : ℝ) ^ (-(d : ℤ)) * (d.choose l : ℝ)) := by
  refine ⟨Nat.succ_pos d, fun t ↦ ?_⟩
  let p : ℝ[T;T⁻¹] :=
    _root_.LaurentPolynomial.C ((2 : ℝ)⁻¹ ^ d) * (1 + _root_.LaurentPolynomial.T 1) ^ (d + 1)
  let q : ℝ[T;T⁻¹] :=
    _root_.LaurentPolynomial.C ((2 : ℝ)⁻¹ ^ d) * (1 + _root_.LaurentPolynomial.T 1) ^ d
  obtain ⟨hpq, _, _, _, _, hq1⟩ := LaurentPolynomial.binomialSymbol_parity_and_factorization d
  change p = (1 + _root_.LaurentPolynomial.T 1) * q at hpq
  change LaurentPolynomial.evalUnit 1 q = 1 at hq1
  have hp_coeff : ∀ k : ℤ, p.coeff k = BSpline.cardinalMask d k := fun k ↦ by
    dsimp [p]; rw [coeff_two_inv_pow_mul_one_add_T_pow, BSpline.cardinalMask_def]; push_cast; rfl
  have hq_coeff : ∀ k : ℤ, q.coeff k =
      if 0 ≤ k ∧ k ≤ (d : ℤ) then (2 : ℝ) ^ (-(d : ℤ)) * (d.choose k.toNat : ℝ) else 0 :=
    coeff_two_inv_pow_mul_one_add_T_pow d d
  have hheav : ∀ i : ℤ,
      (∑' m : ℤ, Subdivision.heavisideSeq (R := ℝ) m * p.coeff (i - 2 * m)) =
        ∑' l : ℤ, q.coeff l * Subdivision.heavisideSeq (R := ℝ) (i - l) := fun i ↦ by
    simpa only [Subdivision.BilateralSeries.ofSeq_coeff] using
      Subdivision.BilateralSeries.tsum_mul_coeff_eq_of_smul_compSq_eq
        ((Subdivision.smul_compSq_heavisideSeq_eq_smul_iff p q).mpr hpq) i
  let M : ℕ := 2 * d + 2 * ⌈|t|⌉₊ + 5
  have hle := le_abs_self t; have hneg := neg_le_abs t; have hceil := Nat.le_ceil |t|
  have hM_cast : (M : ℝ) = 2 * (d : ℝ) + 2 * (⌈|t|⌉₊ : ℝ) + 5 := by dsimp [M]; push_cast; ring
  have hM_b : ∀ i : ℕ, M ≤ i → BSpline.cardinal d (2 * t + (d : ℝ) - (i : ℝ)) = 0 := fun i hi ↦
    BSpline.cardinal_eq_zero_of_lt_zero d (by
      have : (M : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith)
  have hq_sum_one : (∑ l ∈ Finset.range (d + 1), q.coeff (l : ℤ)) = 1 := by
    rw [← hq1, LaurentPolynomial.evalUnit_one_apply, Finsupp.sum,
      ← Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    refine Finset.sum_subset (s₁ := (Finset.range (d + 1)).image (fun l : ℕ ↦ (l : ℤ)))
      (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rcases Finset.mem_image.mp hk with ⟨l, hl, rfl⟩
      have hch : 0 < d.choose l := Nat.choose_pos (by rw [Finset.mem_range] at hl; omega)
      rw [Finsupp.mem_support_iff, hq_coeff,
        ite_eq_left ⟨Int.natCast_nonneg l, by rw [Finset.mem_range] at hl; omega⟩,
        Int.toNat_natCast]; positivity
    · rw [Finsupp.mem_support_iff, hq_coeff, ite_eq_right] at hk
      · exact absurd rfl hk
      · rintro ⟨h0, _⟩; exact hnot (Finset.mem_image.mpr
          ⟨k.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg h0⟩)
  have hLHS_exp : (∑ m ∈ Finset.range M, BSpline.cardinal d (t + (d : ℝ) / 2 - (m : ℕ))) =
      ∑ i ∈ Finset.range (2 * M + d + 3),
        (∑' m : ℤ, Subdivision.heavisideSeq (R := ℝ) m * p.coeff ((i : ℤ) - 2 * m)) *
          BSpline.cardinal d (2 * t + (d : ℝ) - (i : ℝ)) := by
    rw [show (∑ m ∈ Finset.range M, BSpline.cardinal d (t + (d : ℝ) / 2 - (m : ℕ))) =
        ∑ x ∈ Finset.range M ×ˢ Finset.range (d + 2),
          p.coeff (x.2 : ℤ) * BSpline.cardinal d (2 * t + (d : ℝ) - ((2 * x.1 + x.2 : ℕ) : ℝ)) by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [BSpline.cardinal_refinable d]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hp_coeff, BSpline.cardinalMask_of_nat d k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      congr 2; push_cast; ring,
      sum_fiber_cardinal (Finset.range M ×ˢ Finset.range (d + 2))
        (fun x ↦ 2 * x.1 + x.2) (fun x ↦ p.coeff (x.2 : ℤ)) (2 * M + d + 3)
        (fun x hx ↦ by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx; omega) d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hiM : M ≤ i
    · rw [hM_b i hiM, mul_zero, mul_zero]
    · congr 1; rw [tsum_heaviside_mul_eq_sum_range (fun m ↦ p.coeff ((i : ℤ) - 2 * m)) M
        (fun m hm ↦ by rw [hp_coeff, BSpline.cardinalMask_eq_zero_of_lt_zero d (by omega)]),
        Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hcond : (0 : ℤ) ≤ (i : ℤ) - 2 * (m : ℤ) ∧ i - 2 * m < d + 2
      · rw [Finset.sum_eq_single (i - 2 * m) (fun _ _ hne ↦ ite_eq_right (by omega))
          (fun hnot ↦ absurd (Finset.mem_range.mpr hcond.2) hnot), ite_eq_left (by omega)]
        congr 1; omega
      · rw [Finset.sum_eq_zero (fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega))]
        rcases lt_or_ge ((i : ℤ) - 2 * (m : ℤ)) 0 with hlt | hge
        · rw [hp_coeff, BSpline.cardinalMask_eq_zero_of_lt_zero d hlt]
        · rw [show (i : ℤ) - 2 * (m : ℤ) = ((i - 2 * m : ℕ) : ℤ) by omega, hp_coeff,
            BSpline.cardinalMask_eq_zero_of_gt d (by omega)]
  have hRHS_exp :
      (∑ l ∈ Finset.range (d + 1), q.coeff (l : ℤ) *
        ∑ r ∈ Finset.range M,
          BSpline.cardinal d ((2 * t + (d : ℝ) / 2 - (l : ℕ)) + (d : ℝ) / 2 - (r : ℕ))) =
        ∑ i ∈ Finset.range (2 * M + d + 3),
          (∑' l : ℤ, q.coeff l * Subdivision.heavisideSeq (R := ℝ) ((i : ℤ) - l)) *
            BSpline.cardinal d (2 * t + (d : ℝ) - (i : ℝ)) := by
    rw [show (∑ l ∈ Finset.range (d + 1), q.coeff (l : ℤ) *
          ∑ r ∈ Finset.range M,
            BSpline.cardinal d ((2 * t + (d : ℝ) / 2 - (l : ℕ)) + (d : ℝ) / 2 - (r : ℕ))) =
        ∑ x ∈ Finset.range (d + 1) ×ˢ Finset.range M,
          q.coeff (x.1 : ℤ) * BSpline.cardinal d (2 * t + (d : ℝ) - ((x.1 + x.2 : ℕ) : ℝ)) by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2; push_cast; ring,
      sum_fiber_cardinal (Finset.range (d + 1) ×ˢ Finset.range M)
        (fun x ↦ x.1 + x.2) (fun x ↦ q.coeff (x.1 : ℤ)) (2 * M + d + 3)
        (fun x hx ↦ by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx; omega) d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hiM : M ≤ i
    · rw [hM_b i hiM, mul_zero, mul_zero]
    · congr 1; rw [tsum_eq_sum (s := (Finset.range (d + 1)).image (fun l : ℕ ↦ (l : ℤ))),
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h), Finset.sum_product]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_; by_cases hli : l ≤ i
        · rw [Subdivision.heavisideSeq_of_nonneg (by omega), mul_one,
            Finset.sum_eq_single (i - l) (fun _ _ hne ↦ ite_eq_right (by omega))
              (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot), ite_eq_left (by omega)]
        · rw [Subdivision.heavisideSeq_of_neg (by omega), mul_zero,
            Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right (by omega))]
      · intro l hl; simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hl
        rw [hq_coeff, ite_eq_right, zero_mul]
        rintro ⟨h0, _⟩; exact hl l.toNat (by omega) (Int.toNat_of_nonneg h0)
  rw [splineActivation_eq_sum_of_bound d t (M := M) (by linarith), hLHS_exp,
    Finset.sum_congr rfl (fun i _ ↦ by rw [hheav (i : ℤ)]), ← hRHS_exp,
    Fin.sum_univ_eq_sum_range (fun l : ℕ ↦
      ((2 : ℝ) ^ (-(d : ℤ)) * (d.choose l : ℝ)) *
        splineActivation d (2 * t + (d : ℝ) / 2 - (l : ℕ))) (d + 1),
    show (∑ l ∈ Finset.range (d + 1), ((2 : ℝ) ^ (-(d : ℤ)) * (d.choose l : ℝ)) *
          splineActivation d (2 * t + (d : ℝ) / 2 - (l : ℕ))) =
        -(1 / 2) * (∑ l ∈ Finset.range (d + 1), q.coeff (l : ℤ)) +
          ∑ l ∈ Finset.range (d + 1), q.coeff (l : ℤ) *
            ∑ r ∈ Finset.range M,
              BSpline.cardinal d ((2 * t + (d : ℝ) / 2 - (l : ℕ)) + (d : ℝ) / 2 - (r : ℕ)) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      rw [splineActivation_eq_sum_of_bound d _ (M := M) (by linarith), hq_coeff,
        ite_eq_left ⟨Int.natCast_nonneg l, by have := Finset.mem_range.mp hl; omega⟩,
        Int.toNat_natCast]; ring, hq_sum_one]; ring

private lemma sum_range_sub_double (B : ℕ) (g : ℕ → ℝ) :
    (∑ l ∈ Finset.range B, ∑ m ∈ Finset.range (B - l), g (l + m)) =
      ∑ k ∈ Finset.range B, ((k : ℝ) + 1) * g k := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit : ∀ l ∈ Finset.range B, (∑ m ∈ Finset.range (B + 1 - l), g (l + m)) =
        (∑ m ∈ Finset.range (B - l), g (l + m)) + g B := fun l hl ↦ by
      rw [Finset.mem_range] at hl
      rw [show B + 1 - l = (B - l) + 1 by omega, Finset.sum_range_succ,
        show l + (B - l) = B by omega]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.sum_range_one, add_zero,
      Finset.sum_range_succ, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ih]; ring

/-- For `1 ≤ d` and `d ≤ B`, `splineActivation d` sums the identity on
`[-(B - d + 1) / 2, (B - d + 1) / 2]` with `B` shifts and offset `μ = (B - 1) / 2`. -/
theorem splineActivation_sumsIdentityWith {d B : ℕ} (hd : 1 ≤ d) (hB : d ≤ B) :
    SumsIdentityWith (splineActivation d)
      (Set.Icc (-(((B : ℝ) - (d : ℝ) + 1) / 2)) (((B : ℝ) - (d : ℝ) + 1) / 2))
      B (((B : ℝ) - 1) / 2) := by
  have hdB : (d : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  refine ⟨Set.ordConnected_Icc, by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩,
    le_trans hd hB, fun t ht ↦ ?_⟩
  rw [Set.mem_Icc] at ht; rw [Fin.sum_univ_eq_sum_range
    (fun l : ℕ ↦ splineActivation d (t + ((B : ℝ) - 1) / 2 - (l : ℕ))) B]
  have htrunc : ∀ l ∈ Finset.range B,
      splineActivation d (t + ((B : ℝ) - 1) / 2 - (l : ℕ)) =
        -(1 / 2) + ∑ m ∈ Finset.range (B - l),
          BSpline.cardinal d (t + ((B : ℝ) + (d : ℝ) - 1) / 2 - ((l + m : ℕ) : ℝ)) := by
    intro l hl; rw [Finset.mem_range] at hl
    simp only [splineActivation_apply, associatedActivation_apply]; congr 1
    rw [tsum_eq_sum (s := Finset.range (B - l))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1; push_cast; ring
    · intro m hm; have hm' : ((B - l : ℕ) : ℝ) ≤ (m : ℝ) :=
        by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hm)
      rw [Nat.cast_sub hl.le] at hm'
      exact BSpline.cardinal_eq_zero_of_le_zero hd (by linarith [ht.2])
  rw [Finset.sum_congr rfl htrunc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, sum_range_sub_double B
      (fun k : ℕ ↦ BSpline.cardinal d (t + ((B : ℝ) + (d : ℝ) - 1) / 2 - (k : ℝ))),
    show (∑ k ∈ Finset.range B,
        ((k : ℝ) + 1) * BSpline.cardinal d (t + ((B : ℝ) + (d : ℝ) - 1) / 2 - (k : ℝ))) =
      ∑ j ∈ Finset.range (B + 1),
        (j : ℝ) * BSpline.cardinal d (t + ((B : ℝ) + (d : ℝ) + 1) / 2 - (j : ℝ)) by
      rw [Finset.sum_range_succ'
        (fun j : ℕ ↦ (j : ℝ) * BSpline.cardinal d (t + ((B : ℝ) + (d : ℝ) + 1) / 2 - (j : ℝ))) B]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; congr 2; ring,
    show (∑ j ∈ Finset.range (B + 1),
        (j : ℝ) * BSpline.cardinal d (t + ((B : ℝ) + (d : ℝ) + 1) / 2 - (j : ℝ))) =
      ∑' i : ℤ, (i : ℝ) * BSpline.cardinal d (t + ((B : ℝ) + (d : ℝ) + 1) / 2 - (i : ℝ)) by
      symm; rw [tsum_eq_sum (s := (Finset.range (B + 1)).image (fun j : ℕ ↦ (j : ℤ))),
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp
      · intro i hi; simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hi
        rcases lt_or_ge i 0 with hlt | hge
        · have hle : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          rw [BSpline.cardinal_eq_zero_of_ge hd (by linarith [ht.1]), mul_zero]
        · have hB1 : ((B + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by
            have : B + 1 ≤ i.toNat := by
              by_contra hlt_B; exact hi i.toNat (not_le.mp hlt_B) (Int.toNat_of_nonneg hge)
            rw [← Int.toNat_of_nonneg hge]; exact_mod_cast this
          push_cast at hB1
          rw [BSpline.cardinal_eq_zero_of_le_zero hd (by linarith [ht.2]), mul_zero],
    BSpline.tsum_int_mul_cardinal_sub_int hd]; ring

private lemma sum_range_cardinal_eq_sum_truncPow {d : ℕ} (hd : 1 ≤ d) :
    ∀ (M : ℕ) (x : ℝ), x - (M : ℝ) ≤ 0 →
      (∑ m ∈ Finset.range M, BSpline.cardinal d (x - (m : ℝ))) =
        (1 / (d.factorial : ℝ)) *
          ∑ l ∈ Finset.range (d + 1), (-1 : ℝ) ^ l * (d.choose l : ℝ) * max (x - (l : ℝ)) 0 ^ d
  | 0, x, hx => by
    simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty] at hx ⊢
    rw [Finset.sum_eq_zero (fun l _ ↦ by
      have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      rw [max_eq_right (by linarith), zero_pow (by omega), mul_zero]), mul_zero]
  | M + 1, x, hx => by
    have hx' : (x - 1) - (M : ℝ) ≤ 0 := by push_cast at hx; linarith
    let f : ℕ → ℝ := fun l ↦ (-1 : ℝ) ^ l * max (x - (l : ℝ)) 0 ^ d
    rw [Finset.sum_range_succ' (fun m : ℕ ↦ BSpline.cardinal d (x - (m : ℝ))) M,
      Finset.sum_congr rfl (fun m _ ↦ show BSpline.cardinal d (x - ((m + 1 : ℕ) : ℝ)) =
        BSpline.cardinal d ((x - 1) - (m : ℝ)) by congr 1; push_cast; ring),
      sum_range_cardinal_eq_sum_truncPow hd M (x - 1) hx', Nat.cast_zero, sub_zero,
      BSpline.cardinal_eq_sum_truncPow hd x]
    have h1 : (∑ l ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ l * (d.choose l : ℝ) * max (x - 1 - (l : ℝ)) 0 ^ d) =
        -(∑ l ∈ Finset.range (d + 1), (d.choose l : ℝ) * f (l + 1)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [f]
      rw [pow_succ', show x - 1 - (l : ℝ) = x - ((l + 1 : ℕ) : ℝ) by push_cast; ring]; ring
    have h2 : (∑ l ∈ Finset.range (d + 2),
          ((-1 : ℝ) ^ l / (d.factorial : ℝ)) * ((d + 1).choose l : ℝ) * max (x - (l : ℝ)) 0 ^ d) =
        (1 / (d.factorial : ℝ)) * ∑ l ∈ Finset.range (d + 2), ((d + 1).choose l : ℝ) * f l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [f]; ring
    rw [h1, h2, Finset.sum_congr rfl (fun l _ ↦ show (-1 : ℝ) ^ l * (d.choose l : ℝ) *
        max (x - (l : ℝ)) 0 ^ d = (d.choose l : ℝ) * f l by dsimp only [f]; ring), ← mul_add,
      Finset.sum_range_succ' (fun l ↦ ((d + 1).choose l : ℝ) * f l) (d + 1),
      Finset.sum_range_succ' (fun l ↦ (d.choose l : ℝ) * f l) d]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hpad : (∑ k ∈ Finset.range d, (d.choose (k + 1) : ℝ) * f (k + 1)) =
        ∑ k ∈ Finset.range (d + 1), (d.choose (k + 1) : ℝ) * f (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    have hpas : (∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) * f (k + 1)) =
        (∑ k ∈ Finset.range (d + 1), (d.choose (k + 1) : ℝ) * f (k + 1)) +
          ∑ l ∈ Finset.range (d + 1), (d.choose l : ℝ) * f (l + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hpad, hpas]; ring

/-- **Truncated-power closed form**: for `1 ≤ d` and `t : ℝ`,
$$\sigma_{B^d}(t) = -\frac{1}{2} + \frac{1}{d!} \sum_{l=0}^{d} (-1)^l \binom{d}{l}
\max(t + d/2 - l, 0)^d.$$ -/
theorem splineActivation_eq_sum_truncPow {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    splineActivation d t =
      -(1 / 2) + (1 / (d.factorial : ℝ)) *
        ∑ l ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ l * (d.choose l : ℝ) * max (t + (d : ℝ) / 2 - (l : ℝ)) 0 ^ d := by
  let M : ℕ := d + ⌈|t|⌉₊ + 2; have hle := le_abs_self t; have hceil := Nat.le_ceil |t|
  have hM : (M : ℝ) = (d : ℝ) + (⌈|t|⌉₊ : ℝ) + 2 := by dsimp [M]; push_cast; ring
  have hbound : t + (d : ℝ) / 2 - (M : ℝ) < 0 := by linarith
  rw [splineActivation_eq_sum_of_bound d t hbound,
    sum_range_cardinal_eq_sum_truncPow hd M (t + (d : ℝ) / 2) hbound.le]

/-- **Moving-average recurrence**: for every `d : ℕ` and `t : ℝ`,
$$\sigma_{B^{d+1}}(t) = \int_{t - 1/2}^{t + 1/2} \sigma_{B^d}(s)\,ds.$$ -/
theorem splineActivation_succ_eq_intervalIntegral (d : ℕ) (t : ℝ) :
    splineActivation (d + 1) t = ∫ s in (t - 1 / 2)..(t + 1 / 2), splineActivation d s := by
  let M : ℕ := d + ⌈|t|⌉₊ + 5; have hle := le_abs_self t; have hceil := Nat.le_ceil |t|
  have hM : (M : ℝ) = (d : ℝ) + (⌈|t|⌉₊ : ℝ) + 5 := by dsimp [M]; push_cast; ring
  rw [splineActivation_eq_sum_of_bound (d + 1) t (M := M) (by push_cast; linarith)]
  have hcongr : (∫ s in (t - 1 / 2)..(t + 1 / 2), splineActivation d s) =
      ∫ s in (t - 1 / 2)..(t + 1 / 2),
        (-(1 / 2) + ∑ m ∈ Finset.range M, BSpline.cardinal d (s + (d : ℝ) / 2 - (m : ℕ))) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith : t - 1 / 2 ≤ t + 1 / 2)] at hs
      exact splineActivation_eq_sum_of_bound d s (M := M) (by linarith [hs.2])
  have hint_sum : ∀ m ∈ Finset.range M,
      IntervalIntegrable (fun s : ℝ ↦ BSpline.cardinal d (s + (d : ℝ) / 2 - (m : ℕ)))
        MeasureTheory.volume (t - 1 / 2) (t + 1 / 2) := fun m _ ↦ by
    simpa [add_sub_assoc] using
      ((BSpline.integrable_cardinal d).comp_add_right ((d : ℝ) / 2 - (m : ℕ))).intervalIntegrable
  have hint_total : IntervalIntegrable
      (fun s : ℝ ↦ ∑ m ∈ Finset.range M, BSpline.cardinal d (s + (d : ℝ) / 2 - (m : ℕ)))
      MeasureTheory.volume (t - 1 / 2) (t + 1 / 2) := by
    convert IntervalIntegrable.sum (s := Finset.range M) hint_sum using 1
    ext s; exact (Finset.sum_apply s (Finset.range M)
      (fun m s ↦ BSpline.cardinal d (s + (d : ℝ) / 2 - (m : ℕ)))).symm
  have hterms : ∀ m ∈ Finset.range M,
      (∫ s in (t - 1 / 2)..(t + 1 / 2), BSpline.cardinal d (s + (d : ℝ) / 2 - (m : ℕ))) =
        BSpline.cardinal (d + 1) (t + ((d + 1 : ℕ) : ℝ) / 2 - (m : ℕ)) := fun m _ ↦ by
    have hcomp := intervalIntegral.integral_comp_add_right (f := BSpline.cardinal d)
      (a := t - 1 / 2) (b := t + 1 / 2) ((d : ℝ) / 2 - (m : ℕ))
    rw [BSpline.cardinal_succ_apply,
      show (t + ((d + 1 : ℕ) : ℝ) / 2 - (m : ℕ)) - 1 = t - 1 / 2 + ((d : ℝ) / 2 - (m : ℕ)) by
        push_cast; ring,
      show t + ((d + 1 : ℕ) : ℝ) / 2 - (m : ℕ) = t + 1 / 2 + ((d : ℝ) / 2 - (m : ℕ)) by
        push_cast; ring, ← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_total,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hint_sum,
    Finset.sum_congr rfl hterms]; ring

/-- **Unit-box convolution recurrence**: for every `d : ℕ` and `t : ℝ`,
`(BSpline.boxWindow ⋆ splineActivation d) t = splineActivation (d + 1) t`. -/
theorem splineActivation_succ_eq_convolution (d : ℕ) (t : ℝ) :
    MeasureTheory.convolution BSpline.boxWindow (splineActivation d)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t = splineActivation (d + 1) t := by
  rw [MeasureTheory.convolution_mul]
  have hind : (fun s : ℝ ↦ BSpline.boxWindow s * splineActivation d (t - s)) =
      (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun s ↦ splineActivation d (t - s)) := by
    ext s; rw [BSpline.boxWindow_apply, Set.indicator_apply]
    simp only [Set.mem_Ioo, abs_lt]; split_ifs <;> ring
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_comp_sub_left (fun u ↦ splineActivation d u) t,
    splineActivation_succ_eq_intervalIntegral d t]; congr 1; ring

/-- **Derivative formula**: for `2 ≤ d` and `t : ℝ`, `splineActivation d` is differentiable at `t`
with derivative `BSpline.cardinal (d - 1) (t + d / 2)`. -/
theorem hasDerivAt_splineActivation {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (splineActivation d) (BSpline.cardinal (d - 1) (t + (d : ℝ) / 2)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hcont : Continuous (splineActivation (m + 1)) :=
    (splineActivation_contDiff (Nat.succ_pos m)).continuous
  have hFp := ((hcont.integral_hasStrictDerivAt 0 (t + 1 / 2)).hasDerivAt).comp t
    ((hasDerivAt_id t).add_const (1 / 2))
  have hFm := ((hcont.integral_hasStrictDerivAt 0 (t - 1 / 2)).hasDerivAt).comp t
    ((hasDerivAt_id t).sub_const (1 / 2))
  rw [mul_one] at hFp hFm
  have hdiff : HasDerivAt (splineActivation (m + 2))
      (splineActivation (m + 1) (t + 1 / 2) - splineActivation (m + 1) (t - 1 / 2)) t := by
    refine (hFp.sub hFm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (u - 1 / 2))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u - 1 / 2) (u + 1 / 2))
    rw [splineActivation_succ_eq_intervalIntegral (m + 1) u]; linarith
  have hsub := splineActivation_sub_sub_one (m + 1) (t + 1 / 2)
  rw [show t + 1 / 2 - 1 = t - 1 / 2 by ring,
    show t + 1 / 2 + ((m + 1 : ℕ) : ℝ) / 2 = t + ((m + 2 : ℕ) : ℝ) / 2 by push_cast; ring] at hsub
  rw [show m + 2 - 1 = m + 1 from rfl]; rwa [hsub] at hdiff

/-- Pointwise `deriv` formula `deriv (splineActivation d) t = BSpline.cardinal (d - 1) (t + d / 2)`
for `2 ≤ d`. -/
theorem deriv_splineActivation {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    deriv (splineActivation d) t = BSpline.cardinal (d - 1) (t + (d : ℝ) / 2) :=
  (hasDerivAt_splineActivation hd t).deriv

/-- Nonnegativity of `BSpline.cardinal (d - 1) (t + d / 2)` for all `d : ℕ` and `t : ℝ`. -/
theorem splineActivation_deriv_nonneg (d : ℕ) (t : ℝ) :
    0 ≤ BSpline.cardinal (d - 1) (t + (d : ℝ) / 2) :=
  BSpline.cardinal_nonneg (d - 1) (t + (d : ℝ) / 2)

/-! ### Section 1 Explicit Spline Benchmarks (`d = 1` and `d = 2`) -/

/-- Closed piecewise formula for the degree-`1` spline activation function $\sigma_{B^1}$. -/
theorem splineActivation_one_eq (t : ℝ) :
    splineActivation 1 t =
      if t ≤ -(1 / 2) then -(1 / 2) else if t ≤ 1 / 2 then t else 1 / 2 := by
  by_cases h1 : t ≤ -(1 / 2)
  · rw [ite_eq_left h1]; exact splineActivation_eq_neg_half_of_le le_rfl (by norm_num; exact h1)
  · rw [ite_eq_right h1]; by_cases h2 : t ≤ 1 / 2
    · rw [ite_eq_left h2,
        splineActivation_eq_sum_range le_rfl (by norm_num; linarith) (by norm_num; exact h2),
        Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, sub_zero, BSpline.cardinal_one_eq,
        show t + 1 / 2 - 1 = -(1 / 2 - t) by ring, abs_neg, abs_of_nonneg (by linarith),
        max_eq_right (by linarith)]; ring
    · rw [ite_eq_right h2]; exact splineActivation_eq_half_of_ge le_rfl (by norm_num; linarith)

/-- Closed piecewise formula for the degree-`2` spline activation function $\sigma_{B^2}$. -/
theorem splineActivation_two_eq (t : ℝ) :
    splineActivation 2 t =
      if t ≤ -1 then -(1 / 2) else if t ≤ 1 then t * (1 - |t| / 2) else 1 / 2 := by
  by_cases h1 : t ≤ -1
  · rw [ite_eq_left h1]; exact splineActivation_eq_neg_half_of_le (by omega) (by norm_num; exact h1)
  · rw [ite_eq_right h1]; by_cases h2 : t ≤ 1
    · rw [ite_eq_left h2, splineActivation_eq_sum_range (by omega : 1 ≤ 2) (by norm_num; linarith)
        (by norm_num; exact h2), Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero,
        Nat.cast_one, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, sub_zero,
        BSpline.cardinal_two_eq (t + 1), BSpline.cardinal_two_eq (t + 1 - 1)]
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [ite_eq_left ⟨by linarith, by linarith⟩,
          ite_eq_right (fun h : 0 < t + 1 - 1 ∧ _ ↦ by linarith [h.1]),
          ite_eq_right (fun h : 1 < t + 1 - 1 ∧ _ ↦ by linarith [h.1]),
          ite_eq_right (fun h : 2 < t + 1 - 1 ∧ _ ↦ by linarith [h.1]), abs_of_nonpos ht0]; ring
      · rw [ite_eq_right (fun h : _ ∧ t + 1 ≤ 1 ↦ by linarith [h.2]),
          ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_left ⟨by linarith, by linarith⟩,
          abs_of_pos ht0]; ring
    · rw [ite_eq_right h2]; exact splineActivation_eq_half_of_ge (by omega) (by norm_num; linarith)

/-- Monotonicity of `splineActivation d` on `ℝ` for every `d : ℕ`. -/
theorem splineActivation_monotone (d : ℕ) : Monotone (splineActivation d) := by
  rcases d with _ | _ | m
  · have h0 : ∀ x : ℝ, splineActivation 0 x = if 0 ≤ x then 1 / 2 else -(1 / 2) := fun x ↦ by
      rcases lt_or_ge x 0 with hx | hx
      · rw [ite_eq_right (not_le.mpr hx), splineActivation_eq_sum_of_bound 0 x (M := 0) (by simpa),
          Finset.range_zero, Finset.sum_empty, add_zero]
      · rw [ite_eq_left hx]; simp only [splineActivation_apply, associatedActivation_apply,
          Nat.cast_zero, zero_div, add_zero]
        have htsum : (∑' m : ℕ, BSpline.cardinal 0 (x - (m : ℕ))) = 1 := by
          rw [tsum_eq_single ⌊x⌋.toNat]
          · rw [show ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) by
                exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx),
              BSpline.cardinal_zero_apply, ite_eq_left ⟨sub_nonneg.mpr (Int.floor_le x),
              sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩]
          · intro m hm; rw [BSpline.cardinal_zero_apply, ite_eq_right]; rintro ⟨h1, h2⟩; apply hm
            have hm_int : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr
              ⟨by exact_mod_cast (sub_nonneg.mp h1), by exact_mod_cast (sub_lt_iff_lt_add'.mp h2)⟩
            rw [hm_int, Int.toNat_natCast]
        linarith
    intro a b hab; rw [h0 a, h0 b]; split_ifs <;> linarith
  · intro a b hab; rw [splineActivation_one_eq a, splineActivation_one_eq b]; split_ifs <;> linarith
  · intro a b hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_splineActivation (by omega : 2 ≤ m + 2) t)
      (((BSpline.continuous_cardinal (by omega : 1 ≤ m + 1)).comp
        (continuous_id.add continuous_const)).intervalIntegrable a b)
    linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
      fun t _ ↦ splineActivation_deriv_nonneg (m + 2) t]

/-- Two-scale refinement identity for $\sigma_{B^1}$. -/
theorem splineActivation_one_refinable (t : ℝ) :
    splineActivation 1 t =
      (1 / 2) * splineActivation 1 (2 * t + 1 / 2) +
        (1 / 2) * splineActivation 1 (2 * t - 1 / 2) := by
  have h := (splineActivation_isRefinableWith 1).eq_sum t
  rw [Fin.sum_univ_two] at h; dsimp only [Fin.val_zero, Fin.val_one] at h
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, zpow_neg,
    zpow_one, sub_zero] at h
  rw [show 2 * t + 1 / 2 - 1 = 2 * t - 1 / 2 by ring] at h; exact h

/-- Two-scale refinement identity for $\sigma_{B^2}$. -/
theorem splineActivation_two_refinable (t : ℝ) :
    splineActivation 2 t =
      (1 / 4) * splineActivation 2 (2 * t + 1) +
        (1 / 2) * splineActivation 2 (2 * t) +
        (1 / 4) * splineActivation 2 (2 * t - 1) := by
  have h := (splineActivation_isRefinableWith 2).eq_sum t
  rw [Fin.sum_univ_three] at h; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, zpow_neg, zpow_ofNat, sub_zero] at h
  rw [show 2 * t + 1 - 1 = 2 * t by ring, show 2 * t + 1 - 2 = 2 * t - 1 by ring] at h; linarith

/-- Two-term identity-summing relation for $\sigma_{B^2}$ on `[-1 / 2, 1 / 2]`. -/
theorem splineActivation_two_sums_identity {t : ℝ} (ht1 : -(1 / 2) ≤ t) (ht2 : t ≤ 1 / 2) :
    splineActivation 2 (t + 1 / 2) + splineActivation 2 (t - 1 / 2) = t := by
  have h := (splineActivation_sumsIdentityWith (d := 2) (B := 2) (by omega) le_rfl).eq_sum
    (t := t) ⟨by norm_num; exact ht1, by norm_num; exact ht2⟩
  rw [Fin.sum_univ_two] at h; dsimp only [Fin.val_zero, Fin.val_one] at h
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at h
  rw [show t + 1 / 2 - 1 = t - 1 / 2 by ring] at h; exact h.symm

/-! ### Proposition 11: Backpropagation Derivatives for `d = 1` and `d = 2` -/

private lemma hasDerivWithinAt_splineActivation_one_left {t : ℝ} (ht : t ≤ -(1 / 2)) :
    HasDerivWithinAt (splineActivation 1) 0 (Set.Iio (-(1 / 2))) t :=
  ((hasDerivAt_const t (-(1 / 2 : ℝ))).hasDerivWithinAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hu ↦ by
      rw [splineActivation_one_eq, ite_eq_left (Set.mem_Iio.mp hu).le])
    (by rw [splineActivation_one_eq, ite_eq_left ht])

private lemma hasDerivWithinAt_splineActivation_one_mid {t : ℝ} (hm : -(1 / 2) ≤ t)
    (hp : t ≤ 1 / 2) :
    HasDerivWithinAt (splineActivation 1) 1 (Set.Ioo (-(1 / 2)) (1 / 2)) t :=
  ((hasDerivAt_id t).hasDerivWithinAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hu ↦ by
      rw [Set.mem_Ioo] at hu
      rw [splineActivation_one_eq, ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2.le]; rfl)
    (by by_cases ht0 : t ≤ -(1 / 2)
        · rw [splineActivation_one_eq, ite_eq_left ht0]; dsimp only [id_eq]; linarith
        · rw [splineActivation_one_eq, ite_eq_right ht0, ite_eq_left hp]; rfl)

private lemma hasDerivWithinAt_splineActivation_one_right {t : ℝ} (ht : 1 / 2 ≤ t) :
    HasDerivWithinAt (splineActivation 1) 0 (Set.Ioi (1 / 2)) t :=
  ((hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hu ↦ by
      rw [splineActivation_one_eq, ite_eq_right (by linarith [Set.mem_Ioi.mp hu]),
        ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hu))])
    (by rw [splineActivation_one_eq, ite_eq_right (by linarith)]; by_cases ht1 : t ≤ 1 / 2
        · rw [ite_eq_left ht1]; linarith
        · rw [ite_eq_right ht1])

/-- At every point `t ∉ {-1 / 2, 1 / 2}`, `splineActivation 1` is differentiable with derivative
`BSpline.boxWindow (splineActivation 1 t)`. -/
theorem hasDerivAt_splineActivation_one_of_ne {t : ℝ} (hm : t ≠ -(1 / 2)) (hp : t ≠ 1 / 2) :
    HasDerivAt (splineActivation 1) (BSpline.boxWindow (splineActivation 1 t)) t := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [show BSpline.boxWindow (splineActivation 1 t) = 0 by
      rw [splineActivation_one_eq, ite_eq_left hlt.le, BSpline.boxWindow_apply, ite_eq_right]
      norm_num]
    exact (hasDerivWithinAt_splineActivation_one_left hlt.le).hasDerivAt (Iio_mem_nhds hlt)
  · rcases lt_or_gt_of_ne hp with hlt_p | hgt_p
    · rw [show BSpline.boxWindow (splineActivation 1 t) = 1 by
        rw [splineActivation_one_eq, ite_eq_right (not_le.mpr hgt), ite_eq_left hlt_p.le,
          BSpline.boxWindow_apply, ite_eq_left (abs_lt.mpr ⟨hgt, hlt_p⟩)]]
      exact (hasDerivWithinAt_splineActivation_one_mid hgt.le hlt_p.le).hasDerivAt
        (Ioo_mem_nhds hgt hlt_p)
    · rw [show BSpline.boxWindow (splineActivation 1 t) = 0 by
        rw [splineActivation_one_eq, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt_p),
          BSpline.boxWindow_apply, ite_eq_right]; norm_num]
      exact (hasDerivWithinAt_splineActivation_one_right hgt_p.le).hasDerivAt (Ioi_mem_nhds hgt_p)

private lemma not_differentiableAt_of_left_right_deriv {f : ℝ → ℝ} {c d₁ d₂ : ℝ}
    (hl : HasDerivWithinAt f d₁ (Set.Iio c) c)
    (hr : HasDerivWithinAt f d₂ (Set.Ioi c) c) (hne : d₁ ≠ d₂) :
    ¬ DifferentiableAt ℝ f c := by
  rintro ⟨L, hL⟩
  have h0 := congrArg (fun g : ℝ →L[ℝ] ℝ ↦ g 1)
    ((uniqueDiffWithinAt_Iio c).eq hL.hasDerivAt.hasDerivWithinAt hl)
  have h1 := congrArg (fun g : ℝ →L[ℝ] ℝ ↦ g 1)
    ((uniqueDiffWithinAt_Ioi c).eq hL.hasDerivAt.hasDerivWithinAt hr)
  dsimp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h0 h1
  exact hne (by linarith)

/-- Pointwise `deriv` formula
`deriv (splineActivation 1) t = BSpline.boxWindow (splineActivation 1 t)` for all `t : ℝ`. -/
theorem deriv_splineActivation_one_eq_boxWindow (t : ℝ) :
    deriv (splineActivation 1) t = BSpline.boxWindow (splineActivation 1 t) := by
  by_cases hm : t = -(1 / 2)
  · subst hm
    have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhdsWithin (-(1 / 2)) (Set.Ioi (-(1 / 2))) := by
      rw [← Set.Ioi_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num))
    rw [deriv_zero_of_not_differentiableAt (not_differentiableAt_of_left_right_deriv
      (hasDerivWithinAt_splineActivation_one_left le_rfl)
      ((hasDerivWithinAt_splineActivation_one_mid le_rfl (by norm_num)).mono_of_mem_nhdsWithin hmem)
      (by norm_num)), splineActivation_one_eq, ite_eq_left le_rfl,
      BSpline.boxWindow_apply, ite_eq_right]; norm_num
  · by_cases hp : t = 1 / 2
    · subst hp
      have hmem : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhdsWithin (1 / 2) (Set.Iio (1 / 2)) := by
        rw [← Set.Iio_inter_Ioi]; exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num))
      rw [deriv_zero_of_not_differentiableAt (not_differentiableAt_of_left_right_deriv
        ((hasDerivWithinAt_splineActivation_one_mid (by norm_num) le_rfl).mono_of_mem_nhdsWithin
          hmem) (hasDerivWithinAt_splineActivation_one_right le_rfl) (by norm_num)),
        splineActivation_one_eq, ite_eq_right (by norm_num), ite_eq_left le_rfl,
        BSpline.boxWindow_apply, ite_eq_right]; norm_num
    · exact (hasDerivAt_splineActivation_one_of_ne hm hp).deriv

/-- Two-branch backpropagation formula for `deriv (splineActivation 1) t`. -/
theorem deriv_splineActivation_one_cases (t : ℝ) :
    deriv (splineActivation 1) t = if |splineActivation 1 t| < 1 / 2 then 1 else 0 := by
  rw [deriv_splineActivation_one_eq_boxWindow, BSpline.boxWindow_apply]

/-- Left-branch inverse of $\sigma_{B^2}$ on `(-1 / 2, 0]`. -/
theorem splineActivation_two_inv_left {z : ℝ} (hz1 : -(1 / 2) < z) (hz2 : z ≤ 0) :
    splineActivation 2 (-1 + Real.sqrt (1 + 2 * z)) = z := by
  set s : ℝ := Real.sqrt (1 + 2 * z); have hpos : 0 < 1 + 2 * z := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos; have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  rw [splineActivation_two_eq, ite_eq_right (by linarith), ite_eq_left (by linarith),
    abs_of_nonpos (by linarith), show (-1 + s) * (1 - -(-1 + s) / 2) = (s ^ 2 - 1) / 2 by ring,
    Real.sq_sqrt hpos.le]; ring

/-- Right-branch inverse of $\sigma_{B^2}$ on `[0, 1 / 2)`. -/
theorem splineActivation_two_inv_right {z : ℝ} (hz1 : 0 ≤ z) (hz2 : z < 1 / 2) :
    splineActivation 2 (1 - Real.sqrt (1 - 2 * z)) = z := by
  set s : ℝ := Real.sqrt (1 - 2 * z); have hpos : 0 < 1 - 2 * z := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos; have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  rw [splineActivation_two_eq, ite_eq_right (by linarith), ite_eq_left (by linarith),
    abs_of_nonneg (by linarith), show (1 - s) * (1 - (1 - s) / 2) = (1 - s ^ 2) / 2 by ring,
    Real.sq_sqrt hpos.le]; ring

/-- **Quadratic spline backpropagation derivative**: for every `t : ℝ`, `splineActivation 2` is
differentiable at `t` with derivative `Real.sqrt (max 0 (1 - 2 * |splineActivation 2 t|))`. -/
theorem hasDerivAt_splineActivation_two (t : ℝ) :
    HasDerivAt (splineActivation 2) (Real.sqrt (max 0 (1 - 2 * |splineActivation 2 t|))) t := by
  have hd := hasDerivAt_splineActivation (by omega : 2 ≤ 2) t
  have hval : BSpline.cardinal (2 - 1) (t + (2 : ℝ) / 2) =
      Real.sqrt (max 0 (1 - 2 * |splineActivation 2 t|)) := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, show (2 : ℝ) / 2 = 1 by norm_num,
      BSpline.cardinal_one_eq, splineActivation_two_eq]
    by_cases h1 : t ≤ -1
    · rw [ite_eq_left h1, abs_of_nonpos (by linarith), max_eq_left (by linarith)]; norm_num
    · rw [ite_eq_right h1]; by_cases h2 : t ≤ 1
      · rw [ite_eq_left h2]; rcases le_or_gt t 0 with ht0 | ht0
        · rw [abs_of_nonpos ht0, abs_of_nonpos (by linarith : t + 1 - 1 ≤ 0),
            max_eq_right (by linarith),
            abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht0 (by linarith)),
            show 1 - 2 * -(t * (1 - -t / 2)) = (t + 1) ^ 2 by ring,
            max_eq_right (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
        · rw [abs_of_pos ht0, abs_of_pos (by linarith : 0 < t + 1 - 1),
            max_eq_right (by linarith), abs_of_nonneg (mul_nonneg ht0.le (by linarith)),
            show 1 - 2 * (t * (1 - t / 2)) = (1 - t) ^ 2 by ring,
            max_eq_right (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
      · rw [ite_eq_right h2, abs_of_nonneg (by linarith), max_eq_left (by linarith)]; norm_num
  have hc2' : ((2 : ℕ) : ℝ) / 2 = 1 := (by norm_num); have hc2 : (2 : ℝ) / 2 = 1 := (by norm_num)
  rw [hc2'] at hd; rw [hc2] at hval; rwa [hval] at hd

/-- Pointwise `deriv` formula
`deriv (splineActivation 2) t = Real.sqrt (max 0 (1 - 2 * |splineActivation 2 t|))` for all
`t : ℝ`. -/
theorem deriv_splineActivation_two_eq_sqrt (t : ℝ) :
    deriv (splineActivation 2) t = Real.sqrt (max 0 (1 - 2 * |splineActivation 2 t|)) :=
  (hasDerivAt_splineActivation_two t).deriv

/-- Three-branch backpropagation formula for `deriv (splineActivation 2) t`. -/
theorem deriv_splineActivation_two_cases (t : ℝ) :
    deriv (splineActivation 2) t =
      if -(1 / 2) < splineActivation 2 t ∧ splineActivation 2 t ≤ 0 then
        Real.sqrt (1 + 2 * splineActivation 2 t)
      else if 0 < splineActivation 2 t ∧ splineActivation 2 t < 1 / 2 then
        Real.sqrt (1 - 2 * splineActivation 2 t)
      else 0 := by
  rw [deriv_splineActivation_two_eq_sqrt]; set z : ℝ := splineActivation 2 t
  by_cases h1 : -(1 / 2) < z ∧ z ≤ 0
  · rw [ite_eq_left h1, abs_of_nonpos h1.2, max_eq_right (by linarith)]; congr 1; ring
  · rw [ite_eq_right h1]; by_cases h2 : 0 < z ∧ z < 1 / 2
    · rw [ite_eq_left h2, abs_of_pos h2.1, max_eq_right (by linarith)]
    · rw [ite_eq_right h2]
      have hz_abs : 1 / 2 ≤ |z| := by
        rcases le_or_gt z (-(1 / 2)) with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · have hz_ge : 1 / 2 ≤ z := by
            by_contra hlt; rcases le_or_gt z 0 with hz0 | hz0
            · exact h1 ⟨hgt, hz0⟩
            · exact h2 ⟨hz0, not_le.mp hlt⟩
          rw [abs_of_nonneg (by linarith)]; exact hz_ge
      rw [max_eq_left (by linarith), Real.sqrt_zero]

end Papers.arxiv_2410_12625
