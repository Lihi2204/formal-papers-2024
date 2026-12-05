module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul G. Beckman, Michael O’Neil, "A
   Nonuniform Fast Hankel Transform", arXiv:2411.09583, https://arxiv.org/abs/2411.09583, DOI:
   https://doi.org/10.1137/25m1796758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselApproximation.SiegelBound
public import PaperLib.Analysis.SpecialFunctions.BesselApproximation.WimpExpansion
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Wimp Chebyshev Expansion and Low-Rank Factorization

Integer-order Wimp Chebyshev coefficients and truncated sums on `[0, Ω] × [0, R]`, Siegel-based
uniform truncation error bounds for both even and odd integer orders, decay of the error bound
to zero as the expansion order grows, low-rank `C * Tᵀ` block matrix factorization and operation
count, and counterexamples documenting two source typos.

## Main declarations

* `wimpCoeff`, `wimpChebyshevOrder`, `wimpTruncSum`, `wimpTruncAt`: Local Wimp expansion for all
  integer orders `ν : ℤ` (dispatching negative orders via `J_{-n}(x) = (-1)^n J_n(x)`).
* `wimpBeta`, `wimpGamma`, `wimpErrorBound`, `lem_wimp`, `wimpErrorBound_tendsto_zero`,
  `exists_wimpErrorBound_lt`: Uniform Siegel-type truncation error bound and convergence.
* `paperApprox18Coeff`, `erratum_wimp_missing_half_counterexample`,
  `erratum_wimpGamma_boundary_witness`: Counterexample to the missing `/ 2` in `src/approx.tex`
  and boundary witness for the `γ` domain guard.
* `wimpCMatrix`, `wimpTMatrix`, `wimpBlockMatVec`, `wimpBlockMatVec_eq_sum`,
  `wimpBlockMatVec_error_le`, `wimpBlockOps`: Low-rank matrix-vector evaluation and error bound.

## Source correspondence

* `src/approx.tex` Section 3.1 (lines 5–120) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

open scoped Topology Matrix

public section

/-! ## Local Wimp Expansion for All Integer Orders -/

/-- Wimp Chebyshev expansion coefficient `C_ℓ(x)` for an arbitrary integer order `ν : ℤ`. -/
noncomputable def wimpCoeff (ν : ℤ) (ℓ : ℕ) (x : ℝ) : ℝ :=
  (if 0 ≤ ν then (1 : ℝ) else (-1 : ℝ) ^ ν.natAbs) *
    if Even ν then Real.wimpEvenCoeff (ν.natAbs / 2) ℓ x
    else Real.wimpOddCoeff (ν.natAbs / 2) ℓ x

theorem wimpCoeff_def (ν : ℤ) (ℓ : ℕ) (x : ℝ) :
    wimpCoeff ν ℓ x =
      (if 0 ≤ ν then (1 : ℝ) else (-1 : ℝ) ^ ν.natAbs) *
        if Even ν then Real.wimpEvenCoeff (ν.natAbs / 2) ℓ x
        else Real.wimpOddCoeff (ν.natAbs / 2) ℓ x := by rfl

/-- Chebyshev polynomial degree (`2 * ℓ` for even `ν`, `2 * ℓ + 1` for odd `ν`). -/
def wimpChebyshevOrder (ν : ℤ) (ℓ : ℕ) : ℕ :=
  if Even ν then 2 * ℓ else 2 * ℓ + 1

theorem wimpChebyshevOrder_def (ν : ℤ) (ℓ : ℕ) :
    wimpChebyshevOrder ν ℓ = if Even ν then 2 * ℓ else 2 * ℓ + 1 := by rfl

@[simp]
theorem wimpChebyshevOrder_of_even {ν : ℤ} (hν : Even ν) (ℓ : ℕ) :
    wimpChebyshevOrder ν ℓ = 2 * ℓ := by
  rw [wimpChebyshevOrder_def, ite_eq_left_iff.mpr fun h ↦ absurd hν h]

@[simp]
theorem wimpChebyshevOrder_of_odd {ν : ℤ} (hν : Odd ν) (ℓ : ℕ) :
    wimpChebyshevOrder ν ℓ = 2 * ℓ + 1 := by
  rw [wimpChebyshevOrder_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr hν)]

theorem wimpChebyshevOrder_neg (ν : ℤ) (ℓ : ℕ) :
    wimpChebyshevOrder (-ν) ℓ = wimpChebyshevOrder ν ℓ := by
  rw [wimpChebyshevOrder_def, wimpChebyshevOrder_def]
  simp only [even_neg]

theorem wimpCoeff_natCast_even (m ℓ : ℕ) (x : ℝ) :
    wimpCoeff ((2 * m : ℕ) : ℤ) ℓ x = Real.wimpEvenCoeff m ℓ x := by
  have hev : Even ((2 * m : ℕ) : ℤ) := ⟨m, by omega⟩
  rw [wimpCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg _) h, one_mul,
    ite_eq_left_iff.mpr fun h ↦ absurd hev h, Int.natAbs_natCast, Nat.mul_div_right m (by norm_num)]

theorem wimpCoeff_natCast_odd (m ℓ : ℕ) (x : ℝ) :
    wimpCoeff ((2 * m + 1 : ℕ) : ℤ) ℓ x = Real.wimpOddCoeff m ℓ x := by
  have hodd : ¬ Even ((2 * m + 1 : ℕ) : ℤ) :=
    Int.not_even_iff_odd.mpr ⟨m, by omega⟩
  rw [wimpCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg _) h, one_mul,
    ite_eq_right_iff.mpr fun h ↦ absurd h hodd, Int.natAbs_natCast]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv]

theorem wimpCoeff_neg (ν : ℤ) (ℓ : ℕ) (x : ℝ) :
    wimpCoeff (-ν) ℓ x = (-1 : ℝ) ^ ν.natAbs * wimpCoeff ν ℓ x := by
  rw [wimpCoeff_def, wimpCoeff_def]
  simp only [Int.natAbs_neg, even_neg]
  rcases lt_trichotomy ν 0 with hlt | rfl | hgt
  · have h1 : ¬ 0 ≤ ν := not_le.mpr hlt
    have h2 : 0 ≤ -ν := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      one_mul, ← mul_assoc]
    have hsq : (-1 : ℝ) ^ ν.natAbs * (-1 : ℝ) ^ ν.natAbs = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsq, one_mul]
  · simp
  · have h1 : 0 ≤ ν := hgt.le
    have h2 : ¬ 0 ≤ -ν := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, one_mul]

@[simp, grind =]
theorem wimpCoeff_at_zero (ν : ℤ) (ℓ : ℕ) :
    wimpCoeff ν ℓ 0 = if ν = 0 ∧ ℓ = 0 then 1 else 0 := by
  rw [wimpCoeff_def]
  by_cases hev : Even ν
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, Real.wimpEvenCoeff_at_zero]
    by_cases h0 : ν = 0
    · subst h0; simp
    · rcases hev with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by rintro rfl; exact h0 (by omega)
      have hna : ν.natAbs / 2 ≠ 0 := by omega
      simp [h0, hna]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev, Real.wimpOddCoeff_at_zero, mul_zero]
    have h0 : ν ≠ 0 := by rintro rfl; exact hev ⟨0, rfl⟩
    simp [h0]

/-- Truncated `(L + 1)`-term Wimp sum `∑ ℓ ≤ L, C_ℓ(x) T_{order}(y)`. -/
noncomputable def wimpTruncSum (ν : ℤ) (L : ℕ) (x y : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1),
    wimpCoeff ν ℓ x * (Polynomial.Chebyshev.T ℝ (wimpChebyshevOrder ν ℓ : ℤ)).eval y

theorem wimpTruncSum_def (ν : ℤ) (L : ℕ) (x y : ℝ) :
    wimpTruncSum ν L x y =
      ∑ ℓ ∈ Finset.range (L + 1),
        wimpCoeff ν ℓ x * (Polynomial.Chebyshev.T ℝ (wimpChebyshevOrder ν ℓ : ℤ)).eval y := by
  rfl

theorem wimpTruncSum_neg_order (ν : ℤ) (L : ℕ) (x y : ℝ) :
    wimpTruncSum (-ν) L x y = (-1 : ℝ) ^ ν.natAbs * wimpTruncSum ν L x y := by
  rw [wimpTruncSum_def, wimpTruncSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [wimpCoeff_neg, wimpChebyshevOrder_neg]
  ring

@[simp, grind =]
theorem wimpTruncSum_at_zero (ν : ℤ) (L : ℕ) (y : ℝ) :
    wimpTruncSum ν L 0 y = Real.besselJ (ν : ℝ) 0 := by
  rw [wimpTruncSum_def]
  have hsum : ∑ ℓ ∈ Finset.range (L + 1),
      wimpCoeff ν ℓ 0 * (Polynomial.Chebyshev.T ℝ (wimpChebyshevOrder ν ℓ : ℤ)).eval y =
      wimpCoeff ν 0 0 * (Polynomial.Chebyshev.T ℝ (wimpChebyshevOrder ν 0 : ℤ)).eval y := by
    refine Finset.sum_eq_single 0 (fun ℓ _ hℓ ↦ ?_) (fun h0 ↦ ?_)
    · rw [wimpCoeff_at_zero]; simp [hℓ]
    · simp at h0
  rw [hsum, wimpCoeff_at_zero, Real.besselJ_zero]
  by_cases hν : ν = 0
  · subst hν; simp
  · have hνr : (ν : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hν
    simp [hν, hνr]

/-- Block-compatible truncated Wimp evaluation at `(ω, r)` with reference radius `R`, guarding
`R = 0` via `R_eff = if R = 0 then 1 else R`. -/
noncomputable def wimpTruncAt (ν : ℤ) (L : ℕ) (ω R r : ℝ) : ℝ :=
  wimpTruncSum ν L (ω * R) (r / (if R = 0 then 1 else R))

theorem wimpTruncAt_def (ν : ℤ) (L : ℕ) (ω R r : ℝ) :
    wimpTruncAt ν L ω R r =
      wimpTruncSum ν L (ω * R) (r / (if R = 0 then 1 else R)) := by rfl

theorem wimpTruncAt_eq_of_pos (ν : ℤ) (L : ℕ) (ω : ℝ) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    wimpTruncAt ν L ω R r = wimpTruncSum ν L (ω * R) (r / R) := by
  rw [wimpTruncAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hR.ne']

theorem wimpTruncAt_neg_order (ν : ℤ) (L : ℕ) (ω R r : ℝ) :
    wimpTruncAt (-ν) L ω R r = (-1 : ℝ) ^ ν.natAbs * wimpTruncAt ν L ω R r := by
  rw [wimpTruncAt_def, wimpTruncAt_def, wimpTruncSum_neg_order]

theorem wimpTruncAt_at_zero_left (ν : ℤ) (L : ℕ) (R r : ℝ) :
    wimpTruncAt ν L 0 R r = Real.besselJ (ν : ℝ) 0 := by
  rw [wimpTruncAt_def, zero_mul, wimpTruncSum_at_zero]

theorem wimpTruncAt_at_zero_right (ν : ℤ) (L : ℕ) (ω : ℝ) :
    wimpTruncAt ν L ω 0 0 = Real.besselJ (ν : ℝ) 0 := by
  rw [wimpTruncAt_def, mul_zero, wimpTruncSum_at_zero]

/-! ## Siegel-Based Uniform Truncation Error Bound (`lem:wimp`) -/

/-- Auxiliary parameter `β = ψ(z / (2L + 2 + ν))` in the Wimp truncation bound. -/
noncomputable def wimpBeta (ν L : ℕ) (z : ℝ) : ℝ :=
  Real.siegelPsi (z / (2 * L + 2 + ν))

theorem wimpBeta_def (ν L : ℕ) (z : ℝ) :
    wimpBeta ν L z = Real.siegelPsi (z / (2 * L + 2 + ν)) := by rfl

/-- Auxiliary parameter `γ = ψ(z / (2L + 2 - ν))` when `ν < 2L + 2` and `z < 2L + 2 - ν`, and `0`
otherwise. -/
noncomputable def wimpGamma (ν L : ℕ) (z : ℝ) : ℝ :=
  if (ν : ℝ) < 2 * L + 2 ∧ z < 2 * L + 2 - ν then
    Real.siegelPsi (z / (2 * L + 2 - ν))
  else 0

theorem wimpGamma_def (ν L : ℕ) (z : ℝ) :
    wimpGamma ν L z =
      if (ν : ℝ) < 2 * L + 2 ∧ z < 2 * L + 2 - ν then
        Real.siegelPsi (z / (2 * L + 2 - ν))
      else 0 := by rfl

/-- Uniform truncation error bound `B_loc(z)` for the `(L + 1)`-term Wimp expansion of `J_ν` on
`ω * r ≤ z`. -/
noncomputable def wimpErrorBound (ν L : ℕ) (z : ℝ) : ℝ :=
  2 * Real.exp ((ν : ℝ) / 2 * (wimpBeta ν L z - wimpGamma ν L z) +
      (L + 1 : ℝ) * (wimpBeta ν L z + wimpGamma ν L z)) /
    (1 - Real.exp (wimpBeta ν L z + wimpGamma ν L z))

theorem wimpErrorBound_def (ν L : ℕ) (z : ℝ) :
    wimpErrorBound ν L z =
      2 * Real.exp ((ν : ℝ) / 2 * (wimpBeta ν L z - wimpGamma ν L z) +
          (L + 1 : ℝ) * (wimpBeta ν L z + wimpGamma ν L z)) /
        (1 - Real.exp (wimpBeta ν L z + wimpGamma ν L z)) := by rfl

private lemma wimpBeta_neg {ν L : ℕ} {z : ℝ} (hz0 : 0 < z) (hz_lt : z < 2 * L + 2 + ν) :
    wimpBeta ν L z < 0 := by
  rw [wimpBeta_def]
  have hden : (0 : ℝ) < 2 * L + 2 + ν := by positivity
  exact Real.siegelPsi_neg (div_pos hz0 hden) ((div_lt_one hden).mpr hz_lt)

private lemma wimpGamma_nonpos {ν L : ℕ} {z : ℝ} (hz0 : 0 < z) :
    wimpGamma ν L z ≤ 0 := by
  rw [wimpGamma_def]
  split_ifs with h
  · have hden : (0 : ℝ) < 2 * L + 2 - ν := sub_pos.mpr h.1
    exact (Real.siegelPsi_neg (div_pos hz0 hden) ((div_lt_one hden).mpr h.2)).le
  · exact le_rfl

private lemma wimpBeta_le_wimpGamma {ν L : ℕ} {z : ℝ} (hz0 : 0 < z)
    (hz_lt : z < 2 * L + 2 + ν) :
    wimpBeta ν L z ≤ wimpGamma ν L z := by
  rw [wimpGamma_def]
  split_ifs with h
  · rw [wimpBeta_def]
    have hden1 : (0 : ℝ) < 2 * L + 2 - ν := sub_pos.mpr h.1
    have hden2 : (0 : ℝ) < 2 * L + 2 + ν := by positivity
    exact Real.strictMonoOn_siegelPsi.monotoneOn
      ⟨div_pos hz0 hden2, ((div_lt_one hden2).mpr hz_lt).le⟩
      ⟨div_pos hz0 hden1, ((div_lt_one hden1).mpr h.2).le⟩
      (div_le_div_of_nonneg_left hz0.le hden1 (by linarith [ν.cast_nonneg (α := ℝ)]))
  · exact (wimpBeta_neg hz0 hz_lt).le

/-- Positivity of `wimpErrorBound ν L z` for `0 < z < 2 * L + 2 + ν`. -/
theorem wimpErrorBound_pos {ν L : ℕ} {z : ℝ} (hz0 : 0 < z) (hz_lt : z < 2 * L + 2 + ν) :
    0 < wimpErrorBound ν L z := by
  rw [wimpErrorBound_def]
  have hsum_neg : wimpBeta ν L z + wimpGamma ν L z < 0 :=
    add_neg_of_neg_of_nonpos (wimpBeta_neg hz0 hz_lt) (wimpGamma_nonpos hz0)
  have hden : 0 < 1 - Real.exp (wimpBeta ν L z + wimpGamma ν L z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr hsum_neg)
  positivity

private lemma antitoneOn_mul_siegelPsi_div {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun t : ℝ ↦ t * Real.siegelPsi (a / t)) (Set.Ioi a) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.siegelPsi (a / t)
  have hderiv : ∀ t ∈ Set.Ioi a,
      HasDerivAt g (Real.log (a / t) - Real.log (1 + Real.sqrt (1 - (a / t) ^ 2))) t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have ht0 : 0 < t := ha.trans ht
    have hdiv : HasDerivAt (fun x : ℝ ↦ a / x) (a * -(t ^ 2)⁻¹) t := by
      simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0.ne').const_mul a
    have hcomp := (Real.hasDerivAt_siegelPsi (div_pos ha ht0) ((div_lt_one ht0).mpr ht)).comp
      t hdiv
    refine ((hasDerivAt_id' t).mul hcomp).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [Real.siegelPsi_def (a / t)]
    field_simp [ha.ne', ht0.ne']
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi a)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht_mem : t ∈ Set.Ioi a := interior_subset ht
  rw [(hderiv t ht_mem).deriv]
  rw [Set.mem_Ioi] at ht_mem
  have ht0 : 0 < t := ha.trans ht_mem
  have hlog1 : Real.log (a / t) < 0 := Real.log_neg (div_pos ha ht0) ((div_lt_one ht0).mpr ht_mem)
  have hlog2 : 0 ≤ Real.log (1 + Real.sqrt (1 - (a / t) ^ 2)) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (1 - (a / t) ^ 2)])
  linarith

private lemma wimp_tail_factor_one_le {ν L ℓ : ℕ} {Ω R ω : ℝ} (hΩ : 0 < Ω) (hR : 0 < R)
    (hΩR : Ω * R < 2 * L + 2 + ν) (hω0 : 0 < ω) (hωΩ : ω ≤ Ω) {k : ℤ}
    (hk : (ν : ℝ) / 2 + (L + 1 + ℓ : ℝ) ≤ |(k : ℝ)|) :
    |Real.besselJ (k : ℝ) (ω * R / 2)| ≤
      Real.exp (((ν : ℝ) / 2 + (L + 1 + ℓ : ℝ)) * wimpBeta ν L (Ω * R)) := by
  let a : ℝ := ω * R / 2
  let t₀ : ℝ := (ν : ℝ) / 2 + (L + 1 + ℓ : ℝ)
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have ht₀_gt : a < t₀ := by
    have h1 : a ≤ Ω * R / 2 := by dsimp only [a]; gcongr
    have h2 : Ω * R / 2 < (ν : ℝ) / 2 + (L + 1 : ℝ) := by linarith
    have h3 : (ν : ℝ) / 2 + (L + 1 : ℝ) ≤ t₀ := by
      dsimp only [t₀]; linarith [ℓ.cast_nonneg (α := ℝ)]
    linarith
  have hk_abs : a < |(k : ℝ)| := lt_of_lt_of_le ht₀_gt hk
  have hk_ne : k ≠ 0 := by intro h0; subst h0; simp at hk_abs; linarith
  have hsiegel := Real.abs_besselJ_intCast_le_exp_siegelPsi hk_ne ha0 hk_abs.le
  have hanti := antitoneOn_mul_siegelPsi_div ha0 ht₀_gt hk_abs hk
  have hden : (0 : ℝ) < 2 * L + 2 + ν := by positivity
  have hp_le : a / t₀ ≤ Ω * R / (2 * L + 2 + ν) := by
    have h2 : 2 * (L : ℝ) + 2 + ν ≤ 2 * t₀ := by
      dsimp only [t₀]; linarith [ℓ.cast_nonneg (α := ℝ)]
    calc a / t₀ = (ω * R) / (2 * t₀) := by dsimp only [a]; ring
      _ ≤ (Ω * R) / (2 * t₀) := div_le_div_of_nonneg_right (by gcongr) (by positivity)
      _ ≤ Ω * R / (2 * L + 2 + ν) := div_le_div_of_nonneg_left (by positivity) hden h2
  have hpsi_le : Real.siegelPsi (a / t₀) ≤ wimpBeta ν L (Ω * R) := by
    rw [wimpBeta_def]
    exact Real.strictMonoOn_siegelPsi.monotoneOn
      ⟨div_pos ha0 (ha0.trans ht₀_gt), (hp_le.trans ((div_lt_one hden).mpr hΩR).le)⟩
      ⟨div_pos (mul_pos hΩ hR) hden, ((div_lt_one hden).mpr hΩR).le⟩ hp_le
  exact hsiegel.trans (Real.exp_le_exp.mpr
    (hanti.trans (mul_le_mul_of_nonneg_left hpsi_le (ha0.trans ht₀_gt).le)))

private lemma wimp_tail_factor_two_le {ν L ℓ : ℕ} {Ω R ω : ℝ} (hΩ : 0 < Ω) (hR : 0 < R)
    (hω0 : 0 < ω) (hωΩ : ω ≤ Ω) {k : ℤ}
    (hk : (ν : ℝ) < 2 * L + 2 → Ω * R < 2 * L + 2 - ν →
      (L + 1 + ℓ : ℝ) - (ν : ℝ) / 2 ≤ |(k : ℝ)|) :
    |Real.besselJ (k : ℝ) (ω * R / 2)| ≤
      Real.exp (((L + 1 + ℓ : ℝ) - (ν : ℝ) / 2) * wimpGamma ν L (Ω * R)) := by
  by_cases hcond : (ν : ℝ) < 2 * L + 2 ∧ Ω * R < 2 * L + 2 - ν
  · let a : ℝ := ω * R / 2
    let s₀ : ℝ := (L + 1 + ℓ : ℝ) - (ν : ℝ) / 2
    have ha0 : 0 < a := by dsimp only [a]; positivity
    have hs₀_gt : a < s₀ := by
      have h1 : a ≤ Ω * R / 2 := by dsimp only [a]; gcongr
      have h2 : Ω * R / 2 < (L + 1 : ℝ) - (ν : ℝ) / 2 := by linarith [hcond.2]
      have h3 : (L + 1 : ℝ) - (ν : ℝ) / 2 ≤ s₀ := by
        dsimp only [s₀]; linarith [ℓ.cast_nonneg (α := ℝ)]
      linarith
    have hks := hk hcond.1 hcond.2
    have hk_abs : a < |(k : ℝ)| := lt_of_lt_of_le hs₀_gt hks
    have hk_ne : k ≠ 0 := by intro h0; subst h0; simp at hk_abs; linarith
    have hsiegel := Real.abs_besselJ_intCast_le_exp_siegelPsi hk_ne ha0 hk_abs.le
    have hanti := antitoneOn_mul_siegelPsi_div ha0 hs₀_gt hk_abs hks
    have hden : (0 : ℝ) < 2 * L + 2 - ν := sub_pos.mpr hcond.1
    have hp_le : a / s₀ ≤ Ω * R / (2 * L + 2 - ν) := by
      have h2 : 2 * (L : ℝ) + 2 - ν ≤ 2 * s₀ := by
        dsimp only [s₀]; linarith [ℓ.cast_nonneg (α := ℝ)]
      calc a / s₀ = (ω * R) / (2 * s₀) := by dsimp only [a]; ring
        _ ≤ (Ω * R) / (2 * s₀) := div_le_div_of_nonneg_right (by gcongr) (by linarith)
        _ ≤ Ω * R / (2 * L + 2 - ν) := div_le_div_of_nonneg_left (by positivity) hden h2
    have hpsi_le : Real.siegelPsi (a / s₀) ≤ wimpGamma ν L (Ω * R) := by
      rw [wimpGamma_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      exact Real.strictMonoOn_siegelPsi.monotoneOn
        ⟨div_pos ha0 (ha0.trans hs₀_gt), (hp_le.trans ((div_lt_one hden).mpr hcond.2).le)⟩
        ⟨div_pos (mul_pos hΩ hR) hden, ((div_lt_one hden).mpr hcond.2).le⟩ hp_le
    exact hsiegel.trans (Real.exp_le_exp.mpr
      (hanti.trans (mul_le_mul_of_nonneg_left hpsi_le (ha0.trans hs₀_gt).le)))
  · rw [wimpGamma_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mul_zero, Real.exp_zero]
    exact Real.abs_besselJ_int_le_one k (ω * R / 2)

private lemma wimp_tail_sum_le_errorBound {ν L : ℕ} {z : ℝ} (hz0 : 0 < z)
    (hz_lt : z < 2 * L + 2 + ν) {f : ℕ → ℝ} (hf0 : ∀ ℓ, 0 ≤ f ℓ)
    (hf_le : ∀ ℓ : ℕ, f ℓ ≤
      Real.exp (((ν : ℝ) / 2 + (L + 1 + ℓ : ℝ)) * wimpBeta ν L z) *
        Real.exp (((L + 1 + ℓ : ℝ) - (ν : ℝ) / 2) * wimpGamma ν L z)) :
    2 * ∑' ℓ : ℕ, f ℓ ≤ wimpErrorBound ν L z := by
  let β := wimpBeta ν L z
  let γ := wimpGamma ν L z
  let c : ℝ := Real.exp ((ν : ℝ) / 2 * (β - γ) + (L + 1 : ℝ) * (β + γ))
  let q : ℝ := Real.exp (β + γ)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr
    (add_neg_of_neg_of_nonpos (wimpBeta_neg hz0 hz_lt) (wimpGamma_nonpos hz0))
  have hgeom : HasSum (fun ℓ : ℕ ↦ c * q ^ ℓ) (c / (1 - q)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq1).mul_left c
  have hterm : ∀ ℓ : ℕ, f ℓ ≤ c * q ^ ℓ := fun ℓ ↦ by
    refine (hf_le ℓ).trans_eq ?_
    dsimp only [c, q]
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf0 hterm hgeom.summable
  have htsum : ∑' ℓ : ℕ, f ℓ ≤ c / (1 - q) := by
    rw [← hgeom.tsum_eq]; exact hf_sum.tsum_le_tsum hterm hgeom.summable
  refine (mul_le_mul_of_nonneg_left htsum (by norm_num)).trans_eq ?_
  rw [wimpErrorBound_def]; dsimp only [c, q, β, γ]; ring

private lemma abs_besselJ_nat_sub_wimpTruncAt_le (ν L : ℕ) {Ω R ω r : ℝ} (hΩ : 0 < Ω)
    (hR : 0 < R) (hΩR : Ω * R < 2 * L + 2 + ν) (hω : ω ∈ Set.Icc 0 Ω)
    (hr : r ∈ Set.Icc 0 R) :
    |Real.besselJ (ν : ℝ) (ω * r) - wimpTruncAt (ν : ℤ) L ω R r| ≤
      wimpErrorBound ν L (Ω * R) := by
  rcases eq_or_lt_of_le hω.1 with rfl | hω0
  · rw [zero_mul, wimpTruncAt_at_zero_left]
    simp only [Int.cast_natCast, sub_self, abs_zero]
    exact (wimpErrorBound_pos (mul_pos hΩ hR) hΩR).le
  · have hy : r / R ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg hr.1 hR.le], (div_le_one hR).mpr hr.2⟩
    have hprod : (ω * R) * (r / R) = ω * r := by field_simp [hR.ne']
    rcases Nat.even_or_odd' ν with ⟨m, rfl | rfl⟩
    · have hsum_eq : wimpTruncAt ((2 * m : ℕ) : ℤ) L ω R r =
          ∑ ℓ ∈ Finset.range (L + 1),
            Real.wimpEvenCoeff m ℓ (ω * R) *
              (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval (r / R) := by
        rw [wimpTruncAt_eq_of_pos _ _ _ hR, wimpTruncSum_def]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hev : Even ((2 * m : ℕ) : ℤ) := ⟨m, by omega⟩
        rw [wimpCoeff_natCast_even, wimpChebyshevOrder_of_even hev]
        push_cast; rfl
      rw [hsum_eq, ← hprod]
      refine (Real.abs_besselJ_even_sub_sum_wimpEvenCoeff_le m L (ω * R) hy).trans ?_
      refine wimp_tail_sum_le_errorBound (mul_pos hΩ hR) hΩR (fun _ ↦ by positivity) fun ℓ ↦ ?_
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.exp_pos _).le
      · refine wimp_tail_factor_one_le hΩ hR hΩR hω0 hω.2 ?_
        rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; push_cast; linarith
      · refine wimp_tail_factor_two_le hΩ hR hω0 hω.2 fun hν _ ↦ ?_
        have hν' : 2 * m < 2 * L + 2 := by exact_mod_cast hν
        have hnonneg : (0 : ℤ) ≤ (L + 1 + ℓ : ℤ) - m := by omega
        rw [Int.cast_sub, abs_of_nonneg (by exact_mod_cast hnonneg)]
        push_cast; linarith
    · have hsum_eq : wimpTruncAt ((2 * m + 1 : ℕ) : ℤ) L ω R r =
          ∑ ℓ ∈ Finset.range (L + 1),
            Real.wimpOddCoeff m ℓ (ω * R) *
              (Polynomial.Chebyshev.T ℝ (2 * ℓ + 1 : ℤ)).eval (r / R) := by
        rw [wimpTruncAt_eq_of_pos _ _ _ hR, wimpTruncSum_def]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hodd : Odd ((2 * m + 1 : ℕ) : ℤ) := ⟨m, by omega⟩
        rw [wimpCoeff_natCast_odd, wimpChebyshevOrder_of_odd hodd]
        push_cast; rfl
      rw [hsum_eq, ← hprod]
      refine (Real.abs_besselJ_odd_sub_sum_wimpOddCoeff_le m L (ω * R) hy).trans ?_
      refine wimp_tail_sum_le_errorBound (mul_pos hΩ hR) hΩR (fun _ ↦ by positivity) fun ℓ ↦ ?_
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.exp_pos _).le
      · refine wimp_tail_factor_one_le hΩ hR hΩR hω0 hω.2 ?_
        rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; push_cast; linarith
      · refine wimp_tail_factor_two_le hΩ hR hω0 hω.2 fun hν _ ↦ ?_
        have hν' : 2 * m + 1 < 2 * L + 2 := by exact_mod_cast hν
        have hnonneg : (0 : ℤ) ≤ (L + 1 + ℓ : ℤ) - m := by omega
        rw [Int.cast_sub, abs_of_nonneg (by exact_mod_cast hnonneg)]
        push_cast; linarith

/-- **Lemma 1 (`eq:loc-error`)**: uniform Siegel-type truncation error bound for the `(L + 1)`-term
Wimp expansion of `J_ν(ω r)` across all integer orders `ν : ℤ` and `(ω, r) ∈ [0, Ω] × [0, R]`. -/
theorem lem_wimp (ν : ℤ) (L : ℕ) {Ω R ω r : ℝ} (hΩ : 0 < Ω) (hR : 0 < R)
    (hΩR : Ω * R < 2 * L + 2 + ν.natAbs) (hω : ω ∈ Set.Icc 0 Ω) (hr : r ∈ Set.Icc 0 R) :
    |Real.besselJ (ν : ℝ) (ω * r) - wimpTruncAt ν L ω R r| ≤
      wimpErrorBound ν.natAbs L (Ω * R) := by
  rcases Int.natAbs_eq ν with hν | hν
  · conv_lhs => rw [hν]
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using
      abs_besselJ_nat_sub_wimpTruncAt_le ν.natAbs L hΩ hR hΩR hω hr
  · have hJ : Real.besselJ (ν : ℝ) (ω * r) =
        (-1 : ℝ) ^ ν.natAbs * Real.besselJ (ν.natAbs : ℝ) (ω * r) := by
      conv_lhs => rw [hν]
      simpa only [Int.cast_neg, Int.cast_natCast, zpow_natCast] using
        Real.besselJ_neg_int (ν.natAbs : ℤ) (ω * r)
    have hT : wimpTruncAt ν L ω R r =
        (-1 : ℝ) ^ ν.natAbs * wimpTruncAt (ν.natAbs : ℤ) L ω R r := by
      conv_lhs => rw [hν]
      simpa only [Int.natAbs_natCast] using wimpTruncAt_neg_order (ν.natAbs : ℤ) L ω R r
    rw [hJ, hT, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact abs_besselJ_nat_sub_wimpTruncAt_le ν.natAbs L hΩ hR hΩR hω hr

/-- Upper-product relaxation of `lem_wimp` valid on `[0, Ω] × [0, R]` with `Ω * R ≤ z`, including
degenerate `Ω = 0` or `R = 0` blocks. -/
theorem lem_wimp_le_of_mul_le (ν : ℤ) (L : ℕ) {Ω R z ω r : ℝ} (hR : 0 ≤ R) (hz0 : 0 < z)
    (hΩRz : Ω * R ≤ z) (hz_lt : z < 2 * L + 2 + ν.natAbs) (hω : ω ∈ Set.Icc 0 Ω)
    (hr : r ∈ Set.Icc 0 R) :
    |Real.besselJ (ν : ℝ) (ω * r) - wimpTruncAt ν L ω R r| ≤
      wimpErrorBound ν.natAbs L z := by
  rcases eq_or_lt_of_le hR with rfl | hR0
  · have hr0 : r = 0 := le_antisymm hr.2 hr.1
    subst hr0
    rw [mul_zero, wimpTruncAt_at_zero_right, sub_self, abs_zero]
    exact (wimpErrorBound_pos hz0 hz_lt).le
  · let Ω' : ℝ := z / R
    have hmul : Ω' * R = z := div_mul_cancel₀ z hR0.ne'
    have h := lem_wimp ν L (div_pos hz0 hR0) hR0 (by rwa [hmul])
      ⟨hω.1, hω.2.trans ((le_div_iff₀ hR0).mpr hΩRz)⟩ hr
    rwa [hmul] at h

/-! ## Decay of `wimpErrorBound` as `L → ∞` -/

/-- For every fixed `ν : ℕ` and `z > 0`, `wimpErrorBound ν L z → 0` as `L → ∞`. -/
theorem wimpErrorBound_tendsto_zero (ν : ℕ) {z : ℝ} (hz0 : 0 < z) :
    Filter.Tendsto (fun L : ℕ ↦ wimpErrorBound ν L z) Filter.atTop (𝓝 0) := by
  let L₀ : ℕ := Nat.ceil (Real.exp 1 * z)
  have hbound : ∀ L : ℕ, L₀ ≤ L → wimpErrorBound ν L z ≤ 4 * (1 / 2 : ℝ) ^ (L + 1) := by
    intro L hL
    have hez : Real.exp 1 * z ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
    have hz_lt : z < 2 * L + 2 + ν := by
      have h1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [ν.cast_nonneg (α := ℝ), L.cast_nonneg (α := ℝ)]
    have hden : (0 : ℝ) < 2 * L + 2 + ν := by positivity
    have hβ_le : Real.exp (wimpBeta ν L z) ≤ 1 / 2 := by
      rw [wimpBeta_def]
      refine (Real.exp_siegelPsi_le (div_pos hz0 hden) ((div_lt_one hden).mpr hz_lt).le).trans ?_
      calc Real.exp 1 * (z / (2 * L + 2 + ν)) / 2
          = Real.exp 1 * z / (2 * (2 * L + 2 + ν)) := by field_simp [hden.ne']
        _ ≤ (L : ℝ) / (2 * (2 * L + 2 + ν)) := div_le_div_of_nonneg_right hez (by positivity)
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [ν.cast_nonneg (α := ℝ)]
    have hexp_γ : Real.exp (wimpGamma ν L z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (wimpGamma_nonpos hz0)
    have hq_le : Real.exp (wimpBeta ν L z + wimpGamma ν L z) ≤ 1 / 2 := by
      rw [Real.exp_add]
      nlinarith [Real.exp_pos (wimpBeta ν L z), Real.exp_pos (wimpGamma ν L z)]
    have hν_le : Real.exp ((ν : ℝ) / 2 * (wimpBeta ν L z - wimpGamma ν L z)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (wimpBeta_le_wimpGamma hz0 hz_lt)))
    have hL_le : Real.exp ((L + 1 : ℝ) * (wimpBeta ν L z + wimpGamma ν L z)) ≤
        (1 / 2 : ℝ) ^ (L + 1) := by
      rw [show (L + 1 : ℝ) = ((L + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hq_le (L + 1)
    have hnum_le : 2 * Real.exp ((ν : ℝ) / 2 * (wimpBeta ν L z - wimpGamma ν L z) +
          (L + 1 : ℝ) * (wimpBeta ν L z + wimpGamma ν L z)) ≤ 2 * (1 / 2 : ℝ) ^ (L + 1) := by
      rw [Real.exp_add]
      calc 2 * (Real.exp ((ν : ℝ) / 2 * (wimpBeta ν L z - wimpGamma ν L z)) *
              Real.exp ((L + 1 : ℝ) * (wimpBeta ν L z + wimpGamma ν L z)))
          ≤ 2 * (1 * (1 / 2 : ℝ) ^ (L + 1)) := by gcongr
        _ = 2 * (1 / 2 : ℝ) ^ (L + 1) := by ring
    rw [wimpErrorBound_def]
    calc 2 * Real.exp ((ν : ℝ) / 2 * (wimpBeta ν L z - wimpGamma ν L z) +
            (L + 1 : ℝ) * (wimpBeta ν L z + wimpGamma ν L z)) /
          (1 - Real.exp (wimpBeta ν L z + wimpGamma ν L z))
        ≤ 2 * (1 / 2 : ℝ) ^ (L + 1) / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) (by linarith)
      _ = 4 * (1 / 2 : ℝ) ^ (L + 1) := by ring
  have htop : Filter.Tendsto (fun L : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (L + 1)) Filter.atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, mul_zero] using hpow.const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨Nat.ceil z + 1, fun L hL ↦ ?_⟩
    have hz_lt : z < 2 * L + 2 + ν := by
      have : z ≤ (L : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast (Nat.le_of_succ_le hL))
      linarith [ν.cast_nonneg (α := ℝ), L.cast_nonneg (α := ℝ)]
    exact (wimpErrorBound_pos hz0 hz_lt).le
  · exact Filter.eventually_atTop.mpr ⟨L₀, hbound⟩

/-- Existence of a truncation order `L` satisfying `z < 2 * L + 2 + ν` and
`wimpErrorBound ν L z < ε`. -/
theorem exists_wimpErrorBound_lt (ν : ℕ) {z ε : ℝ} (hz0 : 0 < z) (hε : 0 < ε) :
    ∃ L : ℕ, z < 2 * L + 2 + ν ∧ wimpErrorBound ν L z < ε := by
  have hev1 : ∀ᶠ L : ℕ in Filter.atTop, z < 2 * (L : ℝ) + 2 + ν :=
    Filter.eventually_atTop.mpr ⟨Nat.ceil z + 1, fun L hL ↦ by
      have : z ≤ (L : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast (Nat.le_of_succ_le hL))
      linarith [ν.cast_nonneg (α := ℝ), L.cast_nonneg (α := ℝ)]⟩
  exact (hev1.and ((wimpErrorBound_tendsto_zero ν hz0).eventually (Iio_mem_nhds hε))).exists

/-! ## Errata Witnesses (`src/approx.tex` Lines 18 and 49) -/

/-- Erroneous coefficient formula printed in `src/approx.tex` (missing `/ 2` inside both
Bessel arguments). -/
noncomputable def paperApprox18Coeff (ν : ℤ) (ℓ : ℕ) (x : ℝ) : ℝ :=
  Real.wimpNeumannFactor ℓ * Real.besselJ ((ν : ℝ) / 2 + ℓ) x *
    Real.besselJ ((ν : ℝ) / 2 - ℓ) x

theorem paperApprox18Coeff_def (ν : ℤ) (ℓ : ℕ) (x : ℝ) :
    paperApprox18Coeff ν ℓ x =
      Real.wimpNeumannFactor ℓ * Real.besselJ ((ν : ℝ) / 2 + ℓ) x *
        Real.besselJ ((ν : ℝ) / 2 - ℓ) x := by rfl

private lemma two_pow_pred_le_fact : ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ Nat.factorial n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := two_pow_pred_le_fact (n + 1) (by omega)
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h2] at ih
    calc 2 ^ (n + 2 - 1) = 2 * 2 ^ n := by rw [h1, pow_succ']
      _ ≤ (n + 2) * Nat.factorial (n + 1) := Nat.mul_le_mul (by omega) ih
      _ = Nat.factorial (n + 2) := (Nat.factorial_succ (n + 1)).symm

private lemma besselJ_zero_two_le_one_third : Real.besselJ 0 2 ≤ 1 / 3 := by
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (2 / 2 : ℝ) ^ (2 * j + 0) /
      (Nat.factorial j * Nat.factorial (j + 0))) (Real.besselJ 0 2) := by
    simpa only [Nat.cast_zero] using Real.hasSum_besselJ_natCast 0 2
  have hnorm : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j / (Nat.factorial j : ℝ) ^ 2)
      (Real.besselJ 0 2) := by
    refine hsum.congr_fun fun j ↦ ?_
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h22, one_pow, mul_one, add_zero, sq]
  have hshift := (hasSum_nat_add_iff' 2).mpr hnorm
  have hsum2 : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ i / (Nat.factorial i : ℝ) ^ 2 = 0 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum2, sub_zero] at hshift
  have hgeom : HasSum (fun ℓ : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ℓ) (1 / 3 : ℝ) := by
    have hg :=
      (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 4 : ℝ)
    convert hg using 1; norm_num
  refine hasSum_le (fun ℓ ↦ ?_) hshift hgeom
  have hfac : (2 : ℝ) ^ (ℓ + 1) ≤ (Nat.factorial (ℓ + 2) : ℝ) := by
    exact_mod_cast two_pow_pred_le_fact (ℓ + 2) (by omega)
  have hsq : (4 : ℝ) * (4 : ℝ) ^ ℓ ≤ (Nat.factorial (ℓ + 2) : ℝ) ^ 2 := by
    calc (4 : ℝ) * (4 : ℝ) ^ ℓ = ((2 : ℝ) ^ (ℓ + 1)) ^ 2 := by
          rw [← pow_mul, show (ℓ + 1) * 2 = 2 * ℓ + 2 by ring, pow_add, pow_mul]; norm_num; ring
      _ ≤ (Nat.factorial (ℓ + 2) : ℝ) ^ 2 := by gcongr
  have hterm : (-1 : ℝ) ^ (ℓ + 2) / ((Nat.factorial (ℓ + 2) : ℝ) ^ 2) ≤
      ((Nat.factorial (ℓ + 2) : ℝ) ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) ((le_abs_self _).trans (by simp))
  refine hterm.trans ?_
  rw [show (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ℓ = ((4 : ℝ) * (4 : ℝ) ^ ℓ)⁻¹ by
    rw [one_div, inv_pow, mul_inv]]
  exact inv_anti₀ (by positivity) hsq

private lemma two_thirds_le_besselJ_zero_one : (2 / 3 : ℝ) ≤ Real.besselJ 0 1 := by
  let r : ℝ := (1 / 2 : ℝ) ^ 2
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 0) /
      (Nat.factorial j * Nat.factorial (j + 0))) (Real.besselJ 0 1) := by
    simpa only [Nat.cast_zero] using Real.hasSum_besselJ_natCast 0 1
  have hnorm : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * r ^ j / (Nat.factorial j : ℝ) ^ 2)
      (Real.besselJ 0 1) := by
    refine hsum.congr_fun fun j ↦ ?_
    simp only [add_zero, r, pow_mul, sq]
  have hshift := (hasSum_nat_add_iff' 1).mpr hnorm
  have hsum1 : ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * r ^ i / (Nat.factorial i : ℝ) ^ 2 = 1 := by
    norm_num [Finset.sum_range_one]
  rw [hsum1] at hshift
  have hgeom : HasSum (fun ℓ : ℕ ↦ -(r * r ^ ℓ)) (-(1 / 3 : ℝ)) := by
    have hg := ((hasSum_geometric_of_lt_one (r := r) (by norm_num) (by norm_num)).mul_left r).neg
    convert hg using 1; norm_num [r]
  have hle : -(1 / 3 : ℝ) ≤ Real.besselJ 0 1 - 1 := by
    refine hasSum_le (fun ℓ ↦ ?_) hgeom hshift
    have hfac : (1 : ℝ) ≤ ((Nat.factorial (ℓ + 1) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ (Nat.factorial (ℓ + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (ℓ + 1)
      nlinarith
    have habs : |(-1 : ℝ) ^ (ℓ + 1) * r ^ (ℓ + 1) / (Nat.factorial (ℓ + 1) : ℝ) ^ 2| ≤
        r * r ^ ℓ := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg (by positivity) _), abs_of_nonneg (sq_nonneg _), pow_succ']
      exact div_le_self (mul_nonneg (by positivity) (pow_nonneg (by positivity) _)) hfac
    linarith [neg_le_of_abs_le habs]
  linarith

/-- Counterexample to the missing `/ 2` in `paperApprox18Coeff`: at `(ν, x, y) = (0, 1, 1)`,
the series evaluates to `J_0(2) ≤ 1 / 3 < 2 / 3 ≤ J_0(1)` rather than `J_0(1)`. -/
theorem erratum_wimp_missing_half_counterexample :
    HasSum (fun ℓ : ℕ ↦
        paperApprox18Coeff 0 ℓ 1 * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval 1)
      (Real.besselJ 0 2) ∧
      (∑' ℓ : ℕ, paperApprox18Coeff 0 ℓ 1 * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval 1) ≠
        Real.besselJ 0 1 := by
  have heq : (fun ℓ : ℕ ↦
      paperApprox18Coeff 0 ℓ 1 * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval 1) =
      fun ℓ : ℕ ↦
        Real.wimpEvenCoeff 0 ℓ 2 * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval 1 := by
    ext ℓ; rw [paperApprox18Coeff_def, Real.wimpEvenCoeff_def]; simp
  have hsum : HasSum (fun ℓ : ℕ ↦
      paperApprox18Coeff 0 ℓ 1 * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval 1)
      (Real.besselJ 0 2) := by
    rw [heq]
    simpa using Real.hasSum_wimpEvenCoeff_mul_chebyshevT 0 2 (y := 1) (by norm_num)
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq]
  linarith [besselJ_zero_two_le_one_third, two_thirds_le_besselJ_zero_one]

/-- Boundary typo witness for the `γ` condition `L + 1 ≥ ν / 2`: at `ν = 2, L = 0`, the
denominator `2L + 2 - ν` vanishes, and at `ν = 2, L = 1, Ω = 3, R = 1`, `Ω * R < 2L + 2 + ν`
holds while `Ω * R / (2L + 2 - ν) = 3 / 2 > 1`. -/
theorem erratum_wimpGamma_boundary_witness :
    (2 * (0 : ℝ) + 2 - (2 : ℕ) = 0) ∧
      ((3 : ℝ) * 1 < 2 * (1 : ℕ) + 2 + (2 : ℕ) ∧
        (1 : ℝ) + 1 ≥ (2 : ℝ) / 2 ∧
        1 < (3 : ℝ) * 1 / (2 * (1 : ℕ) + 2 - (2 : ℕ))) := by
  norm_num

/-! ## Low-Rank `C * Tᵀ` Block Matrix Evaluation and Error Bound -/

/-- Left low-rank factor `C ∈ ℝ^{m_b × (L + 1)}` with entries
`C(j, ℓ) = wimpCoeff ν ℓ (ω_b j * R)`. -/
noncomputable def wimpCMatrix {m_b : ℕ} (ν : ℤ) (L : ℕ) (ω_b : Fin m_b → ℝ) (R : ℝ) :
    Matrix (Fin m_b) (Fin (L + 1)) ℝ :=
  Matrix.of fun j ℓ ↦ wimpCoeff ν ℓ.1 (ω_b j * R)

theorem wimpCMatrix_apply {m_b : ℕ} (ν : ℤ) (L : ℕ) (ω_b : Fin m_b → ℝ) (R : ℝ)
    (j : Fin m_b) (ℓ : Fin (L + 1)) :
    wimpCMatrix ν L ω_b R j ℓ = wimpCoeff ν ℓ.1 (ω_b j * R) := by rfl

/-- Right low-rank factor `T ∈ ℝ^{n_b × (L + 1)}` with entries `T(k, ℓ) = T_{order}(r_b k / R_eff)`,
guarding `R = 0` via `R_eff = if R = 0 then 1 else R`. -/
noncomputable def wimpTMatrix {n_b : ℕ} (ν : ℤ) (L : ℕ) (r_b : Fin n_b → ℝ) (R : ℝ) :
    Matrix (Fin n_b) (Fin (L + 1)) ℝ :=
  let R_eff := if R = 0 then 1 else R
  Matrix.of fun k ℓ ↦
    (Polynomial.Chebyshev.T ℝ (wimpChebyshevOrder ν ℓ.1 : ℤ)).eval (r_b k / R_eff)

theorem wimpTMatrix_apply {n_b : ℕ} (ν : ℤ) (L : ℕ) (r_b : Fin n_b → ℝ) (R : ℝ)
    (k : Fin n_b) (ℓ : Fin (L + 1)) :
    wimpTMatrix ν L r_b R k ℓ =
      (Polynomial.Chebyshev.T ℝ (wimpChebyshevOrder ν ℓ.1 : ℤ)).eval
        (r_b k / (if R = 0 then 1 else R)) := by rfl

/-- Factored `O((L + 1)(m_b + n_b))` local block matrix-vector product `C *ᵥ (Tᵀ *ᵥ c_b)`. -/
noncomputable def wimpBlockMatVec {m_b n_b : ℕ} (ν : ℤ) (L : ℕ) (ω_b : Fin m_b → ℝ)
    (r_b : Fin n_b → ℝ) (R : ℝ) (c_b : Fin n_b → ℝ) : Fin m_b → ℝ :=
  wimpCMatrix ν L ω_b R *ᵥ ((wimpTMatrix ν L r_b R)ᵀ *ᵥ c_b)

theorem wimpBlockMatVec_def {m_b n_b : ℕ} (ν : ℤ) (L : ℕ) (ω_b : Fin m_b → ℝ)
    (r_b : Fin n_b → ℝ) (R : ℝ) (c_b : Fin n_b → ℝ) :
    wimpBlockMatVec ν L ω_b r_b R c_b =
      wimpCMatrix ν L ω_b R *ᵥ ((wimpTMatrix ν L r_b R)ᵀ *ᵥ c_b) := by rfl

/-- Equivalence between `wimpBlockMatVec` and applying `(C * Tᵀ)` directly. -/
theorem wimpBlockMatVec_eq_mul_mulVec {m_b n_b : ℕ} (ν : ℤ) (L : ℕ) (ω_b : Fin m_b → ℝ)
    (r_b : Fin n_b → ℝ) (R : ℝ) (c_b : Fin n_b → ℝ) :
    wimpBlockMatVec ν L ω_b r_b R c_b =
      (wimpCMatrix ν L ω_b R * (wimpTMatrix ν L r_b R)ᵀ) *ᵥ c_b := by
  rw [wimpBlockMatVec_def, Matrix.mulVec_mulVec]

/-- Entrywise expansion `(wimpBlockMatVec ν L ω_b r_b R c_b) j = ∑ k, wimpTruncAt ... * c_b k`. -/
theorem wimpBlockMatVec_eq_sum {m_b n_b : ℕ} (ν : ℤ) (L : ℕ) (ω_b : Fin m_b → ℝ)
    (r_b : Fin n_b → ℝ) (R : ℝ) (c_b : Fin n_b → ℝ) (j : Fin m_b) :
    wimpBlockMatVec ν L ω_b r_b R c_b j =
      ∑ k : Fin n_b, wimpTruncAt ν L (ω_b j) R (r_b k) * c_b k := by
  rw [wimpBlockMatVec_def, Matrix.mulVec, dotProduct]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, wimpCMatrix_apply,
    wimpTMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wimpTruncAt_def, wimpTruncSum_def, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Block matrix-vector error bound using `wimpErrorBound ν.natAbs L (Ω * R)`. -/
theorem wimpBlockMatVec_error_le {m_b n_b : ℕ} (ν : ℤ) (L : ℕ) {Ω R : ℝ}
    (hΩ : 0 < Ω) (hR : 0 < R) (hΩR : Ω * R < 2 * L + 2 + ν.natAbs)
    {ω_b : Fin m_b → ℝ} {r_b : Fin n_b → ℝ}
    (hω : ∀ j, ω_b j ∈ Set.Icc 0 Ω) (hr : ∀ k, r_b k ∈ Set.Icc 0 R)
    (c_b : Fin n_b → ℝ) (j : Fin m_b) :
    |wimpBlockMatVec ν L ω_b r_b R c_b j -
        ∑ k : Fin n_b, Real.besselJ (ν : ℝ) (ω_b j * r_b k) * c_b k| ≤
      wimpErrorBound ν.natAbs L (Ω * R) * ∑ k : Fin n_b, |c_b k| := by
  rw [wimpBlockMatVec_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by rw [abs_sub_comm]; exact lem_wimp ν L hΩ hR hΩR (hω j) (hr k)) (abs_nonneg _)

/-- Block matrix-vector error bound relative to an upper product `z ≥ Ω * R`, valid including
degenerate `Ω = 0` or `R = 0` blocks. -/
theorem wimpBlockMatVec_error_le_of_mul_le {m_b n_b : ℕ} (ν : ℤ) (L : ℕ) {Ω R z : ℝ}
    (hR : 0 ≤ R) (hz0 : 0 < z) (hΩRz : Ω * R ≤ z) (hz_lt : z < 2 * L + 2 + ν.natAbs)
    {ω_b : Fin m_b → ℝ} {r_b : Fin n_b → ℝ}
    (hω : ∀ j, ω_b j ∈ Set.Icc 0 Ω) (hr : ∀ k, r_b k ∈ Set.Icc 0 R)
    (c_b : Fin n_b → ℝ) (j : Fin m_b) :
    |wimpBlockMatVec ν L ω_b r_b R c_b j -
        ∑ k : Fin n_b, Real.besselJ (ν : ℝ) (ω_b j * r_b k) * c_b k| ≤
      wimpErrorBound ν.natAbs L z * ∑ k : Fin n_b, |c_b k| := by
  rw [wimpBlockMatVec_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by rw [abs_sub_comm]; exact lem_wimp_le_of_mul_le ν L hR hz0 hΩRz hz_lt (hω j) (hr k))
    (abs_nonneg _)

/-- Scalar operation count `(L + 1) * (m_b + n_b)` of applying `C *ᵥ (Tᵀ *ᵥ c_b)`. -/
def wimpBlockOps (L m_b n_b : ℕ) : ℕ :=
  L * (m_b + n_b) + (m_b + n_b)

theorem wimpBlockOps_eq (L m_b n_b : ℕ) :
    wimpBlockOps L m_b n_b = (L + 1) * (m_b + n_b) := by
  rw [wimpBlockOps]; ring

theorem wimpBlockOps_le (L m_b n_b : ℕ) :
    wimpBlockOps L m_b n_b ≤ 2 * (L + 1) * (m_b + n_b) := by
  rw [wimpBlockOps_eq]; nlinarith

end

end Papers.arxiv_2411_09583
