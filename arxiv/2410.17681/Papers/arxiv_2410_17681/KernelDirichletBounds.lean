module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.ModifiedFejerDefs
public import Papers.arxiv_2410_17681.BesselRemainder

import Papers.arxiv_2410_17681.ConvexSequences
import Papers.arxiv_2410_17681.BesselZeros
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries

/-!
# Uniform Lower Bounds for Weighted Bessel--Dirichlet Partial Sums

Formalization of Section 5 (`KMbounds.tex`) of Acosta Babb, *A partial converse to the
Riemann--Lebesgue lemma for Bessel--Fourier series of order zero* (`arXiv:2410.17681v1`), proved
under standard Lean axioms.

## Main declarations (`Papers.arxiv_2410_17681`)

* `tildeS`, `tildeS_def`, `remS`, `remS_def`, `rpow_mul_besselDirichletSum_eq`:
  Hankel asymptotic decomposition
  `x^{α+1} S_M^α(x) = √(2 / π) x^{α+1/2} \tilde{S}_M^α(x) + R_M^α(x)`.
* `cosRpowInt`, `cosRpowInt_def`, `sinRpowInt`, `sinRpowInt_def`,
  `sinRpowInt_nonneg`, `exists_le_cosRpowInt`:
  nonnegativity of `∫_0^y sin v v^{α-1/2} dv` and uniform lower boundedness of
  `∫_0^y cos v v^{α-1/2} dv` on `[0, ∞)` for `0 ≤ α < 1 / 2`.
* `exists_le_rpow_mul_tildeS`, `exists_abs_remS_le`,
  `exists_le_rpow_mul_besselDirichletSum`:
  uniform lower bound on `x^{α+1/2} \tilde{S}_M^α(x)`, uniform `L^∞` bound on `R_M^α(x)`, and
  uniform lower bound `-C ≤ x^{α+1} S_M^α(x)` for `0 ≤ α < 1 / 2`, `M : ℕ`, `x ∈ [0, 1]`.

## Source correspondence

* `KMbounds.tex`:
  - Lines 23--36: `tildeS`, `remS`, `rpow_mul_besselDirichletSum_eq`.
  - Lines 38--172:
    `cosRpowInt`, `sinRpowInt`, `sinRpowInt_nonneg`, `exists_le_cosRpowInt`,
    `exists_le_rpow_mul_tildeS`.
  - Lines 174--199: `exists_abs_remS_le`, `exists_le_rpow_mul_besselDirichletSum`.

## Formalization Notes

* In `KMbounds.tex` lines 183--194, the remainder tail estimate inherits the `1 / t` tail typo from
  `\label{eqn:J0err}` (`bg.tex` lines 12--13). Using the repaired `t^{-1/2}` bound
  `exists_abs_besselJRemainder0_le_integral`, the `Ioi 2` integrand is `t^{-(α+3/2)}`, which is
  integrable on `(2, ∞)` for all `0 ≤ α < 1 / 2`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### Hankel asymptotic decomposition of `x^{α+1} S_M^α(x)` -/

/-- Oscillatory Hankel main-term sum
`\tilde{S}_M^α(x) = ∑_{m=1}^M cos(j_m x - π / 4) / j_m^{1/2 - α}`. -/
def tildeS (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, Real.cos (besselJZero m * x - Real.pi / 4) / (besselJZero m) ^ (1 / 2 - α)

/-- Unfolding formula for `Papers.arxiv_2410_17681.tildeS`. -/
theorem tildeS_def (α : ℝ) (M : ℕ) (x : ℝ) :
    tildeS α M x = ∑ m ∈ Finset.Icc 1 M,
      Real.cos (besselJZero m * x - Real.pi / 4) / (besselJZero m) ^ (1 / 2 - α) := by rfl

/-- Hankel remainder sum `R_M^α(x) = ∑_{m=1}^M x^{α+1} j_m^α R(j_m x)`. -/
def remS (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, x ^ (α + 1) * (besselJZero m) ^ α * besselJRemainder0 (besselJZero m * x)

/-- Unfolding formula for `Papers.arxiv_2410_17681.remS`. -/
theorem remS_def (α : ℝ) (M : ℕ) (x : ℝ) :
    remS α M x = ∑ m ∈ Finset.Icc 1 M,
      x ^ (α + 1) * (besselJZero m) ^ α * besselJRemainder0 (besselJZero m * x) := by rfl

/-- Asymptotic decomposition: for `x > 0`,
`x ^ (α + 1) * S_M^α(x) = √(2 / π) * x ^ (α + 1 / 2) * tildeS α M x + remS α M x`. -/
theorem rpow_mul_besselDirichletSum_eq {α : ℝ} (M : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (α + 1) * besselDirichletSum α M x =
      √(2 / π) * x ^ (α + 1 / 2) * tildeS α M x + remS α M x := by
  rw [besselDirichletSum_def, tildeS_def, remS_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hj_pos : 0 < besselJZero m := besselJZero_pos (Finset.mem_Icc.mp hm).1
  have hx_pow : x ^ (α + 1) = x ^ (α + 1 / 2) * √x := by
    rw [sqrt_eq_rpow, ← rpow_add hx]; congr 1; ring
  have hj_pow : (besselJZero m) ^ α / √(besselJZero m) = ((besselJZero m) ^ (1 / 2 - α))⁻¹ := by
    rw [sqrt_eq_rpow, div_eq_mul_inv, ← rpow_neg hj_pos.le, ← rpow_neg hj_pos.le, ← rpow_add hj_pos]
    congr 1; ring
  rw [besselJ_zero_eq_cos_add_remainder, mul_add, mul_add, sqrt_mul hj_pos.le, hx_pow]
  have hmain : (x ^ (α + 1 / 2) * √x) * ((besselJZero m) ^ α *
      (√(2 / π) * cos (besselJZero m * x - π / 4) / (√(besselJZero m) * √x))) =
      √(2 / π) * x ^ (α + 1 / 2) *
        (cos (besselJZero m * x - π / 4) / (besselJZero m) ^ (1 / 2 - α)) := by
    calc _ = √(2 / π) * x ^ (α + 1 / 2) * cos (besselJZero m * x - π / 4) *
          ((besselJZero m) ^ α / √(besselJZero m)) * (√x / √x) := by ring
      _ = _ := by rw [hj_pow, div_self (sqrt_pos.mpr hx).ne', mul_one, div_eq_mul_inv]; ring
  rw [hmain]; ring

/-! ### Fresnel-type trigonometric power integrals `G(y)` and `H(y)` -/

/-- Indefinite cosine power integral `G(y) = ∫_0^y cos v * v^{α - 1/2} dv`. -/
def cosRpowInt (α y : ℝ) : ℝ := ∫ v in (0 : ℝ)..y, Real.cos v * v ^ (α - 1 / 2)

/-- Unfolding formula for `Papers.arxiv_2410_17681.cosRpowInt`. -/
theorem cosRpowInt_def (α y : ℝ) :
    cosRpowInt α y = ∫ v in (0 : ℝ)..y, Real.cos v * v ^ (α - 1 / 2) := by rfl

/-- Indefinite sine power integral `H(y) = ∫_0^y sin v * v^{α - 1/2} dv`. -/
def sinRpowInt (α y : ℝ) : ℝ := ∫ v in (0 : ℝ)..y, Real.sin v * v ^ (α - 1 / 2)

/-- Unfolding formula for `Papers.arxiv_2410_17681.sinRpowInt`. -/
theorem sinRpowInt_def (α y : ℝ) :
    sinRpowInt α y = ∫ v in (0 : ℝ)..y, Real.sin v * v ^ (α - 1 / 2) := by rfl

private lemma intervalIntegrable_cos_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ cos v * v ^ (α - 1 / 2)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1 / 2)).continuousOn_mul
    continuous_cos.continuousOn

private lemma intervalIntegrable_sin_mul_add_rpow {α c a b : ℝ} (hα0 : 0 ≤ α) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (fun w : ℝ ↦ sin w * (w + c) ^ (α - 1 / 2)) volume a b := by
  rcases hc.eq_or_lt with rfl | _
  · simpa using (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < α - 1 / 2)).continuousOn_mul continuous_sin.continuousOn
  · exact (continuous_sin.continuousOn.mul ((continuousOn_id.add continuousOn_const).rpow_const
      fun w hw ↦ Or.inl (by dsimp; linarith [hw.1]))).intervalIntegrable_of_Icc hb

private lemma sin_add_nat_mul_two_pi (w : ℝ) (k : ℕ) :
    sin (w + 2 * (k : ℝ) * π) = sin w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show w + 2 * ((k + 1 : ℕ) : ℝ) * π = (w + 2 * (k : ℝ) * π) + 2 * π by push_cast; ring,
      sin_add_two_pi, ih]

private lemma integral_sin_add_rpow_nonneg_period {α c r : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * π) :
    0 ≤ ∫ w in (0 : ℝ)..r, sin w * (w + c) ^ (α - 1 / 2) := by
  have hint_g := intervalIntegrable_sin_mul_add_rpow hα0 hc le_rfl hr0
  have hint_h : IntervalIntegrable (fun w : ℝ ↦ sin w * (π + c) ^ (α - 1 / 2)) volume 0 r :=
    (continuous_sin.mul continuous_const).intervalIntegrable 0 r
  have heval : 0 ≤ ∫ w in (0 : ℝ)..r, sin w * (π + c) ^ (α - 1 / 2) := by
    rw [intervalIntegral.integral_mul_const, integral_sin, cos_zero]
    exact mul_nonneg (sub_nonneg.mpr (cos_le_one r)) (rpow_nonneg (by positivity) _)
  refine heval.trans (intervalIntegral.integral_mono_on hr0 hint_h hint_g fun w hw ↦ ?_)
  rcases hw.1.eq_or_lt with rfl | _
  · simp
  · rcases le_or_gt w π with hw_le | _
    · exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
        (sin_nonneg_of_nonneg_of_le_pi hw.1 hw_le)
    · have hsin : sin w ≤ 0 := by
        have h1 := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ w - π) (by linarith [hw.2])
        rw [sin_sub_pi w] at h1; linarith
      exact mul_le_mul_of_nonpos_left
        (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) hsin

private lemma integral_sin_add_rpow_nonneg {α c y : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hc : 0 ≤ c) (hy : 0 ≤ y) :
    0 ≤ ∫ w in (0 : ℝ)..y, sin w * (w + c) ^ (α - 1 / 2) := by
  set k : ℕ := Nat.floor (y / (2 * π))
  have hk_le : 2 * (k : ℝ) * π ≤ y := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hy two_pi_pos.le)) two_pi_pos.le
    rw [div_mul_cancel₀ y two_pi_pos.ne'] at h1; linarith
  have hk_lt : y < 2 * ((k : ℝ) + 1) * π := by
    have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (y / (2 * π))) two_pi_pos
    rw [div_mul_cancel₀ y two_pi_pos.ne'] at h1; linarith
  have hshift : ∀ (m : ℕ) (r : ℝ), 0 ≤ r → r ≤ 2 * π →
      0 ≤ ∫ w in (2 * (m : ℝ) * π)..(2 * (m : ℝ) * π + r), sin w * (w + c) ^ (α - 1 / 2) := by
    intro m r hr0 hr2
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun w : ℝ ↦ sin w * (w + c) ^ (α - 1 / 2)) (2 * (m : ℝ) * π) (a := 0) (b := r)
    rw [zero_add, add_comm r (2 * (m : ℝ) * π)] at hcomp
    have hcongr : (∫ u in (0 : ℝ)..r, sin u * (u + (2 * (m : ℝ) * π + c)) ^ (α - 1 / 2)) =
        ∫ u in (0 : ℝ)..r,
          sin (u + 2 * (m : ℝ) * π) * (u + 2 * (m : ℝ) * π + c) ^ (α - 1 / 2) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [sin_add_nat_mul_two_pi]; ring_nf
    rw [← hcomp, ← hcongr]
    exact integral_sin_add_rpow_nonneg_period hα0 hα1 (by positivity) hr0 hr2
  have hper : ∀ m : ℕ, 0 ≤ ∫ w in (0 : ℝ)..(2 * (m : ℝ) * π), sin w * (w + c) ^ (α - 1 / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sin_mul_add_rpow hα0 hc le_rfl (by positivity : 0 ≤ 2 * (m : ℝ) * π))
        (intervalIntegrable_sin_mul_add_rpow hα0 hc (by positivity : 0 ≤ 2 * (m : ℝ) * π)
          (by push_cast; linarith [pi_pos] : 2 * (m : ℝ) * π ≤ 2 * ((m + 1 : ℕ) : ℝ) * π))
      have hs := hshift m (2 * π) two_pi_pos.le le_rfl
      rw [show 2 * (m : ℝ) * π + 2 * π = 2 * ((m + 1 : ℕ) : ℝ) * π by push_cast; ring] at hs
      linarith
  have htail := hshift k (y - 2 * (k : ℝ) * π) (sub_nonneg.mpr hk_le) (by linarith)
  rw [add_sub_cancel] at htail
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_mul_add_rpow hα0 hc le_rfl (by positivity : 0 ≤ 2 * (k : ℝ) * π))
    (intervalIntegrable_sin_mul_add_rpow hα0 hc (by positivity : 0 ≤ 2 * (k : ℝ) * π) hk_le)
  linarith [hper k]

/-- Nonnegativity of `H(y) = ∫_0^y sin v * v^{α - 1/2} dv` for `0 ≤ α < 1/2` and `y ≥ 0`. -/
theorem sinRpowInt_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ sinRpowInt α y := by
  simpa [sinRpowInt_def] using integral_sin_add_rpow_nonneg hα0 hα1 le_rfl hy

/-- Uniform lower bound for `G(y) = ∫_0^y cos v * v^{α - 1/2} dv` on `[0, ∞)` when
`0 ≤ α < 1/2`. -/
theorem exists_le_cosRpowInt {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ y : ℝ, 0 ≤ y → -C ≤ cosRpowInt α y := by
  refine ⟨max 1 (-min 0 (cosRpowInt α (3 * π / 2))), by positivity, fun y hy ↦ ?_⟩
  refine (show -max 1 (-min 0 (cosRpowInt α (3 * π / 2))) ≤
    min 0 (cosRpowInt α (3 * π / 2)) by
      linarith [le_max_right (1 : ℝ) (-min 0 (cosRpowInt α (3 * π / 2)))]).trans ?_
  rw [cosRpowInt_def, cosRpowInt_def]
  rcases le_or_gt y (π / 2) with hy1 | _
  · refine (min_le_left _ _).trans (intervalIntegral.integral_nonneg hy fun v hv ↦ ?_)
    exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hv.1], hv.2.trans hy1⟩)
      (rpow_nonneg hv.1 _)
  · refine (min_le_right _ _).trans ?_
    rcases le_or_gt y (3 * π / 2) with hy2 | _
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cos_mul_rpow hα0 0 y)
        (intervalIntegrable_cos_mul_rpow hα0 y (3 * π / 2))
      have hnonpos : ∫ v in y..(3 * π / 2), cos v * v ^ (α - 1 / 2) ≤ 0 := by
        simpa using intervalIntegral.integral_mono_on hy2
          (intervalIntegrable_cos_mul_rpow hα0 y (3 * π / 2))
          (intervalIntegrable_const (c := (0 : ℝ))) fun v hv ↦ by
            have hcos : cos v ≤ 0 := by
              have h1 := cos_nonneg_of_mem_Icc
                ⟨show -(π / 2) ≤ v - π by linarith [hv.1], show v - π ≤ π / 2 by linarith [hv.2]⟩
              rw [cos_sub_pi] at h1; linarith
            exact mul_nonpos_of_nonpos_of_nonneg hcos (rpow_nonneg (by linarith [hv.1]) _)
      linarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cos_mul_rpow hα0 0 (3 * π / 2))
        (intervalIntegrable_cos_mul_rpow hα0 (3 * π / 2) y)
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun v : ℝ ↦ cos v * v ^ (α - 1 / 2)) (3 * π / 2) (a := 0) (b := y - 3 * π / 2)
      rw [zero_add, sub_add_cancel] at hcomp
      have hcongr : (∫ w in (0 : ℝ)..(y - 3 * π / 2),
          cos (w + 3 * π / 2) * (w + 3 * π / 2) ^ (α - 1 / 2)) =
          ∫ w in (0 : ℝ)..(y - 3 * π / 2), sin w * (w + 3 * π / 2) ^ (α - 1 / 2) :=
        intervalIntegral.integral_congr fun w _ ↦ by
          rw [show w + 3 * π / 2 = (w + π) + π / 2 by ring, cos_add_pi_div_two, sin_add_pi]; ring
      have hnn := integral_sin_add_rpow_nonneg hα0 hα1 (by positivity : 0 ≤ 3 * π / 2)
        (by linarith : 0 ≤ y - 3 * π / 2)
      linarith

/-! ### Uniform lower bound for `x^{α+1/2} \tilde{S}_M^α(x)` -/

private lemma integral_cos_mul_sub_pi_div_four_interval {m : ℕ} {x : ℝ} (hx : 0 < x) :
    ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2), cos (u * x - π / 4) =
      (sin (π * x / 2) / (x / 2)) * cos (besselJZero m * x - π / 4) := by
  have hderiv : ∀ u ∈ uIcc (besselJZero m - π / 2) (besselJZero m + π / 2),
      HasDerivAt (fun t : ℝ ↦ sin (t * x - π / 4) / x) (cos (u * x - π / 4)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * x - π / 4) x u := by
      simpa using ((hasDerivAt_id' u).mul_const x).sub_const (π / 4)
    refine (((hasDerivAt_sin (u * x - π / 4)).comp u h1).div_const x).congr_deriv ?_
    field_simp [hx.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ cos (u * x - π / 4)).intervalIntegrable _ _)]
  have hdiff : ((besselJZero m + π / 2) * x - π / 4 -
      ((besselJZero m - π / 2) * x - π / 4)) / 2 = π * x / 2 := by ring
  have hsum : ((besselJZero m + π / 2) * x - π / 4 +
      ((besselJZero m - π / 2) * x - π / 4)) / 2 = besselJZero m * x - π / 4 := by ring
  rw [← sub_div, sin_sub_sin, hdiff, hsum]
  field_simp [hx.ne']

private lemma pi_div_four_mul_le_besselJZero_sub {m : ℕ} (hm : 1 ≤ m) :
    (π / 4) * (m : ℝ) ≤ besselJZero m - π / 2 := by
  have h1 := pi_mul_sub_pi_div_four_lt_besselJZero hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith [pi_pos]

private lemma intervalIntegrable_cos_sub_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (x a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ cos (u * x - π / 4) * u ^ (α - 1 / 2)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1 / 2)).continuousOn_mul
    (by fun_prop : Continuous fun u : ℝ ↦ cos (u * x - π / 4)).continuousOn

private lemma abs_integral_mvt_diff_le {α : ℝ} (hα1 : α < 1 / 2) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
        cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2))| ≤
      (π * (1 / 2 - α) * (π / 2) * (π / 4) ^ (α - 3 / 2)) * (m : ℝ) ^ (α - 3 / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlo : (π / 4) * (m : ℝ) ≤ besselJZero m - π / 2 := pi_div_four_mul_le_besselJZero_sub hm
  have hlo_pos : 0 < (π / 4) * (m : ℝ) := by positivity
  have hle_ab : besselJZero m - π / 2 ≤ besselJZero m + π / 2 := by linarith [pi_pos]
  let B : ℝ := (1 / 2 - α) * ((π / 4) * (m : ℝ)) ^ (α - 3 / 2) * (π / 2)
  have hint : IntervalIntegrable (fun u : ℝ ↦
      cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2)))
      volume (besselJZero m - π / 2) (besselJZero m + π / 2) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ cos (u * x - π / 4)).continuousOn.mul
      (continuousOn_const.sub (continuousOn_id.rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hu.1])))).intervalIntegrable_of_Icc hle_ab
  refine (intervalIntegral.abs_integral_le_integral_abs hle_ab).trans ?_
  refine (intervalIntegral.integral_mono_on hle_ab hint.abs (intervalIntegrable_const (c := B))
    fun u hu ↦ ?_).trans_eq ?_
  · have huIcc_sub : uIcc (besselJZero m) u ⊆ Icc (besselJZero m - π / 2) (besselJZero m + π / 2) :=
      fun t ht ↦ ⟨(le_min (by linarith [pi_pos]) hu.1).trans ht.1,
        ht.2.trans (max_le (by linarith [pi_pos]) hu.2)⟩
    have hderiv : ∀ t ∈ uIcc (besselJZero m) u,
        HasDerivAt (fun s : ℝ ↦ s ^ (α - 1 / 2)) ((α - 1 / 2) * t ^ (α - 3 / 2)) t := fun t ht ↦ by
      convert hasDerivAt_rpow_const (p := α - 1 / 2)
        (Or.inl (by linarith [(huIcc_sub ht).1] : t ≠ 0)) using 2; ring_nf
    have hcont_d : ContinuousOn (fun t : ℝ ↦ (α - 1 / 2) * t ^ (α - 3 / 2))
        (uIcc (besselJZero m) u) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (by dsimp; linarith [(huIcc_sub ht).1]))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ (α - 1 / 2) * y ^ (α - 3 / 2))
      (C := (1 / 2 - α) * ((π / 4) * (m : ℝ)) ^ (α - 3 / 2)) fun y hy ↦ by
        have hy_ge : (π / 4) * (m : ℝ) ≤ y := by linarith [(huIcc_sub (uIoc_subset_uIcc hy)).1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by linarith : α - 1 / 2 < 0),
          abs_of_nonneg (rpow_nonneg (hlo_pos.trans_le hy_ge).le _)]
        have hrp := rpow_le_rpow_of_nonpos hlo_pos hy_ge (by linarith : α - 3 / 2 ≤ 0)
        linarith [mul_le_mul_of_nonneg_left hrp (by linarith : 0 ≤ 1 / 2 - α)]
    rw [hftc, Real.norm_eq_abs] at hbd
    have hmvt : |u ^ (α - 1 / 2) - (besselJZero m) ^ (α - 1 / 2)| ≤ B :=
      hbd.trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by positivity))
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul (abs_cos_le_one _) hmvt (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · dsimp only [B]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show besselJZero m + π / 2 - (besselJZero m - π / 2) = π by ring,
      mul_rpow (by positivity) hm_pos.le]
    ring

private lemma exists_abs_sum_interval_sub_integral_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M → ∀ x : ℝ,
      |(∑ m ∈ Finset.Icc 1 M, ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
          cos (u * x - π / 4) * u ^ (α - 1 / 2)) -
        ∫ u in (0 : ℝ)..(besselJZero M + π / 2),
          cos (u * x - π / 4) * u ^ (α - 1 / 2)| ≤ C := by
  obtain ⟨C_gap, hC_gap, hgap⟩ := exists_besselJZero_succ_sub_sub_pi_le
  have hs2 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by simp
  have hj1_lo : π / 4 ≤ besselJZero 1 - π / 2 := by
    simpa using pi_div_four_mul_le_besselJZero_sub (m := 1) le_rfl
  have h0j1 : 0 ≤ besselJZero 1 - π / 2 := by linarith [hj1_lo, pi_pos]
  have hα12 : 0 < α + 1 / 2 := by linarith
  refine ⟨(π / 4) ^ (α - 1 / 2) * C_gap * (∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹) +
    (besselJZero 1 - π / 2) ^ (α + 1 / 2) / (α + 1 / 2) + 1, by positivity, fun M hM x ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ cos (u * x - π / 4) * u ^ (α - 1 / 2)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ intervalIntegrable_cos_sub_mul_rpow hα0 x a b
  have hsplit_sum : ∀ N : ℕ, 1 ≤ N →
      ∫ u in (besselJZero 1 - π / 2)..(besselJZero N - π / 2), g u =
        ∑ m ∈ Finset.Icc 1 (N - 1),
          ∫ u in (besselJZero m - π / 2)..(besselJZero (m + 1) - π / 2), g u := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le hN with h1 | _
      · have hN0 : N = 0 := by omega
        subst hN0; simp
      · have hN1 : 1 ≤ N := by omega
        rw [show N + 1 - 1 = N by omega,
          show Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) by
            ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp; omega), ← ih hN1]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hg_int (besselJZero 1 - π / 2) (besselJZero N - π / 2))
          (hg_int (besselJZero N - π / 2) (besselJZero (N + 1) - π / 2))
        linarith
  have hdiff1 :
      (∑ m ∈ Finset.Icc 1 M, ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2), g u) -
        ∫ u in (besselJZero 1 - π / 2)..(besselJZero M + π / 2), g u =
      ∑ m ∈ Finset.Icc 1 (M - 1),
        ∫ u in (besselJZero (m + 1) - π / 2)..(besselJZero m + π / 2), g u := by
    have hadjM := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (besselJZero 1 - π / 2) (besselJZero M - π / 2))
      (hg_int (besselJZero M - π / 2) (besselJZero M + π / 2))
    rw [hsplit_sum M hM] at hadjM
    have hsplit_M : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [← hadjM, hsplit_M, Finset.sum_insert (by simp; omega),
      add_comm (∫ _ in (besselJZero M - π / 2)..(besselJZero M + π / 2), g _),
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (besselJZero m - π / 2) (besselJZero (m + 1) - π / 2))
      (hg_int (besselJZero (m + 1) - π / 2) (besselJZero m + π / 2))
    linarith
  have hterm : ∀ m ∈ Finset.Icc 1 (M - 1),
      |∫ u in (besselJZero (m + 1) - π / 2)..(besselJZero m + π / 2), g u| ≤
        (π / 4) ^ (α - 1 / 2) * C_gap * ((m : ℝ) ^ 2)⁻¹ := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hlen : |(besselJZero m + π / 2) - (besselJZero (m + 1) - π / 2)| ≤
        C_gap * ((m : ℝ) ^ 2)⁻¹ := by
      rw [show (besselJZero m + π / 2) - (besselJZero (m + 1) - π / 2) =
          -((besselJZero (m + 1) - besselJZero m) - π) by ring, abs_neg, ← div_eq_mul_inv]
      exact hgap m hm1
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g) (C := (π / 4) ^ (α - 1 / 2)) fun u hu ↦ by
        have hj1m : besselJZero 1 ≤ besselJZero m := strictMono_besselJZero.monotone hm1
        have hj1m1 : besselJZero 1 ≤ besselJZero (m + 1) :=
          strictMono_besselJZero.monotone (by omega)
        have hu_ge : π / 4 ≤ u := by
          have := (uIoc_subset_uIcc hu).1
          rcases min_cases (besselJZero (m + 1) - π / 2) (besselJZero m + π / 2) with h | h <;>
            linarith [hj1_lo, hj1m, hj1m1, pi_pos]
        rw [Real.norm_eq_abs]; dsimp only [g]
        rw [abs_mul, abs_of_nonneg (rpow_nonneg (by linarith [pi_pos] : 0 ≤ u) _)]
        have hrp := rpow_le_rpow_of_nonpos (div_pos pi_pos (by norm_num)) hu_ge
          (by linarith : α - 1 / 2 ≤ 0)
        exact (mul_le_mul_of_nonneg_right (abs_cos_le_one _)
          (rpow_nonneg (by linarith [pi_pos] : 0 ≤ u) _)).trans (by simpa using hrp)
    rw [Real.norm_eq_abs] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left hlen
      (rpow_nonneg (div_nonneg pi_pos.le (by norm_num)) _)).trans_eq (by ring_nf))
  have hbd1 : |∑ m ∈ Finset.Icc 1 (M - 1),
      ∫ u in (besselJZero (m + 1) - π / 2)..(besselJZero m + π / 2), g u| ≤
      (π / 4) ^ (α - 1 / 2) * C_gap * (∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hs2.sum_le_tsum (Finset.Icc 1 (M - 1)) fun k _ ↦ by positivity) (by positivity)
  have hbd2 : |∫ u in (0 : ℝ)..(besselJZero 1 - π / 2), g u| ≤
      (besselJZero 1 - π / 2) ^ (α + 1 / 2) / (α + 1 / 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs h0j1).trans ?_
    refine (intervalIntegral.integral_mono_on h0j1 (hg_int 0 _).abs
      (intervalIntegral.intervalIntegrable_rpow' (r := α - 1 / 2) (by linarith))
      fun u hu ↦ ?_).trans_eq ?_
    · dsimp only [g]; rw [abs_mul, abs_of_nonneg (rpow_nonneg hu.1 _)]
      exact mul_le_of_le_one_left (rpow_nonneg hu.1 _) (abs_cos_le_one _)
    · rw [integral_rpow (Or.inl (by linarith)),
        show α - 1 / 2 + 1 = α + 1 / 2 by ring, zero_rpow hα12.ne', sub_zero]
  have hadj0 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int 0 (besselJZero 1 - π / 2)) (hg_int (besselJZero 1 - π / 2) (besselJZero M + π / 2))
  have htot :
      (∑ m ∈ Finset.Icc 1 M, ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2), g u) -
        ∫ u in (0 : ℝ)..(besselJZero M + π / 2), g u =
      (∑ m ∈ Finset.Icc 1 (M - 1),
        ∫ u in (besselJZero (m + 1) - π / 2)..(besselJZero m + π / 2), g u) -
      ∫ u in (0 : ℝ)..(besselJZero 1 - π / 2), g u := by linarith
  rw [htot, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

/-- Uniform lower bound on `x^{α+1/2} \tilde{S}_M^α(x)` for `0 ≤ α < 1/2`, `M : ℕ`, and
`x ∈ [0, 1]`. -/
theorem exists_le_rpow_mul_tildeS {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, -C ≤ x ^ (α + 1 / 2) * tildeS α M x := by
  obtain ⟨C_cos, hC_cos, hcos_bd⟩ := exists_le_cosRpowInt hα0 hα1
  obtain ⟨C_over, hC_over, hover_bd⟩ := exists_abs_sum_interval_sub_integral_le hα0 hα1
  have hs_mvt : Summable (fun m : ℕ ↦ (m : ℝ) ^ (α - 3 / 2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let C_mvt : ℝ := (π * (1 / 2 - α) * (π / 2) * (π / 4) ^ (α - 3 / 2)) *
    (∑' m : ℕ, (m : ℝ) ^ (α - 3 / 2))
  have hC_mvt_nn : 0 ≤ C_mvt := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pi_pos.le
    (by linarith)) (by positivity)) (rpow_nonneg (by positivity) _))
    (tsum_nonneg fun m ↦ rpow_nonneg m.cast_nonneg _)
  let C : ℝ := 1 / 2 * (√2 / 2 * C_cos + C_over + C_mvt) + 1
  refine ⟨C, by positivity, fun M x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [tildeS_def, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty,
      mul_zero]
    linarith [show 0 < C by positivity]
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [zero_rpow (by positivity), zero_mul]; linarith [show 0 < C by positivity]
    · have hsin_pos : 0 < sin (π * x / 2) :=
        sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hx.2, pi_pos])
      have hq_le : (x / 2) / sin (π * x / 2) ≤ 1 / 2 := by
        have hm := Real.mul_le_sin (by positivity : 0 ≤ π * x / 2) (by nlinarith [hx.2, pi_pos])
        have hsin_ge : x ≤ sin (π * x / 2) :=
          (show x = 2 / π * (π * x / 2) by field_simp [pi_ne_zero]).trans_le hm
        rw [div_le_iff₀ hsin_pos]; linarith
      have hq_pos : 0 < (x / 2) / sin (π * x / 2) := by positivity
      have hterm : ∀ m ∈ Finset.Icc 1 M,
          cos (besselJZero m * x - π / 4) / (besselJZero m) ^ (1 / 2 - α) =
            ((x / 2) / sin (π * x / 2)) *
              ((∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
                  cos (u * x - π / 4) * u ^ (α - 1 / 2)) +
                ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
                  cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2))) :=
        fun m hm ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hj_pos : 0 < besselJZero m := besselJZero_pos hm1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hjm_lo_pos : 0 < besselJZero m - π / 2 :=
            lt_of_lt_of_le (by positivity) (pi_div_four_mul_le_besselJZero_sub hm1)
          have hint1 := intervalIntegrable_cos_sub_mul_rpow hα0 x
            (besselJZero m - π / 2) (besselJZero m + π / 2)
          have hint2 : IntervalIntegrable (fun u : ℝ ↦
              cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2)))
              volume (besselJZero m - π / 2) (besselJZero m + π / 2) :=
            ((by fun_prop : Continuous fun u : ℝ ↦ cos (u * x - π / 4)).continuousOn.mul
              (continuousOn_const.sub (continuousOn_id.rpow_const fun u hu ↦
                Or.inl (by dsimp; linarith [hu.1, hjm_lo_pos])))).intervalIntegrable_of_Icc
              (by linarith [pi_pos])
          have hsum_int :
              (∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
                  cos (u * x - π / 4) * u ^ (α - 1 / 2)) +
                (∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
                  cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2))) =
                (∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2), cos (u * x - π / 4)) *
                  (besselJZero m) ^ (α - 1 / 2) := by
            rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_mul_const]
            exact intervalIntegral.integral_congr fun u _ ↦ by ring
          have hj_inv : (besselJZero m ^ (1 / 2 - α))⁻¹ = besselJZero m ^ (α - 1 / 2) := by
            rw [← rpow_neg hj_pos.le]; congr 1; ring
          have hcancel : ((x / 2) / sin (π * x / 2)) * (sin (π * x / 2) / (x / 2)) = 1 :=
            (div_mul_div_cancel₀ hsin_pos.ne').trans (div_self (by positivity))
          rw [hsum_int, integral_cos_mul_sub_pi_div_four_interval hx_pos, div_eq_mul_inv, hj_inv,
            ← mul_assoc, ← mul_assoc, hcancel, one_mul]
      have htilde_eq : tildeS α M x = ((x / 2) / sin (π * x / 2)) *
          ((∑ m ∈ Finset.Icc 1 M, ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
              cos (u * x - π / 4) * u ^ (α - 1 / 2)) +
            ∑ m ∈ Finset.Icc 1 M, ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
              cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2))) := by
        rw [tildeS_def, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hmvt_sum : |∑ m ∈ Finset.Icc 1 M,
          ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
            cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2))| ≤ C_mvt := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun m hm ↦
          abs_integral_mvt_diff_le hα1 (Finset.mem_Icc.mp hm).1 x).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hs_mvt.sum_le_tsum (Finset.Icc 1 M) fun k _ ↦ rpow_nonneg k.cast_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg pi_pos.le (by linarith)) (by positivity))
            (rpow_nonneg (by positivity) _))
      set L : ℝ := besselJZero M + π / 2
      have hL_pos : 0 < L := add_pos (besselJZero_pos hM) (by positivity)
      have hchg : ∫ u in (0 : ℝ)..L, cos (u * x - π / 4) * u ^ (α - 1 / 2) =
          x ^ (-(α + 1 / 2)) * (√2 / 2 * (cosRpowInt α (L * x) + sinRpowInt α (L * x))) := by
        have hcomp := intervalIntegral.integral_comp_mul_right
          (fun v : ℝ ↦ cos (v - π / 4) * v ^ (α - 1 / 2)) hx_pos.ne' (a := 0) (b := L)
        rw [zero_mul, smul_eq_mul] at hcomp
        have h1 : ∫ u in (0 : ℝ)..L, cos (u * x - π / 4) * u ^ (α - 1 / 2) =
            x ^ (1 / 2 - α) * ∫ u in (0 : ℝ)..L, cos (u * x - π / 4) * (u * x) ^ (α - 1 / 2) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le hL_pos.le] at hu; rw [mul_rpow hu.1 hx_pos.le]
          have hxp : x ^ (1 / 2 - α) * x ^ (α - 1 / 2) = 1 := by
            rw [← rpow_add hx_pos, show (1 / 2 - α) + (α - 1 / 2) = 0 by ring, rpow_zero]
          linear_combination -cos (u * x - π / 4) * u ^ (α - 1 / 2) * hxp
        have hsplit_cs : ∫ v in (0 : ℝ)..(L * x), cos (v - π / 4) * v ^ (α - 1 / 2) =
            √2 / 2 * (cosRpowInt α (L * x) + sinRpowInt α (L * x)) := by
          rw [cosRpowInt_def, sinRpowInt_def,
            ← intervalIntegral.integral_add (intervalIntegrable_cos_mul_rpow hα0 0 (L * x))
              ((intervalIntegral.intervalIntegrable_rpow'
                (by linarith : -1 < α - 1 / 2)).continuousOn_mul continuous_sin.continuousOn),
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          rw [cos_sub, cos_pi_div_four, sin_pi_div_four]; ring
        have hxp2 : x ^ (1 / 2 - α) * x⁻¹ = x ^ (-(α + 1 / 2)) := by
          rw [← rpow_neg_one, ← rpow_add hx_pos]; congr 1; ring
        rw [h1, hcomp, hsplit_cs, ← mul_assoc, hxp2]
      have hint_L_lo : -(√2 / 2 * C_cos) * x ^ (-(α + 1 / 2)) ≤
          ∫ u in (0 : ℝ)..L, cos (u * x - π / 4) * u ^ (α - 1 / 2) := by
        have hG_bd := hcos_bd (L * x) (mul_nonneg hL_pos.le hx_pos.le)
        have hH_nn := sinRpowInt_nonneg hα0 hα1 (mul_nonneg hL_pos.le hx_pos.le)
        rw [hchg]
        exact (mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg 2] :
          -(√2 / 2 * C_cos) ≤ √2 / 2 * (cosRpowInt α (L * x) + sinRpowInt α (L * x)))
          (rpow_nonneg hx_pos.le _)).trans_eq' (by ring)
      have hbig : -((√2 / 2 * C_cos) * x ^ (-(α + 1 / 2)) + C_over + C_mvt) ≤
          (∑ m ∈ Finset.Icc 1 M, ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
              cos (u * x - π / 4) * u ^ (α - 1 / 2)) +
            ∑ m ∈ Finset.Icc 1 M, ∫ u in (besselJZero m - π / 2)..(besselJZero m + π / 2),
              cos (u * x - π / 4) * ((besselJZero m) ^ (α - 1 / 2) - u ^ (α - 1 / 2)) := by
        linarith [(abs_le.mp (hover_bd M hM x)).1, (abs_le.mp hmvt_sum).1]
      have hprod_q : -(1 / 2 * ((√2 / 2 * C_cos) * x ^ (-(α + 1 / 2)) + C_over + C_mvt)) ≤
          tildeS α M x := by
        rw [htilde_eq]
        have hnn : 0 ≤ (√2 / 2 * C_cos) * x ^ (-(α + 1 / 2)) + C_over + C_mvt := by positivity
        linarith [mul_le_mul_of_nonneg_right hq_le hnn, mul_le_mul_of_nonneg_left hbig hq_pos.le]
      have hx_cancel : x ^ (α + 1 / 2) * x ^ (-(α + 1 / 2)) = 1 := by
        rw [← rpow_add hx_pos, add_neg_cancel, rpow_zero]
      have hfinal := mul_le_mul_of_nonneg_left hprod_q (rpow_nonneg hx_pos.le (α + 1 / 2))
      have heq : x ^ (α + 1 / 2) *
          -(1 / 2 * ((√2 / 2 * C_cos) * x ^ (-(α + 1 / 2)) + C_over + C_mvt)) =
          -(1 / 2 * (√2 / 2 * C_cos + x ^ (α + 1 / 2) * (C_over + C_mvt))) := by
        linear_combination -(1 / 2) * (√2 / 2 * C_cos) * hx_cancel
      rw [heq] at hfinal; dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_right (rpow_le_one hx.1 hx.2 (by positivity) :
        x ^ (α + 1 / 2) ≤ 1) (show 0 ≤ C_over + C_mvt by positivity)]

/-! ### Uniform `L^∞` bound on `R_M^α(x)` and uniform lower bound on `x^{α+1} S_M^α(x)` -/

private lemma sum_Icc_exp_neg_le {u : ℝ} (hu : 0 < u) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, exp (-((m : ℝ) * u)) ≤ 1 / u := by
  have hsum_eq : ∑ m ∈ Finset.Icc 1 M, exp (-((m : ℝ) * u)) =
      exp (-u) * ∑ k ∈ Finset.range M, (exp (-u)) ^ k := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), ih, Finset.sum_range_succ, mul_add, add_comm]
      congr 1; rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [hsum_eq]
  have hr_lt : exp (-u) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  rw [geom_sum_eq hr_lt.ne]
  have h1r : 0 < 1 - exp (-u) := sub_pos.mpr hr_lt
  have hgeom_le : (exp (-u) ^ M - 1) / (exp (-u) - 1) ≤ 1 / (1 - exp (-u)) := by
    rw [show (exp (-u) ^ M - 1) / (exp (-u) - 1) = (1 - exp (-u) ^ M) / (1 - exp (-u)) by
      field_simp [h1r.ne', sub_ne_zero.mpr hr_lt.ne]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (exp_pos (-u)).le M]) h1r.le
  calc exp (-u) * ((exp (-u) ^ M - 1) / (exp (-u) - 1))
      ≤ exp (-u) * (1 / (1 - exp (-u))) := mul_le_mul_of_nonneg_left hgeom_le (exp_pos _).le
    _ = (exp u - 1)⁻¹ := by
        rw [exp_neg]; have hexp_ne : exp u - 1 ≠ 0 := by linarith [Real.add_one_le_exp u]
        field_simp [(exp_pos u).ne', hexp_ne]
    _ ≤ 1 / u := by rw [one_div]; exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])

private lemma sum_rpow_mul_exp_neg_le {α C_j x t : ℝ} (hα0 : 0 ≤ α) (hC_j : 0 < C_j)
    (hj_bd : ∀ m : ℕ, 1 ≤ m → besselJZero m ≤ C_j * (m : ℝ)) (hx : 0 < x) (ht : 0 < t)
    (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, x ^ (α + 1) * (besselJZero m) ^ α * exp (-(besselJZero m * x) * t) ≤
      (C_j ^ α * (if α = 0 then (1 : ℝ) else (α / Real.exp 1) ^ α) * 2 ^ α * 2) *
        t⁻¹ * t ^ (-α) := by
  let A : ℝ := if α = 0 then (1 : ℝ) else (α / Real.exp 1) ^ α
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      x ^ (α + 1) * (besselJZero m) ^ α * exp (-(besselJZero m * x) * t) ≤
        (C_j ^ α * A * 2 ^ α) * (x * exp (-((m : ℝ) * (x * t / 2)))) * t ^ (-α) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
    have hj_pow : (besselJZero m) ^ α ≤ C_j ^ α * (m : ℝ) ^ α := by
      rw [← mul_rpow hC_j.le hm_nn]
      exact rpow_le_rpow (besselJZero_pos hm1).le (hj_bd m hm1) hα0
    have hexp_le : exp (-(besselJZero m * x) * t) ≤
        exp (-((m : ℝ) * (x * t / 2))) * exp (-((m : ℝ) * (x * t / 2))) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by have := (natCast_lt_besselJZero hm1).le; nlinarith [mul_pos hx ht])
    have hm_exp' : (m : ℝ) ^ α * exp (-((m : ℝ) * (x * t / 2))) ≤ A * (x * t / 2) ^ (-α) := by
      simpa only [neg_mul] using
        rpow_mul_exp_neg_le_nonneg hα0 (show 0 < x * t / 2 by positivity) hm_nn
    have hu_pow : (x * t / 2) ^ (-α) = 2 ^ α * x ^ (-α) * t ^ (-α) := by
      rw [show x * t / 2 = 2⁻¹ * (x * t) by ring, mul_rpow (by positivity) (mul_pos hx ht).le,
        mul_rpow hx.le ht.le, inv_rpow zero_le_two, rpow_neg zero_le_two, inv_inv]; ring
    have hx_comb : x ^ (α + 1) * x ^ (-α) = x := by
      rw [← rpow_add hx, show α + 1 + -α = 1 by ring, rpow_one]
    calc x ^ (α + 1) * (besselJZero m) ^ α * exp (-(besselJZero m * x) * t)
        ≤ x ^ (α + 1) * (C_j ^ α * (m : ℝ) ^ α) *
            (exp (-((m : ℝ) * (x * t / 2))) * exp (-((m : ℝ) * (x * t / 2)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj_pow (rpow_nonneg hx.le _))
            hexp_le (exp_pos _).le (by positivity)
      _ = x ^ (α + 1) * C_j ^ α * ((m : ℝ) ^ α * exp (-((m : ℝ) * (x * t / 2)))) *
            exp (-((m : ℝ) * (x * t / 2))) := by ring
      _ ≤ x ^ (α + 1) * C_j ^ α * (A * (x * t / 2) ^ (-α)) * exp (-((m : ℝ) * (x * t / 2))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm_exp' (by positivity)) (exp_pos _).le
      _ = (C_j ^ α * A * 2 ^ α) * (x * exp (-((m : ℝ) * (x * t / 2)))) * t ^ (-α) := by
          rw [hu_pow]; linear_combination (C_j ^ α * A * exp (-((m : ℝ) * (x * t / 2))) *
            (2 ^ α * t ^ (-α))) * hx_comb
  have hsum : ∑ m ∈ Finset.Icc 1 M,
      x ^ (α + 1) * (besselJZero m) ^ α * exp (-(besselJZero m * x) * t) ≤
      (C_j ^ α * A * 2 ^ α) * (x * ∑ m ∈ Finset.Icc 1 M, exp (-((m : ℝ) * (x * t / 2)))) *
        t ^ (-α) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hgeom : x * ∑ m ∈ Finset.Icc 1 M, exp (-((m : ℝ) * (x * t / 2))) ≤ 2 * t⁻¹ := by
    calc x * ∑ m ∈ Finset.Icc 1 M, exp (-((m : ℝ) * (x * t / 2)))
        ≤ x * (1 / (x * t / 2)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_le (by positivity) M) hx.le
      _ = 2 * t⁻¹ := by field_simp [hx.ne', ht.ne']
  exact hsum.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity))
    (rpow_nonneg ht.le _)).trans_eq (by ring))

/-- Uniform `L^∞` bound on the Hankel remainder sum `R_M^α(x)` (`KMbounds.tex` lines 174--199),
repaired with the `t^{-1/2}` Laplace tail from `exists_abs_besselJRemainder0_le_integral`. -/
theorem exists_abs_remS_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |remS α M x| ≤ C := by
  obtain ⟨C_r, hC_r, hrem_bd⟩ := exists_abs_besselJRemainder0_le_integral
  obtain ⟨C_j, hC_j, hj_bd⟩ := besselJZero_le_mul
  let A : ℝ := if α = 0 then (1 : ℝ) else (α / Real.exp 1) ^ α
  let K : ℝ := C_j ^ α * A * 2 ^ α * 2
  have hK_nn : 0 ≤ K := by dsimp [K, A]; split_ifs <;> positivity
  let I1 : ℝ := ∫ t in (0 : ℝ)..2, t ^ (-(α + 1 / 2))
  let I2 : ℝ := ∫ t in Ioi (2 : ℝ), t ^ (-(α + 3 / 2))
  have hI1_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(α + 1 / 2))) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hI2_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(α + 3 / 2))) (Ioi 2) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) two_pos
  have hI_nn : 0 ≤ I1 + I2 := add_nonneg
    (intervalIntegral.integral_nonneg (by norm_num) fun _ ht ↦ rpow_nonneg ht.1 _)
    (setIntegral_nonneg measurableSet_Ioi fun _ (ht : 2 < _) ↦ rpow_nonneg (by linarith) _)
  refine ⟨C_r * K * (I1 + I2) + 1, by positivity, fun M x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | _
  · rw [remS_def, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, abs_zero]
    positivity
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [show remS α M 0 = 0 from by
        rw [remS_def]; exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [zero_rpow (by positivity), zero_mul, zero_mul], abs_zero]; positivity
    · let F : ℕ → ℝ → ℝ := fun m t ↦
        x ^ (α + 1) * (besselJZero m) ^ α * exp (-(besselJZero m * x) * t)
      have htri : |remS α M x| ≤ ∑ m ∈ Finset.Icc 1 M,
          x ^ (α + 1) * (besselJZero m) ^ α * |besselJRemainder0 (besselJZero m * x)| := by
        rw [remS_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg hx_pos.le _),
          abs_of_nonneg (rpow_nonneg (besselJZero_pos (Finset.mem_Icc.mp hm).1).le _)]
      have hint1_m : ∀ m ∈ Finset.Icc 1 M,
          IntervalIntegrable (fun t : ℝ ↦ F m t * sqrt t) volume 0 2 := fun m _ ↦
        (by dsimp [F]; fun_prop : Continuous fun t : ℝ ↦ F m t * sqrt t).intervalIntegrable 0 2
      have hint2_m : ∀ m ∈ Finset.Icc 1 M,
          IntegrableOn (fun t : ℝ ↦ F m t / sqrt t) (Ioi 2) := fun m hm ↦ by
        dsimp only [F]; simp_rw [mul_div_assoc]
        have hrx : 0 < besselJZero m * x :=
          mul_pos (besselJZero_pos (Finset.mem_Icc.mp hm).1) hx_pos
        have hcont : ContinuousOn (fun t : ℝ ↦ exp (-(besselJZero m * x) * t) / sqrt t) (Ioi 2) :=
          (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
            continuous_sqrt.continuousOn fun t (ht : 2 < t) ↦ (sqrt_pos.mpr (by linarith)).ne'
        refine (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrx) 2).div_const (sqrt 2)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioi) ?_).const_mul _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (exp_pos _),
          abs_of_pos (sqrt_pos.mpr (by linarith))]
        exact div_le_div_of_nonneg_left (exp_pos _).le (sqrt_pos.mpr two_pos) (sqrt_le_sqrt ht.le)
      have hterm_sum :
          ∑ m ∈ Finset.Icc 1 M,
            x ^ (α + 1) * (besselJZero m) ^ α * |besselJRemainder0 (besselJZero m * x)| ≤
          C_r * ((∫ t in (0 : ℝ)..2, ∑ m ∈ Finset.Icc 1 M, F m t * sqrt t) +
            ∫ t in Ioi (2 : ℝ), ∑ m ∈ Finset.Icc 1 M, F m t / sqrt t) := by
        have h1 : ∀ m ∈ Finset.Icc 1 M,
            x ^ (α + 1) * (besselJZero m) ^ α * |besselJRemainder0 (besselJZero m * x)| ≤
              C_r * ((∫ t in (0 : ℝ)..2, F m t * sqrt t) +
                ∫ t in Ioi (2 : ℝ), F m t / sqrt t) := fun m hm ↦ by
          dsimp only [F]
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hbd := hrem_bd (besselJZero m * x) (mul_pos (besselJZero_pos hm1) hx_pos)
          have hnn : 0 ≤ x ^ (α + 1) * (besselJZero m) ^ α :=
            mul_nonneg (rpow_nonneg hx_pos.le _) (rpow_nonneg (besselJZero_pos hm1).le _)
          calc _ ≤ C_r * (x ^ (α + 1) * (besselJZero m) ^ α *
                  (∫ t in (0 : ℝ)..2, exp (-(besselJZero m * x) * t) * sqrt t) +
                  x ^ (α + 1) * (besselJZero m) ^ α *
                  (∫ t in Ioi (2 : ℝ), exp (-(besselJZero m * x) * t) / sqrt t)) :=
                (mul_le_mul_of_nonneg_left hbd hnn).trans_eq (by ring)
            _ = _ := by
                simp_rw [← intervalIntegral.integral_const_mul, ← integral_const_mul,
                  ← mul_assoc, mul_div_assoc]
        refine (Finset.sum_le_sum h1).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum hint1_m,
          ← MeasureTheory.integral_finsetSum (Finset.Icc 1 M) hint2_m]
      have hI1_bd : (∫ t in (0 : ℝ)..2, ∑ m ∈ Finset.Icc 1 M, F m t * sqrt t) ≤ K * I1 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((IntervalIntegrable.sum _ hint1_m).congr fun t _ ↦ by simp)
          (hI1_int.const_mul K) fun t ht ↦ ?_
        rcases ht.1.eq_or_lt with rfl | ht0
        · simp only [sqrt_zero, mul_zero, Finset.sum_const_zero]
          exact mul_nonneg hK_nn (rpow_nonneg le_rfl _)
        · have hmul := mul_le_mul_of_nonneg_right
            (sum_rpow_mul_exp_neg_le hα0 hC_j hj_bd hx_pos ht0 M) (sqrt_nonneg t)
          have ht_pow : t⁻¹ * t ^ (-α) * sqrt t = t ^ (-(α + 1 / 2)) := by
            rw [← rpow_neg_one, sqrt_eq_rpow, ← rpow_add ht0, ← rpow_add ht0]; congr 1; ring
          rw [← Finset.sum_mul]; exact hmul.trans_eq (by
            calc _ = K * (t⁻¹ * t ^ (-α) * sqrt t) := by dsimp [K]; ring
              _ = K * t ^ (-(α + 1 / 2)) := by rw [ht_pow])
      have hI2_bd : (∫ t in Ioi (2 : ℝ), ∑ m ∈ Finset.Icc 1 M, F m t / sqrt t) ≤ K * I2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (MeasureTheory.integrable_finsetSum _ hint2_m)
          (hI2_int.const_mul K) measurableSet_Ioi fun t (ht : 2 < t) ↦ ?_
        have ht0 : 0 < t := by linarith
        have hdiv := div_le_div_of_nonneg_right
          (sum_rpow_mul_exp_neg_le hα0 hC_j hj_bd hx_pos ht0 M) (sqrt_nonneg t)
        have ht_pow : t⁻¹ * t ^ (-α) / sqrt t = t ^ (-(α + 3 / 2)) := by
          rw [div_eq_mul_inv, sqrt_eq_rpow, ← rpow_neg ht0.le, ← rpow_neg_one,
            ← rpow_add ht0, ← rpow_add ht0]; congr 1; ring
        rw [← Finset.sum_div]; exact hdiv.trans_eq (by
          calc _ = K * (t⁻¹ * t ^ (-α) / sqrt t) := by dsimp [K]; ring
            _ = K * t ^ (-(α + 3 / 2)) := by rw [ht_pow])
      exact (htri.trans (hterm_sum.trans (mul_le_mul_of_nonneg_left (add_le_add hI1_bd hI2_bd)
        hC_r.le))).trans (by linarith)

/-- Uniform lower bound on `x ^ (α + 1) * S_M^α(x)` for `0 ≤ α < 1 / 2`, `M : ℕ`, and
`x ∈ [0, 1]` (`KMbounds.tex`, Section 5). -/
theorem exists_le_rpow_mul_besselDirichletSum {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ M : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, -C ≤ x ^ (α + 1) * besselDirichletSum α M x := by
  obtain ⟨C₁, _, htilde⟩ := exists_le_rpow_mul_tildeS hα0 hα1
  obtain ⟨C₂, _, hrem⟩ := exists_abs_remS_le hα0 hα1
  refine ⟨√(2 / π) * C₁ + C₂, by positivity, fun M x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [zero_rpow (by positivity), zero_mul]; linarith [show 0 < √(2 / π) * C₁ + C₂ by positivity]
  · rw [rpow_mul_besselDirichletSum_eq M hx_pos]
    linarith [mul_le_mul_of_nonneg_left (htilde M x hx) (sqrt_nonneg (2 / π)),
      (abs_le.mp (hrem M x hx)).1]

end Papers.arxiv_2410_17681

end
