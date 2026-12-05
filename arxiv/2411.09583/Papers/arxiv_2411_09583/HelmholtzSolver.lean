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

public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselZero

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier–Bessel Orthogonality and Unit-Disk Dirichlet Helmholtz Solver

This module formalizes radial Lommel and 2D polar orthogonality of the Fourier–Bessel modes
`J_ℓ(j_{|ℓ|, j} r) e^{i ℓ θ}` on `[0, 1] × [0, 2π]`, repaired coefficient extraction with the
`(π J_{|ℓ| + 1}(j_{|ℓ|, j})²)⁻¹` normalization (together with a counterexample to the missing
`1 / (2 π)` factor in `eq:FB-coef`), smooth `C^∞` complex Fourier–Bessel eigenmodes on `ℝ²`,
Laplacian eigenvalue identities, homogeneous Dirichlet boundary values, and the diagonal
spectral Helmholtz solver on `TauCeti.PDE.openUnitDisk`, all proved under standard Lean axioms.

## Source correspondence

* `src/results.tex` Section 5.3 (lines 278–376: `eq:helmholtz`, `eq:FB-coef` and its repaired
  `1 / (2 π)` prefactor, and the diagonal unit-disk Dirichlet Helmholtz solver) of
  `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

open MeasureTheory Real Complex
open scoped InnerProductSpace Laplacian

public section

/-! ## Fourier–Bessel Orthogonality and Unit-Disk Dirichlet Helmholtz Solver -/

/-- At every positive zero `j_{ℓ, j}` of `J_ℓ`, the adjacent Bessel function satisfies
`J_{ℓ + 1}(j_{ℓ, j}) ≠ 0`. -/
theorem besselJ_succ_besselJNatZero_ne_zero (ℓ : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Real.besselJ ((ℓ : ℝ) + 1) (Real.besselJNatZero ℓ j) ≠ 0 := by
  have hpos : 0 < Real.besselJNatZero ℓ j := Real.besselJNatZero_pos ℓ hj
  have hzero : Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ j) = 0 :=
    Real.besselJ_besselJNatZero ℓ hj
  have hderiv : deriv (Real.besselJ (ℓ : ℝ)) (Real.besselJNatZero ℓ j) =
      -Real.besselJ ((ℓ : ℝ) + 1) (Real.besselJNatZero ℓ j) := by
    have hd := Real.deriv_besselJ_int (ℓ : ℤ) hpos.ne'
    simp only [Int.cast_natCast] at hd
    rw [hd, hzero, mul_zero, zero_sub]
  have hne : deriv (Real.besselJ (ℓ : ℝ)) (Real.besselJNatZero ℓ j) ≠ 0 :=
    Real.deriv_besselJ_besselJNatZero_ne_zero ℓ hj
  rw [hderiv] at hne
  exact neg_ne_zero.mp hne

/-- Squared normalization identity `J_{ℓ + 1}(j_{|ℓ|, j})² = J_{|ℓ| + 1}(j_{|ℓ|, j})²` valid
for every integer order `ℓ : ℤ` and every `j ≥ 1`. -/
theorem besselJ_int_succ_sq_besselJNatZero (ℓ : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    Real.besselJ ((ℓ : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) ^ 2 =
      Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) ^ 2 := by
  by_cases hℓ : 0 ≤ ℓ
  · have hcast : (ℓ : ℝ) = (ℓ.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hℓ]
    rw [hcast]
  · push Not at hℓ
    set n : ℕ := ℓ.natAbs
    have hn1 : 1 ≤ n := by omega
    have hℓ_eq : ℓ = -(n : ℤ) := by omega
    set a : ℝ := Real.besselJNatZero n j
    have ha_pos : 0 < a := Real.besselJNatZero_pos n hj
    have hzero : Real.besselJ (n : ℝ) a = 0 := Real.besselJ_besselJNatZero n hj
    have hrec := Real.two_mul_self_mul_besselJ (n : ℝ) a
    rw [hzero, mul_zero] at hrec
    have hprev : Real.besselJ ((n : ℝ) - 1) a = -Real.besselJ ((n : ℝ) + 1) a := by
      have hmul : a * (Real.besselJ ((n : ℝ) - 1) a + Real.besselJ ((n : ℝ) + 1) a) = 0 := by
        linarith
      have hsum : Real.besselJ ((n : ℝ) - 1) a + Real.besselJ ((n : ℝ) + 1) a = 0 :=
        (mul_eq_zero.mp hmul).resolve_left ha_pos.ne'
      linarith
    have hneg : Real.besselJ ((ℓ : ℝ) + 1) a =
        (-1 : ℝ) ^ (n - 1 : ℕ) * Real.besselJ ((n : ℝ) - 1) a := by
      have hstep := Real.besselJ_neg_int ((n - 1 : ℕ) : ℤ) a
      have hlhs : ((-((n - 1 : ℕ) : ℤ) : ℤ) : ℝ) = (ℓ : ℝ) + 1 := by
        rw [hℓ_eq]
        push_cast [Nat.cast_sub hn1]
        ring
      have hrhs : (((n - 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) - 1 := by
        push_cast [Nat.cast_sub hn1]
        rfl
      rw [hlhs, hrhs] at hstep
      simpa using hstep
    rw [hneg, hprev, mul_pow, neg_sq, ← pow_mul, mul_comm (n - 1) 2, pow_mul]
    norm_num

private lemma besselJ_natCast_zero_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.besselJ (ℓ : ℝ) 0 = 0 := by
  rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced]
  simp [zero_div, zero_pow (by omega : ℓ ≠ 0)]

/-- Radial Lommel orthogonality of Bessel functions on `[0, 1]` for all natural orders `ℓ : ℕ`
and positive zero indices `j, k ≥ 1`. -/
theorem integral_mul_besselJ_besselJNatZero (ℓ : ℕ) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ r in (0 : ℝ)..1,
        r * Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ j * r) *
          Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ k * r) =
      if j = k then
        (1 / 2 : ℝ) * Real.besselJ ((ℓ : ℝ) + 1) (Real.besselJNatZero ℓ j) ^ 2
      else 0 := by
  set a : ℝ := Real.besselJNatZero ℓ j
  set b : ℝ := Real.besselJNatZero ℓ k
  have ha_pos : 0 < a := Real.besselJNatZero_pos ℓ hj
  have hb_pos : 0 < b := Real.besselJNatZero_pos ℓ hk
  have ha_zero : Real.besselJ (ℓ : ℝ) a = 0 := Real.besselJ_besselJNatZero ℓ hj
  have hb_zero : Real.besselJ (ℓ : ℝ) b = 0 := Real.besselJ_besselJNatZero ℓ hk
  have hJ_cont : Continuous (Real.besselJ (ℓ : ℝ)) := by
    simpa using Real.continuous_besselJ_int (ℓ : ℤ)
  have hu_cont : Continuous (fun y : ℝ ↦ Real.besselJ (ℓ : ℝ) (a * y)) :=
    hJ_cont.comp (continuous_const.mul continuous_id)
  have hv_cont : Continuous (fun y : ℝ ↦ Real.besselJ (ℓ : ℝ) (b * y)) :=
    hJ_cont.comp (continuous_const.mul continuous_id)
  have hdu_cont : Continuous (deriv (fun y : ℝ ↦ Real.besselJ (ℓ : ℝ) (a * y))) := by
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : ℝ ↦ Real.besselJ (ℓ : ℝ) (a * y)) :=
      (by simpa using Real.contDiff_besselJ_int (ℓ : ℤ) :
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Real.besselJ (ℓ : ℝ))).comp
          (contDiff_const.mul contDiff_id)
    exact hcd.continuous_deriv (by norm_num)
  have hdv_cont : Continuous (deriv (fun y : ℝ ↦ Real.besselJ (ℓ : ℝ) (b * y))) := by
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : ℝ ↦ Real.besselJ (ℓ : ℝ) (b * y)) :=
      (by simpa using Real.contDiff_besselJ_int (ℓ : ℤ) :
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Real.besselJ (ℓ : ℝ))).comp
          (contDiff_const.mul contDiff_id)
    exact hcd.continuous_deriv (by norm_num)
  split_ifs with hjk
  · subst hjk
    let u : ℝ → ℝ := fun y ↦ Real.besselJ (ℓ : ℝ) (a * y)
    let G : ℝ → ℝ := fun y ↦
      (1 / 2 : ℝ) * ((y * deriv u y) ^ 2 + (a ^ 2 * y ^ 2 - (ℓ : ℝ) ^ 2) * (u y) ^ 2)
    have hG_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (a ^ 2 * (r * u r * u r)) r := by
      intro r _
      have hu : HasDerivAt u (deriv u r) r := by
        have h1 := Real.hasDerivAt_besselJ_natCast_mul ℓ a r
        rw [show deriv u r = a * deriv (Real.besselJ (ℓ : ℝ)) (a * r) from h1.deriv]
        exact h1
      have hdu : HasDerivAt (deriv u) (a ^ 2 * deriv (deriv (Real.besselJ (ℓ : ℝ))) (a * r)) r :=
        Real.hasDerivAt_deriv_besselJ_natCast_mul ℓ a r
      have h1 : HasDerivAt (fun y ↦ y * deriv u y)
          (1 * deriv u r + r * (a ^ 2 * deriv (deriv (Real.besselJ (ℓ : ℝ))) (a * r))) r :=
        (hasDerivAt_id' r).mul hdu
      have h2 := h1.pow 2
      have h3 : HasDerivAt (fun y ↦ a ^ 2 * y ^ 2 - (ℓ : ℝ) ^ 2) (a ^ 2 * (2 * r ^ 1)) r := by
        simpa using ((hasDerivAt_pow 2 r).const_mul (a ^ 2)).sub_const ((ℓ : ℝ) ^ 2)
      have h4 := h3.mul (hu.pow 2)
      have h5 := (h2.add h4).const_mul (1 / 2 : ℝ)
      refine h5.congr_deriv ?_
      have hdu_eq : deriv u r = a * deriv (Real.besselJ (ℓ : ℝ)) (a * r) :=
        (Real.hasDerivAt_besselJ_natCast_mul ℓ a r).deriv
      have hode := Real.sq_mul_deriv_deriv_besselJ_int_add (ℓ : ℤ) (a * r)
      simp only [Int.cast_natCast] at hode
      rw [hdu_eq]
      dsimp only [u]
      simp only [Pi.pow_apply]
      linear_combination (a * deriv (Real.besselJ (ℓ : ℝ)) (a * r)) * hode
    have hint : IntervalIntegrable (fun r : ℝ ↦ a ^ 2 * (r * u r * u r)) volume 0 1 :=
      (continuous_const.mul ((continuous_id.mul hu_cont).mul hu_cont)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have hG0 : G 0 = 0 := by
      dsimp only [G, u]
      rw [mul_zero]
      by_cases hℓ : ℓ = 0
      · subst hℓ; norm_num
      · rw [besselJ_natCast_zero_of_pos (by omega : 1 ≤ ℓ)]
        norm_num
    have hG1 : G 1 = (1 / 2 : ℝ) * a ^ 2 * Real.besselJ ((ℓ : ℝ) + 1) a ^ 2 := by
      have hdu1 : deriv u 1 = a * deriv (Real.besselJ (ℓ : ℝ)) a := by
        simpa [mul_one] using (Real.hasDerivAt_besselJ_natCast_mul ℓ a 1).deriv
      have hdJ : deriv (Real.besselJ (ℓ : ℝ)) a = -Real.besselJ ((ℓ : ℝ) + 1) a := by
        have hd := Real.deriv_besselJ_int (ℓ : ℤ) ha_pos.ne'
        simp only [Int.cast_natCast] at hd
        rw [hd, ha_zero, mul_zero, zero_sub]
      dsimp only [G, u]
      rw [mul_one, hdu1, hdJ, ha_zero]
      ring
    rw [hG1, hG0, sub_zero] at hftc
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
    have hres : a ^ 2 * ∫ r in (0 : ℝ)..1, r * u r * u r =
        a ^ 2 * ((1 / 2 : ℝ) * Real.besselJ ((ℓ : ℝ) + 1) a ^ 2) := by
      linarith
    exact mul_left_cancel₀ ha2 hres
  · have hab : a ≠ b := fun h ↦ hjk ((Real.strictMono_besselJNatZero ℓ).injective h)
    have hba2 : b ^ 2 - a ^ 2 ≠ 0 := by
      have hsum : 0 < b + a := add_pos hb_pos ha_pos
      have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]
      exact mul_ne_zero hsub hsum.ne'
    let u : ℝ → ℝ := fun y ↦ Real.besselJ (ℓ : ℝ) (a * y)
    let v : ℝ → ℝ := fun y ↦ Real.besselJ (ℓ : ℝ) (b * y)
    let W : ℝ → ℝ := fun y ↦ y * (deriv u y * v y - u y * deriv v y)
    have hW_cont : ContinuousOn W (Set.Icc 0 1) :=
      (continuous_id.mul ((hdu_cont.mul hv_cont).sub (hu_cont.mul hdv_cont))).continuousOn
    have hW_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt W ((b ^ 2 - a ^ 2) * (r * u r * v r)) r := by
      intro r hr
      have hr0 : r ≠ 0 := hr.1.ne'
      have hu : HasDerivAt u (deriv u r) r := by
        have h1 := Real.hasDerivAt_besselJ_natCast_mul ℓ a r
        rw [show deriv u r = a * deriv (Real.besselJ (ℓ : ℝ)) (a * r) from h1.deriv]
        exact h1
      have hv : HasDerivAt v (deriv v r) r := by
        have h1 := Real.hasDerivAt_besselJ_natCast_mul ℓ b r
        rw [show deriv v r = b * deriv (Real.besselJ (ℓ : ℝ)) (b * r) from h1.deriv]
        exact h1
      have hdu : HasDerivAt (deriv u) (a ^ 2 * deriv (deriv (Real.besselJ (ℓ : ℝ))) (a * r)) r :=
        Real.hasDerivAt_deriv_besselJ_natCast_mul ℓ a r
      have hdv : HasDerivAt (deriv v) (b ^ 2 * deriv (deriv (Real.besselJ (ℓ : ℝ))) (b * r)) r :=
        Real.hasDerivAt_deriv_besselJ_natCast_mul ℓ b r
      have hW' := (hasDerivAt_id' r).mul ((hdu.mul hv).sub (hu.mul hdv))
      refine hW'.congr_deriv ?_
      have hdu_eq : deriv u r = a * deriv (Real.besselJ (ℓ : ℝ)) (a * r) :=
        (Real.hasDerivAt_besselJ_natCast_mul ℓ a r).deriv
      have hdv_eq : deriv v r = b * deriv (Real.besselJ (ℓ : ℝ)) (b * r) :=
        (Real.hasDerivAt_besselJ_natCast_mul ℓ b r).deriv
      have hode_a := Real.sq_mul_deriv_deriv_besselJ_int_add (ℓ : ℤ) (a * r)
      have hode_b := Real.sq_mul_deriv_deriv_besselJ_int_add (ℓ : ℤ) (b * r)
      simp only [Int.cast_natCast] at hode_a hode_b
      apply mul_left_cancel₀ hr0
      dsimp only [u, v]
      simp only [Pi.mul_apply, Pi.sub_apply]
      rw [hdu_eq, hdv_eq]
      linear_combination v r * hode_a - u r * hode_b
    have hint : IntervalIntegrable (fun r : ℝ ↦ (b ^ 2 - a ^ 2) * (r * u r * v r)) volume 0 1 :=
      (continuous_const.mul ((continuous_id.mul hu_cont).mul hv_cont)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hW_cont hW_deriv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have hW0 : W 0 = 0 := by simp [W]
    have hW1 : W 1 = 0 := by
      dsimp only [W, u, v]
      simp only [mul_one, ha_zero, hb_zero]
      ring
    rw [hW1, hW0, sub_zero] at hftc
    exact (mul_eq_zero.mp hftc).resolve_left hba2

/-- Extension of radial Bessel orthogonality on `[0, 1]` to all integer orders `ℓ : ℤ`. -/
theorem integral_mul_besselJ_int_besselJNatZero (ℓ : ℤ) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ r in (0 : ℝ)..1,
        r * Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) *
          Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs k * r) =
      if j = k then
        (1 / 2 : ℝ) * Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) ^ 2
      else 0 := by
  have hcongr : ∀ r : ℝ,
      r * Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) *
          Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs k * r) =
        r * Real.besselJ (ℓ.natAbs : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) *
          Real.besselJ (ℓ.natAbs : ℝ) (Real.besselJNatZero ℓ.natAbs k * r) := by
    intro r
    by_cases hℓ : 0 ≤ ℓ
    · have hc : (ℓ : ℝ) = (ℓ.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hℓ]
      rw [hc]
    · push Not at hℓ
      have hℓ_eq : ℓ = -(ℓ.natAbs : ℤ) := by omega
      have h1 := Real.besselJ_neg_int (ℓ.natAbs : ℤ) (Real.besselJNatZero ℓ.natAbs j * r)
      have h2 := Real.besselJ_neg_int (ℓ.natAbs : ℤ) (Real.besselJNatZero ℓ.natAbs k * r)
      have hcast : (ℓ : ℝ) = -(ℓ.natAbs : ℝ) := by
        conv_lhs => rw [hℓ_eq]
        simp only [Int.cast_neg, Int.cast_natCast]
      rw [show ((-(ℓ.natAbs : ℤ) : ℤ) : ℝ) = -(ℓ.natAbs : ℝ) by
        simp only [Int.cast_neg, Int.cast_natCast]] at h1 h2
      rw [hcast, h1, h2]
      simp only [Int.cast_natCast, zpow_natCast]
      have hsq : ((-1 : ℝ) ^ ℓ.natAbs) * ((-1 : ℝ) ^ ℓ.natAbs) = 1 := by
        rw [← sq, ← pow_mul, mul_comm ℓ.natAbs 2, pow_mul]
        norm_num
      linear_combination
        (r * Real.besselJ (ℓ.natAbs : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) *
          Real.besselJ (ℓ.natAbs : ℝ) (Real.besselJNatZero ℓ.natAbs k * r)) * hsq
  simp_rw [hcongr]
  exact integral_mul_besselJ_besselJNatZero ℓ.natAbs hj hk

private lemma integral_exp_I_int_zero_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hmC : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) /
          (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ))
          (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * (m : ℂ))
      refine h2.congr_deriv ?_
      field_simp [hmC]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp2pi : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp2pi]
    simp

private lemma polar_fourierBessel_radial_integral (ℓ₁ ℓ₂ : ℤ) (j₁ j₂ : ℕ) (θ : ℝ) :
    (∫ r in (0 : ℝ)..1,
      (Real.besselJ (ℓ₁ : ℝ) (Real.besselJNatZero ℓ₁.natAbs j₁ * r) : ℂ) *
        Complex.exp (Complex.I * (ℓ₁ : ℂ) * (θ : ℂ)) *
        (Real.besselJ (ℓ₂ : ℝ) (Real.besselJNatZero ℓ₂.natAbs j₂ * r) : ℂ) *
        Complex.exp (-Complex.I * (ℓ₂ : ℂ) * (θ : ℂ)) * (r : ℂ)) =
      Complex.exp (Complex.I * ((ℓ₁ - ℓ₂ : ℤ) : ℂ) * (θ : ℂ)) *
        ((∫ r in (0 : ℝ)..1,
          r * Real.besselJ (ℓ₁ : ℝ) (Real.besselJNatZero ℓ₁.natAbs j₁ * r) *
            Real.besselJ (ℓ₂ : ℝ) (Real.besselJNatZero ℓ₂.natAbs j₂ * r) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (ℓ₁ : ℂ) * (θ : ℂ)) *
      Complex.exp (-Complex.I * (ℓ₂ : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * ((ℓ₁ - ℓ₂ : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    (Real.besselJ (ℓ₁ : ℝ) (Real.besselJNatZero ℓ₁.natAbs j₁ * r) : ℂ) *
        Complex.exp (Complex.I * (ℓ₁ : ℂ) * (θ : ℂ)) *
        (Real.besselJ (ℓ₂ : ℝ) (Real.besselJNatZero ℓ₂.natAbs j₂ * r) : ℂ) *
        Complex.exp (-Complex.I * (ℓ₂ : ℂ) * (θ : ℂ)) * (r : ℂ)
      = (Complex.exp (Complex.I * (ℓ₁ : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (ℓ₂ : ℂ) * (θ : ℂ))) *
        ((r * Real.besselJ (ℓ₁ : ℝ) (Real.besselJNatZero ℓ₁.natAbs j₁ * r) *
          Real.besselJ (ℓ₂ : ℝ) (Real.besselJNatZero ℓ₂.natAbs j₂ * r) : ℝ) : ℂ) := by
        push_cast; ring
    _ = Complex.exp (Complex.I * ((ℓ₁ - ℓ₂ : ℤ) : ℂ) * (θ : ℂ)) *
        ((r * Real.besselJ (ℓ₁ : ℝ) (Real.besselJNatZero ℓ₁.natAbs j₁ * r) *
          Real.besselJ (ℓ₂ : ℝ) (Real.besselJNatZero ℓ₂.natAbs j₂ * r) : ℝ) : ℂ) := by
        rw [hexp]

/-- Full 2D polar orthogonality of the complex Fourier–Bessel basis functions
`J_ℓ(j_{|ℓ|, j} r) e^{i ℓ θ}` over `[0, 2π] × [0, 1]` with weight `r dr dθ`. -/
theorem integral_polar_fourierBessel_ortho {ℓ₁ ℓ₂ : ℤ} {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..1,
          (Real.besselJ (ℓ₁ : ℝ) (Real.besselJNatZero ℓ₁.natAbs j₁ * r) : ℂ) *
            Complex.exp (Complex.I * (ℓ₁ : ℂ) * (θ : ℂ)) *
            (Real.besselJ (ℓ₂ : ℝ) (Real.besselJNatZero ℓ₂.natAbs j₂ * r) : ℂ) *
            Complex.exp (-Complex.I * (ℓ₂ : ℂ) * (θ : ℂ)) * (r : ℂ) =
      if ℓ₁ = ℓ₂ ∧ j₁ = j₂ then
        (Real.pi : ℂ) *
          (Real.besselJ ((ℓ₁.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ₁.natAbs j₁) : ℂ) ^ 2
      else 0 := by
  simp_rw [polar_fourierBessel_radial_integral]
  rw [intervalIntegral.integral_mul_const, integral_exp_I_int_zero_two_pi (ℓ₁ - ℓ₂)]
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    simp only [sub_self, ↓reduceIte, true_and]
    rw [integral_mul_besselJ_int_besselJNatZero ℓ₁ hj₁ hj₂]
    split_ifs with hj
    · push_cast; ring
    · simp
  · have hsub : ℓ₁ - ℓ₂ ≠ 0 := sub_ne_zero.mpr hℓ
    simp [hsub, hℓ]

/-- Repaired Fourier–Bessel coefficient extraction functional with the exact
`(π J_{|ℓ| + 1}(j_{|ℓ|, j})²)⁻¹` prefactor. -/
noncomputable def fourierBesselCoeff (f : ℝ → ℝ → ℂ) (j : ℕ) (ℓ : ℤ) : ℂ :=
  ((Real.pi : ℂ) *
    (Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) : ℂ) ^ 2)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (0 : ℝ)..1,
        f r θ * (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
          Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ)

theorem fourierBesselCoeff_def (f : ℝ → ℝ → ℂ) (j : ℕ) (ℓ : ℤ) :
    fourierBesselCoeff f j ℓ =
      ((Real.pi : ℂ) *
        (Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) : ℂ) ^ 2)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in (0 : ℝ)..1,
            f r θ * (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
              Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ) := by rfl

@[simp]
theorem fourierBesselCoeff_apply (f : ℝ → ℝ → ℂ) (j : ℕ) (ℓ : ℤ) :
    fourierBesselCoeff f j ℓ =
      ((Real.pi : ℂ) *
        (Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) : ℂ) ^ 2)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in (0 : ℝ)..1,
            f r θ * (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
              Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ) := by rfl

/-- Exact recovery of Fourier–Bessel coefficients for any finite superposition of modes using
the repaired `(π J_{|ℓ| + 1}(j_{|ℓ|, j})²)⁻¹` prefactor. -/
theorem fourierBesselCoeff_finset (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 1 ≤ p.1)
    (α : ℕ × ℤ → ℂ) {j : ℕ} (hj : 1 ≤ j) (ℓ : ℤ) :
    fourierBesselCoeff
      (fun r θ ↦ ∑ p ∈ S, α p *
        (Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
        Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ))) j ℓ =
      if (j, ℓ) ∈ S then α (j, ℓ) else 0 := by
  rw [fourierBesselCoeff_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hJne : (Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (besselJ_succ_besselJNatZero_ne_zero ℓ.natAbs hj)
  have hnorm_ne : (Real.pi : ℂ) *
      (Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero hpi (pow_ne_zero 2 hJne)
  have hinner : ∀ θ : ℝ,
      (∫ r in (0 : ℝ)..1,
        (∑ p ∈ S, α p *
          (Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
          Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ))) *
        (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
        Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ)) =
      ∑ p ∈ S, α p *
        ∫ r in (0 : ℝ)..1,
          (Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
            Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) *
            (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ) := by
    intro θ
    have hdistrib : ∀ r : ℝ,
        (∑ p ∈ S, α p *
          (Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
          Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ))) *
        (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
        Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ) =
        ∑ p ∈ S, α p *
          ((Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
            Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) *
            (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ)) := fun r ↦ by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    simp_rw [hdistrib]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro p _
      have hJp : Continuous (Real.besselJ (p.2 : ℝ)) := Real.continuous_besselJ_int p.2
      have hJℓ : Continuous (Real.besselJ (ℓ : ℝ)) := Real.continuous_besselJ_int ℓ
      exact (continuous_const.mul (((((Complex.continuous_ofReal.comp
        (hJp.comp (continuous_const.mul continuous_id))).mul continuous_const).mul
        (Complex.continuous_ofReal.comp (hJℓ.comp (continuous_const.mul continuous_id)))).mul
        continuous_const).mul Complex.continuous_ofReal)).intervalIntegrable 0 1
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ p ∈ S,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), α p *
          ∫ r in (0 : ℝ)..1,
            (Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
              Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) *
              (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
              Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ)) =
        if p = (j, ℓ) then
          α (j, ℓ) * ((Real.pi : ℂ) *
            (Real.besselJ ((ℓ.natAbs : ℝ) + 1) (Real.besselJNatZero ℓ.natAbs j) : ℂ) ^ 2)
        else 0 := by
      intro p hp
      rw [intervalIntegral.integral_const_mul, integral_polar_fourierBessel_ortho (hS p hp) hj]
      by_cases hpeq : p = (j, ℓ)
      · subst hpeq; simp
      · have hnot : ¬ (p.2 = ℓ ∧ p.1 = j) := fun ⟨h2, h1⟩ ↦ hpeq (Prod.ext h1 h2)
        simp [hpeq, hnot]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · field_simp [hnorm_ne]
    · simp
  · intro p _
    have hcont : Continuous (fun θ : ℝ ↦
        α p * ∫ r in (0 : ℝ)..1,
          (Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
            Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) *
            (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
            Complex.exp (-Complex.I * (ℓ : ℂ) * (θ : ℂ)) * (r : ℂ)) := by
      simp_rw [polar_fourierBessel_radial_integral]
      fun_prop
    exact hcont.intervalIntegrable 0 (2 * Real.pi)

/-- Counterexample showing that the un-repaired Fourier–Bessel coefficient formula with prefactor
`2 / J_{ℓ + 1}(j_{ℓ, j})²` (missing the `1 / (2 π)` angular normalization factor) evaluates to
`2 π ≠ 1` on the unit-amplitude mode `f(r, θ) = J_0(j_{0, 1} r)`. -/
theorem fourierBesselCoeff_missing_two_pi_counterexample :
    let j01 : ℝ := Real.besselJNatZero 0 1
    let f : ℝ → ℝ → ℂ := fun r _ ↦ (Real.besselJ 0 (j01 * r) : ℂ)
    (2 : ℂ) / (Real.besselJ 1 j01 : ℂ) ^ 2 *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in (0 : ℝ)..1,
            f r θ * (Real.besselJ 0 (j01 * r) : ℂ) *
              Complex.exp (-Complex.I * (0 : ℂ) * (θ : ℂ)) * (r : ℂ)) =
      (2 * Real.pi : ℂ) ∧
    (2 * Real.pi : ℂ) ≠ 1 := by
  intro j01 f
  have hJ1 : (Real.besselJ 1 j01 : ℂ) ≠ 0 := by
    have h := besselJ_succ_besselJNatZero_ne_zero 0 le_rfl
    simpa [j01] using Complex.ofReal_ne_zero.mpr h
  have hortho := integral_polar_fourierBessel_ortho (ℓ₁ := 0) (ℓ₂ := 0) (j₁ := 1) (j₂ := 1)
    le_rfl le_rfl
  simp only [Int.cast_zero, Int.natAbs_zero, Nat.cast_zero,
    zero_add, and_self, ↓reduceIte] at hortho
  refine ⟨?_, ?_⟩
  · have heq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..1,
          f r θ * (Real.besselJ 0 (j01 * r) : ℂ) *
            Complex.exp (-Complex.I * (0 : ℂ) * (θ : ℂ)) * (r : ℂ)) =
        (Real.pi : ℂ) * (Real.besselJ 1 j01 : ℂ) ^ 2 := by
      simpa [f, j01] using hortho
    rw [heq]
    field_simp [hJ1]
  · intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at hre
    linarith [Real.pi_gt_three]

/-- Smooth complex Fourier–Bessel eigenmode `ψ_{j, ℓ}(r, θ) = J_ℓ(j_{|ℓ|, j} r) e^{i ℓ θ}` on
`ℝ²`, defined globally via the canonical real cosine and sine eigenmodes
`Real.unitDiskBesselCosMode` and `Real.unitDiskBesselSinMode`. -/
noncomputable def unitDiskFourierBesselMode (j : ℕ) (ℓ : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if 0 ≤ ℓ then
    (Real.unitDiskBesselCosMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ) +
      Complex.I * (Real.unitDiskBesselSinMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ)
  else
    (-1 : ℂ) ^ ℓ.natAbs *
      ((Real.unitDiskBesselCosMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ) -
        Complex.I * (Real.unitDiskBesselSinMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ))

theorem unitDiskFourierBesselMode_def (j : ℕ) (ℓ : ℤ) :
    unitDiskFourierBesselMode j ℓ = fun p : EuclideanSpace ℝ (Fin 2) ↦
      if 0 ≤ ℓ then
        (Real.unitDiskBesselCosMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ) +
          Complex.I *
            (Real.unitDiskBesselSinMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ)
      else
        (-1 : ℂ) ^ ℓ.natAbs *
          ((Real.unitDiskBesselCosMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ) -
            Complex.I *
              (Real.unitDiskBesselSinMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ)) := by
  rfl

@[simp]
theorem unitDiskFourierBesselMode_apply (j : ℕ) (ℓ : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    unitDiskFourierBesselMode j ℓ p =
      if 0 ≤ ℓ then
        (Real.unitDiskBesselCosMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ) +
          Complex.I *
            (Real.unitDiskBesselSinMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ)
      else
        (-1 : ℂ) ^ ℓ.natAbs *
          ((Real.unitDiskBesselCosMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ) -
            Complex.I *
              (Real.unitDiskBesselSinMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ)) := by
  rfl

/-- Polar evaluation of `unitDiskFourierBesselMode`:
`ψ_{j, ℓ}(polarVec2D r θ) = J_ℓ(j_{|ℓ|, j} r) e^{i ℓ θ}` for all `r, θ : ℝ`. -/
theorem unitDiskFourierBesselMode_polar (j : ℕ) (ℓ : ℤ) (r θ : ℝ) :
    unitDiskFourierBesselMode j ℓ (MeasureTheory.polarVec2D r θ) =
      (Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ.natAbs j * r) : ℂ) *
        Complex.exp (Complex.I * (ℓ : ℂ) * (θ : ℂ)) := by
  rw [unitDiskFourierBesselMode_apply, MeasureTheory.polarVec2D_def,
    Real.unitDiskBesselCosMode_polar, Real.unitDiskBesselSinMode_polar]
  split_ifs with hℓ
  · have hcast : (ℓ : ℝ) = (ℓ.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hℓ]
    have hcastC : (ℓ : ℂ) = (ℓ.natAbs : ℂ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hℓ]
    rw [hcast, hcastC,
      show Complex.I * (ℓ.natAbs : ℂ) * (θ : ℂ) = (((ℓ.natAbs : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  · push Not at hℓ
    have hℓ_eq : ℓ = -(ℓ.natAbs : ℤ) := by omega
    have hneg := Real.besselJ_neg_int (ℓ.natAbs : ℤ) (Real.besselJNatZero ℓ.natAbs j * r)
    have hcast : (ℓ : ℝ) = -(ℓ.natAbs : ℝ) := by
      conv_lhs => rw [hℓ_eq]
      simp only [Int.cast_neg, Int.cast_natCast]
    have hcastC : (ℓ : ℂ) = -(ℓ.natAbs : ℂ) := by
      conv_lhs => rw [hℓ_eq]
      simp only [Int.cast_neg, Int.cast_natCast]
    rw [show ((-(ℓ.natAbs : ℤ) : ℤ) : ℝ) = -(ℓ.natAbs : ℝ) by
      simp only [Int.cast_neg, Int.cast_natCast]] at hneg
    rw [hcast, hneg, hcastC,
      show Complex.I * -(ℓ.natAbs : ℂ) * (θ : ℂ) =
          ((-((ℓ.natAbs : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    simp only [Int.cast_natCast, zpow_natCast]; push_cast; ring

/-- Every complex Fourier–Bessel eigenmode is globally `C^∞` on `ℝ²`. -/
theorem contDiff_unitDiskFourierBesselMode (j : ℕ) (ℓ : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitDiskFourierBesselMode j ℓ) := by
  have hcos : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselCosMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_unitDiskBesselCosMode _ _)
  have hsin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselSinMode ℓ.natAbs (Real.besselJNatZero ℓ.natAbs j) p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_unitDiskBesselSinMode _ _)
  rw [unitDiskFourierBesselMode_def]
  by_cases hℓ : 0 ≤ ℓ
  · simp only [hℓ, ↓reduceIte]; exact hcos.add (contDiff_const.mul hsin)
  · simp only [hℓ, ↓reduceIte]; exact contDiff_const.mul (hcos.sub (contDiff_const.mul hsin))

/-- Cartesian Laplacian eigenvalue equation for every Fourier–Bessel mode:
`Δ ψ_{j, ℓ}(p) = -j_{|ℓ|, j}² ψ_{j, ℓ}(p)` everywhere on `ℝ²`. -/
theorem laplacian_unitDiskFourierBesselMode (j : ℕ) (ℓ : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (unitDiskFourierBesselMode j ℓ) p =
      -((Real.besselJNatZero ℓ.natAbs j : ℂ) ^ 2) * unitDiskFourierBesselMode j ℓ p := by
  set n : ℕ := ℓ.natAbs
  set s : ℝ := Real.besselJNatZero n j
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by norm_num
  have hcos_cd : ContDiffAt ℝ 2 (Real.unitDiskBesselCosMode n s) p :=
    (Real.contDiff_unitDiskBesselCosMode n s).contDiffAt.of_le h2le
  have hsin_cd : ContDiffAt ℝ 2 (Real.unitDiskBesselSinMode n s) p :=
    (Real.contDiff_unitDiskBesselSinMode n s).contDiffAt.of_le h2le
  have hcosC_cd : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ Real.unitDiskBesselCosMode n s) p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.of_le h2le).comp p hcos_cd
  have hsinC_cd : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ Real.unitDiskBesselSinMode n s) p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.of_le h2le).comp p hsin_cd
  have hIsin_cd : ContDiffAt ℝ 2
      (Complex.I • (Complex.ofRealCLM ∘ Real.unitDiskBesselSinMode n s)) p :=
    hsinC_cd.const_smul Complex.I
  have hΔcos : Δ (Complex.ofRealCLM ∘ Real.unitDiskBesselCosMode n s) p =
      -((s : ℂ) ^ 2) * (Real.unitDiskBesselCosMode n s p : ℂ) := by
    rw [hcos_cd.laplacian_CLM_comp_left, Function.comp_apply,
      Real.laplacian_unitDiskBesselCosMode]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hΔsin : Δ (Complex.ofRealCLM ∘ Real.unitDiskBesselSinMode n s) p =
      -((s : ℂ) ^ 2) * (Real.unitDiskBesselSinMode n s p : ℂ) := by
    rw [hsin_cd.laplacian_CLM_comp_left, Function.comp_apply,
      Real.laplacian_unitDiskBesselSinMode]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hΔIsin : Δ (Complex.I • (Complex.ofRealCLM ∘ Real.unitDiskBesselSinMode n s)) p =
      Complex.I * (-((s : ℂ) ^ 2) * (Real.unitDiskBesselSinMode n s p : ℂ)) := by
    rw [InnerProductSpace.laplacian_smul Complex.I hsinC_cd, hΔsin, smul_eq_mul]
  rw [unitDiskFourierBesselMode_def]
  by_cases hℓ : 0 ≤ ℓ
  · rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ if 0 ≤ ℓ then
        (Real.unitDiskBesselCosMode n s q : ℂ) + Complex.I * (Real.unitDiskBesselSinMode n s q : ℂ)
        else (-1 : ℂ) ^ n * ((Real.unitDiskBesselCosMode n s q : ℂ) -
          Complex.I * (Real.unitDiskBesselSinMode n s q : ℂ))) =
        (Complex.ofRealCLM ∘ Real.unitDiskBesselCosMode n s) +
          Complex.I • (Complex.ofRealCLM ∘ Real.unitDiskBesselSinMode n s) by ext q; simp [hℓ],
      hcosC_cd.laplacian_add hIsin_cd, hΔcos, hΔIsin]
    simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  · have hsub_cd : ContDiffAt ℝ 2
        ((Complex.ofRealCLM ∘ Real.unitDiskBesselCosMode n s) -
          Complex.I • (Complex.ofRealCLM ∘ Real.unitDiskBesselSinMode n s)) p :=
      hcosC_cd.sub hIsin_cd
    rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ if 0 ≤ ℓ then
        (Real.unitDiskBesselCosMode n s q : ℂ) + Complex.I * (Real.unitDiskBesselSinMode n s q : ℂ)
        else (-1 : ℂ) ^ n * ((Real.unitDiskBesselCosMode n s q : ℂ) -
          Complex.I * (Real.unitDiskBesselSinMode n s q : ℂ))) =
        ((-1 : ℂ) ^ n) • ((Complex.ofRealCLM ∘ Real.unitDiskBesselCosMode n s) -
          Complex.I • (Complex.ofRealCLM ∘ Real.unitDiskBesselSinMode n s)) by ext q; simp [hℓ],
      InnerProductSpace.laplacian_smul ((-1 : ℂ) ^ n) hsub_cd,
      hcosC_cd.laplacian_sub hIsin_cd, hΔcos, hΔIsin]
    simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]; ring

/-- Homogeneous Dirichlet boundary condition on the unit circle `∂ B_1(0)` for every
Fourier–Bessel mode with `j ≥ 1`. -/
theorem unitDiskFourierBesselMode_frontier_eq_zero {j : ℕ} (hj : 1 ≤ j) (ℓ : ℤ)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    unitDiskFourierBesselMode j ℓ p = 0 := by
  have hz : Real.besselJ (ℓ.natAbs : ℝ) (Real.besselJNatZero ℓ.natAbs j) = 0 :=
    Real.besselJ_besselJNatZero ℓ.natAbs hj
  rw [unitDiskFourierBesselMode_apply,
    Real.unitDiskBesselCosMode_frontier_eq_zero hz hp,
    Real.unitDiskBesselSinMode_frontier_eq_zero hz hp]
  simp

/-- Each squared Bessel zero `j_{|ℓ|, j}²` (`j ≥ 1`) is a Dirichlet eigenvalue of the negative
Laplacian on `TauCeti.PDE.openUnitDisk`. -/
theorem helmholtz_eigenvalue_isDirichletEigenvalue {j : ℕ} (hj : 1 ≤ j) (ℓ : ℤ) :
    TauCeti.PDE.IsDirichletEigenvalue volume TauCeti.PDE.openUnitDisk (fun _ ↦ 1) 0 0
      (Real.besselJNatZero ℓ.natAbs j ^ 2) :=
  TauCeti.PDE.isDirichletEigenvalue_laplacian_openUnitDisk ℓ.natAbs hj

private lemma laplacian_finset_sum {ι : Type*} (S : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : ∀ i ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F i)) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q ↦ ∑ i ∈ S, F i q) p = ∑ i ∈ S, Δ (F i) p := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [InnerProductSpace.laplacian_const]
  | insert a s ha ih =>
    have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by norm_num
    have ha_cd : ContDiffAt ℝ 2 (F a) p :=
      (hF a (Finset.mem_insert_self a s)).contDiffAt.of_le h2le
    have hs_cd : ContDiffAt ℝ 2 (fun q ↦ ∑ i ∈ s, F i q) p := by
      have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q ↦ ∑ i ∈ s, F i q) :=
        ContDiff.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      exact hcd.contDiffAt.of_le h2le
    have hsplit : (fun q ↦ ∑ i ∈ insert a s, F i q) = F a + fun q ↦ ∑ i ∈ s, F i q := by
      ext q
      simp [Finset.sum_insert ha]
    rw [hsplit, ha_cd.laplacian_add hs_cd, Finset.sum_insert ha,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- Diagonal spectral Helmholtz solver on the unit disk: for any finite Fourier–Bessel forcing
`f(p) = ∑_{(j, ℓ) ∈ S} α_{j, ℓ} ψ_{j, ℓ}(p)` and non-resonant wavenumber `κ`
(`κ² ≠ j_{|ℓ|, j}²` for all `(j, ℓ) ∈ S`), setting
`β_{j, ℓ} := α_{j, ℓ} / (-j_{|ℓ|, j}² + κ²)` defines a `C^∞` solution `u` satisfying
`Δ u + κ² u = f` everywhere on `ℝ²` and `u = 0` on `∂ openUnitDisk` (`∂ B_1(0)`). -/
theorem helmholtz_fourierBessel_solution (S : Finset (ℕ × ℤ)) (hS : ∀ m ∈ S, 1 ≤ m.1)
    (α : ℕ × ℤ → ℂ) (κ : ℝ)
    (hκ : ∀ m ∈ S, κ ^ 2 ≠ Real.besselJNatZero m.2.natAbs m.1 ^ 2) :
    let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun p ↦ ∑ m ∈ S, α m * unitDiskFourierBesselMode m.1 m.2 p
    let β : ℕ × ℤ → ℂ :=
      fun m ↦ α m / (-(Real.besselJNatZero m.2.natAbs m.1 : ℂ) ^ 2 + (κ : ℂ) ^ 2)
    let u : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun p ↦ ∑ m ∈ S, β m * unitDiskFourierBesselMode m.1 m.2 p
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧
    (∀ p : EuclideanSpace ℝ (Fin 2), Δ u p + (κ : ℂ) ^ 2 * u p = f p) ∧
    (∀ p ∈ frontier (TauCeti.PDE.openUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), u p = 0) := by
  intro f β u
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by norm_num
  have hterm_cd : ∀ m ∈ S,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q ↦ β m * unitDiskFourierBesselMode m.1 m.2 q) :=
    fun m _ ↦ contDiff_const.mul (contDiff_unitDiskFourierBesselMode m.1 m.2)
  refine ⟨ContDiff.sum hterm_cd, ?_, ?_⟩
  · intro p
    rw [laplacian_finset_sum S (fun m q ↦ β m * unitDiskFourierBesselMode m.1 m.2 q) hterm_cd p,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hcd : ContDiffAt ℝ 2 (unitDiskFourierBesselMode m.1 m.2) p :=
      (contDiff_unitDiskFourierBesselMode m.1 m.2).contDiffAt.of_le h2le
    have hsmul : (fun q ↦ β m * unitDiskFourierBesselMode m.1 m.2 q) =
        β m • unitDiskFourierBesselMode m.1 m.2 := rfl
    rw [hsmul, InnerProductSpace.laplacian_smul (β m) hcd,
      laplacian_unitDiskFourierBesselMode m.1 m.2 p, smul_eq_mul]
    have hden : -(Real.besselJNatZero m.2.natAbs m.1 : ℂ) ^ 2 + (κ : ℂ) ^ 2 ≠ 0 := by
      have hreal : -(Real.besselJNatZero m.2.natAbs m.1) ^ 2 + κ ^ 2 ≠ 0 := by
        intro h
        exact hκ m hm (by linarith)
      exact_mod_cast hreal
    dsimp only [β]
    field_simp [hden]
  · intro p hp
    rw [TauCeti.PDE.coe_openUnitDisk] at hp
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [unitDiskFourierBesselMode_frontier_eq_zero (hS m hm) m.2 hp, mul_zero]

/-- End-to-end spectral Helmholtz recovery: for any finite Fourier–Bessel forcing `f`, the
coefficients `α m` entering `helmholtz_fourierBessel_solution` are recovered exactly from the
polar boundary-to-interior integral `fourierBesselCoeff` of `f ∘ polarVec2D`. -/
theorem helmholtz_forcing_coeff_recovery (S : Finset (ℕ × ℤ)) (hS : ∀ m ∈ S, 1 ≤ m.1)
    (α : ℕ × ℤ → ℂ) {j : ℕ} (hj : 1 ≤ j) (ℓ : ℤ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun p ↦ ∑ m ∈ S, α m * unitDiskFourierBesselMode m.1 m.2 p
    fourierBesselCoeff (fun r θ ↦ f (MeasureTheory.polarVec2D r θ)) j ℓ =
      if (j, ℓ) ∈ S then α (j, ℓ) else 0 := by
  intro f
  have hf_polar : (fun r θ : ℝ ↦ f (MeasureTheory.polarVec2D r θ)) =
      fun r θ : ℝ ↦ ∑ p ∈ S, α p *
        (Real.besselJ (p.2 : ℝ) (Real.besselJNatZero p.2.natAbs p.1 * r) : ℂ) *
        Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) := by
    funext r θ
    dsimp only [f]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [unitDiskFourierBesselMode_polar]
    ring
  rw [hf_polar]
  exact fourierBesselCoeff_finset S hS α hj ℓ

end

end Papers.arxiv_2411_09583
