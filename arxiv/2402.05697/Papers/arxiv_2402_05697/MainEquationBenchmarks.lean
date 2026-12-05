module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationScaling
public import Papers.arxiv_2402_05697.MainEquationSimpleSpectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Right-Interval Scaling Failure (`MainEquationBenchmarks`)

This module proves the Erratum 5 counterexamples on `x ∈ (b, T]` (building on
`Papers.arxiv-2402.05697.MainEquationSimpleSpectrum`): using `θ_{k1} = 1` from `[0, b]` causes
exponential blow-up of `|φ(x, λ_{k1})|`, `scaledFRight`, and the series terms of Eq. `(3.5)`
on `(b, T]` (`counterexample_literal_phi_k1_unbounded_on_right`,
`counterexample_literal_mainEq_unbounded_on_right`), whereas the weight
`exp(|Im(ρ_{k1} a₂)| (x - b))` keeps `|φ(x, λ_{k1})|` bounded on `[b, T]`
(`phiRight_rescaled_bounded_on_right`).

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 264, 358–360,
  396–398, and 402–408.

## Formalization notes

* `main.tex` (`arXiv:2402.05697v1`), lines 264 and 396–408
  (Erratum 5): the scaling weights `θ_{kj}` from `[0, b]` fail to bound `φ(x, λ_{k1})` on `(b, T]`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Erratum 5: Failure of `[0, b]` Scaling Weights `θ_{kj}` on `(b, T]` -/

/-- Closed-form left solution `φ(x, ρ²)` on `shiftedRobinJumpSL` (`h = 1, H = 1, a₁ = 2i`)
for `x ∈ [0, 1]`. -/
theorem shiftedRobinJumpSL_phiLeft_eq (ρ : ℂ) (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    shiftedRobinJumpSL.phiLeft (ρ ^ 2) x =
      Complex.cosh (2 * ρ * (x : ℂ)) + (2 * ρ)⁻¹ * Complex.sinh (2 * ρ * (x : ℂ)) ∧
      shiftedRobinJumpSL.phiDerivLeft (ρ ^ 2) x =
        2 * ρ * Complex.sinh (2 * ρ * (x : ℂ)) + Complex.cosh (2 * ρ * (x : ℂ)) := by
  let L := shiftedRobinJumpSL
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let y : ℝ → ℂ := fun t ↦
    Complex.cosh (2 * ρ * (t : ℂ)) + (2 * ρ)⁻¹ * Complex.sinh (2 * ρ * (t : ℂ))
  let y' : ℝ → ℂ := fun t ↦
    2 * ρ * Complex.sinh (2 * ρ * (t : ℂ)) + Complex.cosh (2 * ρ * (t : ℂ))
  have harg : Continuous (fun t : ℝ ↦ 2 * ρ * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hy_sol : IsIntervalODESol L.q L.a₁ (ρ ^ 2) 0 1 y y' := by
    refine ⟨((Complex.continuous_cosh.comp harg).add
        (continuous_const.mul (Complex.continuous_sinh.comp harg))).continuousOn,
      ((continuous_const.mul (Complex.continuous_sinh.comp harg)).add
        (Complex.continuous_cosh.comp harg)).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ρ * (s : ℂ)) (2 * ρ) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (2 * ρ)
      have hc := (Complex.hasDerivAt_cosh (2 * ρ * (t : ℂ))).comp t h1
      have hs := ((Complex.hasDerivAt_sinh (2 * ρ * (t : ℂ))).comp t h1).const_mul (2 * ρ)⁻¹
      have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
      have hd :
          Complex.sinh (2 * ρ * (t : ℂ)) * (2 * ρ) +
            (2 * ρ)⁻¹ * (Complex.cosh (2 * ρ * (t : ℂ)) * (2 * ρ)) = y' t := by
        dsimp only [y']; field_simp [h2ρ]
      exact ((hc.add hs).congr_deriv hd).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt y' ((0 - ρ ^ 2 * L.a₁ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ 2 * ρ * (u : ℂ)) (2 * ρ) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (2 * ρ)
        have hs := ((Complex.hasDerivAt_sinh (2 * ρ * (s : ℂ))).comp s h1).const_mul (2 * ρ)
        have hc := (Complex.hasDerivAt_cosh (2 * ρ * (s : ℂ))).comp s h1
        refine (hs.add hc).congr_deriv ?_
        dsimp only [y, L]
        have ha₁ : L.a₁ = 2 * Complex.I := rfl
        rw [ha₁]
        have hi : Complex.I ^ 2 = -1 := Complex.I_sq
        have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
        field_simp [h2ρ]
        linear_combination 4 * ρ ^ 2 * (2 * ρ * Complex.cosh (2 * ρ * (s : ℂ)) +
          Complex.sinh (2 * ρ * (s : ℂ))) * hi
      have hint : IntervalIntegrable (fun s ↦ (0 - ρ ^ 2 * L.a₁ ^ 2) * y s) volume 0 t :=
        (((Complex.continuous_cosh.comp harg).add
          (continuous_const.mul (Complex.continuous_sinh.comp harg))).const_mul
            _).intervalIntegrable _ _
      have ha₁ : L.a₁ = 2 * Complex.I := rfl
      have hq0 : ∀ s, L.q s = 0 := fun _ ↦ rfl
      simpa [y', hq0, ha₁] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphi_sol : IsIntervalODESol L.q L.a₁ (ρ ^ 2) 0 1
      (L.phiLeft (ρ ^ 2)) (L.phiDerivLeft (ρ ^ 2)) := by
    have hb1 : L.b = 1 := rfl
    simpa [hb1] using (L.phi_isJumpODESol (ρ ^ 2)).1
  have hphi_int : IntervalIntegrable L.q volume 0 1 := by
    have hb1 : L.b = 1 := rfl
    simpa [hb1] using L.hq_int_left
  have hh1 : L.h = 1 := rfl
  exact intervalODESol_unique_forward h01 hphi_int hphi_sol hy_sol
    (by simp [y, L]) (by simp [y', L, hh1]) x hx

/-- Closed-form right solution on `shiftedRobinJumpSL` for `x ∈ [1, 2]`. -/
theorem shiftedRobinJumpSL_phiRight_eq (ρ : ℂ) (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    shiftedRobinJumpSL.phiRight (ρ ^ 2) x =
      (Complex.cosh (2 * ρ) + (2 * ρ)⁻¹ * Complex.sinh (2 * ρ)) *
          Complex.cos (ρ * ((x - 1 : ℝ) : ℂ)) +
        (2 * Complex.sinh (2 * ρ) + ρ⁻¹ * Complex.cosh (2 * ρ)) *
          Complex.sin (ρ * ((x - 1 : ℝ) : ℂ)) := by
  let L := shiftedRobinJumpSL
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  let A : ℂ := Complex.cosh (2 * ρ) + (2 * ρ)⁻¹ * Complex.sinh (2 * ρ)
  let B : ℂ := 2 * Complex.sinh (2 * ρ) + ρ⁻¹ * Complex.cosh (2 * ρ)
  let y : ℝ → ℂ := fun t ↦
    A * Complex.cos (ρ * ((t - 1 : ℝ) : ℂ)) + B * Complex.sin (ρ * ((t - 1 : ℝ) : ℂ))
  let y' : ℝ → ℂ := fun t ↦
    -ρ * A * Complex.sin (ρ * ((t - 1 : ℝ) : ℂ)) + ρ * B * Complex.cos (ρ * ((t - 1 : ℝ) : ℂ))
  have harg : Continuous (fun t : ℝ ↦ ρ * ((t - 1 : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
  have hy_sol : IsIntervalODESol L.q L.a₂ (ρ ^ 2) 1 2 y y' := by
    refine ⟨((continuous_const.mul (Complex.continuous_cos.comp harg)).add
        (continuous_const.mul (Complex.continuous_sin.comp harg))).continuousOn,
      ((continuous_const.mul (Complex.continuous_sin.comp harg)).add
        (continuous_const.mul (Complex.continuous_cos.comp harg))).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ ρ * ((s - 1 : ℝ) : ℂ)) ρ t := by
        simpa using (((hasDerivAt_id t).sub_const (1 : ℝ)).ofReal_comp).const_mul ρ
      have hc := ((Complex.hasDerivAt_cos (ρ * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul A
      have hs := ((Complex.hasDerivAt_sin (ρ * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul B
      exact ((hc.add hs).congr_deriv (by dsimp only [y']; ring)).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (1 : ℝ) t,
          HasDerivAt y' ((0 - ρ ^ 2 * L.a₂ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ ρ * ((u - 1 : ℝ) : ℂ)) ρ s := by
          simpa using (((hasDerivAt_id s).sub_const (1 : ℝ)).ofReal_comp).const_mul ρ
        have hs := ((Complex.hasDerivAt_sin (ρ * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul (-ρ * A)
        have hc := ((Complex.hasDerivAt_cos (ρ * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul (ρ * B)
        refine (hs.add hc).congr_deriv ?_
        dsimp only [y, L]
        have ha₂ : L.a₂ = 1 := rfl
        rw [ha₂]
        ring
      have hint : IntervalIntegrable (fun s ↦ (0 - ρ ^ 2 * L.a₂ ^ 2) * y s) volume 1 t :=
        (((continuous_const.mul (Complex.continuous_cos.comp harg)).add
          (continuous_const.mul (Complex.continuous_sin.comp harg))).const_mul _).intervalIntegrable
            _ _
      have ha₂ : L.a₂ = 1 := rfl
      have hq0 : ∀ s, L.q s = 0 := fun _ ↦ rfl
      simpa [y', hq0, ha₂] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphiR_sol : IsIntervalODESol L.q L.a₂ (ρ ^ 2) 1 2
      (L.phiRight (ρ ^ 2)) (L.phiDerivRight (ρ ^ 2)) := by
    have hb1 : L.b = 1 := rfl
    have hT2 : L.T = 2 := rfl
    simpa [hb1, hT2] using (L.phi_isJumpODESol (ρ ^ 2)).2.1
  have hphiR_int : IntervalIntegrable L.q volume 1 2 := by
    have hb1 : L.b = 1 := rfl
    have hT2 : L.T = 2 := rfl
    simpa [hb1, hT2] using L.hq_int_right
  obtain ⟨hphiL1, hphiL'1⟩ := shiftedRobinJumpSL_phiLeft_eq ρ hρ (right_mem_Icc.mpr zero_le_one)
  have hy1 : L.phiRight (ρ ^ 2) 1 = y 1 := by
    have hj := (L.phi_isJumpODESol (ρ ^ 2)).2.2.1
    change L.phiRight (ρ ^ 2) 1 = 1 * L.phiLeft (ρ ^ 2) 1 at hj
    rw [hj, hphiL1]
    simp [y, A]
  have hy'1 : L.phiDerivRight (ρ ^ 2) 1 = y' 1 := by
    have hj := (L.phi_isJumpODESol (ρ ^ 2)).2.2.2
    change L.phiDerivRight (ρ ^ 2) 1 =
      L.phiDerivLeft (ρ ^ 2) 1 / 1 + 0 * L.phiLeft (ρ ^ 2) 1 at hj
    rw [hj, hphiL'1]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.sin_zero, Complex.cos_zero,
      mul_one, add_zero, zero_add, div_one, zero_mul, Complex.ofReal_one, y', B]
    field_simp [hρ]
  exact (intervalODESol_unique_forward h12 hphiR_int hphiR_sol hy_sol hy1 hy'1 x hx).1

private lemma branch1_root_bracket (k : ℕ) (hk : 1 ≤ k) :
    ∃ y : ℝ, (k : ℝ) * (Real.pi / 2) < y ∧ y < (k : ℝ) * (Real.pi / 2) + Real.pi / 6 ∧
      Real.sinh y * Real.cos (2 * y) = 2 * Real.cosh y * Real.sin (2 * y) := by
  let L : ℝ := (k : ℝ) * (Real.pi / 2)
  let R : ℝ := (k : ℝ) * (Real.pi / 2) + Real.pi / 6
  have hLR : L ≤ R := by dsimp only [L, R]; linarith [Real.pi_pos]
  let f : ℝ → ℝ := fun y ↦
    Real.sinh y * Real.cos (2 * y) - 2 * Real.cosh y * Real.sin (2 * y)
  have hf_cont : ContinuousOn f (Icc L R) := by fun_prop
  have hcos2L : Real.cos (2 * L) = (-1 : ℝ) ^ k := by
    have h1 : 2 * L = 0 + (k : ℕ) * Real.pi := by dsimp only [L]; ring
    rw [h1, Real.cos_add_nat_mul_pi, Real.cos_zero, mul_one]
  have hsin2L : Real.sin (2 * L) = 0 := by
    have h1 : 2 * L = 0 + (k : ℕ) * Real.pi := by dsimp only [L]; ring
    rw [h1, Real.sin_add_nat_mul_pi, Real.sin_zero, mul_zero]
  have hcos2R : Real.cos (2 * R) = (-1 : ℝ) ^ k * (1 / 2) := by
    have h1 : 2 * R = Real.pi / 3 + (k : ℕ) * Real.pi := by dsimp only [R]; ring
    rw [h1, Real.cos_add_nat_mul_pi, Real.cos_pi_div_three, mul_comm]
  have hsin2R : Real.sin (2 * R) = (-1 : ℝ) ^ k * (Real.sqrt 3 / 2) := by
    have h1 : 2 * R = Real.pi / 3 + (k : ℕ) * Real.pi := by dsimp only [R]; ring
    rw [h1, Real.sin_add_nat_mul_pi, Real.sin_pi_div_three, mul_comm]
  have hL_pos : 0 < L := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := Real.pi_pos
    dsimp only [L]; positivity
  have hsinhL_pos : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL_pos
  have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hL_val : 0 < (-1 : ℝ) ^ k * f L := by
    have hid : (-1 : ℝ) ^ k * f L = ((-1 : ℝ) ^ k) ^ 2 * Real.sinh L := by
      dsimp only [f]; rw [hcos2L, hsin2L]; ring
    rw [hid, hsq1, one_mul]; exact hsinhL_pos
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    have h1 : (1 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hR_val : (-1 : ℝ) ^ k * f R < 0 := by
    have hid : (-1 : ℝ) ^ k * f R =
        ((-1 : ℝ) ^ k) ^ 2 * (Real.sinh R / 2 - Real.sqrt 3 * Real.cosh R) := by
      dsimp only [f]; rw [hcos2R, hsin2R]; ring
    rw [hid, hsq1, one_mul]
    have h1 := Real.sinh_lt_cosh R
    have h2 : 0 < Real.cosh R := Real.cosh_pos R
    nlinarith
  have hsign : (0 : ℝ) ∈ Ioo ((-1 : ℝ) ^ k * f R) ((-1 : ℝ) ^ k * f L) := ⟨hR_val, hL_val⟩
  obtain ⟨y, hy_mem, hy_zero⟩ :=
    intermediate_value_Ioo' hLR (continuousOn_const.mul hf_cont) hsign
  have hfy : f y = 0 := by
    have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    exact (mul_eq_zero.mp hy_zero).resolve_left hne
  exact ⟨y, hy_mem.1, hy_mem.2, sub_eq_zero.mp hfy⟩

private noncomputable def branch1Root (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (branch1_root_bracket k hk).choose else (Real.pi / 6)

private lemma branch1Root_spec {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (Real.pi / 2) < branch1Root k ∧
      branch1Root k < (k : ℝ) * (Real.pi / 2) + Real.pi / 6 ∧
      Real.sinh (branch1Root k) * Real.cos (2 * branch1Root k) =
        2 * Real.cosh (branch1Root k) * Real.sin (2 * branch1Root k) := by
  dsimp only [branch1Root]
  rw [dite_eq_left hk]
  exact (branch1_root_bracket k hk).choose_spec

/-- Branch-1 spectral parameter sequence `ρ̃_{k1} = i * y_k` (`y_k ∈ (kπ/2, kπ/2 + π/6)`)
along the positive imaginary axis for the model operator `Ltilde = zeroPotentialJumpSL`.
For `k ≥ 1`, `λ̃_{k1} = ρ̃_{k1}²` is a genuine eigenvalue of `zeroPotentialJumpSL` with
`Im(ρ̃_{k1} a₁) = 0` (`θ_{k1} = 1` on `[0, b]`). -/
noncomputable def zeroPotentialBranch1Rho (k : ℕ) : ℂ :=
  Complex.I * (branch1Root k : ℂ)

/-- Every `λ̃_{k1} = ρ̃_{k1}²` (`k ≥ 1`) is a genuine eigenvalue of `zeroPotentialJumpSL`. -/
theorem zeroPotentialBranch1Rho_isZero {k : ℕ} (hk : 1 ≤ k) :
    zeroPotentialJumpSL.charDelta ((zeroPotentialBranch1Rho k) ^ 2) = 0 := by
  rw [zeroPotentialJumpSL_charDelta_eq]
  set y : ℝ := branch1Root k
  have hrel := (branch1Root_spec hk).2.2
  have hsin : Complex.sin (Complex.I * (y : ℂ)) = (Real.sinh y : ℂ) * Complex.I := by
    rw [mul_comm, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hcos : Complex.cos (Complex.I * (y : ℂ)) = (Real.cosh y : ℂ) := by
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hcosh2 : Complex.cosh (2 * (Complex.I * (y : ℂ))) = (Real.cos (2 * y) : ℂ) := by
    have hid : 2 * (Complex.I * (y : ℂ)) = ((2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hid, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hsinh2 : Complex.sinh (2 * (Complex.I * (y : ℂ))) = (Real.sin (2 * y) : ℂ) * Complex.I := by
    have hid : 2 * (Complex.I * (y : ℂ)) = ((2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hid, Complex.sinh_mul_I, ← Complex.ofReal_sin]
  dsimp only [zeroPotentialBranch1Rho]
  rw [hsin, hcos, hcosh2, hsinh2]
  have hzero_real : Real.sinh y * Real.cos (2 * y) - 2 * Real.cosh y * Real.sin (2 * y) = 0 :=
    sub_eq_zero.mpr hrel
  have hzero : (Real.sinh y : ℂ) * (Real.cos (2 * y) : ℂ) -
      2 * (Real.cosh y : ℂ) * (Real.sin (2 * y) : ℂ) = 0 := by
    exact_mod_cast hzero_real
  calc
    Complex.I * (y : ℂ) *
        ((Real.sinh y : ℂ) * Complex.I * (Real.cos (2 * y) : ℂ) -
          2 * (Real.cosh y : ℂ) * ((Real.sin (2 * y) : ℂ) * Complex.I))
        = (Complex.I ^ 2 * (y : ℂ)) *
            ((Real.sinh y : ℂ) * (Real.cos (2 * y) : ℂ) -
              2 * (Real.cosh y : ℂ) * (Real.sin (2 * y) : ℂ)) := by ring
    _ = 0 := by rw [hzero, mul_zero]

private lemma shiftedRobin_imag_alg (c2 s2 ch sh yc : ℂ) (hyc : yc ≠ 0) :
    (c2 + (2 * (Complex.I * yc))⁻¹ * (s2 * Complex.I)) * ch +
        (2 * (s2 * Complex.I) + (Complex.I * yc)⁻¹ * c2) * (sh * Complex.I) =
      (c2 * ch - 2 * s2 * sh) + yc⁻¹ * (s2 * ch / 2 + c2 * sh) := by
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  have hIinv : Complex.I⁻¹ = -Complex.I := Complex.inv_I
  have hid1 : (2 * (Complex.I * yc))⁻¹ * (s2 * Complex.I) = s2 / (2 * yc) := by
    rw [mul_comm Complex.I yc, mul_left_comm, mul_inv, mul_inv, hIinv]
    field_simp [hyc, Complex.I_ne_zero]
    ring_nf
    rw [hi]
    ring
  have hid2 : (Complex.I * yc)⁻¹ * c2 = -Complex.I * c2 / yc := by
    rw [mul_inv, hIinv]; ring
  rw [hid1, hid2]
  field_simp [hyc]
  ring_nf
  rw [hi]
  ring

/-- **Erratum 5 (`main.tex` lines 264 and 396–408)**:
For `L = shiftedRobinJumpSL` (`h = 1, H = 1`) and model `Ltilde = zeroPotentialJumpSL`
(`a₁ = 2i, a₂ = 1, b = 1, T = 2`), along Branch-1 eigenvalues `λ̃_{k1} = (i y_k)²` of `Ltilde`,
`Im(ρ̃_{k1} a₁) = 0` so the `[0, b]` weight is `θ_{k1} = 1`. Nevertheless, for every `x ∈ (1, 2]`
(e.g. `x = 3/2`), `‖L.phiRight λ̃_{k1} x‖ → +∞` exponentially (`≥ c * exp(k π / 4) / (k + 1)`),
refuting `|f_{k1}(x)| ≤ C` and membership `scaledFRight ∈ BoundedSeqV` on `(b, T]`. -/
theorem counterexample_literal_phi_k1_unbounded_on_right :
    ∀ (x : ℝ), x ∈ Ioc zeroPotentialJumpSL.b zeroPotentialJumpSL.T →
    ∀ (C : ℝ), ∃ k : ℕ, 1 ≤ k ∧
      C < ‖shiftedRobinJumpSL.phiRight ((zeroPotentialBranch1Rho k) ^ 2) x‖ := by
  intro x hx C
  simp only [zeroPotentialJumpSL_b, zeroPotentialJumpSL_T, mem_Ioc] at hx
  obtain ⟨hx1, hx2⟩ := hx
  set d : ℝ := x - 1
  have hd_pos : 0 < d := sub_pos.mpr hx1
  have hd_le : d ≤ 1 := by linarith
  have hx_mem : x ∈ Icc (1 : ℝ) 2 := ⟨hx1.le, hx2⟩
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hgrow : ∀ K : ℝ, ∃ k : ℕ, 1 ≤ k ∧
      K < (branch1Root k)⁻¹ * ((1 / 2 : ℝ) * Real.sinh (branch1Root k * d)) - 1 := by
    intro K
    set M : ℝ := max (4 / d) (max (24 * (max K 0 + 2) / d ^ 3) 4)
    set k : ℕ := Nat.ceil M + 1
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hkM : M ≤ (k : ℝ) :=
      (Nat.le_ceil M).trans (by exact_mod_cast Nat.le_succ (Nat.ceil M))
    have hy_gt := (branch1Root_spec hk1).1
    set y : ℝ := branch1Root k
    have hy_ge_k : (k : ℝ) ≤ y := by
      have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hy_pos : 0 < y := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    have hyd_ge4 : 4 ≤ y * d := by
      have h1 : 4 / d ≤ M := le_max_left _ _
      have h2 : 4 / d ≤ y := h1.trans (hkM.trans hy_ge_k)
      calc
        4 = (4 / d) * d := by field_simp [hd_pos.ne']
        _ ≤ y * d := by gcongr
    have hexp_ge : (y * d) ^ 3 / 6 ≤ Real.exp (y * d) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ y * d by positivity) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at hsum
      have hnonneg : 0 ≤ 1 + y * d + (y * d) ^ 2 / 2 := by positivity
      norm_num at hsum
      linarith
    have hexpn_le : Real.exp (-(y * d)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsinh_ge : Real.sinh (y * d) ≥ ((y * d) ^ 3 / 6 - 1) / 2 := by
      rw [Real.sinh_eq]; linarith
    have h1 : (y * d) ^ 3 / 6 - 1 ≥ (y * d) ^ 3 / 12 := by
      have h64 : (4 : ℝ) ^ 3 ≤ (y * d) ^ 3 := pow_le_pow_left₀ (by norm_num) hyd_ge4 3
      linarith
    have hsinh_ge2 : (y * d) ^ 3 / 24 ≤ Real.sinh (y * d) := by linarith
    have hy2_ge : 24 * (max K 0 + 2) / d ^ 3 ≤ y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hkM.trans hy_ge_k)
    have hmain : max K 0 + 2 ≤ y⁻¹ * ((1 / 2 : ℝ) * Real.sinh (y * d)) := by
      calc
        max K 0 + 2
            ≤ (d ^ 3 / 24) * y ^ 1 * 1 := by
              rw [pow_one, mul_one]
              calc
                max K 0 + 2 = (d ^ 3 / 24) * (24 * (max K 0 + 2) / d ^ 3) := by
                  field_simp [hd_pos.ne']
                _ ≤ (d ^ 3 / 24) * y := by gcongr
        _ ≤ (d ^ 3 / 48) * y ^ 2 := by
              have hy_ge4 : 4 ≤ y :=
                ((le_max_right _ _).trans (le_max_right _ _)).trans (hkM.trans hy_ge_k)
              nlinarith [pow_pos hd_pos 3]
        _ = y⁻¹ * ((1 / 2 : ℝ) * ((y * d) ^ 3 / 24)) := by field_simp [hy_pos.ne']; ring
        _ ≤ y⁻¹ * ((1 / 2 : ℝ) * Real.sinh (y * d)) := by gcongr
    refine ⟨k, hk1, ?_⟩
    have hKle : K ≤ max K 0 := le_max_left _ _
    linarith
  obtain ⟨k, hk1, hk_gt⟩ := hgrow C
  refine ⟨k, hk1, ?_⟩
  set y : ℝ := branch1Root k
  have hy_gt := (branch1Root_spec hk1).1
  have hy_lt := (branch1Root_spec hk1).2.1
  have hrel := (branch1Root_spec hk1).2.2
  have hy_pos : 0 < y := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have := Real.pi_pos
    nlinarith
  have hρ_ne : zeroPotentialBranch1Rho k ≠ 0 := by
    dsimp only [zeroPotentialBranch1Rho]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne')
  have hφ := shiftedRobinJumpSL_phiRight_eq (zeroPotentialBranch1Rho k) hρ_ne hx_mem
  have hcosh2 : Complex.cosh (2 * zeroPotentialBranch1Rho k) = (Real.cos (2 * y) : ℂ) := by
    have hid : 2 * zeroPotentialBranch1Rho k = ((2 * y : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho]; push_cast; ring
    rw [hid, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hsinh2 : Complex.sinh (2 * zeroPotentialBranch1Rho k) =
      (Real.sin (2 * y) : ℂ) * Complex.I := by
    have hid : 2 * zeroPotentialBranch1Rho k = ((2 * y : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho]; push_cast; ring
    rw [hid, Complex.sinh_mul_I, ← Complex.ofReal_sin]
  have hcos_xd : Complex.cos (zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ)) =
      (Real.cosh (y * d) : ℂ) := by
    have hid : zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ) =
        ((y * d : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho, d]; push_cast; ring
    rw [hid, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hsin_xd : Complex.sin (zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ)) =
      (Real.sinh (y * d) : ℂ) * Complex.I := by
    have hid : zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ) =
        ((y * d : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho, d]; push_cast; ring
    rw [hid, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hval : shiftedRobinJumpSL.phiRight ((zeroPotentialBranch1Rho k) ^ 2) x =
      (((Real.cos (2 * y) * Real.cosh (y * d) - 2 * Real.sin (2 * y) * Real.sinh (y * d)) +
        y⁻¹ * (Real.sin (2 * y) * Real.cosh (y * d) / 2 +
          Real.cos (2 * y) * Real.sinh (y * d)) : ℝ) : ℂ) := by
    rw [hφ, hcosh2, hsinh2, hcos_xd, hsin_xd]
    dsimp only [zeroPotentialBranch1Rho]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    have h_alg := shiftedRobin_imag_alg (Real.cos (2 * y) : ℂ) (Real.sin (2 * y) : ℂ)
      (Real.cosh (y * d) : ℂ) (Real.sinh (y * d) : ℂ) (y : ℂ) hyc
    rw [h_alg]
    push_cast
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  have hmain_bnd : |Real.cos (2 * y) * Real.cosh (y * d) -
      2 * Real.sin (2 * y) * Real.sinh (y * d)| ≤ 1 := by
    have hcosh_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have hsin_eq : 2 * Real.sin (2 * y) = Real.cos (2 * y) * (Real.sinh y / Real.cosh y) := by
      field_simp [hcosh_ne]
      linarith [hrel]
    have hid : Real.cos (2 * y) * Real.cosh (y * d) - 2 * Real.sin (2 * y) * Real.sinh (y * d) =
        Real.cos (2 * y) * (Real.cosh (y * (1 - d)) / Real.cosh y) := by
      rw [hsin_eq]
      have hcsub : Real.cosh (y * (1 - d)) =
          Real.cosh y * Real.cosh (y * d) - Real.sinh y * Real.sinh (y * d) := by
        have harg : y * (1 - d) = y - y * d := by ring
        rw [harg, Real.cosh_sub]
      rw [hcsub]
      field_simp [hcosh_ne]
    rw [hid, abs_mul, abs_div, abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)]
    have hcos1 : |Real.cos (2 * y)| ≤ 1 := Real.abs_cos_le_one _
    have hcosh_le : Real.cosh (y * (1 - d)) ≤ Real.cosh y := by
      rw [Real.cosh_le_cosh]
      have h1d0 : 0 ≤ 1 - d := sub_nonneg.mpr hd_le
      have h1d1 : 1 - d ≤ 1 := by linarith
      rw [abs_of_nonneg (mul_nonneg hy_pos.le h1d0), abs_of_pos hy_pos]
      nlinarith
    have hdiv_le : Real.cosh (y * (1 - d)) / Real.cosh y ≤ 1 :=
      (div_le_one (Real.cosh_pos _)).mpr hcosh_le
    nlinarith [abs_nonneg (Real.cos (2 * y)),
      div_nonneg (Real.cosh_pos (y * (1 - d))).le (Real.cosh_pos y).le]
  have htail_bnd : (1 / 2 : ℝ) * y⁻¹ * Real.sinh (y * d) ≤
      |y⁻¹ * (Real.sin (2 * y) * Real.cosh (y * d) / 2 +
        Real.cos (2 * y) * Real.sinh (y * d))| := by
    set α : ℝ := 2 * y - (k : ℝ) * Real.pi
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_lt : α < Real.pi / 3 := by dsimp only [α]; linarith
    have h2y : 2 * y = α + (k : ℕ) * Real.pi := by dsimp only [α]; ring
    have hcos_eq : Real.cos (2 * y) = (-1 : ℝ) ^ k * Real.cos α := by
      rw [h2y, Real.cos_add_nat_mul_pi, mul_comm]
    have hsin_eq : Real.sin (2 * y) = (-1 : ℝ) ^ k * Real.sin α := by
      rw [h2y, Real.sin_add_nat_mul_pi, mul_comm]
    have hcos_α : 1 / 2 < Real.cos α := by
      have h1 := Real.strictAntiOn_cos ⟨hα_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_lt
      rwa [Real.cos_pi_div_three] at h1
    have hsin_α : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    rw [hcos_eq, hsin_eq]
    have hfac : y⁻¹ * (((-1 : ℝ) ^ k * Real.sin α) * Real.cosh (y * d) / 2 +
          ((-1 : ℝ) ^ k * Real.cos α) * Real.sinh (y * d)) =
        (-1 : ℝ) ^ k * (y⁻¹ * (Real.sin α * Real.cosh (y * d) / 2 +
          Real.cos α * Real.sinh (y * d))) := by ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsinh_pos : 0 < Real.sinh (y * d) := Real.sinh_pos_iff.mpr (mul_pos hy_pos hd_pos)
    have hcosh_pos : 0 < Real.cosh (y * d) := Real.cosh_pos _
    have hsum_pos : 0 < y⁻¹ * (Real.sin α * Real.cosh (y * d) / 2 +
        Real.cos α * Real.sinh (y * d)) := by positivity
    rw [abs_of_pos hsum_pos]
    have hyinv_pos : 0 < y⁻¹ := inv_pos.mpr hy_pos
    have h1 : (1 / 2 : ℝ) * Real.sinh (y * d) ≤
        Real.sin α * Real.cosh (y * d) / 2 + Real.cos α * Real.sinh (y * d) := by
      nlinarith
    calc
      (1 / 2 : ℝ) * y⁻¹ * Real.sinh (y * d) = y⁻¹ * ((1 / 2 : ℝ) * Real.sinh (y * d)) := by ring
      _ ≤ y⁻¹ * (Real.sin α * Real.cosh (y * d) / 2 + Real.cos α * Real.sinh (y * d)) :=
            mul_le_mul_of_nonneg_left h1 hyinv_pos.le
  have hrev := abs_sub_abs_le_abs_sub
    (y⁻¹ * (Real.sin (2 * y) * Real.cosh (y * d) / 2 + Real.cos (2 * y) * Real.sinh (y * d)))
    (-(Real.cos (2 * y) * Real.cosh (y * d) - 2 * Real.sin (2 * y) * Real.sinh (y * d)))
  rw [abs_neg, sub_neg_eq_add] at hrev
  have hcomm :
      (Real.cos (2 * y) * Real.cosh (y * d) - 2 * Real.sin (2 * y) * Real.sinh (y * d)) +
          y⁻¹ * (Real.sin (2 * y) * Real.cosh (y * d) / 2 +
            Real.cos (2 * y) * Real.sinh (y * d)) =
        y⁻¹ * (Real.sin (2 * y) * Real.cosh (y * d) / 2 +
            Real.cos (2 * y) * Real.sinh (y * d)) +
          (Real.cos (2 * y) * Real.cosh (y * d) -
            2 * Real.sin (2 * y) * Real.sinh (y * d)) := by ring
  rw [hcomm]
  linarith

/-- **Erratum 5 (`main.tex` lines 396–408)**:
With the `[0, b]` weight `θ_k = 1` along Branch-1 roots `λ̃_{k1} = (zeroPotentialBranch1Rho k)²`,
`scaledFRight` for `L = shiftedRobinJumpSL` is unbounded on `(b, T]` (`scaledFRight ∉ BoundedSeqV`),
contradicting Eq. `(3.4)` and Theorem 3.2's uniform bound on `[0, T]`. -/
theorem counterexample_literal_mainEq_unbounded_on_right
    (rho Mseq Mtseq : ℕ → ℂ) (x : ℝ)
    (hx : x ∈ Ioc zeroPotentialJumpSL.b zeroPotentialJumpSL.T) :
    ¬ ∃ C : ℝ, ∀ u : SpectralMapIdx,
      ‖scaledFRight shiftedRobinJumpSL (fun k ↦ rho k ^ 2)
        (fun k ↦ zeroPotentialBranch1Rho k ^ 2)
        (xiSeq rho zeroPotentialBranch1Rho Mseq Mtseq (fun _ ↦ 1))
        (fun _ ↦ 1) u x‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, _, hgt⟩ := counterexample_literal_phi_k1_unbounded_on_right x hx C
  have hle := hC (k, 1)
  simp only [scaledFRight_one, Complex.ofReal_one, div_one, phiPairRight_apply, zPair_one] at hle
  linarith

/-- Rescaling on `[b, T]` by `‖expGrowthE L.a₂ ρ (x - b)‖ = exp(|Im(ρ a₂)| (x - b))`
keeps `phiRight` bounded uniformly along `zeroPotentialBranch1Rho k` for `x ∈ [1, 2]`. -/
theorem phiRight_rescaled_bounded_on_right :
    ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Icc (1 : ℝ) 2,
      ‖shiftedRobinJumpSL.phiRight ((zeroPotentialBranch1Rho k) ^ 2) x‖ /
        ‖expGrowthE shiftedRobinJumpSL.a₂ (zeroPotentialBranch1Rho k) (x - 1)‖ ≤ 5 := by
  intro k hk x hx
  set y : ℝ := branch1Root k
  have hy_gt := (branch1Root_spec hk).1
  have hy_pos : 0 < y := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := Real.pi_pos
    nlinarith
  have hy_ge1 : 1 ≤ y := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := Real.pi_gt_three
    nlinarith
  have hρ_ne : zeroPotentialBranch1Rho k ≠ 0 := by
    dsimp only [zeroPotentialBranch1Rho]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne')
  have hφ := shiftedRobinJumpSL_phiRight_eq (zeroPotentialBranch1Rho k) hρ_ne hx
  set d : ℝ := x - 1
  have hd0 : 0 ≤ d := sub_nonneg.mpr hx.1
  have hcosh2 : Complex.cosh (2 * zeroPotentialBranch1Rho k) = (Real.cos (2 * y) : ℂ) := by
    have hid : 2 * zeroPotentialBranch1Rho k = ((2 * y : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho]; push_cast; ring
    rw [hid, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hsinh2 : Complex.sinh (2 * zeroPotentialBranch1Rho k) =
      (Real.sin (2 * y) : ℂ) * Complex.I := by
    have hid : 2 * zeroPotentialBranch1Rho k = ((2 * y : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho]; push_cast; ring
    rw [hid, Complex.sinh_mul_I, ← Complex.ofReal_sin]
  have hcos_xd : Complex.cos (zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ)) =
      (Real.cosh (y * d) : ℂ) := by
    have hid : zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ) =
        ((y * d : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho, d]; push_cast; ring
    rw [hid, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hsin_xd : Complex.sin (zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ)) =
      (Real.sinh (y * d) : ℂ) * Complex.I := by
    have hid : zeroPotentialBranch1Rho k * ((x - 1 : ℝ) : ℂ) =
        ((y * d : ℝ) : ℂ) * Complex.I := by
      dsimp only [zeroPotentialBranch1Rho, d]; push_cast; ring
    rw [hid, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hE : ‖expGrowthE shiftedRobinJumpSL.a₂ (zeroPotentialBranch1Rho k) (x - 1)‖ =
      Real.exp (y * d) := by
    rw [norm_expGrowthE]
    have ha₂ : shiftedRobinJumpSL.a₂ = 1 := rfl
    rw [ha₂, mul_one]
    have him : (zeroPotentialBranch1Rho k).im = y := by
      dsimp only [zeroPotentialBranch1Rho]; simp [y]
    rw [him, abs_of_pos hy_pos]
  have hcosh_le : Real.cosh (y * d) ≤ Real.exp (y * d) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(y * d)) ≤ Real.exp (y * d) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hsinh_le : |Real.sinh (y * d)| ≤ Real.exp (y * d) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hy_pos.le hd0)), Real.sinh_eq]
    have h1 : 0 < Real.exp (-(y * d)) := Real.exp_pos _
    linarith [Real.exp_pos (y * d)]
  have hphi_le : ‖shiftedRobinJumpSL.phiRight ((zeroPotentialBranch1Rho k) ^ 2) x‖ ≤
      5 * Real.exp (y * d) := by
    rw [hφ, hcosh2, hsinh2, hcos_xd, hsin_xd]
    dsimp only [zeroPotentialBranch1Rho]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    have h_alg := shiftedRobin_imag_alg (Real.cos (2 * y) : ℂ) (Real.sin (2 * y) : ℂ)
      (Real.cosh (y * d) : ℂ) (Real.sinh (y * d) : ℂ) (y : ℂ) hyc
    have h_alg' :
        ((Real.cos (2 * y) : ℂ) +
            (2 * (Complex.I * (y : ℂ)))⁻¹ * ((Real.sin (2 * y) : ℂ) * Complex.I)) *
              (Real.cosh (y * d) : ℂ) +
            (2 * ((Real.sin (2 * y) : ℂ) * Complex.I) + (Complex.I * (y : ℂ))⁻¹ *
                (Real.cos (2 * y) : ℂ)) *
              ((Real.sinh (y * d) : ℂ) * Complex.I) =
          (((Real.cos (2 * y) + (2 * y)⁻¹ * Real.sin (2 * y)) * Real.cosh (y * d) -
            (2 * Real.sin (2 * y) - y⁻¹ * Real.cos (2 * y)) * Real.sinh (y * d) : ℝ) : ℂ) := by
      rw [h_alg]
      push_cast
      ring
    rw [h_alg', Complex.norm_real, Real.norm_eq_abs]
    have hcos_bnd : |Real.cos (2 * y)| ≤ 1 := Real.abs_cos_le_one _
    have hsin_bnd : |Real.sin (2 * y)| ≤ 1 := Real.abs_sin_le_one _
    have hyinv : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy_ge1
    have hterm1 : |(2 * y)⁻¹ * Real.sin (2 * y)| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos (by positivity)]
      have h2yinv : (2 * y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [abs_nonneg (Real.sin (2 * y))]
    have hterm2 : |y⁻¹ * Real.cos (2 * y)| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hy_pos]
      nlinarith [abs_nonneg (Real.cos (2 * y))]
    have hterm3 : |2 * Real.sin (2 * y)| ≤ 2 := by
      rw [abs_mul, abs_of_pos zero_lt_two]; linarith
    calc
      |((Real.cos (2 * y) + (2 * y)⁻¹ * Real.sin (2 * y)) * Real.cosh (y * d) -
          (2 * Real.sin (2 * y) - y⁻¹ * Real.cos (2 * y)) * Real.sinh (y * d))|
          ≤ |(Real.cos (2 * y) + (2 * y)⁻¹ * Real.sin (2 * y)) * Real.cosh (y * d)| +
              |(2 * Real.sin (2 * y) - y⁻¹ * Real.cos (2 * y)) * Real.sinh (y * d)| :=
            abs_sub _ _
      _ = |Real.cos (2 * y) + (2 * y)⁻¹ * Real.sin (2 * y)| * Real.cosh (y * d) +
              |2 * Real.sin (2 * y) - y⁻¹ * Real.cos (2 * y)| * |Real.sinh (y * d)| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
      _ ≤ (|Real.cos (2 * y)| + |(2 * y)⁻¹ * Real.sin (2 * y)|) * Real.exp (y * d) +
              (|2 * Real.sin (2 * y)| + |y⁻¹ * Real.cos (2 * y)|) * Real.exp (y * d) := by
            gcongr
            · exact abs_add_le _ _
            · exact abs_sub _ _
      _ ≤ (1 + 1) * Real.exp (y * d) + (2 + 1) * Real.exp (y * d) := by gcongr
      _ = 5 * Real.exp (y * d) := by ring
  rw [hE]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hphi_le

end Papers.arxiv_2402_05697
