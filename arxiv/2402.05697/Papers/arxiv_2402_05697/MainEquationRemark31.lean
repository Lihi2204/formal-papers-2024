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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Constant Benchmark Operators and Weyl Asymptotics (`MainEquationRemark31`)

This module introduces `constPotentialJumpSL c` (`T = 2, b = 1, q ≡ c, a₁ = 2i, a₂ = 1,
h = H = 0, d₁ = 1, d₂ = 0`, agreeing with `zeroPotentialJumpSL` at `c = 0`) and derives
closed-form fundamental solutions and quantitative exponential bounds for `M(λ_k)` and
`Φ(x, λ_k)` along `λ_k = (2 k π)²`.

Companion module `Papers.arxiv-2402.05697.MainEquationRemark31Limit` completes the Remark 3.1
Eq. `(3.7)` `O(1/λ)` limit theorem and the Erratum 6 counterexample.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 503–509.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2402_05697

/-- Piecewise-constant potential operator with `T = 2, b = 1, q ≡ c, a₁ = 2i, a₂ = 1, h = H = 0,
d₁ = 1, d₂ = 0`. For `c = 0`, this equals `zeroPotentialJumpSL`. -/
@[expose]
def constPotentialJumpSL (c : ℂ) : JumpSturmLiouville where
  T := 2
  b := 1
  q := fun _ ↦ c
  a₁ := 2 * Complex.I
  a₂ := 1
  h := 0
  H := 0
  d₁ := 1
  d₂ := 0
  hb_pos := zero_lt_one
  hb_lt := one_lt_two
  hq_int := intervalIntegrable_const
  ha₁_ne := mul_ne_zero two_ne_zero Complex.I_ne_zero
  ha₂_ne := one_ne_zero
  hd₁_ne := one_ne_zero
  hd₁_arg := hasUpperHalfArg_one

theorem constPotentialJumpSL_a₁ (c : ℂ) : (constPotentialJumpSL c).a₁ = 2 * Complex.I := rfl

theorem constPotentialJumpSL_b (c : ℂ) : (constPotentialJumpSL c).b = 1 := rfl

theorem constPotentialJumpSL_q (c : ℂ) (x : ℝ) : (constPotentialJumpSL c).q x = c := rfl

/-- Closed-form left fundamental solutions `φ(x, λ)` and `S(x, λ)` on `constPotentialJumpSL c`
for `λ = (s² + c) / a₁²` (`s ≠ 0`) and `x ∈ [0, 1]`. -/
theorem constPotentialJumpSL_sols_left_eq (c s : ℂ) (hs : s ≠ 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (constPotentialJumpSL c).phiLeft ((s ^ 2 + c) / (constPotentialJumpSL c).a₁ ^ 2) x =
        Complex.cos (s * (x : ℂ)) ∧
      (constPotentialJumpSL c).solSLeft ((s ^ 2 + c) / (constPotentialJumpSL c).a₁ ^ 2) x =
        Complex.sin (s * (x : ℂ)) / s := by
  let L := constPotentialJumpSL c
  let lam : ℂ := (s ^ 2 + c) / L.a₁ ^ 2
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have ha₁_sq : L.a₁ ^ 2 ≠ 0 := pow_ne_zero 2 L.ha₁_ne
  have hcoef : c - lam * L.a₁ ^ 2 = -s ^ 2 := by
    dsimp only [lam]
    rw [div_mul_cancel₀ _ ha₁_sq]
    ring
  have harg : Continuous (fun t : ℝ ↦ s * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hphi_sol : IsIntervalODESol L.q L.a₁ lam 0 1
      (fun t ↦ Complex.cos (s * (t : ℂ))) (fun t ↦ -s * Complex.sin (s * (t : ℂ))) := by
    refine ⟨(Complex.continuous_cos.comp harg).continuousOn,
      (continuous_const.mul (Complex.continuous_sin.comp harg)).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun u : ℝ ↦ s * (u : ℂ)) s t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul s
      have hd := (Complex.hasDerivAt_cos (s * (t : ℂ))).comp t h1
      have hderiv_eq : -Complex.sin (s * (t : ℂ)) * s = -s * Complex.sin (s * (t : ℂ)) := by ring
      exact (hd.congr_deriv hderiv_eq).hasDerivWithinAt
    · have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun v : ℝ ↦ -s * Complex.sin (s * (v : ℂ)))
            ((L.q u - lam * L.a₁ ^ 2) * Complex.cos (s * (u : ℂ))) u := by
        intro u _
        have h1 : HasDerivAt (fun v : ℝ ↦ s * (v : ℂ)) s u := by
          simpa using ((hasDerivAt_id u).ofReal_comp).const_mul s
        have hs' := ((Complex.hasDerivAt_sin (s * (u : ℂ))).comp u h1).const_mul (-s)
        refine hs'.congr_deriv ?_
        have hqu : L.q u = c := rfl
        rw [hqu, hcoef]
        ring
      have hint : IntervalIntegrable
          (fun u ↦ (L.q u - lam * L.a₁ ^ 2) * Complex.cos (s * (u : ℂ))) volume 0 t := by
        have hcont : Continuous (fun u : ℝ ↦ (c - lam * L.a₁ ^ 2) * Complex.cos (s * (u : ℂ))) :=
          continuous_const.mul (Complex.continuous_cos.comp harg)
        exact hcont.intervalIntegrable _ _
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hs_sol : IsIntervalODESol L.q L.a₁ lam 0 1
      (fun t ↦ Complex.sin (s * (t : ℂ)) / s) (fun t ↦ Complex.cos (s * (t : ℂ))) := by
    refine ⟨((Complex.continuous_sin.comp harg).div_const s).continuousOn,
      (Complex.continuous_cos.comp harg).continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun u : ℝ ↦ s * (u : ℂ)) s t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul s
      have hd := ((Complex.hasDerivAt_sin (s * (t : ℂ))).comp t h1).div_const s
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      field_simp [hs]
    · have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun v : ℝ ↦ Complex.cos (s * (v : ℂ)))
            ((L.q u - lam * L.a₁ ^ 2) * (Complex.sin (s * (u : ℂ)) / s)) u := by
        intro u _
        have h1 : HasDerivAt (fun v : ℝ ↦ s * (v : ℂ)) s u := by
          simpa using ((hasDerivAt_id u).ofReal_comp).const_mul s
        have hc' := (Complex.hasDerivAt_cos (s * (u : ℂ))).comp u h1
        refine hc'.congr_deriv ?_
        have hqu : L.q u = c := rfl
        rw [hqu, hcoef]
        field_simp [hs]
      have hint : IntervalIntegrable
          (fun u ↦ (L.q u - lam * L.a₁ ^ 2) * (Complex.sin (s * (u : ℂ)) / s)) volume 0 t := by
        have hcont : Continuous
            (fun u : ℝ ↦ (c - lam * L.a₁ ^ 2) * (Complex.sin (s * (u : ℂ)) / s)) :=
          continuous_const.mul ((Complex.continuous_sin.comp harg).div_const s)
        exact hcont.intervalIntegrable _ _
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphi_int : IntervalIntegrable L.q volume 0 1 := by
    have hb1 : L.b = 1 := rfl
    simpa [hb1] using L.hq_int_left
  have hphiL_sol : IsIntervalODESol L.q L.a₁ lam 0 1 (L.phiLeft lam) (L.phiDerivLeft lam) := by
    have hb1 : L.b = 1 := rfl
    simpa [hb1] using (L.phi_isJumpODESol lam).1
  have hSL_sol : IsIntervalODESol L.q L.a₁ lam 0 1 (L.solSLeft lam) (L.solSDerivLeft lam) := by
    have hb1 : L.b = 1 := rfl
    simpa [hb1] using (L.solS_isJumpODESol lam).1
  have h1 := (intervalODESol_unique_forward h01 hphi_int hphiL_sol hphi_sol
    (by simp [L]) (by simp [L, constPotentialJumpSL]) x hx).1
  have h2 := (intervalODESol_unique_forward h01 hphi_int hSL_sol hs_sol
    (by simp [L]) (by simp [L]) x hx).1
  exact ⟨h1, h2⟩

theorem constPotentialJumpSL_sols_left_hyperbolic (c : ℝ) {w : ℝ} (hw : 0 < w)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let L := constPotentialJumpSL (c : ℂ)
    let lam : ℂ := (((w ^ 2 - c) / 4 : ℝ) : ℂ)
    L.phiLeft lam x = (Real.cosh (w * x) : ℂ) ∧
      L.phiDerivLeft lam x = (w * Real.sinh (w * x) : ℂ) ∧
      L.solSLeft lam x = (Real.sinh (w * x) / w : ℂ) ∧
      L.solSDerivLeft lam x = (Real.cosh (w * x) : ℂ) := by
  intro L lam
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hcoef : (c : ℂ) - lam * L.a₁ ^ 2 = (w ^ 2 : ℂ) := by
    dsimp only [lam, L]
    rw [constPotentialJumpSL_a₁]
    have ha1sq : (2 * Complex.I) ^ 2 = -4 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [ha1sq]
    push_cast
    ring
  have hphi_int : IntervalIntegrable L.q volume 0 1 := by
    have hb1 : L.b = 1 := rfl; simpa [hb1] using L.hq_int_left
  let y1 : ℝ → ℂ := fun t ↦ (Real.cosh (w * t) : ℂ)
  let y1' : ℝ → ℂ := fun t ↦ (w * Real.sinh (w * t) : ℂ)
  let y2 : ℝ → ℂ := fun t ↦ (Real.sinh (w * t) / w : ℂ)
  let y2' : ℝ → ℂ := fun t ↦ (Real.cosh (w * t) : ℂ)
  have hc_y1 : Continuous y1 := by dsimp only [y1]; fun_prop
  have hc_y1' : Continuous y1' := by dsimp only [y1']; fun_prop
  have hc_y2 : Continuous y2 := by dsimp only [y2]; fun_prop
  have hy1_sol : IsIntervalODESol L.q L.a₁ lam 0 1 y1 y1' := by
    refine ⟨hc_y1.continuousOn, hc_y1'.continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hd := ((Real.hasDerivAt_cosh (w * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul w)).ofReal_comp
      exact (hd.congr_deriv (by dsimp only [y1']; push_cast; ring)).hasDerivWithinAt
    · have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
          HasDerivAt y1' ((L.q u - lam * L.a₁ ^ 2) * y1 u) u := by
        intro u _
        have hwu : HasDerivAt (fun v : ℝ ↦ w * v) w u := by
          simpa using (hasDerivAt_id u).const_mul w
        have hsh : HasDerivAt (fun v : ℝ ↦ Real.sinh (w * v)) (Real.cosh (w * u) * w) u :=
          (Real.hasDerivAt_sinh (w * u)).comp u hwu
        have hd := (hsh.ofReal_comp).const_mul (w : ℂ)
        refine hd.congr_deriv ?_
        have hqu : L.q u = (c : ℂ) := rfl
        rw [hqu, hcoef]
        dsimp only [y1]
        push_cast; ring
      have hint : IntervalIntegrable
          (fun u ↦ (L.q u - lam * L.a₁ ^ 2) * y1 u) volume 0 t := by
        have hcont : Continuous (fun u : ℝ ↦ ((c : ℂ) - lam * L.a₁ ^ 2) * y1 u) :=
          continuous_const.mul hc_y1
        exact hcont.intervalIntegrable _ _
      simpa [y1'] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hy2_sol : IsIntervalODESol L.q L.a₁ lam 0 1 y2 y2' := by
    refine ⟨hc_y2.continuousOn, hc_y1.continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hwt : HasDerivAt (fun v : ℝ ↦ w * v) w t := by
        simpa using (hasDerivAt_id t).const_mul w
      have hsh : HasDerivAt (fun v : ℝ ↦ Real.sinh (w * v)) (Real.cosh (w * t) * w) t :=
        (Real.hasDerivAt_sinh (w * t)).comp t hwt
      have hd := (hsh.ofReal_comp).div_const (w : ℂ)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      dsimp only [y2']
      have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      push_cast
      field_simp [hwc]
    · have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
          HasDerivAt y2' ((L.q u - lam * L.a₁ ^ 2) * y2 u) u := by
        intro u _
        have hd := ((Real.hasDerivAt_cosh (w * u)).comp u
          (by simpa using (hasDerivAt_id u).const_mul w)).ofReal_comp
        refine hd.congr_deriv ?_
        have hqu : L.q u = (c : ℂ) := rfl
        rw [hqu, hcoef]
        have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
        dsimp only [y2]
        push_cast; field_simp [hwc]
      have hint : IntervalIntegrable
          (fun u ↦ (L.q u - lam * L.a₁ ^ 2) * y2 u) volume 0 t := by
        have hcont : Continuous (fun u : ℝ ↦ ((c : ℂ) - lam * L.a₁ ^ 2) * y2 u) :=
          continuous_const.mul hc_y2
        exact hcont.intervalIntegrable _ _
      simpa [y2'] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphiL_sol : IsIntervalODESol L.q L.a₁ lam 0 1 (L.phiLeft lam) (L.phiDerivLeft lam) := by
    have hb1 : L.b = 1 := rfl; simpa [hb1] using (L.phi_isJumpODESol lam).1
  have hSL_sol : IsIntervalODESol L.q L.a₁ lam 0 1 (L.solSLeft lam) (L.solSDerivLeft lam) := by
    have hb1 : L.b = 1 := rfl; simpa [hb1] using (L.solS_isJumpODESol lam).1
  have hu1 := intervalODESol_unique_forward h01 hphi_int hphiL_sol hy1_sol
    (by simp [L, y1]) (by simp [L, constPotentialJumpSL, y1']) x hx
  have hu2 := intervalODESol_unique_forward h01 hphi_int hSL_sol hy2_sol
    (by simp [L, y2]) (by simp [L, y2']) x hx
  exact ⟨hu1.1, hu1.2, hu2.1, hu2.2⟩

private lemma constPotentialJumpSL_phiRight_sol (c : ℝ) {ρ u : ℂ} (hu : u ≠ 0)
    (hcu : (c : ℂ) - ρ ^ 2 = -(u ^ 2)) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    let L := constPotentialJumpSL (c : ℂ)
    let lam : ℂ := ρ ^ 2
    L.phiRight lam x =
        L.phiLeft lam 1 * Complex.cos (u * ((x - 1 : ℝ) : ℂ)) +
          (L.phiDerivLeft lam 1 / u) * Complex.sin (u * ((x - 1 : ℝ) : ℂ)) ∧
      L.phiDerivRight lam x =
        -u * L.phiLeft lam 1 * Complex.sin (u * ((x - 1 : ℝ) : ℂ)) +
          L.phiDerivLeft lam 1 * Complex.cos (u * ((x - 1 : ℝ) : ℂ)) := by
  intro L lam
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  let A : ℂ := L.phiLeft lam 1
  let B : ℂ := L.phiDerivLeft lam 1 / u
  let y : ℝ → ℂ := fun t ↦
    A * Complex.cos (u * ((t - 1 : ℝ) : ℂ)) + B * Complex.sin (u * ((t - 1 : ℝ) : ℂ))
  let y' : ℝ → ℂ := fun t ↦
    -u * A * Complex.sin (u * ((t - 1 : ℝ) : ℂ)) +
      L.phiDerivLeft lam 1 * Complex.cos (u * ((t - 1 : ℝ) : ℂ))
  have harg : Continuous (fun t : ℝ ↦ u * ((t - 1 : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
  have hy_sol : IsIntervalODESol L.q L.a₂ lam 1 2 y y' := by
    refine ⟨((continuous_const.mul (Complex.continuous_cos.comp harg)).add
        (continuous_const.mul (Complex.continuous_sin.comp harg))).continuousOn,
      ((continuous_const.mul (Complex.continuous_sin.comp harg)).add
        (continuous_const.mul (Complex.continuous_cos.comp harg))).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ u * ((s - 1 : ℝ) : ℂ)) u t := by
        simpa using (((hasDerivAt_id t).sub_const (1 : ℝ)).ofReal_comp).const_mul u
      have hc := ((Complex.hasDerivAt_cos (u * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul A
      have hs := ((Complex.hasDerivAt_sin (u * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul B
      have hderiv_eq :
          A * (-Complex.sin (u * ((t - 1 : ℝ) : ℂ)) * u) +
            B * (Complex.cos (u * ((t - 1 : ℝ) : ℂ)) * u) = y' t := by
        dsimp only [y', B]
        field_simp [hu]
      exact ((hc.add hs).congr_deriv hderiv_eq).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (1 : ℝ) t,
          HasDerivAt y' ((L.q s - lam * L.a₂ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun v : ℝ ↦ u * ((v - 1 : ℝ) : ℂ)) u s := by
          simpa using (((hasDerivAt_id s).sub_const (1 : ℝ)).ofReal_comp).const_mul u
        have hs := ((Complex.hasDerivAt_sin (u * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul (-u * A)
        have hc := ((Complex.hasDerivAt_cos (u * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul
          (L.phiDerivLeft lam 1)
        refine (hs.add hc).congr_deriv ?_
        dsimp only [y, B]
        have hqs : L.q s = (c : ℂ) := rfl
        have ha₂ : L.a₂ = 1 := rfl
        rw [hqs, ha₂]
        have hlam2 : (c : ℂ) - lam * 1 ^ 2 = -(u ^ 2) := by simpa [lam] using hcu
        rw [hlam2]
        field_simp [hu]
        ring
      have hint : IntervalIntegrable (fun s ↦ (L.q s - lam * L.a₂ ^ 2) * y s) volume 1 t := by
        have hcont : Continuous (fun s : ℝ ↦ ((c : ℂ) - lam * L.a₂ ^ 2) * y s) :=
          continuous_const.mul ((continuous_const.mul (Complex.continuous_cos.comp harg)).add
            (continuous_const.mul (Complex.continuous_sin.comp harg)))
        exact hcont.intervalIntegrable _ _
      simpa [y'] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphiR_sol : IsIntervalODESol L.q L.a₂ lam 1 2
      (L.phiRight lam) (L.phiDerivRight lam) := by
    have hb1 : L.b = 1 := rfl
    have hT2 : L.T = 2 := rfl
    simpa [hb1, hT2] using (L.phi_isJumpODESol lam).2.1
  have hphiR_int : IntervalIntegrable L.q volume 1 2 := by
    have hb1 : L.b = 1 := rfl
    have hT2 : L.T = 2 := rfl
    simpa [hb1, hT2] using L.hq_int_right
  have hy1 : L.phiRight lam 1 = y 1 := by
    have hj := (L.phi_isJumpODESol lam).2.2.1
    change L.phiRight lam 1 = 1 * L.phiLeft lam 1 at hj
    rw [hj]
    simp [y, A]
  have hy'1 : L.phiDerivRight lam 1 = y' 1 := by
    have hj := (L.phi_isJumpODESol lam).2.2.2
    change L.phiDerivRight lam 1 = L.phiDerivLeft lam 1 / 1 + 0 * L.phiLeft lam 1 at hj
    rw [hj]
    simp [y']
  exact intervalODESol_unique_forward h12 hphiR_int hphiR_sol hy_sol hy1 hy'1 x hx

private lemma constPotentialJumpSL_solSRight_sol (c : ℝ) {ρ u : ℂ} (hu : u ≠ 0)
    (hcu : (c : ℂ) - ρ ^ 2 = -(u ^ 2)) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    let L := constPotentialJumpSL (c : ℂ)
    let lam : ℂ := ρ ^ 2
    L.solSRight lam x =
        L.solSLeft lam 1 * Complex.cos (u * ((x - 1 : ℝ) : ℂ)) +
          (L.solSDerivLeft lam 1 / u) * Complex.sin (u * ((x - 1 : ℝ) : ℂ)) ∧
      L.solSDerivRight lam x =
        -u * L.solSLeft lam 1 * Complex.sin (u * ((x - 1 : ℝ) : ℂ)) +
          L.solSDerivLeft lam 1 * Complex.cos (u * ((x - 1 : ℝ) : ℂ)) := by
  intro L lam
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  let A : ℂ := L.solSLeft lam 1
  let B : ℂ := L.solSDerivLeft lam 1 / u
  let y : ℝ → ℂ := fun t ↦
    A * Complex.cos (u * ((t - 1 : ℝ) : ℂ)) + B * Complex.sin (u * ((t - 1 : ℝ) : ℂ))
  let y' : ℝ → ℂ := fun t ↦
    -u * A * Complex.sin (u * ((t - 1 : ℝ) : ℂ)) +
      L.solSDerivLeft lam 1 * Complex.cos (u * ((t - 1 : ℝ) : ℂ))
  have harg : Continuous (fun t : ℝ ↦ u * ((t - 1 : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
  have hy_sol : IsIntervalODESol L.q L.a₂ lam 1 2 y y' := by
    refine ⟨((continuous_const.mul (Complex.continuous_cos.comp harg)).add
        (continuous_const.mul (Complex.continuous_sin.comp harg))).continuousOn,
      ((continuous_const.mul (Complex.continuous_sin.comp harg)).add
        (continuous_const.mul (Complex.continuous_cos.comp harg))).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ u * ((s - 1 : ℝ) : ℂ)) u t := by
        simpa using (((hasDerivAt_id t).sub_const (1 : ℝ)).ofReal_comp).const_mul u
      have hc := ((Complex.hasDerivAt_cos (u * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul A
      have hs := ((Complex.hasDerivAt_sin (u * ((t - 1 : ℝ) : ℂ))).comp t h1).const_mul B
      have hderiv_eq :
          A * (-Complex.sin (u * ((t - 1 : ℝ) : ℂ)) * u) +
            B * (Complex.cos (u * ((t - 1 : ℝ) : ℂ)) * u) = y' t := by
        dsimp only [y', B]
        field_simp [hu]
      exact ((hc.add hs).congr_deriv hderiv_eq).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (1 : ℝ) t,
          HasDerivAt y' ((L.q s - lam * L.a₂ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun v : ℝ ↦ u * ((v - 1 : ℝ) : ℂ)) u s := by
          simpa using (((hasDerivAt_id s).sub_const (1 : ℝ)).ofReal_comp).const_mul u
        have hs := ((Complex.hasDerivAt_sin (u * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul (-u * A)
        have hc := ((Complex.hasDerivAt_cos (u * ((s - 1 : ℝ) : ℂ))).comp s h1).const_mul
          (L.solSDerivLeft lam 1)
        refine (hs.add hc).congr_deriv ?_
        dsimp only [y, B]
        have hqs : L.q s = (c : ℂ) := rfl
        have ha₂ : L.a₂ = 1 := rfl
        rw [hqs, ha₂]
        have hlam2 : (c : ℂ) - lam * 1 ^ 2 = -(u ^ 2) := by simpa [lam] using hcu
        rw [hlam2]
        field_simp [hu]
        ring
      have hint : IntervalIntegrable (fun s ↦ (L.q s - lam * L.a₂ ^ 2) * y s) volume 1 t := by
        have hcont : Continuous (fun s : ℝ ↦ ((c : ℂ) - lam * L.a₂ ^ 2) * y s) :=
          continuous_const.mul ((continuous_const.mul (Complex.continuous_cos.comp harg)).add
            (continuous_const.mul (Complex.continuous_sin.comp harg)))
        exact hcont.intervalIntegrable _ _
      simpa [y'] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphiR_sol : IsIntervalODESol L.q L.a₂ lam 1 2
      (L.solSRight lam) (L.solSDerivRight lam) := by
    have hb1 : L.b = 1 := rfl
    have hT2 : L.T = 2 := rfl
    simpa [hb1, hT2] using (L.solS_isJumpODESol lam).2.1
  have hphiR_int : IntervalIntegrable L.q volume 1 2 := by
    have hb1 : L.b = 1 := rfl
    have hT2 : L.T = 2 := rfl
    simpa [hb1, hT2] using L.hq_int_right
  have hy1 : L.solSRight lam 1 = y 1 := by
    have hj := (L.solS_isJumpODESol lam).2.2.1
    change L.solSRight lam 1 = 1 * L.solSLeft lam 1 at hj
    rw [hj]
    simp [y, A]
  have hy'1 : L.solSDerivRight lam 1 = y' 1 := by
    have hj := (L.solS_isJumpODESol lam).2.2.2
    change L.solSDerivRight lam 1 = L.solSDerivLeft lam 1 / 1 + 0 * L.solSLeft lam 1 at hj
    rw [hj]
    simp [y']
  exact intervalODESol_unique_forward h12 hphiR_int hphiR_sol hy_sol hy1 hy'1 x hx

lemma constPotentialJumpSL_weylM_add_inv_bound (c : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hk_large : |c| ≤ (k : ℝ)) :
    let ρ : ℝ := 2 * (k : ℝ) * Real.pi
    let w : ℝ := Real.sqrt (4 * ρ ^ 2 + c)
    let L := constPotentialJumpSL (c : ℂ)
    L.charDelta ((ρ : ℂ) ^ 2) ≠ 0 ∧
      ‖L.weylM ((ρ : ℂ) ^ 2) + ((w⁻¹ : ℝ) : ℂ)‖ ≤ 24 * Real.exp (-2 * w) / w := by
  intro ρ w L
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ_ge : 6 ≤ ρ := by dsimp only [ρ]; nlinarith
  have hc_abs : -ρ ≤ c ∧ c ≤ ρ := abs_le.mp (by nlinarith)
  have hw2_pos : 0 < 4 * ρ ^ 2 + c := by nlinarith
  have hu2_pos : 0 < ρ ^ 2 - c := by nlinarith
  have hw_sq : w ^ 2 = 4 * ρ ^ 2 + c := Real.sq_sqrt hw2_pos.le
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hw2_pos
  set u : ℝ := Real.sqrt (ρ ^ 2 - c)
  have hu_sq : u ^ 2 = ρ ^ 2 - c := Real.sq_sqrt hu2_pos.le
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hu2_pos
  have hlam : (((w ^ 2 - c) / 4 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 := by
    rw [hw_sq]; push_cast; ring
  have hsol1 := constPotentialJumpSL_sols_left_hyperbolic c hw_pos (right_mem_Icc.mpr zero_le_one)
  rw [hlam] at hsol1
  have hcu : (c : ℂ) - (ρ : ℂ) ^ 2 = -((u : ℂ) ^ 2) := by
    have : (u : ℂ) ^ 2 = (ρ : ℂ) ^ 2 - (c : ℂ) := by exact_mod_cast hu_sq
    rw [this]; ring
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hphi2 := constPotentialJumpSL_phiRight_sol c huc hcu (right_mem_Icc.mpr one_le_two)
  have hS2 := constPotentialJumpSL_solSRight_sol c huc hcu (right_mem_Icc.mpr one_le_two)
  have hT2 : L.T = 2 := rfl
  have hH0 : L.H = 0 := rfl
  have hΔ_eq : L.charDelta ((ρ : ℂ) ^ 2) =
      ((u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u : ℝ) : ℂ) := by
    rw [L.charDelta_eq_neg_boundaryV, L.boundaryV_apply, hT2, hH0, zero_mul, add_zero, hphi2.2,
      hsol1.1, hsol1.2.1]
    simp only [show (2 - 1 : ℝ) = 1 by norm_num, Complex.ofReal_one, mul_one]
    rw [← Complex.ofReal_cos u, ← Complex.ofReal_sin u]
    push_cast
    ring
  have hΔ₀_eq : L.charDeltaZero ((ρ : ℂ) ^ 2) =
      ((Real.cosh w * Real.cos u - (u / w) * Real.sinh w * Real.sin u : ℝ) : ℂ) := by
    rw [L.charDeltaZero_eq_boundaryV, L.boundaryV_apply, hT2, hH0, zero_mul, add_zero, hS2.2,
      hsol1.2.2.1, hsol1.2.2.2]
    simp only [show (2 - 1 : ℝ) = 1 by norm_num, Complex.ofReal_one, mul_one]
    rw [← Complex.ofReal_cos u, ← Complex.ofReal_sin u]
    push_cast
    ring
  have hdiff_u : |u - ρ| ≤ 1 / 6 := by
    have hsq : u ^ 2 - ρ ^ 2 = -c := by linarith
    have habs : |u - ρ| * (u + ρ) = |c| := by
      have hid : (u - ρ) * (u + ρ) = -c := by linear_combination hsq
      rw [← abs_of_pos (by linarith : 0 < u + ρ), ← abs_mul, hid, abs_neg]
    have hc_le : |c| ≤ ρ / 6 := by
      have : (k : ℝ) = ρ / (2 * Real.pi) := by dsimp only [ρ]; field_simp [Real.pi_pos.ne']
      have h1 : (k : ℝ) ≤ ρ / 6 := by
        have h3 : 6 ≤ 2 * Real.pi := by linarith
        nlinarith [div_mul_cancel₀ ρ (by positivity : (2 * Real.pi) ≠ 0)]
      linarith
    have hur : ρ ≤ u + ρ := by linarith
    have h1 : |u - ρ| * ρ ≤ |c| := (mul_le_mul_of_nonneg_left hur (abs_nonneg _)).trans habs.le
    nlinarith
  have hcos_ge : (5 / 6 : ℝ) ≤ Real.cos u := by
    have hcos_ρ : Real.cos ρ = 1 := by
      have hid : ρ = 0 + (k : ℕ) * (2 * Real.pi) := by dsimp only [ρ]; ring
      rw [hid, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    have hlip := Real.abs_cos_sub_cos_le u ρ
    rw [hcos_ρ] at hlip
    have : |Real.cos u - 1| ≤ 1 / 6 := hlip.trans hdiff_u
    linarith [abs_le.mp this]
  have hsin_le : |Real.sin u| ≤ 1 / 6 := by
    have hsin_ρ : Real.sin ρ = 0 := by
      have hid : ρ = 0 + (k : ℕ) * (2 * Real.pi) := by dsimp only [ρ]; ring
      rw [hid, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hlip := Real.abs_sin_sub_sin_le u ρ
    rw [hsin_ρ, sub_zero] at hlip
    exact hlip.trans hdiff_u
  have hw_ge_11 : 11 ≤ w := by
    have hρ2 : 36 ≤ ρ ^ 2 := by nlinarith
    have h121 : (11 : ℝ) ^ 2 ≤ w ^ 2 := by nlinarith
    nlinarith [hw_pos]
  have hexpw : 4 ≤ Real.exp w := by
    have h1 := Real.add_one_le_exp w
    linarith
  have hsinh_ge : (1 / 4 : ℝ) * Real.exp w ≤ Real.sinh w := by
    rw [Real.sinh_eq]
    have hexpn : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hcosh_le : Real.cosh w ≤ Real.exp w := by
    rw [Real.cosh_eq]
    have hexpn : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hu_le_w2 : u ≤ 2 * w / 3 := by
    have hρ2 : 36 ≤ ρ ^ 2 := by nlinarith
    have h9 : 9 * u ^ 2 ≤ 4 * w ^ 2 := by nlinarith
    nlinarith
  have hden_lb : (1 / 12 : ℝ) * w * Real.exp w ≤
      |w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u| := by
    have ht1 : (5 / 24 : ℝ) * w * Real.exp w ≤ w * Real.sinh w * Real.cos u := by
      calc
        (5 / 24 : ℝ) * w * Real.exp w
            = w * ((1 / 4 : ℝ) * Real.exp w) * (5 / 6) := by ring
        _ ≤ w * Real.sinh w * Real.cos u := by gcongr
    have ht2 : |u * Real.cosh w * Real.sin u| ≤ (1 / 9 : ℝ) * w * Real.exp w := by
      have h_eq : |u * Real.cosh w * Real.sin u| = u * Real.cosh w * |Real.sin u| := by
        rw [abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.cosh_pos w)]
      rw [h_eq]
      calc
        u * Real.cosh w * |Real.sin u|
            ≤ (2 * w / 3) * Real.exp w * (1 / 6) := by gcongr
        _ = (1 / 9 : ℝ) * w * Real.exp w := by ring
    have hrev := abs_sub_abs_le_abs_sub (w * Real.sinh w * Real.cos u)
      (u * Real.cosh w * Real.sin u)
    have ht1_pos : 0 ≤ w * Real.sinh w * Real.cos u := by
      have : 0 < (5 / 24 : ℝ) * w * Real.exp w := by positivity
      linarith
    have habs_t1 : |w * Real.sinh w * Real.cos u| = w * Real.sinh w * Real.cos u :=
      abs_of_nonneg ht1_pos
    linarith
  have hden_pos : 0 < |w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u| := by
    have : 0 < (1 / 12 : ℝ) * w * Real.exp w := by positivity
    linarith
  have hden_ne : w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u ≠ 0 :=
    abs_pos.mp hden_pos
  have hΔ_ne : L.charDelta ((ρ : ℂ) ^ 2) ≠ 0 := by
    rw [hΔ_eq, ne_eq, Complex.ofReal_eq_zero]
    intro h0
    apply hden_ne
    linear_combination -h0
  refine ⟨hΔ_ne, ?_⟩
  rw [L.weylM_def, hΔ₀_eq, hΔ_eq]
  have hid_real : (Real.cosh w * Real.cos u - u / w * Real.sinh w * Real.sin u) /
        (u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u) + w⁻¹ =
      -Real.exp (-w) * (w * Real.cos u + u * Real.sin u) /
        (w * (w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u)) := by
    have hexp_sub : Real.cosh w - Real.sinh w = Real.exp (-w) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hden_neg_eq : u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u =
        -(w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u) := by ring
    have hden_neg : u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u ≠ 0 := by
      rw [hden_neg_eq]; exact neg_ne_zero.mpr hden_ne
    have h1 : (Real.cosh w * Real.cos u - u / w * Real.sinh w * Real.sin u) * w +
        (u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u) =
        Real.exp (-w) * (w * Real.cos u + u * Real.sin u) := by
      rw [← hexp_sub]
      field_simp [hw_pos.ne']
      ring
    have h_step1 :
        (Real.cosh w * Real.cos u - u / w * Real.sinh w * Real.sin u) /
            (u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u) + w⁻¹ =
          ((Real.cosh w * Real.cos u - u / w * Real.sinh w * Real.sin u) * w +
              (u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u)) /
            (w * (u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u)) := by
      have hw0 : w ≠ 0 := hw_pos.ne'
      rw [← one_div, div_add_div _ _ hden_neg hw0]
      ring
    rw [h_step1, h1, hden_neg_eq]
    have hmulneg : w * -(w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u) =
        -(w * (w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u)) := by ring
    rw [hmulneg, div_neg]
    ring
  have hid : ((Real.cosh w * Real.cos u - u / w * Real.sinh w * Real.sin u : ℝ) : ℂ) /
      ((u * Real.cosh w * Real.sin u - w * Real.sinh w * Real.cos u : ℝ) : ℂ) +
      ((w⁻¹ : ℝ) : ℂ) =
      (((-Real.exp (-w) * (w * Real.cos u + u * Real.sin u) /
        (w * (w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u)) : ℝ)) : ℂ) := by
    exact_mod_cast hid_real
  rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hw_pos]
  have hnum_le : |w * Real.cos u + u * Real.sin u| ≤ 2 * w := by
    calc
      |w * Real.cos u + u * Real.sin u|
          ≤ |w * Real.cos u| + |u * Real.sin u| := abs_add_le _ _
      _ = w * |Real.cos u| + u * |Real.sin u| := by
            rw [abs_mul, abs_mul, abs_of_pos hw_pos, abs_of_pos hu_pos]
      _ ≤ w * 1 + (2 * w / 3) * (1 / 6) := by
            gcongr
            exact Real.abs_cos_le_one u
      _ ≤ 2 * w := by linarith
  have hexp_div : Real.exp (-w) / Real.exp w = Real.exp (-2 * w) := by
    rw [← Real.exp_sub]; congr 1; ring
  calc
    Real.exp (-w) * |w * Real.cos u + u * Real.sin u| /
        (w * |w * Real.sinh w * Real.cos u - u * Real.cosh w * Real.sin u|)
        ≤ Real.exp (-w) * (2 * w) / (w * ((1 / 12 : ℝ) * w * Real.exp w)) := by
            gcongr
    _ = 24 * (Real.exp (-w) / Real.exp w) / w := by
            field_simp [hw_pos.ne', (Real.exp_pos w).ne']; ring
    _ = 24 * Real.exp (-2 * w) / w := by rw [hexp_div]

lemma constPotentialJumpSL_weylPhi_left_bound (c : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hk_large : |c| ≤ (k : ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let ρ : ℝ := 2 * (k : ℝ) * Real.pi
    let w : ℝ := Real.sqrt (4 * ρ ^ 2 + c)
    let L := constPotentialJumpSL (c : ℂ)
    ‖L.weylPhiLeft ((ρ : ℂ) ^ 2) x - ((-Real.exp (-w * x) / w : ℝ) : ℂ)‖ ≤
      25 * Real.exp (-w * (2 - x)) / w := by
  intro ρ w L
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ_ge : 6 ≤ ρ := by dsimp only [ρ]; nlinarith
  have hw2_pos : 0 < 4 * ρ ^ 2 + c := by
    have h1 : -ρ ≤ c := (abs_le.mp (by nlinarith)).1
    nlinarith
  have hw_sq : w ^ 2 = 4 * ρ ^ 2 + c := Real.sq_sqrt hw2_pos.le
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hw2_pos
  have hlam : (((w ^ 2 - c) / 4 : ℝ) : ℂ) = (ρ : ℂ) ^ 2 := by
    rw [hw_sq]; push_cast; ring
  have hsol := constPotentialJumpSL_sols_left_hyperbolic c hw_pos hx
  rw [hlam] at hsol
  have hM := (constPotentialJumpSL_weylM_add_inv_bound c hk hk_large).2
  set M_err : ℂ := L.weylM ((ρ : ℂ) ^ 2) + ((w⁻¹ : ℝ) : ℂ)
  have hΦ_eq : L.weylPhiLeft ((ρ : ℂ) ^ 2) x - ((-Real.exp (-w * x) / w : ℝ) : ℂ) =
      M_err * (Real.cosh (w * x) : ℂ) := by
    have hb1 : L.b = 1 := rfl
    rw [(weylPhiLeft_eq_solS_add_weylM_mul_phi L ((ρ : ℂ) ^ 2) (by simpa [hb1] using hx)).1,
      hsol.1, hsol.2.2.1]
    have hM_eq : L.weylM ((ρ : ℂ) ^ 2) = M_err - ((w⁻¹ : ℝ) : ℂ) := by
      dsimp only [M_err]; ring
    rw [hM_eq]
    have hexp_sub : Real.sinh (w * x) - Real.cosh (w * x) = -Real.exp (-w * x) := by
      have hneg : -(w * x) = -w * x := by ring
      rw [Real.sinh_eq, Real.cosh_eq, hneg]; ring
    have hexp_c : ((Real.sinh (w * x) - Real.cosh (w * x) : ℝ) : ℂ) =
        ((-Real.exp (-w * x) : ℝ) : ℂ) := congrArg Complex.ofReal hexp_sub
    have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have h_alg : (Real.sinh (w * x) : ℂ) / (w : ℂ) +
        (M_err - (w : ℂ)⁻¹) * (Real.cosh (w * x) : ℂ) -
        (-(Real.exp (-w * x) : ℂ) / (w : ℂ)) =
        M_err * (Real.cosh (w * x) : ℂ) +
          (((Real.sinh (w * x) - Real.cosh (w * x) : ℝ) : ℂ) -
            ((-Real.exp (-w * x) : ℝ) : ℂ)) / (w : ℂ) := by
      push_cast; field_simp [hwc]; ring
    rw [show (Real.sinh (w * x) / w : ℂ) = (Real.sinh (w * x) : ℂ) / (w : ℂ) by push_cast; rfl,
      show ((-Real.exp (-w * x) / w : ℝ) : ℂ) = -(Real.exp (-w * x) : ℂ) / (w : ℂ) by
        push_cast; rfl,
      show ((w⁻¹ : ℝ) : ℂ) = (w : ℂ)⁻¹ by push_cast; rfl, h_alg, hexp_c, sub_self, zero_div,
      add_zero]
  rw [hΦ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  have hcosh_le : Real.cosh (w * x) ≤ Real.exp (w * x) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(w * x)) ≤ Real.exp (w * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.1])
    linarith
  have hexp_prod : Real.exp (-2 * w) * Real.exp (w * x) = Real.exp (-w * (2 - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 ≤ Real.exp (-w * (2 - x)) / w :=
    div_nonneg (Real.exp_pos _).le hw_pos.le
  calc
    ‖M_err‖ * Real.cosh (w * x)
        ≤ (24 * Real.exp (-2 * w) / w) * Real.exp (w * x) := by
            gcongr
    _ = 24 * (Real.exp (-w * (2 - x)) / w) := by rw [← hexp_prod]; ring
    _ ≤ 25 * (Real.exp (-w * (2 - x)) / w) := by linarith
    _ = 25 * Real.exp (-w * (2 - x)) / w := by ring

end Papers.arxiv_2402_05697
