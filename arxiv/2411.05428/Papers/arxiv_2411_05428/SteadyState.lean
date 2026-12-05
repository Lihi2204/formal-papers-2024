module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Exact
   Non-Local Hydrodynamics Predict Rarefaction Effects", arXiv:2411.05428 (v1),
   https://arxiv.org/abs/2411.05428. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05428.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Steady-State Solution and Distributional Decomposition

This module formalizes the steady-state Fourier analysis of Kogelbauer and Karlin,
*Exact Non-Local Hydrodynamics Predict Rarefaction Effects* (`arXiv:2411.05428v1`,
eqs. (2)–(3) and (6)–(8)):

- Admissible shear Fourier multipliers `IsShearMultiplier` satisfying `λ̂(-k) = λ̂(k)`,
  `λ̂(k) = -ν` for `|k| ≥ k_crit`, and Chapman–Enskog behavior `λ̂(k) = -c k² + O(k⁴)` near `0`.
- Principal-value convergence of the smooth component `steadyStateSmooth` of eqs. (7)–(8), its
  continuity and global boundedness, and its reduction to `ū` when `σ̄ = 0`.
- The tempered-distribution steady state `steadyStateDist : 𝓢'(ℝ, ℂ)` in Mathlib's
  `TemperedDistribution`, the repaired smooth + Dirac-delta decomposition
  `u = u_smooth + (σ̄ / ν)(δ₀ - δ_L)` (with a formal counterexample to the literal `(2π ν)⁻¹`
  factor in eq. (8), line 143), and distributional satisfaction of eq. (6).
-/

public section

namespace Papers.arxiv_2411_05428

open scoped Real Complex Matrix FourierTransform TemperedDistribution SchwartzMap
open MeasureTheory Set Filter Topology Asymptotics

/-! ### Admissible Shear Fourier Multipliers -/

/-- Structural hypotheses satisfied by a 1D shear-mode Fourier multiplier `λ̂ : ℝ → ℝ` with
collision frequency `ν > 0` and critical wave number `k_crit > 0`
(eqs. (2)–(3) and line 280 of main.tex). -/
structure IsShearMultiplier (lam : ℝ → ℝ) (ν k_crit : ℝ) : Prop where
  /-- Positivity of the collision frequency `ν`. -/
  hν : 0 < ν
  /-- Positivity of the critical wave number `k_crit`. -/
  hk : 0 < k_crit
  /-- Evenness `λ̂(-k) = λ̂(k)`. -/
  even : ∀ k : ℝ, lam (-k) = lam k
  /-- Continuity on `ℝ`. -/
  cont : Continuous lam
  /-- Nonvanishing away from `k = 0`. -/
  nonzero : ∀ k : ℝ, k ≠ 0 → lam k ≠ 0
  /-- Constant supercritical extension `λ̂(k) = -ν` for `|k| ≥ k_crit` (eq. (3)). -/
  ext_eq : ∀ k : ℝ, k_crit ≤ |k| → lam k = -ν
  /-- Quadratic Chapman–Enskog small-`k` behavior `λ̂(k) = -c k² + O(k⁴)` with `c > 0`. -/
  small_k : ∃ c : ℝ, 0 < c ∧ (fun k : ℝ => lam k + c * k ^ 2) =O[𝓝 0] (fun k : ℝ => k ^ 4)

/-! ### Smooth Steady-State Velocity and Principal-Value Convergence -/

/-- Smooth component of the steady-state velocity field on `ℝ` arising from the symmetric
principal value of eq. (8) (main.tex line 142):
`u_smooth(x) = ū + (σ̄ / π) ∫₀^{k_crit} ((1/λ̂(k)) + (1/ν)) (cos(k(x - L)) - cos(kx)) dk`. -/
noncomputable def steadyStateSmooth (lam : ℝ → ℝ) (ν k_crit L u_bar σ_bar x : ℝ) : ℝ :=
  u_bar + (σ_bar / π) * ∫ k in Ioo (0 : ℝ) k_crit,
    ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))

theorem steadyStateSmooth_def (lam : ℝ → ℝ) (ν k_crit L u_bar σ_bar x : ℝ) :
    steadyStateSmooth lam ν k_crit L u_bar σ_bar x =
      u_bar + (σ_bar / π) * ∫ k in Ioo (0 : ℝ) k_crit,
        ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x)) := by rfl

theorem steadyStateSmooth_of_sigma_zero (lam : ℝ → ℝ) (ν k_crit L u_bar x : ℝ) :
    steadyStateSmooth lam ν k_crit L u_bar 0 x = u_bar := by
  simp [steadyStateSmooth]

/-- Small-wavenumber lower bound and remainder bound from `hlam.small_k`. -/
private theorem exists_small_k_quad_bounds {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ ≤ k_crit / 2 ∧
      ∀ k ∈ Ioo (0 : ℝ) δ, |lam k + c * k ^ 2| ≤ C * k ^ 4 ∧ (c / 2) * k ^ 2 ≤ |lam k| := by
  rcases hlam.small_k with ⟨c, hc, hO⟩
  rcases Asymptotics.isBigO_iff.mp hO with ⟨C₀, hC₀⟩
  rcases Metric.eventually_nhds_iff.mp hC₀ with ⟨r, hr, hball⟩
  set C := |C₀| + 1
  have hC : 0 < C := by positivity
  set δ := min (min r (k_crit / 2)) (√(c / (2 * C)))
  have hδ : 0 < δ := lt_min (lt_min hr (half_pos hlam.hk)) (by positivity)
  refine ⟨c, C, δ, hc, hC, hδ, le_trans (min_le_left _ _) (min_le_right _ _), fun k hk => ?_⟩
  have hk_lt_r : k < r := lt_of_lt_of_le hk.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hdist : dist k 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hk.1]; exact hk_lt_r
  have hCk := hball hdist
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show (0 : ℝ) ≤ k ^ 4 by positivity)] at hCk
  have hC_le : C₀ ≤ C := by linarith [le_abs_self C₀]
  have hrem : |lam k + c * k ^ 2| ≤ C * k ^ 4 :=
    le_trans hCk (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have hksq_le : k ^ 2 ≤ c / (2 * C) := by
    have h1 : k ≤ √(c / (2 * C)) := le_trans hk.2.le (min_le_right _ _)
    calc k ^ 2 ≤ (√(c / (2 * C))) ^ 2 := by gcongr; exact hk.1.le
      _ = c / (2 * C) := Real.sq_sqrt (by positivity)
  have hCk4 : C * k ^ 4 ≤ (c / 2) * k ^ 2 := by
    calc C * k ^ 4 = (C * k ^ 2) * k ^ 2 := by ring
      _ ≤ (C * (c / (2 * C))) * k ^ 2 := by gcongr
      _ = (c / 2) * k ^ 2 := by field_simp [hC.ne']
  have hlam_abs : (c / 2) * k ^ 2 ≤ |lam k| := by
    have h1 := (abs_le.mp hrem).2
    have hneg : lam k ≤ -(c / 2) * k ^ 2 := by linarith
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
    rw [abs_of_neg (by nlinarith)]
    linarith
  exact ⟨hrem, hlam_abs⟩

/-- Near `k = 0`, `|((1/λ̂(k)) + (1/ν)) * k²|` is bounded on `(0, k_crit)`. -/
private theorem exists_bound_inv_lam_mul_sq {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ∈ Ioo (0 : ℝ) k_crit, |((lam k)⁻¹ + ν⁻¹) * k ^ 2| ≤ M := by
  rcases exists_small_k_quad_bounds hlam with ⟨c, C, δ, hc, _, hδ, hδ_le, hquad⟩
  have hcomp_cont : ContinuousOn (fun k : ℝ => |((lam k)⁻¹ + ν⁻¹) * k ^ 2|) (Icc δ k_crit) := by
    refine ((ContinuousOn.add ?_ continuousOn_const).mul (continuous_pow 2).continuousOn).abs
    exact hlam.cont.continuousOn.inv₀ fun k hk => hlam.nonzero k (lt_of_lt_of_le hδ hk.1).ne'
  rcases isCompact_Icc.exists_bound_of_continuousOn hcomp_cont with ⟨M₂, hM₂⟩
  refine ⟨max (2 / c + ν⁻¹ * k_crit ^ 2) (max M₂ 0),
    le_trans (le_max_right _ _) (le_max_right _ _), fun k hk => ?_⟩
  by_cases hlt : k < δ
  · have hlam_abs := (hquad k ⟨hk.1, hlt⟩).2
    have hinv_le : |(lam k)⁻¹ * k ^ 2| ≤ 2 / c := by
      have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
      have hpos : 0 < (c / 2) * k ^ 2 := by positivity
      rw [abs_mul, abs_inv, abs_of_pos hk2, inv_mul_eq_div,
        div_le_iff₀ (lt_of_lt_of_le hpos hlam_abs)]
      have hmul : (2 / c) * ((c / 2) * k ^ 2) = k ^ 2 := by field_simp [hc.ne']
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]
    have hnu_le : |ν⁻¹ * k ^ 2| ≤ ν⁻¹ * k_crit ^ 2 := by
      have hν_inv : 0 < ν⁻¹ := inv_pos.mpr hlam.hν
      have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
      rw [abs_of_pos (mul_pos hν_inv hk2)]
      have hsq : k ^ 2 ≤ k_crit ^ 2 := by nlinarith [hk.1, hk.2]
      exact mul_le_mul_of_nonneg_left hsq hν_inv.le
    calc |((lam k)⁻¹ + ν⁻¹) * k ^ 2| = |(lam k)⁻¹ * k ^ 2 + ν⁻¹ * k ^ 2| := by ring_nf
      _ ≤ |(lam k)⁻¹ * k ^ 2| + |ν⁻¹ * k ^ 2| := abs_add_le _ _
      _ ≤ 2 / c + ν⁻¹ * k_crit ^ 2 := add_le_add hinv_le hnu_le
      _ ≤ _ := le_max_left _ _
  · push Not at hlt
    have hb := hM₂ k ⟨hlt, hk.2.le⟩
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))

private theorem abs_cos_sub_cos_le_const_mul_sq (k L x : ℝ) :
    |Real.cos (k * (x - L)) - Real.cos (k * x)| ≤ (|L| * (|x| + |L| / 2)) * k ^ 2 := by
  have h1 : Real.cos (k * (x - L)) - Real.cos (k * x) =
      2 * Real.sin (k * (L / 2)) * Real.sin (k * (x - L / 2)) := by
    have hsum := Real.cos_sub_cos (k * (x - L)) (k * x)
    have ha : (k * (x - L) + k * x) / 2 = k * (x - L / 2) := by ring
    have hb : (k * (x - L) - k * x) / 2 = -(k * (L / 2)) := by ring
    rw [hsum, ha, hb, Real.sin_neg]; ring
  rw [h1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |Real.sin (k * (L / 2))| * |Real.sin (k * (x - L / 2))| ≤
      |k * (L / 2)| * |k * (x - L / 2)| :=
    mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
  have htri : |x - L / 2| ≤ |x| + |L| / 2 := by
    calc |x - L / 2| = |x + -(L / 2)| := by ring_nf
      _ ≤ |x| + |-(L / 2)| := abs_add_le _ _
      _ = |x| + |L| / 2 := by rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : |k| * |k| = k ^ 2 := by rw [← sq, sq_abs]
  calc 2 * |Real.sin (k * (L / 2))| * |Real.sin (k * (x - L / 2))|
      = 2 * (|Real.sin (k * (L / 2))| * |Real.sin (k * (x - L / 2))|) := by ring
    _ ≤ 2 * (|k * (L / 2)| * |k * (x - L / 2)|) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 2 * (|k| * (|L| / 2)) * (|k| * |x - L / 2|) := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    _ = |L| * |x - L / 2| * (|k| * |k|) := by ring
    _ = |L| * |x - L / 2| * k ^ 2 := by rw [hsq]
    _ ≤ (|L| * (|x| + |L| / 2)) * k ^ 2 := by gcongr

/-- The smooth steady-state integrand is Lebesgue integrable on `(0, k_crit)` for every `x ∈ ℝ`. -/
theorem integrableOn_steadyStateSmooth_integrand {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L x : ℝ) :
    IntegrableOn (fun k : ℝ =>
      ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))) (Ioo 0 k_crit) := by
  rcases exists_bound_inv_lam_mul_sq hlam with ⟨M, hM, hMb⟩
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ => ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x)))
      (volume.restrict (Ioo 0 k_crit)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact (hlam.cont.continuousOn.inv₀ fun k (hk : k ∈ Ioo 0 k_crit) =>
      hlam.nonzero k hk.1.ne').add continuousOn_const
  refine (integrableOn_const (C := M * (|L| * (|x| + |L| / 2))) (by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
  rw [Real.norm_eq_abs, abs_mul]
  have hksq : 0 < k ^ 2 := sq_pos_of_pos hk.1
  have hstep : |((lam k)⁻¹ + ν⁻¹)| * |Real.cos (k * (x - L)) - Real.cos (k * x)| ≤
      |((lam k)⁻¹ + ν⁻¹) * k ^ 2| * (|L| * (|x| + |L| / 2)) := by
    rw [abs_mul, abs_of_pos hksq]
    calc |((lam k)⁻¹ + ν⁻¹)| * |Real.cos (k * (x - L)) - Real.cos (k * x)|
        ≤ |((lam k)⁻¹ + ν⁻¹)| * ((|L| * (|x| + |L| / 2)) * k ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le_const_mul_sq k L x) (abs_nonneg _)
      _ = |((lam k)⁻¹ + ν⁻¹)| * k ^ 2 * (|L| * (|x| + |L| / 2)) := by ring
  exact le_trans hstep (mul_le_mul_of_nonneg_right (hMb k hk) (by positivity))

private theorem cexp_symm_sum (k L x : ℝ) :
    (Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) +
      (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      2 * ((Real.cos (k * (x - L)) - Real.cos (k * x) : ℝ) : ℂ) := by
  have h1 : Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      Complex.exp (((k * (x - L) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) =
      Complex.exp (-(((k * (x - L) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have h4 : Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) =
      Complex.exp (-(((k * x : ℝ) : ℂ) * Complex.I)) := by congr 1; push_cast; ring
  have hcos : ∀ θ : ℝ,
      Complex.exp (-((θ : ℂ) * Complex.I)) + Complex.exp ((θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
    intro θ
    rw [Complex.ofReal_cos, Complex.cos, show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring]
    ring
  calc (Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) +
      (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
      = (Complex.exp (-(((k * (x - L) : ℝ) : ℂ) * Complex.I)) +
          Complex.exp (((k * (x - L) : ℝ) : ℂ) * Complex.I)) -
        (Complex.exp (-(((k * x : ℝ) : ℂ) * Complex.I)) +
          Complex.exp (((k * x : ℝ) : ℂ) * Complex.I)) := by
        rw [sub_mul, sub_mul, one_mul, one_mul, h1, h2, h3, h4]; ring
    _ = 2 * (Real.cos (k * (x - L)) : ℂ) - 2 * (Real.cos (k * x) : ℂ) := by
        rw [hcos (k * (x - L)), hcos (k * x)]
    _ = 2 * ((Real.cos (k * (x - L)) - Real.cos (k * x) : ℝ) : ℂ) := by push_cast; ring

private theorem symm_pv_eq_double_real {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L x ε : ℝ) (hε : 0 < ε) (hεk : ε < k_crit) :
    (∫ k in Icc (-k_crit) (-ε),
        (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
      (∫ k in Icc ε k_crit,
        (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      2 * ((∫ k in Icc ε k_crit,
        ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x)) : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun k =>
    (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  set g : ℝ → ℝ := fun k =>
    ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))
  have hneg_eq : ∫ k in Icc (-k_crit) (-ε), f k = ∫ k in Icc ε k_crit, f (-k) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -k_crit ≤ -ε),
      ← intervalIntegral.integral_of_le hεk.le, intervalIntegral.integral_comp_neg]
  have hinv_cont : ContinuousOn (fun k : ℝ => (lam k)⁻¹ + ν⁻¹) (Icc ε k_crit) :=
    (hlam.cont.continuousOn.inv₀ fun k (hk : k ∈ Icc ε k_crit) =>
      hlam.nonzero k (lt_of_lt_of_le hε hk.1).ne').add continuousOn_const
  have hcont_f : ContinuousOn f (Icc ε k_crit) :=
    ((Complex.continuous_ofReal.continuousOn.comp hinv_cont (mapsTo_univ _ _)).mul
      (by fun_prop)).mul (by fun_prop)
  have hcont_fn : ContinuousOn (fun k => f (-k)) (Icc ε k_crit) := by
    have hlam_neg : ContinuousOn (fun k : ℝ => (lam (-k))⁻¹ + ν⁻¹) (Icc ε k_crit) := by
      refine ContinuousOn.congr hinv_cont fun k _ => ?_
      rw [hlam.even]
    exact ((Complex.continuous_ofReal.continuousOn.comp hlam_neg (mapsTo_univ _ _)).mul
      (by fun_prop)).mul (by fun_prop)
  rw [hneg_eq, ← integral_add hcont_fn.integrableOn_Icc hcont_f.integrableOn_Icc]
  have hpt : ∀ k : ℝ, f (-k) + f k = 2 * ((g k : ℝ) : ℂ) := by
    intro k
    simp only [f, g, hlam.even]
    calc (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
            Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) +
          (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
        = (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
            ((Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
              Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) +
            (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by ring
      _ = (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
            (2 * ((Real.cos (k * (x - L)) - Real.cos (k * x) : ℝ) : ℂ)) := by rw [cexp_symm_sum]
      _ = 2 * ((((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x)) : ℝ) : ℂ) := by
          push_cast; ring
  have hsum_eq : ∫ k in Icc ε k_crit, (f (-k) + f k) =
      ∫ k in Icc ε k_crit, (2 : ℂ) * ((g k : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Icc fun k _ => hpt k
  have hg_cont : ContinuousOn g (Icc ε k_crit) := hinv_cont.mul (by fun_prop)
  rw [hsum_eq, integral_const_mul]
  congr 1
  exact Complex.ofRealCLM.integral_comp_comm hg_cont.integrableOn_Icc

/-- Convergence of truncated integrals `∫ k in Icc ε k_crit, g k → ∫ k in Ioo 0 k_crit, g k`
as `ε → 0⁺` for any `g` integrable on `Ioo 0 k_crit`. -/
private theorem tendsto_integral_Icc_Ioo {k_crit : ℝ} (hk : 0 < k_crit) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 k_crit)) :
    Tendsto (fun ε : ℝ => ∫ k in Icc ε k_crit, g k) (𝓝[>] 0)
      (𝓝 (∫ k in Ioo 0 k_crit, g k)) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ k in Icc ε k_crit, g k = ∫ k in Ioo 0 k_crit, (Ici ε).indicator g k := by
    filter_upwards [Ioo_mem_nhdsGT hk] with ε hε
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Ioo (0 : ℝ) k_crit ∩ Ici ε = Ico ε k_crit := by
      ext k; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hε.1 h1, h2⟩, h1⟩⟩
    rw [hset]
    exact setIntegral_congr_set Ico_ae_eq_Icc.symm
  refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun k => |g k|)
    ?_ ?_ hg.abs ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact hg.aestronglyMeasurable.indicator measurableSet_Ici
  · filter_upwards [self_mem_nhdsWithin] with ε _
    filter_upwards with k
    rw [Real.norm_eq_abs]
    by_cases hk' : k ∈ Ici ε
    · simp [indicator_of_mem hk']
    · simp [indicator_of_notMem hk']
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hk'.1] with ε hε
    exact (indicator_of_mem hε.2.le g).symm

/-- Principal-value convergence of the regular integral in eq. (8) (main.tex line 142) to
`steadyStateSmooth`. -/
theorem tendsto_pv_steadyStateSmooth {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L u_bar σ_bar x : ℝ) :
    Tendsto (fun ε : ℝ =>
      (u_bar : ℂ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
        ((∫ k in Icc (-k_crit) (-ε),
            (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
         (∫ k in Icc ε k_crit,
            (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))))
      (𝓝[>] 0) (𝓝 (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ)) := by
  set g : ℝ → ℝ := fun k =>
    ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))
  have hlim_real := tendsto_integral_Icc_Ioo hlam.hk
    (integrableOn_steadyStateSmooth_integrand hlam L x)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (u_bar : ℂ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
        ((∫ k in Icc (-k_crit) (-ε),
            (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
         (∫ k in Icc ε k_crit,
            (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) =
      (u_bar : ℂ) + ((σ_bar / π : ℝ) : ℂ) * ((∫ k in Icc ε k_crit, g k : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hlam.hk] with ε hε
    rw [symm_pv_eq_double_real hlam L x ε hε.1 hε.2]
    push_cast; ring
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have htarget : (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ) =
      (u_bar : ℂ) + ((σ_bar / π : ℝ) : ℂ) * ((∫ k in Ioo 0 k_crit, g k : ℝ) : ℂ) := by
    rw [steadyStateSmooth_def]; push_cast; rfl
  rw [htarget]
  exact tendsto_const_nhds.add
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real))

/-- `steadyStateSmooth` is continuous on `ℝ`. -/
theorem continuous_steadyStateSmooth {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L u_bar σ_bar : ℝ) :
    Continuous (steadyStateSmooth lam ν k_crit L u_bar σ_bar) := by
  unfold steadyStateSmooth
  refine continuous_const.add (continuous_const.mul ?_)
  rcases exists_bound_inv_lam_mul_sq hlam with ⟨M, hM, hMb⟩
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ : ℝ => M * (|L| * ((|x₀| + 1) + |L| / 2))) ?_ ?_ ?_ ?_
  · filter_upwards with x
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact (hlam.cont.continuousOn.inv₀ fun k (hk : k ∈ Ioo 0 k_crit) =>
      hlam.nonzero k hk.1.ne').add continuousOn_const
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
    rw [Real.norm_eq_abs, abs_mul]
    have hx_le : |x| ≤ |x₀| + 1 := by
      have hdist : |x - x₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    have hksq : 0 < k ^ 2 := sq_pos_of_pos hk.1
    have hstep : |((lam k)⁻¹ + ν⁻¹)| * |Real.cos (k * (x - L)) - Real.cos (k * x)| ≤
        |((lam k)⁻¹ + ν⁻¹) * k ^ 2| * (|L| * ((|x₀| + 1) + |L| / 2)) := by
      rw [abs_mul, abs_of_pos hksq]
      have hcos := abs_cos_sub_cos_le_const_mul_sq k L x
      have hmono : |L| * (|x| + |L| / 2) ≤ |L| * ((|x₀| + 1) + |L| / 2) := by gcongr
      calc |((lam k)⁻¹ + ν⁻¹)| * |Real.cos (k * (x - L)) - Real.cos (k * x)|
          ≤ |((lam k)⁻¹ + ν⁻¹)| * ((|L| * (|x| + |L| / 2)) * k ^ 2) :=
            mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
        _ ≤ |((lam k)⁻¹ + ν⁻¹)| * ((|L| * ((|x₀| + 1) + |L| / 2)) * k ^ 2) := by gcongr
        _ = |((lam k)⁻¹ + ν⁻¹)| * k ^ 2 * (|L| * ((|x₀| + 1) + |L| / 2)) := by ring
    exact le_trans hstep (mul_le_mul_of_nonneg_right (hMb k hk) (by positivity))
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with k _
    exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).continuousAt

/-- Elementary cubic bound `|sin t - t| ≤ |t|³ / 6` for all `t ∈ ℝ`. -/
private theorem abs_sin_sub_self_le (t : ℝ) : |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 3 / 6 := by
    intro u hu
    constructor
    · have hmono : MonotoneOn (fun s => s - Real.sin s) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s _ => by
          have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos s) s :=
            (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
          rw [hd.deriv]
          linarith [Real.cos_le_one s]
      have := hmono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
      simpa using this
    · have hmono : MonotoneOn (fun s => s ^ 3 / 6 - (s - Real.sin s)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s _ => by
          have hd : HasDerivAt (fun s => s ^ 3 / 6 - (s - Real.sin s))
              (s ^ 2 / 2 - (1 - Real.cos s)) s := by
            have h1 : HasDerivAt (fun s => s ^ 3 / 6) (s ^ 2 / 2) s := by
              convert ((hasDerivAt_pow 3 s).div_const 6) using 1; ring
            exact h1.sub ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
          rw [hd.deriv]
          have hcos : 1 - Real.cos s = 2 * (Real.sin (s / 2)) ^ 2 := by
            have h2 := Real.cos_two_mul' (s / 2)
            rw [show 2 * (s / 2) = s by ring] at h2
            linarith [Real.sin_sq_add_cos_sq (s / 2)]
          have hsin : (Real.sin (s / 2)) ^ 2 ≤ (s / 2) ^ 2 := by
            have hle := Real.abs_sin_le_abs (x := s / 2)
            nlinarith [sq_abs (Real.sin (s / 2)), sq_abs (s / 2), abs_nonneg (Real.sin (s / 2))]
          linarith
      have := hmono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.sin_zero,
        sub_self] at this
      linarith
  rcases le_total 0 t with ht | ht
  · rcases hnonneg t ht with ⟨h1, h2⟩
    rw [abs_of_nonpos (by linarith), neg_sub, abs_of_nonneg ht]; exact h2
  · rcases hnonneg (-t) (by linarith) with ⟨h1, h2⟩
    rw [Real.sin_neg, sub_neg_eq_add] at h1 h2
    rw [show Real.sin t - t = -t + Real.sin t by ring, abs_of_nonneg h1, abs_of_nonpos ht]; exact h2

/-- The sine integral `a ↦ ∫ k in (0, k_crit), sin (k * a) / k` is uniformly bounded on `ℝ`. -/
private theorem exists_bound_integral_sin_div {k_crit : ℝ} (hk : 0 < k_crit) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, |∫ k in Ioo (0 : ℝ) k_crit, Real.sin (k * a) / k| ≤ B := by
  set Si : ℝ → ℝ := fun R => ∫ u in (0 : ℝ)..R, Real.sin u / u
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.sin u / u) volume a b := fun a b => by
    have hmeas : AEStronglyMeasurable (fun u => Real.sin u / u) (volume.restrict (uIoc a b)) :=
      (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
    by_cases hu : u = 0
    · simp [hu]
    · rw [abs_div, div_le_one (abs_pos.mpr hu)]; exact Real.abs_sin_le_abs
  have hlip : ∀ R₁ R₂ : ℝ, |Si R₂ - Si R₁| ≤ |R₂ - R₁| := fun R₁ R₂ => by
    have hsub : Si R₂ - Si R₁ = ∫ u in R₁..R₂, Real.sin u / u := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 R₁) (hint R₁ R₂)
      simp only [Si]; linarith
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := R₁) (b := R₂) (C := 1)
      (f := fun u => Real.sin u / u) (fun u _ => by
        rw [Real.norm_eq_abs]
        by_cases hu : u = 0
        · simp [hu]
        · rw [abs_div, div_le_one (abs_pos.mpr hu)]; exact Real.abs_sin_le_abs)
    simpa [Real.norm_eq_abs] using hnorm
  have hcont_Si : Continuous Si :=
    continuous_iff_continuousAt.mpr fun R => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε, hε, fun R' hR' => by rw [Real.dist_eq] at hR' ⊢; exact lt_of_le_of_lt (hlip R R') hR'⟩
  have hodd_Si : ∀ R : ℝ, Si (-R) = -Si R := fun R => by
    simp only [Si]
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -R)
      (f := fun u => Real.sin u / u)
    simp only [neg_neg, neg_zero] at h
    have heven : (fun u : ℝ => Real.sin (-u) / (-u)) = fun u => Real.sin u / u := by
      ext u; rw [Real.sin_neg, neg_div_neg_eq]
    rw [heven] at h
    rw [← intervalIntegral.integral_symm, h]
  rcases Metric.tendsto_atTop.mp TauCeti.Contour.tendsto_integral_sin_div_atTop 1 zero_lt_one with
    ⟨R₀, hR₀⟩
  set R₁ := max R₀ 1
  rcases isCompact_Icc.exists_bound_of_continuousOn
      (hcont_Si.continuousOn (s := Icc (-R₁) R₁)) with ⟨M₀, hM₀⟩
  have hSi_bdd : ∀ R : ℝ, |Si R| ≤ max (π / 2 + 1) (max M₀ 0) := fun R => by
    by_cases h1 : R₁ ≤ R
    · have hdist := hR₀ R (le_trans (le_max_left _ _) h1)
      rw [Real.dist_eq] at hdist
      have := abs_sub_abs_le_abs_sub (Si R) (π / 2)
      rw [abs_of_pos (half_pos Real.pi_pos)] at this
      exact le_trans (by linarith) (le_max_left _ _)
    · by_cases h2 : R ≤ -R₁
      · have hdist := hR₀ (-R) (le_trans (le_max_left _ _) (by linarith))
        rw [Real.dist_eq] at hdist
        have := abs_sub_abs_le_abs_sub (Si (-R)) (π / 2)
        rw [abs_of_pos (half_pos Real.pi_pos)] at this
        have hle : |Si (-R)| ≤ π / 2 + 1 := by linarith
        rw [hodd_Si, abs_neg] at hle
        exact le_trans hle (le_max_left _ _)
      · push Not at h1 h2
        have hb := hM₀ R ⟨h2.le, h1.le⟩
        rw [Real.norm_eq_abs] at hb
        exact le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨max (π / 2 + 1) (max M₀ 0), le_trans (le_max_right _ _) (le_max_right _ _), fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha, le_trans (le_max_right _ _) (le_max_right _ _)]
  · have heq : ∫ k in Ioo (0 : ℝ) k_crit, Real.sin (k * a) / k = Si (a * k_crit) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hk.le]
      have h1 : ∫ k in (0 : ℝ)..k_crit, Real.sin (k * a) / k =
          a • ∫ k in (0 : ℝ)..k_crit, Real.sin (a * k) / (a * k) := by
        rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun k _ => ?_
        by_cases hk0 : k = 0
        · simp [hk0]
        · rw [mul_comm k a]; field_simp [ha, hk0]
      rw [h1, intervalIntegral.integral_comp_mul_left (f := fun u => Real.sin u / u) ha]
      simp only [Si, smul_eq_mul, mul_zero]
      field_simp [ha]
    rw [heq]; exact hSi_bdd (a * k_crit)

/-- `steadyStateSmooth` is globally bounded on `ℝ`. -/
theorem bdd_steadyStateSmooth {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L u_bar σ_bar : ℝ) :
    ∃ M : ℝ, ∀ x : ℝ, |steadyStateSmooth lam ν k_crit L u_bar σ_bar x| ≤ M := by
  rcases exists_small_k_quad_bounds hlam with ⟨c, C, δ, hc, hC, hδ, hδ_le, hquad⟩
  set rem : ℝ → ℝ := fun k =>
    ((lam k)⁻¹ + ν⁻¹) * (2 * Real.sin (k * (L / 2))) + L / (c * k)
  have hrem_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ k ∈ Ioo (0 : ℝ) k_crit, |rem k| ≤ K := by
    have hcomp : ContinuousOn rem (Icc δ k_crit) := by
      refine ContinuousOn.add ?_ ?_
      · refine ContinuousOn.mul ?_ (by fun_prop)
        exact (hlam.cont.continuousOn.inv₀ fun k (hk : k ∈ Icc δ k_crit) =>
          hlam.nonzero k (lt_of_lt_of_le hδ hk.1).ne').add continuousOn_const
      · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun k (hk : k ∈ Icc δ k_crit) => mul_ne_zero hc.ne' (lt_of_lt_of_le hδ hk.1).ne'
    rcases isCompact_Icc.exists_bound_of_continuousOn hcomp with ⟨K₂, hK₂⟩
    set K₁ := 4 * C / c ^ 2 + 2 * ν⁻¹ + |L| ^ 3 * k_crit / (24 * c)
    refine ⟨max K₁ (max K₂ 0), le_trans (le_max_right _ _) (le_max_right _ _), fun k hk => ?_⟩
    by_cases hlt : k < δ
    · rcases hquad k ⟨hk.1, hlt⟩ with ⟨hrem_le, hlam_abs⟩
      have hlam_ne : lam k ≠ 0 := hlam.nonzero k hk.1.ne'
      have hsplit : rem k =
          ((lam k)⁻¹ + (c * k ^ 2)⁻¹) * (2 * Real.sin (k * (L / 2))) +
          ν⁻¹ * (2 * Real.sin (k * (L / 2))) -
          (c * k ^ 2)⁻¹ * (2 * Real.sin (k * (L / 2)) - L * k) := by
        simp only [rem]; field_simp [hlam_ne, hc.ne', hk.1.ne']; ring
      have hck2 : 0 < c * k ^ 2 := mul_pos hc (sq_pos_of_pos hk.1)
      have hterm1 : |((lam k)⁻¹ + (c * k ^ 2)⁻¹) * (2 * Real.sin (k * (L / 2)))| ≤
          4 * C / c ^ 2 := by
        have hfrac : (lam k)⁻¹ + (c * k ^ 2)⁻¹ = (lam k + c * k ^ 2) / (lam k * (c * k ^ 2)) := by
          field_simp [hlam_ne, hc.ne', hk.1.ne']; ring
        rw [hfrac, abs_mul, abs_div, abs_mul, abs_of_pos hck2]
        have hden : (c / 2) * k ^ 2 * (c * k ^ 2) ≤ |lam k| * (c * k ^ 2) :=
          mul_le_mul_of_nonneg_right hlam_abs hck2.le
        have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
        have hden_pos : 0 < (c / 2) * k ^ 2 * (c * k ^ 2) := by positivity
        have hq : |lam k + c * k ^ 2| / (|lam k| * (c * k ^ 2)) ≤ 2 * C / c ^ 2 := by
          calc |lam k + c * k ^ 2| / (|lam k| * (c * k ^ 2))
              ≤ (C * k ^ 4) / ((c / 2) * k ^ 2 * (c * k ^ 2)) :=
                div_le_div₀ (by positivity) hrem_le hden_pos hden
            _ = 2 * C / c ^ 2 := by field_simp [hc.ne', hk.1.ne']
        have hsin : |2 * Real.sin (k * (L / 2))| ≤ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [Real.abs_sin_le_one (k * (L / 2))]
        calc |lam k + c * k ^ 2| / (|lam k| * (c * k ^ 2)) * |2 * Real.sin (k * (L / 2))|
            ≤ (2 * C / c ^ 2) * 2 := mul_le_mul hq hsin (abs_nonneg _) (by positivity)
          _ = 4 * C / c ^ 2 := by ring
      have hterm2 : |ν⁻¹ * (2 * Real.sin (k * (L / 2)))| ≤ 2 * ν⁻¹ := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam.hν),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.abs_sin_le_one (k * (L / 2)), inv_pos.mpr hlam.hν]
      have hterm3 : |(c * k ^ 2)⁻¹ * (2 * Real.sin (k * (L / 2)) - L * k)| ≤
          |L| ^ 3 * k_crit / (24 * c) := by
        rw [show 2 * Real.sin (k * (L / 2)) - L * k =
            2 * (Real.sin (k * (L / 2)) - k * (L / 2)) by ring,
          abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hck2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcub := abs_sin_sub_self_le (k * (L / 2))
        rw [abs_mul, abs_div, abs_of_pos hk.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcub
        calc (c * k ^ 2)⁻¹ * (2 * |Real.sin (k * (L / 2)) - k * (L / 2)|)
            ≤ (c * k ^ 2)⁻¹ * (2 * ((k * (|L| / 2)) ^ 3 / 6)) := by gcongr
          _ = |L| ^ 3 * k / (24 * c) := by field_simp [hc.ne', hk.1.ne']; ring
          _ ≤ |L| ^ 3 * k_crit / (24 * c) := by gcongr; exact hk.2.le
      rw [hsplit]
      have htri1 := abs_sub
        (((lam k)⁻¹ + (c * k ^ 2)⁻¹) * (2 * Real.sin (k * (L / 2))) +
          ν⁻¹ * (2 * Real.sin (k * (L / 2))))
        ((c * k ^ 2)⁻¹ * (2 * Real.sin (k * (L / 2)) - L * k))
      have htri2 := abs_add_le
        (((lam k)⁻¹ + (c * k ^ 2)⁻¹) * (2 * Real.sin (k * (L / 2))))
        (ν⁻¹ * (2 * Real.sin (k * (L / 2))))
      exact le_trans (by linarith : |((lam k)⁻¹ + (c * k ^ 2)⁻¹) * (2 * Real.sin (k * (L / 2))) +
        ν⁻¹ * (2 * Real.sin (k * (L / 2))) -
        (c * k ^ 2)⁻¹ * (2 * Real.sin (k * (L / 2)) - L * k)| ≤ K₁) (le_max_left _ _)
    · push Not at hlt
      have hb := hK₂ k ⟨hlt, hk.2.le⟩
      rw [Real.norm_eq_abs] at hb
      exact le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))
  rcases hrem_bdd with ⟨K, hK, hKb⟩
  rcases exists_bound_integral_sin_div hlam.hk with ⟨B, hB, hBb⟩
  refine ⟨|u_bar| + |σ_bar / π| * ((|L| / c) * B + K * k_crit), fun x => ?_⟩
  rw [steadyStateSmooth_def]
  have hint_sin : IntegrableOn (fun k : ℝ => -(L / c) * (Real.sin (k * (x - L / 2)) / k))
      (Ioo 0 k_crit) := by
    refine Integrable.const_mul ?_ _
    have hmeas : AEStronglyMeasurable (fun k : ℝ => Real.sin (k * (x - L / 2)) / k)
        (volume.restrict (Ioo 0 k_crit)) :=
      (ContinuousOn.div (by fun_prop) continuousOn_id
        fun k (hk : k ∈ Ioo 0 k_crit) => hk.1.ne').aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := |x - L / 2|) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk.1, div_le_iff₀ hk.1]
    calc |Real.sin (k * (x - L / 2))| ≤ |k * (x - L / 2)| := Real.abs_sin_le_abs
      _ = |x - L / 2| * k := by rw [abs_mul, abs_of_pos hk.1, mul_comm]
  have hint_rem : IntegrableOn (fun k : ℝ => rem k * Real.sin (k * (x - L / 2)))
      (Ioo 0 k_crit) := by
    have hmeas : AEStronglyMeasurable (fun k : ℝ => rem k * Real.sin (k * (x - L / 2)))
        (volume.restrict (Ioo 0 k_crit)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.mul (ContinuousOn.add ?_ ?_) (by fun_prop)
      · refine ContinuousOn.mul ?_ (by fun_prop)
        exact (hlam.cont.continuousOn.inv₀ fun k (hk : k ∈ Ioo 0 k_crit) =>
          hlam.nonzero k hk.1.ne').add continuousOn_const
      · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun k (hk : k ∈ Ioo 0 k_crit) => mul_ne_zero hc.ne' hk.1.ne'
    refine (integrableOn_const (C := K) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
    rw [Real.norm_eq_abs, abs_mul]
    calc |rem k| * |Real.sin (k * (x - L / 2))| ≤ K * 1 :=
          mul_le_mul (hKb k hk) (Real.abs_sin_le_one _) (abs_nonneg _) hK
      _ = K := mul_one K
  have hdecomp : ∫ k in Ioo (0 : ℝ) k_crit,
      ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x)) =
      -(L / c) * (∫ k in Ioo (0 : ℝ) k_crit, Real.sin (k * (x - L / 2)) / k) +
      ∫ k in Ioo (0 : ℝ) k_crit, rem k * Real.sin (k * (x - L / 2)) := by
    rw [← integral_const_mul, ← integral_add hint_sin hint_rem]
    refine setIntegral_congr_fun measurableSet_Ioo fun k hk => ?_
    have hcos : Real.cos (k * (x - L)) - Real.cos (k * x) =
        2 * Real.sin (k * (L / 2)) * Real.sin (k * (x - L / 2)) := by
      have hsum := Real.cos_sub_cos (k * (x - L)) (k * x)
      rw [show (k * (x - L) + k * x) / 2 = k * (x - L / 2) by ring,
        show (k * (x - L) - k * x) / 2 = -(k * (L / 2)) by ring, Real.sin_neg] at hsum
      linarith
    rw [hcos]; simp only [rem]; field_simp [hc.ne', hk.1.ne']; ring
  have hrem_int : |∫ k in Ioo (0 : ℝ) k_crit, rem k * Real.sin (k * (x - L / 2))| ≤ K * k_crit := by
    have h1 := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hs := (measure_Ioo_lt_top : volume (Ioo (0 : ℝ) k_crit) < ⊤))
      (f := fun k => rem k * Real.sin (k * (x - L / 2))) (C := K) (fun k hk => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |rem k| * |Real.sin (k * (x - L / 2))| ≤ K * 1 :=
              mul_le_mul (hKb k hk) (Real.abs_sin_le_one _) (abs_nonneg _) hK
          _ = K := mul_one K)
    rw [Real.norm_eq_abs, Real.volume_real_Ioo_of_le hlam.hk.le, sub_zero] at h1
    exact h1
  have hI_le : |∫ k in Ioo (0 : ℝ) k_crit,
      ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))| ≤
      (|L| / c) * B + K * k_crit := by
    rw [hdecomp]
    calc |-(L / c) * (∫ k in Ioo (0 : ℝ) k_crit, Real.sin (k * (x - L / 2)) / k) +
            ∫ k in Ioo (0 : ℝ) k_crit, rem k * Real.sin (k * (x - L / 2))|
        ≤ |-(L / c) * (∫ k in Ioo (0 : ℝ) k_crit, Real.sin (k * (x - L / 2)) / k)| +
          |∫ k in Ioo (0 : ℝ) k_crit, rem k * Real.sin (k * (x - L / 2))| := abs_add_le _ _
      _ = (|L| / c) * |∫ k in Ioo (0 : ℝ) k_crit, Real.sin (k * (x - L / 2)) / k| +
          |∫ k in Ioo (0 : ℝ) k_crit, rem k * Real.sin (k * (x - L / 2))| := by
          rw [abs_mul, abs_neg, abs_div, abs_of_pos hc]
      _ ≤ (|L| / c) * B + K * k_crit :=
          add_le_add (mul_le_mul_of_nonneg_left (hBb (x - L / 2)) (by positivity)) hrem_int
  calc |u_bar + (σ_bar / π) * ∫ k in Ioo (0 : ℝ) k_crit,
          ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))|
      ≤ |u_bar| + |(σ_bar / π) * ∫ k in Ioo (0 : ℝ) k_crit,
          ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))| := abs_add_le _ _
    _ = |u_bar| + |σ_bar / π| * |∫ k in Ioo (0 : ℝ) k_crit,
          ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))| := by rw [abs_mul]
    _ ≤ |u_bar| + |σ_bar / π| * ((|L| / c) * B + K * k_crit) := by gcongr

/-! ### Angular-Frequency Fourier Transform and Tempered-Distribution Steady State -/

/-- Angular-frequency Fourier pairing of a Schwartz test function `φ : 𝓢(ℝ, ℂ)`:
`angFourier φ k = ∫ x, φ x * exp (i k x)`. -/
noncomputable def angFourier (φ : 𝓢(ℝ, ℂ)) (k : ℝ) : ℂ :=
  ∫ x : ℝ, φ x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem angFourier_def (φ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    angFourier φ k = ∫ x : ℝ, φ x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

private theorem angFourier_eq_fourierInv (φ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    angFourier φ k = (𝓕⁻ φ) (k / (2 * π)) := by
  rw [angFourier_def, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (φ x), Real.inner_apply]
  congr 2
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  push_cast; field_simp [hpi]

/-- `angFourier φ` is Lebesgue integrable on `ℝ` for every Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
theorem integrable_angFourier (φ : 𝓢(ℝ, ℂ)) : Integrable (angFourier φ) volume := by
  have heq : angFourier φ = fun k : ℝ => (𝓕⁻ φ) ((2 * π)⁻¹ * k) := by
    ext k; rw [angFourier_eq_fourierInv, div_eq_inv_mul]
  rw [heq]
  exact (𝓕⁻ φ).integrable.comp_mul_left'
    (inv_ne_zero (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne')

/-- Angular-frequency Fourier inversion for Schwartz functions:
`(2π)⁻¹ ∫ k, angFourier φ k * exp (-i k a) = φ a`. -/
theorem angFourier_inversion (φ : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) =
      φ a := by
  have h2pi_pos : (0 : ℝ) < 2 * π := mul_pos (by norm_num) Real.pi_pos
  have hchg := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun k : ℝ => angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)))
    (a := 2 * π)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul] at hchg
  have hinv_eq : ((2 * π)⁻¹ : ℂ) *
      ∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) =
      ∫ ξ : ℝ, (𝓕⁻ φ) ξ * Complex.exp (-Complex.I * ((2 * π * ξ : ℝ) : ℂ) * (a : ℂ)) := by
    have h1 : (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) =
        ∫ ξ : ℝ, angFourier φ (2 * π * ξ) *
          Complex.exp (-Complex.I * ((2 * π * ξ : ℝ) : ℂ) * (a : ℂ)) := by
      simpa using hchg.symm
    rw [show (2 * π : ℂ)⁻¹ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [angFourier_eq_fourierInv, mul_div_cancel_left₀ ξ h2pi_pos.ne']
  rw [hinv_eq]
  have hfour : ∫ ξ : ℝ, (𝓕⁻ φ) ξ * Complex.exp (-Complex.I * ((2 * π * ξ : ℝ) : ℂ) * (a : ℂ)) =
      𝓕 (𝓕⁻ φ) a := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 2; push_cast; ring
  rw [hfour]
  exact congr_arg (fun ψ : 𝓢(ℝ, ℂ) => ψ a) (FourierInvPair.fourier_fourierInv_eq φ)

private theorem memLp_top_steadyStateSmooth {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L u_bar σ_bar : ℝ) :
    MemLp (fun x : ℝ => (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ)) ⊤ volume := by
  rcases bdd_steadyStateSmooth hlam L u_bar σ_bar with ⟨M, hM⟩
  have hmeas := (Complex.continuous_ofReal.comp
    (continuous_steadyStateSmooth hlam L u_bar σ_bar)).aestronglyMeasurable (μ := volume)
  refine memLp_top_of_bound hmeas M (Filter.Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]; exact hM x

/-- Tempered-distribution steady-state velocity field `u ∈ 𝓢'(ℝ, ℂ)` given by the smooth
steady-state velocity plus the boundary Dirac-delta contribution `(σ̄ / ν)(δ₀ - δ_L)`
(repaired eq. (8), main.tex lines 140–145). -/
noncomputable def steadyStateDist (lam : ℝ → ℝ) (ν k_crit L u_bar σ_bar : ℝ)
    (hlam : IsShearMultiplier lam ν k_crit) : 𝓢'(ℝ, ℂ) :=
  MeasureTheory.Lp.toTemperedDistribution
    ((memLp_top_steadyStateSmooth hlam L u_bar σ_bar).toLp
      (fun x : ℝ => (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ))) +
    ((σ_bar / ν : ℝ) : ℂ) •
      (TemperedDistribution.delta (0 : ℝ) - TemperedDistribution.delta L)

/-- Pairing formula for `steadyStateDist` against a Schwartz test function `φ : 𝓢(ℝ, ℂ)`. -/
theorem steadyStateDist_apply {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L u_bar σ_bar : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    steadyStateDist lam ν k_crit L u_bar σ_bar hlam φ =
      (∫ x : ℝ, φ x * (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ)) +
      ((σ_bar / ν : ℝ) : ℂ) * (φ 0 - φ L) := by
  unfold steadyStateDist
  simp only [add_apply, smul_apply, sub_apply, TemperedDistribution.delta_apply, smul_eq_mul]
  rw [MeasureTheory.Lp.toTemperedDistribution_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_top_steadyStateSmooth hlam L u_bar σ_bar).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

/-- Smooth-plus-delta decomposition of `steadyStateDist` (repaired eq. (8), main.tex line 143). -/
theorem steadyStateDist_eq_smooth_add_deltas {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L u_bar σ_bar : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    steadyStateDist lam ν k_crit L u_bar σ_bar hlam φ =
      (∫ x : ℝ, φ x * (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ)) +
      ((σ_bar / ν : ℝ) : ℂ) *
        (TemperedDistribution.delta (0 : ℝ) φ - TemperedDistribution.delta L φ) := by
  rw [steadyStateDist_apply, TemperedDistribution.delta_apply, TemperedDistribution.delta_apply]

private theorem fubini_reg_interval {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L a b : ℝ) (φ : 𝓢(ℝ, ℂ))
    (hnz : ∀ k ∈ Icc a b, lam k ≠ 0) :
    (∫ k in Icc a b,
      (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
        angFourier φ k) =
    ∫ x : ℝ, φ x * ∫ k in Icc a b,
      (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  set F : ℝ × ℝ → ℂ := fun p =>
    (((lam p.1)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (p.1 : ℂ)) - 1) *
      (φ p.2 * Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))
  have hcont_k : ContinuousOn (fun k : ℝ => (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1)) (Icc a b) :=
    (Complex.continuous_ofReal.continuousOn.comp
      ((hlam.cont.continuousOn.inv₀ hnz).add continuousOn_const) (mapsTo_univ _ _)).mul
      (by fun_prop)
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_k with ⟨C₁, hC₁⟩
  have hF_int : Integrable F ((volume.restrict (Icc a b)).prod volume) := by
    have hmeas : AEStronglyMeasurable F ((volume.restrict (Icc a b)).prod volume) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Icc.prod MeasurableSet.univ)
      exact (hcont_k.comp continuous_fst.continuousOn
        (fun p (hp : p ∈ Icc a b ×ˢ (univ : Set ℝ)) => hp.1)).mul
        ((φ.continuous.comp continuous_snd).continuousOn.mul (by fun_prop))
    have hdom : Integrable (fun p : ℝ × ℝ => (max C₁ 0) * ‖φ p.2‖)
        ((volume.restrict (Icc a b)).prod volume) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max C₁ 0)).mul_prod
        φ.integrable.norm
    refine hdom.mono' hmeas ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc a b)).prod volume), p.1 ∈ Icc a b := by
      have : (Icc a b ×ˢ (univ : Set ℝ)) ∈ ae ((volume.restrict (Icc a b)).prod volume) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
      filter_upwards [this] with p hp using hp.1
    filter_upwards [hmem] with p hp
    change ‖((((lam p.1)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (L : ℂ) * (p.1 : ℂ)) - 1)) *
      (φ p.2 * Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))‖ ≤ (max C₁ 0) * ‖φ p.2‖
    rw [norm_mul, norm_mul (φ p.2), show Complex.I * (p.1 : ℂ) * (p.2 : ℂ) =
      (((p.1 * p.2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right (le_trans (hC₁ p.1 hp) (le_max_left _ _)) (norm_nonneg _)
  have hlhs : (∫ k in Icc a b,
      (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
        angFourier φ k) = ∫ k in Icc a b, ∫ x : ℝ, F (k, x) :=
    setIntegral_congr_fun measurableSet_Icc fun k _ => by
      simp only [angFourier_def, F, integral_const_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun k _ => by simp only [F]; ring

private theorem integrable_phi_mul_reg_interval {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L a b : ℝ) (φ : 𝓢(ℝ, ℂ))
    (hnz : ∀ k ∈ Icc a b, lam k ≠ 0) :
    Integrable (fun x : ℝ => φ x * ∫ k in Icc a b,
      (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) volume := by
  have hcont_k : ContinuousOn (fun k : ℝ => (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1)) (Icc a b) :=
    (Complex.continuous_ofReal.continuousOn.comp
      ((hlam.cont.continuousOn.inv₀ hnz).add continuousOn_const) (mapsTo_univ _ _)).mul
      (by fun_prop)
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_k with ⟨C₁, hC₁⟩
  have hcont_int : Continuous (fun x : ℝ => ∫ k in Icc a b,
      (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : ℝ => max C₁ 0) ?_ ?_ (integrableOn_const (by simp)) ?_
    · intro x; exact (hcont_k.mul (by fun_prop)).aestronglyMeasurable measurableSet_Icc
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
      rw [norm_mul, show Complex.I * (k : ℂ) * (x : ℂ) = (((k * x : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_trans (hC₁ k hk) (le_max_left _ _)
    · filter_upwards with k; fun_prop
  refine (φ.integrable.norm.const_mul ((max C₁ 0) * volume.real (Icc a b))).mono'
    (φ.continuous.aestronglyMeasurable.mul hcont_int.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, mul_comm ((max C₁ 0) * volume.real (Icc a b))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (hs := (measure_Icc_lt_top : volume (Icc a b) < ⊤))
    (f := fun k : ℝ => (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
    (C := max C₁ 0) (fun k hk => by
      rw [norm_mul, show Complex.I * (k : ℂ) * (x : ℂ) = (((k * x : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_trans (hC₁ k hk) (le_max_left _ _))
  linarith

/-- Principal-value distributional pairing of eq. (7) (main.tex line 135) converges to
`steadyStateDist`, establishing the exact `(σ̄ / ν)(δ₀ - δ_L)` normalization of eq. (8). -/
theorem steadyStateDist_pv_pairing {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L u_bar σ_bar : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ =>
      (u_bar : ℂ) * (∫ x : ℝ, φ x) +
      ((σ_bar / (2 * π) : ℝ) : ℂ) *
        ((∫ k in Iic (-ε),
            ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k) +
         (∫ k in Ici ε,
            ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k)))
      (𝓝[>] 0) (𝓝 (steadyStateDist lam ν k_crit L u_bar σ_bar hlam φ)) := by
  set h_tail : ℝ → ℂ := fun k =>
    (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) * angFourier φ k
  have htail_int : Integrable h_tail volume := by
    have hmeas : AEStronglyMeasurable h_tail volume :=
      (by fun_prop : Continuous fun k : ℝ =>
        Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1).aestronglyMeasurable.mul
        (integrable_angFourier φ).aestronglyMeasurable
    refine ((integrable_angFourier φ).norm.const_mul 2).mono' hmeas ?_
    filter_upwards with k
    simp only [h_tail, norm_mul]
    have hbd : ‖Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1‖
          ≤ ‖Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by
            rw [norm_one, show -Complex.I * (L : ℂ) * (k : ℂ) = (((-(L * k) : ℝ) : ℂ) * Complex.I)
              by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  set h_reg : ℝ → ℂ := fun k =>
    (((lam k)⁻¹ + ν⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) *
      angFourier φ k
  set g : ℝ → ℝ → ℝ := fun x k =>
    ((lam k)⁻¹ + ν⁻¹) * (Real.cos (k * (x - L)) - Real.cos (k * x))
  have hcont_ang : Continuous (angFourier φ) := by
    rw [show angFourier φ = fun k : ℝ => (𝓕⁻ φ) (k / (2 * π)) from
      funext (angFourier_eq_fourierInv φ)]
    exact (𝓕⁻ φ).continuous.comp (continuous_id.div_const _)
  have hsplit_k : ∀ ε : ℝ, 0 < ε → ε < k_crit →
      (∫ k in Iic (-ε),
          ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k) +
      (∫ k in Ici ε,
          ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k) =
      (∫ x : ℝ, φ x * (2 * ((∫ k in Icc ε k_crit, g x k : ℝ) : ℂ))) -
        ((ν : ℂ)⁻¹ * ((∫ k in Iic (-ε), h_tail k) + (∫ k in Ici ε, h_tail k))) := by
    intro ε hε hεk
    have hpt : ∀ k : ℝ,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k =
        h_reg k - (ν : ℂ)⁻¹ * h_tail k := fun k => by simp only [h_reg, h_tail]; push_cast; ring
    have hreg_zero_pos : ∀ k ∈ Ioi k_crit, h_reg k = 0 := fun k hk => by
      have hge : k_crit ≤ |k| := by rw [abs_of_pos (lt_trans hlam.hk hk)]; exact hk.le
      simp [h_reg, hlam.ext_eq k hge]
    have hreg_zero_neg : ∀ k ∈ Iio (-k_crit), h_reg k = 0 := fun k hk => by
      have hge : k_crit ≤ |k| := by
        rw [abs_of_neg (lt_trans hk (neg_lt_zero.mpr hlam.hk))]; linarith [hk.out]
      simp [h_reg, hlam.ext_eq k hge]
    have hnz_pos : ∀ k ∈ Icc ε k_crit, lam k ≠ 0 := fun k hk =>
      hlam.nonzero k (lt_of_lt_of_le hε hk.1).ne'
    have hnz_neg : ∀ k ∈ Icc (-k_crit) (-ε), lam k ≠ 0 := fun k hk =>
      hlam.nonzero k (lt_of_le_of_lt hk.2 (neg_lt_zero.mpr hε)).ne
    have hreg_int_pos : IntegrableOn h_reg (Ici ε) := by
      rw [show Ici ε = Icc ε k_crit ∪ Ioi k_crit from (Icc_union_Ioi_eq_Ici hεk.le).symm]
      refine IntegrableOn.union (ContinuousOn.integrableOn_Icc ?_)
        ((integrableOn_zero (s := Ioi k_crit)).congr_fun
          (fun k hk => (hreg_zero_pos k hk).symm) measurableSet_Ioi)
      exact ((Complex.continuous_ofReal.continuousOn.comp
        ((hlam.cont.continuousOn.inv₀ hnz_pos).add continuousOn_const) (mapsTo_univ _ _)).mul
        (by fun_prop)).mul hcont_ang.continuousOn
    have hreg_int_neg : IntegrableOn h_reg (Iic (-ε)) := by
      rw [show Iic (-ε) = Iio (-k_crit) ∪ Icc (-k_crit) (-ε) from
        (Iio_union_Icc_eq_Iic (by linarith)).symm]
      refine IntegrableOn.union
        ((integrableOn_zero (s := Iio (-k_crit))).congr_fun
          (fun k hk => (hreg_zero_neg k hk).symm) measurableSet_Iio)
        (ContinuousOn.integrableOn_Icc ?_)
      exact ((Complex.continuous_ofReal.continuousOn.comp
        ((hlam.cont.continuousOn.inv₀ hnz_neg).add continuousOn_const) (mapsTo_univ _ _)).mul
        (by fun_prop)).mul hcont_ang.continuousOn
    have hpos_eq : ∫ k in Ici ε, h_reg k = ∫ k in Icc ε k_crit, h_reg k := by
      rw [show Ici ε = Icc ε k_crit ∪ Ioi k_crit from (Icc_union_Ioi_eq_Ici hεk.le).symm,
        setIntegral_union
          (disjoint_left.mpr fun k (hk1 : k ∈ Icc ε k_crit) (hk2 : k ∈ Ioi k_crit) =>
            not_lt_of_ge hk1.2 hk2)
          measurableSet_Ioi (hreg_int_pos.mono_set Icc_subset_Ici_self)
          (hreg_int_pos.mono_set (Ioi_subset_Ici hεk.le)),
        setIntegral_eq_zero_of_forall_eq_zero hreg_zero_pos, add_zero]
    have hneg_eq : ∫ k in Iic (-ε), h_reg k = ∫ k in Icc (-k_crit) (-ε), h_reg k := by
      rw [show Iic (-ε) = Iio (-k_crit) ∪ Icc (-k_crit) (-ε) from
          (Iio_union_Icc_eq_Iic (by linarith)).symm,
        setIntegral_union
          (disjoint_left.mpr fun k (hk1 : k ∈ Iio (-k_crit)) (hk2 : k ∈ Icc (-k_crit) (-ε)) =>
            not_le_of_gt hk1 hk2.1)
          measurableSet_Icc
          (hreg_int_neg.mono_set (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (by linarith))))
          (hreg_int_neg.mono_set Icc_subset_Iic_self),
        setIntegral_eq_zero_of_forall_eq_zero hreg_zero_neg, zero_add]
    have hint1 : ∫ k in Iic (-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k =
        (∫ k in Icc (-k_crit) (-ε), h_reg k) - (ν : ℂ)⁻¹ * ∫ k in Iic (-ε), h_tail k := by
      rw [setIntegral_congr_fun measurableSet_Iic fun k _ => hpt k,
        integral_sub hreg_int_neg (htail_int.integrableOn.const_mul _),
        integral_const_mul, hneg_eq]
    have hint2 : ∫ k in Ici ε,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k =
        (∫ k in Icc ε k_crit, h_reg k) - (ν : ℂ)⁻¹ * ∫ k in Ici ε, h_tail k := by
      rw [setIntegral_congr_fun measurableSet_Ici fun k _ => hpt k,
        integral_sub hreg_int_pos (htail_int.integrableOn.const_mul _),
        integral_const_mul, hpos_eq]
    have hfub : (∫ k in Icc (-k_crit) (-ε), h_reg k) + (∫ k in Icc ε k_crit, h_reg k) =
        ∫ x : ℝ, φ x * (2 * ((∫ k in Icc ε k_crit, g x k : ℝ) : ℂ)) := by
      rw [fubini_reg_interval hlam L (-k_crit) (-ε) φ hnz_neg,
        fubini_reg_interval hlam L ε k_crit φ hnz_pos,
        ← integral_add (integrable_phi_mul_reg_interval hlam L (-k_crit) (-ε) φ hnz_neg)
          (integrable_phi_mul_reg_interval hlam L ε k_crit φ hnz_pos)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← mul_add, symm_pv_eq_double_real hlam L x ε hε hεk]
    rw [hint1, hint2, show
      ((∫ k in Icc (-k_crit) (-ε), h_reg k) - (ν : ℂ)⁻¹ * ∫ k in Iic (-ε), h_tail k) +
      ((∫ k in Icc ε k_crit, h_reg k) - (ν : ℂ)⁻¹ * ∫ k in Ici ε, h_tail k) =
      ((∫ k in Icc (-k_crit) (-ε), h_reg k) + (∫ k in Icc ε k_crit, h_reg k)) -
        (ν : ℂ)⁻¹ * ((∫ k in Iic (-ε), h_tail k) + (∫ k in Ici ε, h_tail k)) by ring, hfub]
  have hlim_reg : Tendsto (fun ε : ℝ =>
      ∫ x : ℝ, φ x * (2 * ((∫ k in Icc ε k_crit, g x k : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, φ x * (2 * ((∫ k in Ioo 0 k_crit, g x k : ℝ) : ℂ)))) := by
    rcases exists_bound_inv_lam_mul_sq hlam with ⟨M, hM, hMb⟩
    have hdom_int : Integrable (fun x : ℝ =>
        ‖φ x‖ * (2 * (M * (|L| * (|x| + |L| / 2)) * k_crit))) volume := by
      have h1 : Integrable (fun x : ℝ => ‖φ x‖) volume := φ.integrable.norm
      have h2 : Integrable (fun x : ℝ => ‖x‖ * ‖φ x‖) volume := by
        simpa [pow_one] using φ.integrable_pow_mul volume 1
      rw [show (fun x : ℝ => ‖φ x‖ * (2 * (M * (|L| * (|x| + |L| / 2)) * k_crit))) =
          fun x : ℝ => (2 * M * |L| * k_crit) * (‖x‖ * ‖φ x‖) +
            (M * |L| * |L| * k_crit) * ‖φ x‖ by ext x; rw [Real.norm_eq_abs]; ring]
      exact (h2.const_mul _).add (h1.const_mul _)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom_int ?_
    · filter_upwards [Ioo_mem_nhdsGT hlam.hk] with ε hε
      have hinv : ContinuousOn (fun k : ℝ => (lam k)⁻¹ + ν⁻¹) (Icc ε k_crit) :=
        (hlam.cont.continuousOn.inv₀ fun k (hk : k ∈ Icc ε k_crit) =>
          hlam.nonzero k (lt_of_lt_of_le hε.1 hk.1).ne').add continuousOn_const
      refine φ.continuous.aestronglyMeasurable.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp ?_)).aestronglyMeasurable)
      refine MeasureTheory.continuous_of_dominated
        (bound := fun k : ℝ => |((lam k)⁻¹ + ν⁻¹)| * 2) ?_ ?_
        ((hinv.abs.mul continuousOn_const).integrableOn_Icc) ?_
      · intro x; exact (hinv.mul (by fun_prop)).aestronglyMeasurable measurableSet_Icc
      · intro x
        filter_upwards with k
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |Real.cos (k * (x - L)) - Real.cos (k * x)|
            ≤ |Real.cos (k * (x - L))| + |Real.cos (k * x)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          _ = 2 := by norm_num
      · filter_upwards with k; fun_prop
    · filter_upwards [Ioo_mem_nhdsGT hlam.hk] with ε hε
      filter_upwards with x
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (norm_nonneg _)
      have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (hs := (measure_Icc_lt_top : volume (Icc ε k_crit) < ⊤))
        (f := g x) (C := M * (|L| * (|x| + |L| / 2))) (fun k (hk : k ∈ Icc ε k_crit) => by
          rw [Real.norm_eq_abs]
          by_cases hkc : k = k_crit
          · have hge : k_crit ≤ |k| := by rw [hkc, abs_of_pos hlam.hk]
            have hzero : g x k = 0 := by simp [g, hlam.ext_eq k hge]
            rw [hzero, abs_zero]; positivity
          · have hmem : k ∈ Ioo 0 k_crit :=
              ⟨lt_of_lt_of_le hε.1 hk.1, lt_of_le_of_ne hk.2 hkc⟩
            have hksq : 0 < k ^ 2 := sq_pos_of_pos hmem.1
            rw [abs_mul]
            have hstep : |((lam k)⁻¹ + ν⁻¹)| * |Real.cos (k * (x - L)) - Real.cos (k * x)| ≤
                |((lam k)⁻¹ + ν⁻¹) * k ^ 2| * (|L| * (|x| + |L| / 2)) := by
              rw [abs_mul, abs_of_pos hksq]
              calc |((lam k)⁻¹ + ν⁻¹)| * |Real.cos (k * (x - L)) - Real.cos (k * x)|
                  ≤ |((lam k)⁻¹ + ν⁻¹)| * ((|L| * (|x| + |L| / 2)) * k ^ 2) :=
                    mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le_const_mul_sq k L x) (abs_nonneg _)
                _ = |((lam k)⁻¹ + ν⁻¹)| * k ^ 2 * (|L| * (|x| + |L| / 2)) := by ring
            exact le_trans hstep (mul_le_mul_of_nonneg_right (hMb k hmem) (by positivity)))
      rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le hε.2.le] at hle
      exact le_trans hle (mul_le_mul_of_nonneg_left (by linarith [hε.1]) (by positivity))
    · filter_upwards with x
      have hlim_x := tendsto_integral_Icc_Ioo hlam.hk
        (integrableOn_steadyStateSmooth_integrand hlam L x)
      exact tendsto_const_nhds.mul
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_x))
  have hlim_tail : Tendsto (fun ε : ℝ =>
      (∫ k in Iic (-ε), h_tail k) + (∫ k in Ici ε, h_tail k))
      (𝓝[>] 0) (𝓝 (∫ k : ℝ, h_tail k)) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∫ k in Iic (-ε), h_tail k) + (∫ k in Ici ε, h_tail k) =
        ∫ k : ℝ, (Iic (-ε) ∪ Ici ε).indicator h_tail k := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hdisj : Disjoint (Iic (-ε)) (Ici ε) :=
        disjoint_left.mpr fun k hk1 hk2 => by linarith [hk1.out, hk2.out, hε.out]
      rw [integral_indicator (measurableSet_Iic.union measurableSet_Ici),
        setIntegral_union hdisj measurableSet_Ici htail_int.integrableOn htail_int.integrableOn]
    refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun k => ‖h_tail k‖)
      ?_ ?_ htail_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact htail_int.aestronglyMeasurable.indicator (measurableSet_Iic.union measurableSet_Ici)
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards with k
      by_cases hk : k ∈ Iic (-ε) ∪ Ici ε
      · simp [indicator_of_mem hk]
      · simp [indicator_of_notMem hk]
    · have hne0 : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with k hk
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hk)] with ε hε
      have hmem : k ∈ Iic (-ε) ∪ Ici ε := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · left; rw [abs_of_neg hlt] at hε; exact show k ≤ -ε by linarith [hε.2]
        · right; rw [abs_of_pos hgt] at hε; exact hε.2.le
      exact (indicator_of_mem hmem h_tail).symm
  have htail_val : ∫ k : ℝ, h_tail k = (2 * π : ℂ) * (φ L - φ 0) := by
    have hint1 : Integrable (fun k : ℝ =>
        angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ))) volume := by
      refine (integrable_angFourier φ).norm.mono'
        ((integrable_angFourier φ).aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with k
      rw [norm_mul, show -Complex.I * (k : ℂ) * (L : ℂ) = (((-(k * L) : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hint2 : Integrable (fun k : ℝ =>
        angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ))) volume := by
      simpa using integrable_angFourier φ
    have hsub : (2 * π : ℂ)⁻¹ * ∫ k : ℝ, h_tail k = φ L - φ 0 := by
      have hcongr : ∫ k : ℝ, h_tail k =
          (∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ))) -
          (∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ))) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        simp only [h_tail, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        rw [show -Complex.I * (L : ℂ) * (k : ℂ) = -Complex.I * (k : ℂ) * (L : ℂ) by ring]
        ring
      rw [hcongr, mul_sub, angFourier_inversion φ L, angFourier_inversion φ 0]
    have h2pi : (2 * π : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
    calc ∫ k : ℝ, h_tail k = (2 * π : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ k : ℝ, h_tail k) := by
          field_simp [h2pi]
      _ = (2 * π : ℂ) * (φ L - φ 0) := by rw [hsub]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (u_bar : ℂ) * (∫ x : ℝ, φ x) +
      ((σ_bar / (2 * π) : ℝ) : ℂ) *
        ((∫ k in Iic (-ε),
            ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k) +
         (∫ k in Ici ε,
            ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * angFourier φ k)) =
      (u_bar : ℂ) * (∫ x : ℝ, φ x) +
      ((σ_bar / (2 * π) : ℝ) : ℂ) *
        ((∫ x : ℝ, φ x * (2 * ((∫ k in Icc ε k_crit, g x k : ℝ) : ℂ))) -
          (ν : ℂ)⁻¹ * ((∫ k in Iic (-ε), h_tail k) + (∫ k in Ici ε, h_tail k))) := by
    filter_upwards [Ioo_mem_nhdsGT hlam.hk] with ε hε
    rw [hsplit_k ε hε.1 hε.2]
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have hcomb : Tendsto (fun ε : ℝ =>
      (u_bar : ℂ) * (∫ x : ℝ, φ x) +
      ((σ_bar / (2 * π) : ℝ) : ℂ) *
        ((∫ x : ℝ, φ x * (2 * ((∫ k in Icc ε k_crit, g x k : ℝ) : ℂ))) -
          (ν : ℂ)⁻¹ * ((∫ k in Iic (-ε), h_tail k) + (∫ k in Ici ε, h_tail k))))
      (𝓝[>] 0)
      (𝓝 ((u_bar : ℂ) * (∫ x : ℝ, φ x) +
        ((σ_bar / (2 * π) : ℝ) : ℂ) *
          ((∫ x : ℝ, φ x * (2 * ((∫ k in Ioo 0 k_crit, g x k : ℝ) : ℂ))) -
            (ν : ℂ)⁻¹ * ∫ k : ℝ, h_tail k))) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hlim_reg.sub (tendsto_const_nhds.mul hlim_tail)))
  have htarget : (u_bar : ℂ) * (∫ x : ℝ, φ x) +
      ((σ_bar / (2 * π) : ℝ) : ℂ) *
        ((∫ x : ℝ, φ x * (2 * ((∫ k in Ioo 0 k_crit, g x k : ℝ) : ℂ))) -
          (ν : ℂ)⁻¹ * ∫ k : ℝ, h_tail k) =
      steadyStateDist lam ν k_crit L u_bar σ_bar hlam φ := by
    rw [htail_val, steadyStateDist_apply]
    have hint_u : Integrable (fun x : ℝ => φ x * (u_bar : ℂ)) volume := φ.integrable.mul_const _
    have hint_sm : Integrable (fun x : ℝ =>
        φ x * (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ)) volume := by
      rcases bdd_steadyStateSmooth hlam L u_bar σ_bar with ⟨M, hM⟩
      refine (φ.integrable.norm.mul_const (max M 0)).mono'
        (φ.continuous.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            (continuous_steadyStateSmooth hlam L u_bar σ_bar)).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_trans (hM x) (le_max_left _ _)) (norm_nonneg _)
    have hint_pert : Integrable (fun x : ℝ =>
        φ x * (((σ_bar / π : ℝ) : ℂ) * ((∫ k in Ioo 0 k_crit, g x k : ℝ) : ℂ))) volume := by
      rw [show (fun x : ℝ => φ x * (((σ_bar / π : ℝ) : ℂ) *
          ((∫ k in Ioo 0 k_crit, g x k : ℝ) : ℂ))) =
          fun x : ℝ => φ x * (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ) -
            φ x * (u_bar : ℂ) by ext x; rw [steadyStateSmooth_def]; push_cast; ring]
      exact hint_sm.sub hint_u
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hsmooth_split : ∫ x : ℝ, φ x * (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ) =
        (u_bar : ℂ) * (∫ x : ℝ, φ x) +
        ((σ_bar / (2 * π) : ℝ) : ℂ) *
          (∫ x : ℝ, φ x * (2 * ((∫ k in Ioo 0 k_crit, g x k : ℝ) : ℂ))) := by
      have h1 : ∫ x : ℝ, φ x * (steadyStateSmooth lam ν k_crit L u_bar σ_bar x : ℂ) =
          (∫ x : ℝ, φ x * (u_bar : ℂ)) +
          (∫ x : ℝ, φ x * (((σ_bar / π : ℝ) : ℂ) * ((∫ k in Ioo 0 k_crit, g x k : ℝ) : ℂ))) := by
        rw [← integral_add hint_u hint_pert]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [steadyStateSmooth_def]; push_cast; ring
      rw [h1, integral_mul_const, mul_comm (∫ x : ℝ, φ x) (u_bar : ℂ)]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      push_cast; field_simp [hpi]
    rw [hsmooth_split]
    have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hlam.hν.ne'
    push_cast; field_simp [hpi, hνC]; ring
  rwa [htarget] at hcomb

/-- Counterexample to the literal `(2π ν)⁻¹` Dirac-delta normalization in eq. (8) (main.tex
line 143): in `𝓢'(ℝ, ℂ)`, for any `σ̄ ≠ 0`, `ν > 0`, and `L ≠ 0`, the literal distributional
term `(σ̄ / (2π ν))(δ₀ - δ_L)` is strictly unequal to the true `(σ̄ / ν)(δ₀ - δ_L)`. -/
theorem steadyStateDist_literal_eq8_ne {ν L σ_bar : ℝ}
    (hν : 0 < ν) (hL : L ≠ 0) (hσ : σ_bar ≠ 0) :
    ((σ_bar / (2 * π * ν) : ℝ) : ℂ) •
        (TemperedDistribution.delta (0 : ℝ) - TemperedDistribution.delta L) ≠
      ((σ_bar / ν : ℝ) : ℂ) •
        (TemperedDistribution.delta (0 : ℝ) - TemperedDistribution.delta L) := by
  intro heq
  set φ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  have hval := congr_arg (fun T : 𝓢'(ℝ, ℂ) => T φ) heq
  simp only [smul_apply, sub_apply, TemperedDistribution.delta_apply, smul_eq_mul] at hval
  have hφ0 : φ 0 = 1 := by simp [φ, SchwartzMap.gaussian_apply]
  have hφL : φ L = (Real.exp (-L ^ 2) : ℂ) := by
    simp only [φ, SchwartzMap.gaussian_apply, Real.norm_eq_abs]
    rw [Complex.ofReal_exp, ← Complex.ofReal_pow, sq_abs]; push_cast; ring_nf
  have hdiff_ne : φ 0 - φ L ≠ 0 := by
    rw [hφ0, hφL]
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hexp : Real.exp (-L ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hL])
    linarith
  have hcoeff := mul_right_cancel₀ hdiff_ne hval
  have hre := congr_arg Complex.re hcoeff
  simp only [Complex.ofReal_re] at hre
  have h2pi_ne : (2 * π : ℝ) ≠ 1 := by linarith [Real.pi_gt_three]
  have hsn : σ_bar / ν ≠ 0 := div_ne_zero hσ hν.ne'
  have hinv : (2 * π : ℝ)⁻¹ = 1 :=
    mul_left_cancel₀ hsn (by
      calc (σ_bar / ν) * (2 * π)⁻¹ = σ_bar / (2 * π * ν) := by ring
        _ = σ_bar / ν := hre
        _ = (σ_bar / ν) * 1 := (mul_one _).symm)
  exact h2pi_ne (by simpa using congr_arg Inv.inv hinv)

/-- Distributional satisfaction of the repaired boundary-forced Fourier multiplier equation
eq. (6) (main.tex line 130): multiplying the Fourier-space steady-state amplitude
`σ̄ (e^{-iLk} - 1) / λ̂(k)` by `λ̂(k)` and pairing against `(2π)⁻¹ angFourier φ` yields
`σ̄ (δ_L(φ) - δ₀(φ))`. -/
theorem steadyState_satisfies_fourierMultiplier_eq {lam : ℝ → ℝ} {ν k_crit : ℝ}
    (hlam : IsShearMultiplier lam ν k_crit) (L σ_bar : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    (2 * π : ℂ)⁻¹ * ∫ k : ℝ,
        (lam k : ℂ) * (((σ_bar : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1)) /
          (lam k : ℂ)) * angFourier φ k =
      (σ_bar : ℂ) * (TemperedDistribution.delta L φ - TemperedDistribution.delta (0 : ℝ) φ) := by
  have hne0 : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by
    rw [ae_iff]; simp
  have hae : (fun k : ℝ =>
      (lam k : ℂ) * (((σ_bar : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1)) /
        (lam k : ℂ)) * angFourier φ k) =ᵐ[volume]
      fun k : ℝ => (σ_bar : ℂ) *
        (angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ)) -
          angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ))) := by
    filter_upwards [hne0] with k hk
    have hlam0 : (lam k : ℂ) ≠ 0 := by exact_mod_cast hlam.nonzero k hk
    rw [mul_div_cancel₀ _ hlam0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [show Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ)) by congr 1; ring]
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  have hint1 : Integrable (fun k : ℝ =>
      angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ))) volume := by
    refine (integrable_angFourier φ).norm.mono'
      ((integrable_angFourier φ).aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards with k
    rw [norm_mul, show -Complex.I * (k : ℂ) * (L : ℂ) = (((-(k * L) : ℝ) : ℂ) * Complex.I)
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint2 : Integrable (fun k : ℝ =>
      angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ))) volume := by
    simpa using integrable_angFourier φ
  rw [integral_sub hint1 hint2, TemperedDistribution.delta_apply, TemperedDistribution.delta_apply]
  have hL := angFourier_inversion φ L
  have h0 := angFourier_inversion φ 0
  calc (2 * π : ℂ)⁻¹ * ((σ_bar : ℂ) *
        ((∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ))) -
         (∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)))))
      = (σ_bar : ℂ) *
          ((2 * π : ℂ)⁻¹ *
            (∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ))) -
           (2 * π : ℂ)⁻¹ *
            (∫ k : ℝ, angFourier φ k * Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)))) := by
        ring
    _ = (σ_bar : ℂ) * (φ L - φ 0) := by rw [hL, h0]

end Papers.arxiv_2411_05428
