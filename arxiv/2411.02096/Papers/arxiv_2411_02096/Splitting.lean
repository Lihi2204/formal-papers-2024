module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tod, "Rod Structures and Patching
   Matrices: a review", arXiv:2411.02096, https://arxiv.org/abs/2411.02096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02096.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ward Splitting Construction and Whittaker Harmonic Functions (Appendix 2)

This module formalizes Appendix 2 of Paul Tod, *Rod Structures and Patching Matrices: a review*
(`arXiv:2411.02096`):

1. **Classical Whittaker / Laurent PDE**: the argument `whittakerArg r z ζ = z - (r / 2)(ζ - ζ⁻¹)`,
   the pointwise PDE identity relating the cylindrical Laplacian in `(r, z)` to `(ζ ∂_ζ)²`, the
   contour-integral Laurent coefficients `whittakerCoeff F n (r, z)` and axisymmetric harmonic
   function `whittakerHarmonic F (r, z) = a₀(r, z)`, its axis restriction `a₀(0, z) = F(z)`, the
   Laurent mode PDE `r a_{n,rr} + a_{n,r} + r a_{n,zz} - (n² / r) a_n = 0`, and harmonicity
   `Δ a₀ = 0`;
2. **Ward splitting for Weyl static solutions**: diagonal splitting matrices `weylH` and `weylHHat`,
   the factorization `weylH h * (weylHHat hHat)⁻¹`, and verification that the resulting Ernst
   potential `diag(exp(-a₀), exp(a₀))` satisfies Yang's equation (11) whenever `Δ a₀ = 0`;
3. **Ward splitting for Gibbons–Hawking solutions**: splitting matrices `ghH` and `ghHHat`,
   their determinants and factorization `ghH h * (ghHHat hHat)⁻¹ = !![h + hHat, -1; -1, 0]`, and
   verification that the resulting Ernst potential `!![a₀, -1; -1, 0]` satisfies Yang's equation
   (11) whenever `Δ a₀ = 0`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Matrix MeasureTheory
open scoped Topology Interval

/-! ### Part 1: Classical Whittaker / Laurent PDE (Appendix 2) -/

/-- The Whittaker substitution argument `z - (r / 2)(ζ - ζ⁻¹)` (Appendix 2). -/
def whittakerArg (r z : ℝ) (ζ : ℂ) : ℂ :=
  (z : ℂ) - (r : ℂ) / 2 * (ζ - ζ⁻¹)

theorem whittakerArg_def (r z : ℝ) (ζ : ℂ) :
    whittakerArg r z ζ = (z : ℂ) - (r : ℂ) / 2 * (ζ - ζ⁻¹) := by rfl

@[simp]
theorem whittakerArg_zero_left (z : ℝ) (ζ : ℂ) : whittakerArg 0 z ζ = (z : ℂ) := by
  simp [whittakerArg_def]

/-- On the unit circle `ζ = e^{i θ}`, the Whittaker argument reduces to `z - i r sin θ`. -/
theorem whittakerArg_circleMap (r z θ : ℝ) :
    whittakerArg r z (circleMap 0 1 θ) = (z : ℂ) - Complex.I * (r : ℂ) * (Real.sin θ : ℂ) := by
  rw [whittakerArg_def]
  have hcm : circleMap (0 : ℂ) 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [circleMap]
  rw [hcm, ← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
  have hsub : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * Complex.I * ((Complex.exp (-(θ : ℂ) * Complex.I) -
        Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I / 2) := by
    have hneg : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
    rw [hneg]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsub]
  ring

private theorem hasDerivAt_comp_complex {F : ℂ → ℂ} {u : ℝ → ℂ} {t : ℝ} {F' u' : ℂ}
    (hu : HasDerivAt u u' t) (hF : HasDerivAt F F' (u t)) :
    HasDerivAt (fun s ↦ F (u s)) (u' * F') t := by
  have h1 : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) F').restrictScalars ℝ)
      (u t) := hF.hasFDerivAt.restrictScalars ℝ
  simpa [Function.comp_def, smul_eq_mul] using h1.comp_hasDerivAt t hu

private theorem hasDerivAt_whittakerArg_r (r z : ℝ) (ζ : ℂ) :
    HasDerivAt (fun r' : ℝ ↦ whittakerArg r' z ζ) (-((ζ - ζ⁻¹) / 2)) r := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ)) (1 : ℂ) r := (hasDerivAt_id r).ofReal_comp
  have h2 := ((h1.div_const (2 : ℂ)).mul_const (ζ - ζ⁻¹)).const_sub (z : ℂ)
  convert h2 using 1
  · ext r'; simp [whittakerArg_def]
  · ring

private theorem hasDerivAt_whittakerArg_z (r z : ℝ) (ζ : ℂ) :
    HasDerivAt (fun z' : ℝ ↦ whittakerArg r z' ζ) (1 : ℂ) z := by
  have h1 : HasDerivAt (fun z' : ℝ ↦ (z' : ℂ)) (1 : ℂ) z := (hasDerivAt_id z).ofReal_comp
  have h2 := h1.sub_const ((r : ℂ) / 2 * (ζ - ζ⁻¹))
  convert h2 using 1
  ext z'; simp [whittakerArg_def]

private theorem hasDerivAt_whittakerArg_zeta (r z : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun ζ' : ℂ ↦ whittakerArg r z ζ') (-((r : ℂ) / 2 * (1 + ζ⁻¹ ^ 2))) ζ := by
  have h1 := (hasDerivAt_id ζ).sub (hasDerivAt_inv hζ)
  have h2 := (h1.const_mul ((r : ℂ) / 2)).const_sub (z : ℂ)
  convert h2 using 1
  · ext ζ'; simp [whittakerArg_def]
  · field_simp [hζ]; ring

/-- Pointwise Whittaker PDE identity relating the axisymmetric cylindrical operator in `(r, z)` to
`r⁻¹ (ζ ∂_ζ)²` acting on `F(z - (r / 2)(ζ - ζ⁻¹))` (Appendix 2). -/
theorem whittaker_pointwise_pde {F : ℂ → ℂ} {r z : ℝ} {ζ : ℂ}
    (hr : r ≠ 0) (hζ : ζ ≠ 0) (hF : ContDiffAt ℂ 2 F (whittakerArg r z ζ)) :
    let G : ℝ × ℝ → ℂ := fun q ↦ F (whittakerArg q.1 q.2 ζ)
    let Gζ : ℂ → ℂ := fun ζ' ↦ F (whittakerArg r z ζ')
    (r : ℂ) * partialR (partialR G) (r, z) + partialR G (r, z) +
        (r : ℂ) * partialZ (partialZ G) (r, z) -
      (r : ℂ)⁻¹ * (ζ * deriv (fun ζ' ↦ ζ' * deriv Gζ ζ') ζ) = 0 := by
  intro G Gζ
  have hF_ev : ∀ᶠ w in 𝓝 (whittakerArg r z ζ), HasDerivAt F (deriv F w) w := by
    have h1 : ContDiffAt ℂ 1 F (whittakerArg r z ζ) := hF.of_le (by norm_num)
    exact (h1.eventually (by simp)).mono fun w hw ↦ (hw.differentiableAt (by simp)).hasDerivAt
  have hF'_diff : DifferentiableAt ℂ (deriv F) (whittakerArg r z ζ) := by
    have h1 : ContDiffAt ℂ 1 (fun w ↦ fderiv ℂ F w 1) (whittakerArg r z ζ) :=
      (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have heq : deriv F =ᶠ[𝓝 (whittakerArg r z ζ)] fun w ↦ fderiv ℂ F w 1 :=
      hF_ev.mono fun w hw ↦ by
        dsimp only
        rw [hw.hasFDerivAt.fderiv]
        simp
    exact (h1.congr_of_eventuallyEq heq).differentiableAt (by simp)
  have hF2 : HasDerivAt (deriv F) (deriv (deriv F) (whittakerArg r z ζ)) (whittakerArg r z ζ) :=
    hF'_diff.hasDerivAt
  have hcont_r : ContinuousAt (fun r' : ℝ ↦ whittakerArg r' z ζ) r :=
    (hasDerivAt_whittakerArg_r r z ζ).continuousAt
  have hcont_z : ContinuousAt (fun z' : ℝ ↦ whittakerArg r z' ζ) z :=
    (hasDerivAt_whittakerArg_z r z ζ).continuousAt
  have hcont_ζ : ContinuousAt (fun ζ' : ℂ ↦ whittakerArg r z ζ') ζ :=
    (hasDerivAt_whittakerArg_zeta r z hζ).continuousAt
  have hGr_ev : (fun r' : ℝ ↦ partialR G (r', z)) =ᶠ[𝓝 r]
      fun r' ↦ -((ζ - ζ⁻¹) / 2) * deriv F (whittakerArg r' z ζ) := by
    filter_upwards [hcont_r.eventually hF_ev] with r' hr'
    rw [partialR_def]
    exact (hasDerivAt_comp_complex (hasDerivAt_whittakerArg_r r' z ζ) hr').deriv
  have hGz_ev : (fun z' : ℝ ↦ partialZ G (r, z')) =ᶠ[𝓝 z]
      fun z' ↦ deriv F (whittakerArg r z' ζ) := by
    filter_upwards [hcont_z.eventually hF_ev] with z' hz'
    rw [partialZ_def]
    simpa using (hasDerivAt_comp_complex (hasDerivAt_whittakerArg_z r z' ζ) hz').deriv
  have hGr : partialR G (r, z) = -((ζ - ζ⁻¹) / 2) * deriv F (whittakerArg r z ζ) :=
    hGr_ev.self_of_nhds
  have hGrr : partialR (partialR G) (r, z) =
      (-((ζ - ζ⁻¹) / 2)) * (-((ζ - ζ⁻¹) / 2) * deriv (deriv F) (whittakerArg r z ζ)) := by
    rw [partialR_def, hGr_ev.deriv_eq]
    have hd := (hasDerivAt_comp_complex (hasDerivAt_whittakerArg_r r z ζ) hF2).const_mul
      (-((ζ - ζ⁻¹) / 2))
    exact hd.deriv
  have hGzz : partialZ (partialZ G) (r, z) = deriv (deriv F) (whittakerArg r z ζ) := by
    rw [partialZ_def, hGz_ev.deriv_eq]
    simpa using (hasDerivAt_comp_complex (hasDerivAt_whittakerArg_z r z ζ) hF2).deriv
  have hGζ_ev : (fun ζ' : ℂ ↦ ζ' * deriv Gζ ζ') =ᶠ[𝓝 ζ]
      fun ζ' ↦ -((r : ℂ) / 2 * (ζ' + ζ'⁻¹)) * deriv F (whittakerArg r z ζ') := by
    have hne : ∀ᶠ ζ' in 𝓝 ζ, ζ' ≠ 0 := continuousAt_id.eventually_ne hζ
    filter_upwards [hcont_ζ.eventually hF_ev, hne] with ζ' hζF hζ'
    have hd := hζF.comp ζ' (hasDerivAt_whittakerArg_zeta r z hζ')
    change ζ' * deriv (F ∘ fun ζ'' ↦ whittakerArg r z ζ'') ζ' = _
    rw [hd.deriv]
    field_simp [hζ']
  have hGζ2 : deriv (fun ζ' ↦ ζ' * deriv Gζ ζ') ζ =
      -((r : ℂ) / 2 * (1 - ζ⁻¹ ^ 2)) * deriv F (whittakerArg r z ζ) +
      -((r : ℂ) / 2 * (ζ + ζ⁻¹)) *
        (-((r : ℂ) / 2 * (1 + ζ⁻¹ ^ 2)) * deriv (deriv F) (whittakerArg r z ζ)) := by
    rw [hGζ_ev.deriv_eq]
    have hcoeff : HasDerivAt (fun ζ' : ℂ ↦ -((r : ℂ) / 2 * (ζ' + ζ'⁻¹)))
        (-((r : ℂ) / 2 * (1 - ζ⁻¹ ^ 2))) ζ := by
      have h1 : HasDerivAt (fun ζ' : ℂ ↦ -((r : ℂ) / 2 * (ζ' + ζ'⁻¹)))
          (-((r : ℂ) / 2 * (1 + -(ζ ^ 2)⁻¹))) ζ :=
        (((hasDerivAt_id ζ).add (hasDerivAt_inv hζ)).const_mul ((r : ℂ) / 2)).neg
      convert h1 using 1
      field_simp [hζ]
      ring
    have hF'comp : HasDerivAt (fun ζ' ↦ deriv F (whittakerArg r z ζ'))
        (deriv (deriv F) (whittakerArg r z ζ) * -((r : ℂ) / 2 * (1 + ζ⁻¹ ^ 2))) ζ :=
      hF2.comp ζ (hasDerivAt_whittakerArg_zeta r z hζ)
    exact (hcoeff.mul hF'comp).deriv.trans (by ring)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [hGrr, hGr, hGzz, hGζ2]
  field_simp [hrc, hζ]
  ring

/-- The `n`-th Laurent coefficient `a_n(r, z)` of `F(z - (r / 2)(ζ - ζ⁻¹))` extracted by a
contour integral around the unit circle `C(0, 1)` (Appendix 2). -/
def whittakerCoeff (F : ℂ → ℂ) (n : ℤ) (p : ℝ × ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ ζ in C(0, 1), F (whittakerArg p.1 p.2 ζ) * ζ ^ (-n - 1)

theorem whittakerCoeff_def (F : ℂ → ℂ) (n : ℤ) (p : ℝ × ℝ) :
    whittakerCoeff F n p =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, 1), F (whittakerArg p.1 p.2 ζ) * ζ ^ (-n - 1) := by rfl

/-- The axisymmetric harmonic function `a₀(r, z)` generated from boundary data `F(z)` on the
symmetry axis `r = 0` via the Whittaker contour integral (Appendix 2). -/
def whittakerHarmonic (F : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  whittakerCoeff F 0 p

theorem whittakerHarmonic_def (F : ℂ → ℂ) (p : ℝ × ℝ) :
    whittakerHarmonic F p = whittakerCoeff F 0 p := by rfl

/-- Parametrization of `whittakerCoeff` as a real Fourier integral over `[0, 2π]`. -/
theorem whittakerCoeff_eq_intervalIntegral (F : ℂ → ℂ) (n : ℤ) (p : ℝ × ℝ) :
    whittakerCoeff F n p =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          F ((p.2 : ℂ) - Complex.I * (p.1 : ℂ) * (Real.sin θ : ℂ)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
  rw [whittakerCoeff_def, circleIntegral]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hintegrand : ∀ θ : ℝ,
      deriv (circleMap (0 : ℂ) 1) θ •
          (F (whittakerArg p.1 p.2 (circleMap 0 1 θ)) * (circleMap 0 1 θ) ^ (-n - 1)) =
        Complex.I * (F ((p.2 : ℂ) - Complex.I * (p.1 : ℂ) * (Real.sin θ : ℂ)) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
    intro θ
    rw [deriv_circleMap, whittakerArg_circleMap, smul_eq_mul]
    have hcm : circleMap (0 : ℂ) 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [circleMap]
    rw [hcm]
    have hpow : Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-n - 1) =
        Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
      have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-n - 1) =
          (Complex.exp ((θ : ℂ) * Complex.I)) ^ (1 + (-n - 1)) := by
        rw [zpow_add₀ (Complex.exp_ne_zero _), zpow_one]
      rw [h1]
      have hexp : (1 : ℤ) + (-n - 1) = -n := by ring
      rw [hexp, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    calc
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (F ((p.2 : ℂ) - Complex.I * (p.1 : ℂ) * (Real.sin θ : ℂ)) *
            Complex.exp ((θ : ℂ) * Complex.I) ^ (-n - 1))
        = Complex.I * (F ((p.2 : ℂ) - Complex.I * (p.1 : ℂ) * (Real.sin θ : ℂ)) *
            (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp ((θ : ℂ) * Complex.I) ^ (-n - 1))) := by ring
      _ = Complex.I * (F ((p.2 : ℂ) - Complex.I * (p.1 : ℂ) * (Real.sin θ : ℂ)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by rw [hpow]
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_const_mul]
  field_simp [hpi, Complex.I_ne_zero]

/-- Axis restriction of the Whittaker harmonic function: `a₀(0, z) = F(z)` (Appendix 2). -/
theorem whittakerHarmonic_axis (F : ℂ → ℂ) (z : ℝ) :
    whittakerHarmonic F (0, z) = F (z : ℂ) := by
  rw [whittakerHarmonic_def, whittakerCoeff_eq_intervalIntegral]
  simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_zero, mul_zero, sub_zero]
  rw [intervalIntegral.integral_const, Complex.real_smul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]
  ring

private theorem hasDerivAt_intervalIntegral_of_continuous {a b x₀ ε : ℝ} (hε : 0 < ε)
    {g g' : ℝ → ℝ → ℂ}
    (hderiv : ∀ x ∈ Metric.ball x₀ ε, ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ g y t) (g' x t) x)
    (hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2)
      (Metric.closedBall x₀ (ε / 2) ×ˢ Set.uIcc a b))
    (hg'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ g' q.1 q.2)
      (Metric.closedBall x₀ (ε / 2) ×ˢ Set.uIcc a b)) :
    HasDerivAt (fun x ↦ ∫ t in a..b, g x t) (∫ t in a..b, g' x₀ t) x₀ := by
  have hcomp : IsCompact (Metric.closedBall x₀ (ε / 2) ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall x₀ (ε / 2)).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg'_cont
  have hball_mem : Metric.ball x₀ (ε / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hε)
  have hsub : Metric.ball x₀ (ε / 2) ⊆ Metric.ball x₀ ε :=
    Metric.ball_subset_ball (by linarith)
  have hsub_cl : Metric.ball x₀ (ε / 2) ⊆ Metric.closedBall x₀ (ε / 2) :=
    Metric.ball_subset_closedBall
  have h1 : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g x) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hball_mem] with x hx
    have hcx : ContinuousOn (g x) (Set.uIcc a b) :=
      hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
        ⟨hsub_cl hx, ht⟩
    exact (hcx.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have h2 : IntervalIntegrable (g x₀) volume a b := by
    have hcx : ContinuousOn (g x₀) (Set.uIcc a b) :=
      hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
        ⟨Metric.mem_closedBall_self (by positivity), ht⟩
    exact hcx.intervalIntegrable
  have h3 : AEStronglyMeasurable (g' x₀) (volume.restrict (Set.uIoc a b)) := by
    have hcx : ContinuousOn (g' x₀) (Set.uIcc a b) :=
      hg'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
        ⟨Metric.mem_closedBall_self (by positivity), ht⟩
    exact (hcx.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have h4 : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ∀ x ∈ Metric.ball x₀ (ε / 2), ‖g' x t‖ ≤ M := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    exact hM (x, t) ⟨hsub_cl hx, Set.uIoc_subset_uIcc ht⟩
  have h5 : IntervalIntegrable (fun _ : ℝ ↦ M) volume a b := intervalIntegrable_const
  have h6 : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      ∀ x ∈ Metric.ball x₀ (ε / 2), HasDerivAt (fun y ↦ g y t) (g' x t) x :=
    Filter.Eventually.of_forall fun t ht x hx ↦ hderiv x (hsub hx) t (Set.uIoc_subset_uIcc ht)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball_mem h1 h2 h3 h4 h5 h6).2

/-- Laurent mode PDE (Appendix 2): for `F` holomorphic on an open set `U` containing the circle
image `{whittakerArg r z ζ | ‖ζ‖ = 1}` with `r ≠ 0`, every Laurent coefficient
`a_n = whittakerCoeff F n` satisfies `r a_{n,rr} + a_{n,r} + r a_{n,zz} - (n² / r) a_n = 0`. -/
theorem whittakerCoeff_pde {F : ℂ → ℂ} {U : Set ℂ} {r z : ℝ} (n : ℤ)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hsub : ∀ ζ : ℂ, ‖ζ‖ = 1 → whittakerArg r z ζ ∈ U) (hr : r ≠ 0) :
    (r : ℂ) * partialR (partialR (whittakerCoeff F n)) (r, z) +
        partialR (whittakerCoeff F n) (r, z) +
        (r : ℂ) * partialZ (partialZ (whittakerCoeff F n)) (r, z) -
      ((n : ℂ) ^ 2 / (r : ℂ)) * whittakerCoeff F n (r, z) = 0 := by
  let u : ℝ × ℝ → ℝ → ℂ := fun q θ ↦ (q.2 : ℂ) - Complex.I * (q.1 : ℂ) * (Real.sin θ : ℂ)
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
  have hu_cont : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ u x.1 x.2) := by
    dsimp only [u]
    fun_prop
  have he_cont : Continuous e := by
    dsimp only [e]
    fun_prop
  have hu_mem : ∀ θ : ℝ, u (r, z) θ ∈ U := by
    intro θ
    have hnorm : ‖circleMap (0 : ℂ) 1 θ‖ = 1 := by simp [circleMap]
    have h := hsub (circleMap 0 1 θ) hnorm
    rwa [whittakerArg_circleMap] at h
  -- Tube lemma: find δ > 0 so u(q, θ) ∈ U for q ∈ closedBall (r, z) δ and θ ∈ [0, 2π]
  have hpre_open : IsOpen ((fun x : (ℝ × ℝ) × ℝ ↦ u x.1 x.2) ⁻¹' U) := hU.preimage hu_cont
  have htube : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ((r, z), θ) ∈
      (fun x : (ℝ × ℝ) × ℝ ↦ u x.1 x.2) ⁻¹' U := fun θ _ ↦ hu_mem θ
  obtain ⟨V, W, hV_open, hW_open, hrzV, hIccW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (r, z)))
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) hpre_open (by
      rintro ⟨q, θ⟩ ⟨hq, hθ⟩
      change q ∈ ({(r, z)} : Set (ℝ × ℝ)) at hq
      rw [Set.mem_singleton_iff] at hq
      rw [hq]
      exact htube θ hθ)
  obtain ⟨δ, hδ_pos, hballV⟩ := Metric.isOpen_iff.mp hV_open (r, z) (hrzV (Set.mem_singleton _))
  have hu_in_U : ∀ q ∈ Metric.ball (r, z) δ, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), u q θ ∈ U := by
    intro q hq θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
    exact hVW (Set.mk_mem_prod (hballV hq) (hIccW hθ))
  -- Holomorphicity of F, F', F'' on U
  have hF' : DifferentiableOn ℂ (deriv F) U := hF.deriv hU
  have hF'' : DifferentiableOn ℂ (deriv (deriv F)) U := hF'.deriv hU
  have hF_cont : ContinuousOn F U := hF.continuousOn
  have hF'_cont : ContinuousOn (deriv F) U := hF'.continuousOn
  have hF''_cont : ContinuousOn (deriv (deriv F)) U := hF''.continuousOn
  have hhasF : ∀ w ∈ U, HasDerivAt F (deriv F w) w := fun w hw ↦
    (hF.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have hhasF' : ∀ w ∈ U, HasDerivAt (deriv F) (deriv (deriv F) w) w := fun w hw ↦
    (hF'.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  -- Shrink radius for 1D slices along r and z
  have hδ2 : 0 < δ / 2 := half_pos hδ_pos
  have hu_ball_r : ∀ r' ∈ Metric.ball r δ, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      u (r', z) θ ∈ U := fun r' hr' θ hθ ↦
    hu_in_U (r', z) (by simpa [Prod.dist_eq] using hr') θ hθ
  have hu_ball_z : ∀ z' ∈ Metric.ball z δ, ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      u (r, z') θ ∈ U := fun z' hz' θ hθ ↦
    hu_in_U (r, z') (by simpa [Prod.dist_eq] using hz') θ hθ
  have hu_deriv_r : ∀ r' z' θ : ℝ,
      HasDerivAt (fun s : ℝ ↦ u (s, z') θ) (-Complex.I * (Real.sin θ : ℂ)) r' := by
    intro r' z' θ
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) r' := (hasDerivAt_id r').ofReal_comp
    have h2 := ((h1.const_mul Complex.I).mul_const (Real.sin θ : ℂ)).const_sub (z' : ℂ)
    convert h2 using 1
    ring
  have hu_deriv_z : ∀ r' z' θ : ℝ, HasDerivAt (fun s : ℝ ↦ u (r', s) θ) (1 : ℂ) z' := by
    intro r' z' θ
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) z' := (hasDerivAt_id z').ofReal_comp
    exact h1.sub_const (Complex.I * (r' : ℂ) * (Real.sin θ : ℂ))
  have hsin_snd : Continuous (fun q : ℝ × ℝ ↦ -Complex.I * (Real.sin q.2 : ℂ)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_sin).comp continuous_snd)
  have huR_cont : Continuous (fun q : ℝ × ℝ ↦ u (q.1, z) q.2) :=
    hu_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have huZ_cont : Continuous (fun q : ℝ × ℝ ↦ u (r, q.1) q.2) :=
    hu_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  -- 1st r-derivative on ball r (δ / 2)
  have ha_r_ball : ∀ r' ∈ Metric.ball r (δ / 2),
      partialR (whittakerCoeff F n) (r', z) =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (-Complex.I * (Real.sin θ : ℂ)) * deriv F (u (r', z) θ) * e θ := by
    intro r' hr'
    have hsub_r : ∀ x ∈ Metric.ball r' (δ / 2), x ∈ Metric.ball r δ := by
      intro x hx
      rw [Metric.mem_ball] at hx hr' ⊢
      linarith [dist_triangle x r' r]
    have hsub_cl : ∀ x ∈ Metric.closedBall r' (δ / 2 / 2), x ∈ Metric.ball r δ := by
      intro x hx
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball] at hr' ⊢
      linarith [dist_triangle x r' r]
    let S := Metric.closedBall r' (δ / 2 / 2) ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ u (q.1, z) q.2) S U :=
      fun q hq ↦ hu_ball_r q.1 (hsub_cl q.1 hq.1) q.2 hq.2
    have hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F (u (q.1, z) q.2) * e q.2) S :=
      (hF_cont.comp huR_cont.continuousOn hmaps).mul (he_cont.comp continuous_snd).continuousOn
    have hg'_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ (-Complex.I * (Real.sin q.2 : ℂ)) * deriv F (u (q.1, z) q.2) * e q.2) S :=
      (hsin_snd.continuousOn.mul (hF'_cont.comp huR_cont.continuousOn hmaps)).mul
        (he_cont.comp continuous_snd).continuousOn
    have hd := hasDerivAt_intervalIntegral_of_continuous hδ2
      (g := fun x θ ↦ F (u (x, z) θ) * e θ)
      (g' := fun x θ ↦ (-Complex.I * (Real.sin θ : ℂ)) * deriv F (u (x, z) θ) * e θ)
      (fun x hx θ hθ ↦
        (hasDerivAt_comp_complex (hu_deriv_r x z θ)
          (hhasF _ (hu_ball_r x (hsub_r x hx) θ hθ))).mul_const (e θ))
      hg_cont hg'_cont
    rw [partialR_def]
    have hfun : (fun s : ℝ ↦ whittakerCoeff F n (s, z)) =
        fun s ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F (u (s, z) θ) * e θ :=
      funext fun s ↦ whittakerCoeff_eq_intervalIntegral F n (s, z)
    rw [hfun]
    exact (hd.const_mul (2 * Real.pi : ℂ)⁻¹).deriv
  have ha_r : partialR (whittakerCoeff F n) (r, z) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (-Complex.I * (Real.sin θ : ℂ)) * deriv F (u (r, z) θ) * e θ :=
    ha_r_ball r (Metric.mem_ball_self hδ2)
  -- 2nd r-derivative at (r, z)
  have ha_rr : partialR (partialR (whittakerCoeff F n)) (r, z) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (-Complex.I * (Real.sin θ : ℂ)) * ((-Complex.I * (Real.sin θ : ℂ)) *
            deriv (deriv F) (u (r, z) θ)) * e θ := by
    have hev : (fun r' ↦ partialR (whittakerCoeff F n) (r', z)) =ᶠ[𝓝 r]
        fun r' ↦ (2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (-Complex.I * (Real.sin θ : ℂ)) * deriv F (u (r', z) θ) * e θ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds r hδ2) ha_r_ball
    rw [partialR_def, hev.deriv_eq]
    let S := Metric.closedBall r (δ / 2) ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ u (q.1, z) q.2) S U :=
      fun q hq ↦ hu_ball_r q.1 (Metric.closedBall_subset_ball (by linarith) hq.1) q.2 hq.2
    have hg_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ (-Complex.I * (Real.sin q.2 : ℂ)) * deriv F (u (q.1, z) q.2) * e q.2) S :=
      (hsin_snd.continuousOn.mul (hF'_cont.comp huR_cont.continuousOn hmaps)).mul
        (he_cont.comp continuous_snd).continuousOn
    have hg'_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ (-Complex.I * (Real.sin q.2 : ℂ)) *
          ((-Complex.I * (Real.sin q.2 : ℂ)) * deriv (deriv F) (u (q.1, z) q.2)) * e q.2) S :=
      (hsin_snd.continuousOn.mul
        (hsin_snd.continuousOn.mul (hF''_cont.comp huR_cont.continuousOn hmaps))).mul
        (he_cont.comp continuous_snd).continuousOn
    have hd := hasDerivAt_intervalIntegral_of_continuous hδ_pos
      (g := fun x θ ↦ (-Complex.I * (Real.sin θ : ℂ)) * deriv F (u (x, z) θ) * e θ)
      (g' := fun x θ ↦ (-Complex.I * (Real.sin θ : ℂ)) * ((-Complex.I * (Real.sin θ : ℂ)) *
        deriv (deriv F) (u (x, z) θ)) * e θ)
      (fun x hx θ hθ ↦
        ((hasDerivAt_comp_complex (hu_deriv_r x z θ)
          (hhasF' _ (hu_ball_r x hx θ hθ))).const_mul (-Complex.I * (Real.sin θ : ℂ))).mul_const
          (e θ))
      hg_cont hg'_cont
    exact (hd.const_mul (2 * Real.pi : ℂ)⁻¹).deriv
  -- 1st z-derivative on ball z (δ / 2)
  have ha_z_ball : ∀ z' ∈ Metric.ball z (δ / 2),
      partialZ (whittakerCoeff F n) (r, z') =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, deriv F (u (r, z') θ) * e θ := by
    intro z' hz'
    have hsub_z : ∀ x ∈ Metric.ball z' (δ / 2), x ∈ Metric.ball z δ := by
      intro x hx
      rw [Metric.mem_ball] at hx hz' ⊢
      linarith [dist_triangle x z' z]
    have hsub_cl : ∀ x ∈ Metric.closedBall z' (δ / 2 / 2), x ∈ Metric.ball z δ := by
      intro x hx
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball] at hz' ⊢
      linarith [dist_triangle x z' z]
    let S := Metric.closedBall z' (δ / 2 / 2) ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ u (r, q.1) q.2) S U :=
      fun q hq ↦ hu_ball_z q.1 (hsub_cl q.1 hq.1) q.2 hq.2
    have hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F (u (r, q.1) q.2) * e q.2) S :=
      (hF_cont.comp huZ_cont.continuousOn hmaps).mul (he_cont.comp continuous_snd).continuousOn
    have hg'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv F (u (r, q.1) q.2) * e q.2) S :=
      (hF'_cont.comp huZ_cont.continuousOn hmaps).mul (he_cont.comp continuous_snd).continuousOn
    have hd := hasDerivAt_intervalIntegral_of_continuous hδ2
      (g := fun x θ ↦ F (u (r, x) θ) * e θ)
      (g' := fun x θ ↦ deriv F (u (r, x) θ) * e θ)
      (fun x hx θ hθ ↦ by
        simpa using (hasDerivAt_comp_complex (hu_deriv_z r x θ)
          (hhasF _ (hu_ball_z x (hsub_z x hx) θ hθ))).mul_const (e θ))
      hg_cont hg'_cont
    rw [partialZ_def]
    have hfun : (fun s : ℝ ↦ whittakerCoeff F n (r, s)) =
        fun s ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F (u (r, s) θ) * e θ :=
      funext fun s ↦ whittakerCoeff_eq_intervalIntegral F n (r, s)
    rw [hfun]
    exact (hd.const_mul (2 * Real.pi : ℂ)⁻¹).deriv
  -- 2nd z-derivative at (r, z)
  have ha_zz : partialZ (partialZ (whittakerCoeff F n)) (r, z) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (deriv F) (u (r, z) θ) * e θ := by
    have hev : (fun z' ↦ partialZ (whittakerCoeff F n) (r, z')) =ᶠ[𝓝 z]
        fun z' ↦ (2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, deriv F (u (r, z') θ) * e θ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ2) ha_z_ball
    rw [partialZ_def, hev.deriv_eq]
    let S := Metric.closedBall z (δ / 2) ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ u (r, q.1) q.2) S U :=
      fun q hq ↦ hu_ball_z q.1 (Metric.closedBall_subset_ball (by linarith) hq.1) q.2 hq.2
    have hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv F (u (r, q.1) q.2) * e q.2) S :=
      (hF'_cont.comp huZ_cont.continuousOn hmaps).mul (he_cont.comp continuous_snd).continuousOn
    have hg'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (deriv F) (u (r, q.1) q.2) * e q.2) S :=
      (hF''_cont.comp huZ_cont.continuousOn hmaps).mul (he_cont.comp continuous_snd).continuousOn
    have hd := hasDerivAt_intervalIntegral_of_continuous hδ_pos
      (g := fun x θ ↦ deriv F (u (r, x) θ) * e θ)
      (g' := fun x θ ↦ deriv (deriv F) (u (r, x) θ) * e θ)
      (fun x hx θ hθ ↦ by
        simpa using (hasDerivAt_comp_complex (hu_deriv_z r x θ)
          (hhasF' _ (hu_ball_z x hx θ hθ))).mul_const (e θ))
      hg_cont hg'_cont
    exact (hd.const_mul (2 * Real.pi : ℂ)⁻¹).deriv
  -- Combine into a single interval integral and evaluate via FTC
  let h : ℝ → ℂ := fun θ ↦ F (u (r, z) θ)
  let h' : ℝ → ℂ := fun θ ↦ -Complex.I * (r : ℂ) * (Real.cos θ : ℂ) * deriv F (u (r, z) θ)
  let h'' : ℝ → ℂ := fun θ ↦
    Complex.I * (r : ℂ) * (Real.sin θ : ℂ) * deriv F (u (r, z) θ) -
      (r : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 * deriv (deriv F) (u (r, z) θ)
  have hu_θ : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ u (r, z) s)
      (-Complex.I * (r : ℂ) * (Real.cos θ : ℂ)) θ := by
    intro θ
    have h1 :=
      ((Real.hasDerivAt_sin θ).ofReal_comp.const_mul (Complex.I * (r : ℂ))).const_sub (z : ℂ)
    convert h1 using 1
    ring
  have hh_deriv : ∀ θ : ℝ, HasDerivAt h (h' θ) θ := fun θ ↦
    hasDerivAt_comp_complex (hu_θ θ) (hhasF _ (hu_mem θ))
  have hh'_deriv : ∀ θ : ℝ, HasDerivAt h' (h'' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (r : ℂ) * (Real.cos s : ℂ))
        (Complex.I * (r : ℂ) * (Real.sin θ : ℂ)) θ := by
      have hc := (Real.hasDerivAt_cos θ).ofReal_comp.const_mul (-Complex.I * (r : ℂ))
      convert hc using 1
      push_cast; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ deriv F (u (r, z) s))
        (-Complex.I * (r : ℂ) * (Real.cos θ : ℂ) * deriv (deriv F) (u (r, z) θ)) θ :=
      hasDerivAt_comp_complex (hu_θ θ) (hhasF' _ (hu_mem θ))
    convert h1.mul h2 using 1
    dsimp only [h'']
    linear_combination -(r : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 * deriv (deriv F) (u (r, z) θ) *
      Complex.I_sq
  have he_deriv : ∀ θ : ℝ, HasDerivAt e (-Complex.I * (n : ℂ) * e θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun s : ℝ ↦ -((n : ℂ) * (s : ℂ) * Complex.I))
        (-Complex.I * (n : ℂ)) θ := by
      have ha := ((((hasDerivAt_id' θ).ofReal_comp).const_mul (n : ℂ)).mul_const Complex.I).neg
      convert ha using 1
      push_cast
      ring
    convert h1.cexp using 1
    dsimp only [e]
    ring
  have hFTC_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ (h' s + Complex.I * (n : ℂ) * h s) * e s)
        ((h'' θ + (n : ℂ) ^ 2 * h θ) * e θ) θ := by
    intro θ _
    have h1 := (hh'_deriv θ).add ((hh_deriv θ).const_mul (Complex.I * (n : ℂ)))
    convert h1.mul (he_deriv θ) using 1
    simp only [Pi.add_apply]
    linear_combination (n : ℂ) ^ 2 * h θ * e θ * Complex.I_sq
  have hcont_u : Continuous (fun θ : ℝ ↦ u (r, z) θ) :=
    hu_cont.comp (continuous_const.prodMk continuous_id)
  have hcont_F : Continuous (fun θ : ℝ ↦ F (u (r, z) θ)) :=
    hF_cont.comp_continuous hcont_u hu_mem
  have hcont_F' : Continuous (fun θ : ℝ ↦ deriv F (u (r, z) θ)) :=
    hF'_cont.comp_continuous hcont_u hu_mem
  have hcont_F'' : Continuous (fun θ : ℝ ↦ deriv (deriv F) (u (r, z) θ)) :=
    hF''_cont.comp_continuous hcont_u hu_mem
  have hcont_sinC : Continuous (fun θ : ℝ ↦ (Real.sin θ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  have hcont_cosC : Continuous (fun θ : ℝ ↦ (Real.cos θ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hint_FTC : IntervalIntegrable (fun θ ↦ (h'' θ + (n : ℂ) ^ 2 * h θ) * e θ)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    exact ((((continuous_const.mul hcont_sinC).mul hcont_F').sub
      ((continuous_const.mul (hcont_cosC.pow 2)).mul hcont_F'')).add
      (continuous_const.mul hcont_F)).mul he_cont
  have hFTC : ∫ θ in (0 : ℝ)..2 * Real.pi, (h'' θ + (n : ℂ) ^ 2 * h θ) * e θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC_deriv hint_FTC]
    have h2pi_e : e (2 * Real.pi) = 1 := by
      dsimp only [e]
      have harg : -((n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have h0_e : e 0 = 1 := by simp [e]
    have hcos : Real.cos (2 * Real.pi) = Real.cos 0 := by simp
    have hu_per : u (r, z) (2 * Real.pi) = u (r, z) 0 := by simp [u]
    simp only [h2pi_e, h0_e, mul_one, h, h', hu_per, hcos, sub_self]
  -- Relate the 4 integrals to hFTC
  have hi1 : IntervalIntegrable (fun θ ↦
      (-Complex.I * (Real.sin θ : ℂ)) * ((-Complex.I * (Real.sin θ : ℂ)) *
        deriv (deriv F) (u (r, z) θ)) * e θ) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul hcont_sinC).mul
      ((continuous_const.mul hcont_sinC).mul hcont_F'')).mul he_cont).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦
      (-Complex.I * (Real.sin θ : ℂ)) * deriv F (u (r, z) θ) * e θ) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul hcont_sinC).mul hcont_F').mul he_cont).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ deriv (deriv F) (u (r, z) θ) * e θ)
      volume 0 (2 * Real.pi) :=
    (hcont_F''.mul he_cont).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun θ ↦ F (u (r, z) θ) * e θ) volume 0 (2 * Real.pi) :=
    (hcont_F.mul he_cont).intervalIntegrable _ _
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [ha_rr, ha_r, ha_zz, whittakerCoeff_eq_intervalIntegral]
  have hcomb : (r : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          (-Complex.I * (Real.sin θ : ℂ)) * ((-Complex.I * (Real.sin θ : ℂ)) *
            deriv (deriv F) (u (r, z) θ)) * e θ)) +
      (2 * Real.pi : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          (-Complex.I * (Real.sin θ : ℂ)) * deriv F (u (r, z) θ) * e θ) +
      (r : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (deriv F) (u (r, z) θ) * e θ)) -
      (n : ℂ) ^ 2 / (r : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..2 * Real.pi, F (u (r, z) θ) * e θ)) =
      (2 * Real.pi : ℂ)⁻¹ * (-(r : ℂ)⁻¹) *
        (∫ θ in (0 : ℝ)..2 * Real.pi, (h'' θ + (n : ℂ) ^ 2 * h θ) * e θ) := by
    have hfactor : ∀ c₁ c₃ c₄ I₁ I₂ I₃ I₄ : ℂ,
        c₁ * ((2 * Real.pi : ℂ)⁻¹ * I₁) + (2 * Real.pi : ℂ)⁻¹ * I₂ +
          c₃ * ((2 * Real.pi : ℂ)⁻¹ * I₃) - c₄ * ((2 * Real.pi : ℂ)⁻¹ * I₄) =
        (2 * Real.pi : ℂ)⁻¹ * (c₁ * I₁ + I₂ + c₃ * I₃ - c₄ * I₄) := fun _ _ _ _ _ _ _ ↦ by ring
    rw [hfactor]
    rw [← intervalIntegral.integral_const_mul (r : ℂ),
      ← intervalIntegral.integral_const_mul (r : ℂ),
      ← intervalIntegral.integral_const_mul ((n : ℂ) ^ 2 / (r : ℂ)),
      ← intervalIntegral.integral_add (hi1.const_mul _) hi2,
      ← intervalIntegral.integral_add ((hi1.const_mul _).add hi2) (hi3.const_mul _),
      ← intervalIntegral.integral_sub (((hi1.const_mul _).add hi2).add (hi3.const_mul _))
        (hi4.const_mul _),
      mul_assoc, ← intervalIntegral.integral_const_mul (-(r : ℂ)⁻¹)]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [h, h'']
    have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    field_simp [hrc]
    linear_combination
      -(r : ℂ) ^ 2 * deriv (deriv F) (u (r, z) θ) * e θ * hpyth
        + (r : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 * deriv (deriv F) (u (r, z) θ) * e θ *
            Complex.I_sq
  dsimp only [u, e] at hcomb
  exact hcomb.trans (by rw [hFTC, mul_zero])

/-- Harmonicity of the Whittaker integral `a₀(r, z) = whittakerHarmonic F (r, z)` (Appendix 2):
`Δ a₀(r, z) = 0` for `r ≠ 0` whenever `F` is holomorphic on an open neighborhood of the image
`{whittakerArg r z ζ | ‖ζ‖ = 1}`. -/
theorem cylLaplacianC_whittakerHarmonic {F : ℂ → ℂ} {U : Set ℂ} {r z : ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hsub : ∀ ζ : ℂ, ‖ζ‖ = 1 → whittakerArg r z ζ ∈ U) (hr : r ≠ 0) :
    cylLaplacianC (whittakerHarmonic F) (r, z) = 0 := by
  have h0 := whittakerCoeff_pde (F := F) (U := U) (r := r) (z := z) 0 hU hF hsub hr
  have hfn : whittakerHarmonic F = whittakerCoeff F 0 := funext fun p ↦ whittakerHarmonic_def F p
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [hfn, cylLaplacianC_def]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_mul, sub_zero] at h0
  have hmul : (r : ℂ) * (partialR (partialR (whittakerCoeff F 0)) (r, z) +
      (r : ℂ)⁻¹ * partialR (whittakerCoeff F 0) (r, z) +
      partialZ (partialZ (whittakerCoeff F 0)) (r, z)) = 0 := by
    calc
      (r : ℂ) * (partialR (partialR (whittakerCoeff F 0)) (r, z) +
          (r : ℂ)⁻¹ * partialR (whittakerCoeff F 0) (r, z) +
          partialZ (partialZ (whittakerCoeff F 0)) (r, z))
        = (r : ℂ) * partialR (partialR (whittakerCoeff F 0)) (r, z) +
            partialR (whittakerCoeff F 0) (r, z) +
            (r : ℂ) * partialZ (partialZ (whittakerCoeff F 0)) (r, z) := by
            field_simp [hrc]
      _ = 0 := h0
  exact (mul_eq_zero.mp hmul).resolve_left hrc

/-! ### Part 2: Ward Splitting for Weyl Static Solutions (Appendix 2) -/

/-- The holomorphic-at-`0` diagonal splitting factor `H = diag(e^{-h}, e^h)` for Weyl static
solutions (Appendix 2). -/
def weylH (h : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-h), 0; 0, Complex.exp h]

theorem weylH_def (h : ℂ) : weylH h = !![Complex.exp (-h), 0; 0, Complex.exp h] := by rfl

/-- The holomorphic-at-`∞` diagonal splitting factor `Ĥ = diag(e^{ĥ}, e^{-ĥ})` for Weyl static
solutions (Appendix 2). -/
def weylHHat (hHat : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp hHat, 0; 0, Complex.exp (-hHat)]

theorem weylHHat_def (hHat : ℂ) :
    weylHHat hHat = !![Complex.exp hHat, 0; 0, Complex.exp (-hHat)] := by rfl

@[simp]
theorem det_weylH (h : ℂ) : (weylH h).det = 1 := by
  rw [weylH_def, Matrix.det_fin_two_of, ← Complex.exp_add]
  simp

@[simp]
theorem det_weylHHat (hHat : ℂ) : (weylHHat hHat).det = 1 := by
  rw [weylHHat_def, Matrix.det_fin_two_of, ← Complex.exp_add]
  simp

/-- Explicit inverse of a `2 × 2` complex matrix with determinant `1`. -/
private theorem inv_fin_two_complex (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A⁻¹ = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- Diagonal Ward splitting identity `H * Ĥ⁻¹ = diag(e^{-(h + ĥ)}, e^{h + ĥ})` for Weyl static
solutions (Appendix 2). -/
theorem weylH_mul_weylHHat_inv (h hHat : ℂ) :
    weylH h * (weylHHat hHat)⁻¹ =
      !![Complex.exp (-(h + hHat)), 0; 0, Complex.exp (h + hHat)] := by
  rw [inv_fin_two_complex, det_weylHHat, inv_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylH_def, weylHHat_def, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  ring_nf

/-- Specialization at `ζ = 0, ∞` (`h = a₀`, `ĥ = 0`) yielding the Weyl Ernst matrix
`J' = diag(e^{-a₀}, e^{a₀})` (equation (84), Appendix 2). -/
theorem weylH_mul_weylHHat_inv_zero (a₀ : ℂ) :
    weylH a₀ * (weylHHat 0)⁻¹ = !![Complex.exp (-a₀), 0; 0, Complex.exp a₀] := by
  simpa using weylH_mul_weylHHat_inv a₀ 0

private theorem hasDerivAt_mk_left_s (z r : ℝ) :
    HasDerivAt (fun r' : ℝ ↦ (r', z)) (1, (0 : ℝ)) r :=
  (hasDerivAt_id r).prodMk (hasDerivAt_const r z)

private theorem hasDerivAt_mk_right_s (r z : ℝ) :
    HasDerivAt (fun z' : ℝ ↦ (r, z')) ((0 : ℝ), 1) z :=
  (hasDerivAt_const z r).prodMk (hasDerivAt_id z)

private theorem hasDerivAt_sliceR_real {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun r' ↦ F (r', p.2)) (partialR F p) p.1 := by
  have h1 := hF.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_mk_left_s p.2 p.1)
  have h2 : HasDerivAt (fun r' ↦ F (r', p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
    simpa [Function.comp_def] using h1
  rw [partialR_def, h2.deriv]
  exact h2

private theorem hasDerivAt_sliceZ_real {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun z' ↦ F (p.1, z')) (partialZ F p) p.2 := by
  have h1 := hF.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_mk_right_s p.1 p.2)
  have h2 : HasDerivAt (fun z' ↦ F (p.1, z')) (fderiv ℝ F p (0, 1)) p.2 := by
    simpa [Function.comp_def] using h1
  rw [partialZ_def, h2.deriv]
  exact h2

private theorem partialR_eventuallyEq_real {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    partialR F p = partialR G p := by
  rw [partialR_def, partialR_def]
  exact (h.comp_tendsto (hasDerivAt_mk_left_s p.2 p.1).continuousAt).deriv_eq

private theorem partialZ_eventuallyEq_real {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    partialZ F p = partialZ G p := by
  rw [partialZ_def, partialZ_def]
  exact (h.comp_tendsto (hasDerivAt_mk_right_s p.1 p.2).continuousAt).deriv_eq

private theorem differentiableAt_partialR_of_contDiff {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (partialR F) p := by
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
    have h1 : ContDiffAt ℝ 1 F p := hF.of_le (by norm_num)
    exact (h1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have h1 : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ F q (1, 0)) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have heq : partialR F =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F q (1, 0) :=
    hdiff.mono fun q hq ↦ by
      rw [partialR_def]
      have hd : HasDerivAt (fun r' ↦ F (r', q.2)) (fderiv ℝ F q (1, 0)) q.1 := by
        simpa [Function.comp_def] using
          hq.hasFDerivAt.comp_hasDerivAt q.1 (hasDerivAt_mk_left_s q.2 q.1)
      exact hd.deriv
  exact (h1.congr_of_eventuallyEq heq).differentiableAt (by simp)

private theorem differentiableAt_partialZ_of_contDiff {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (partialZ F) p := by
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
    have h1 : ContDiffAt ℝ 1 F p := hF.of_le (by norm_num)
    exact (h1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have h1 : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ F q (0, 1)) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have heq : partialZ F =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F q (0, 1) :=
    hdiff.mono fun q hq ↦ by
      rw [partialZ_def]
      have hd : HasDerivAt (fun z' ↦ F (q.1, z')) (fderiv ℝ F q (0, 1)) q.2 := by
        simpa [Function.comp_def] using
          hq.hasFDerivAt.comp_hasDerivAt q.2 (hasDerivAt_mk_right_s q.1 q.2)
      exact hd.deriv
  exact (h1.congr_of_eventuallyEq heq).differentiableAt (by simp)

/-- The real Weyl static Ernst matrix `J'(r, z) = diag(exp(-a₀(r, z)), exp(a₀(r, z)))` satisfies
Yang's equation (11) at `p` if and only if `a₀` is axisymmetric harmonic (`Δ a₀(p) = 0`)
(Appendix 2). -/
theorem yangOp_weylErnst_eq_zero_iff {a₀ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : ContDiffAt ℝ 2 a₀ p) (hr : p.1 ≠ 0) :
    yangOp (fun q ↦ !![Real.exp (-a₀ q), 0; 0, Real.exp (a₀ q)]) p = 0 ↔
      cylLaplacian a₀ p = 0 := by
  let J' : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun q ↦ !![Real.exp (-a₀ q), 0; 0, Real.exp (a₀ q)]
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a₀ q := by
    have h1 : ContDiffAt ℝ 1 a₀ p := ha.of_le (by norm_num)
    exact (h1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have hRmat : (fun q ↦ q.1 • ((J' q)⁻¹ * partialRMat J' q)) =ᶠ[𝓝 p]
      fun q ↦ !![-(q.1 * partialR a₀ q), 0; 0, q.1 * partialR a₀ q] := by
    filter_upwards [hdiff] with q hq
    have hdet : (J' q).det = 1 := by
      simp [J', Matrix.det_fin_two_of, ← Real.exp_add]
    have h00 : partialR (fun s ↦ J' s 0 0) q = -partialR a₀ q * Real.exp (-a₀ q) := by
      rw [partialR_def]
      have hd := (hasDerivAt_sliceR_real hq).neg.exp
      simpa [J', mul_comm] using hd.deriv
    have h01 : partialR (fun s ↦ J' s 0 1) q = 0 := by simp [J', partialR_def]
    have h10 : partialR (fun s ↦ J' s 1 0) q = 0 := by simp [J', partialR_def]
    have h11 : partialR (fun s ↦ J' s 1 1) q = partialR a₀ q * Real.exp (a₀ q) := by
      rw [partialR_def]
      have hd := (hasDerivAt_sliceR_real hq).exp
      simpa [J', mul_comm] using hd.deriv
    rw [inv_fin_two, hdet, inv_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, partialRMat_apply,
          smul_eq_mul]
        try rw [h00]
        try rw [h01]
        try rw [h10]
        try rw [h11]
        simp only [J', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.exp_neg]
        field_simp [Real.exp_ne_zero (a₀ q)]
        ring
  have hZmat : (fun q ↦ (J' q)⁻¹ * partialZMat J' q) =ᶠ[𝓝 p]
      fun q ↦ !![-partialZ a₀ q, 0; 0, partialZ a₀ q] := by
    filter_upwards [hdiff] with q hq
    have hdet : (J' q).det = 1 := by
      simp [J', Matrix.det_fin_two_of, ← Real.exp_add]
    have h00 : partialZ (fun s ↦ J' s 0 0) q = -partialZ a₀ q * Real.exp (-a₀ q) := by
      rw [partialZ_def]
      have hd := (hasDerivAt_sliceZ_real hq).neg.exp
      simpa [J', mul_comm] using hd.deriv
    have h01 : partialZ (fun s ↦ J' s 0 1) q = 0 := by simp [J', partialZ_def]
    have h10 : partialZ (fun s ↦ J' s 1 0) q = 0 := by simp [J', partialZ_def]
    have h11 : partialZ (fun s ↦ J' s 1 1) q = partialZ a₀ q * Real.exp (a₀ q) := by
      rw [partialZ_def]
      have hd := (hasDerivAt_sliceZ_real hq).exp
      simpa [J', mul_comm] using hd.deriv
    rw [inv_fin_two, hdet, inv_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, partialZMat_apply]
        try rw [h00]
        try rw [h01]
        try rw [h10]
        try rw [h11]
        simp only [J', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.exp_neg]
        field_simp [Real.exp_ne_zero (a₀ q)]
        ring
  have haR_diff : DifferentiableAt ℝ (partialR a₀) p := differentiableAt_partialR_of_contDiff ha
  have haZ_diff : DifferentiableAt ℝ (partialZ a₀) p := differentiableAt_partialZ_of_contDiff ha
  have hY : yangOp J' p = !![-cylLaplacian a₀ p, 0; 0, cylLaplacian a₀ p] := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · have hR : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 0 0) p =
          -(1 * partialR a₀ p + p.1 * partialR (partialR a₀) p) := by
        rw [partialR_eventuallyEq_real (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 0),
          partialR_def]
        exact (((hasDerivAt_id p.1).mul (hasDerivAt_sliceR_real haR_diff)).neg).deriv
      have hZ : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 0 0) p =
          -partialZ (partialZ a₀) p := by
        rw [partialZ_eventuallyEq_real (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 0),
          partialZ_def]
        exact (hasDerivAt_sliceZ_real haZ_diff).neg.deriv
      rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
        smul_eq_mul, hR, hZ, cylLaplacian_def]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
      field_simp [hr]
      ring
    · have hR : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 0 1) p = 0 := by
        rw [partialR_eventuallyEq_real (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 1)]
        simp [partialR_def]
      have hZ : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 0 1) p = 0 := by
        rw [partialZ_eventuallyEq_real (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 1)]
        simp [partialZ_def]
      rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
        smul_eq_mul, hR, hZ]
      simp
    · have hR : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 1 0) p = 0 := by
        rw [partialR_eventuallyEq_real (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 0)]
        simp [partialR_def]
      have hZ : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 1 0) p = 0 := by
        rw [partialZ_eventuallyEq_real (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 0)]
        simp [partialZ_def]
      rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
        smul_eq_mul, hR, hZ]
      simp
    · have hR : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 1 1) p =
          1 * partialR a₀ p + p.1 * partialR (partialR a₀) p := by
        rw [partialR_eventuallyEq_real (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 1),
          partialR_def]
        exact ((hasDerivAt_id p.1).mul (hasDerivAt_sliceR_real haR_diff)).deriv
      have hZ : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 1 1) p =
          partialZ (partialZ a₀) p := by
        rw [partialZ_eventuallyEq_real (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 1),
          partialZ_def]
        exact (hasDerivAt_sliceZ_real haZ_diff).deriv
      rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
        smul_eq_mul, hR, hZ, cylLaplacian_def]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hr]
      ring
  change yangOp J' p = 0 ↔ cylLaplacian a₀ p = 0
  rw [hY]
  constructor
  · intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simpa using h11
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

/-! ### Part 3: Ward Splitting for Gibbons–Hawking Solutions (Appendix 2) -/

/-- The holomorphic-at-`0` splitting factor `H = !![1, h; 0, -1]` for Gibbons–Hawking solutions
(Appendix 2). -/
def ghH (h : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, h; 0, -1]

theorem ghH_def (h : ℂ) : ghH h = !![1, h; 0, -1] := by rfl

/-- The holomorphic-at-`∞` splitting factor `Ĥ = !![0, 1; -1, ĥ]` for Gibbons–Hawking solutions
(Appendix 2). -/
def ghHHat (hHat : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, hHat]

theorem ghHHat_def (hHat : ℂ) : ghHHat hHat = !![0, 1; -1, hHat] := by rfl

@[simp]
theorem det_ghH (h : ℂ) : (ghH h).det = -1 := by
  rw [ghH_def, Matrix.det_fin_two_of]
  ring

@[simp]
theorem det_ghHHat (hHat : ℂ) : (ghHHat hHat).det = 1 := by
  rw [ghHHat_def, Matrix.det_fin_two_of]
  ring

/-- Gibbons–Hawking Ward splitting identity `H * Ĥ⁻¹ = !![h + ĥ, -1; -1, 0]` (Appendix 2). -/
theorem ghH_mul_ghHHat_inv (h hHat : ℂ) :
    ghH h * (ghHHat hHat)⁻¹ = !![h + hHat, -1; -1, 0] := by
  rw [inv_fin_two_complex, det_ghHHat, inv_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ghH_def, ghHHat_def, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Specialization at `ζ = 0, ∞` (`h = a₀`, `ĥ = 0`) yielding the Gibbons–Hawking Ernst matrix
`J' = !![a₀, -1; -1, 0]` (Appendix 2). -/
theorem ghH_mul_ghHHat_inv_zero (a₀ : ℂ) :
    ghH a₀ * (ghHHat 0)⁻¹ = !![a₀, -1; -1, 0] := by
  simpa using ghH_mul_ghHHat_inv a₀ 0

/-- The real Gibbons–Hawking Ernst matrix `J'(r, z) = !![a₀(r, z), -1; -1, 0]` satisfies Yang's
equation (11) at `p` if and only if `a₀` is axisymmetric harmonic (`Δ a₀(p) = 0`) (Appendix 2). -/
theorem yangOp_ghErnst_eq_zero_iff {a₀ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : ContDiffAt ℝ 2 a₀ p) (hr : p.1 ≠ 0) :
    yangOp (fun q ↦ !![a₀ q, -1; -1, 0]) p = 0 ↔ cylLaplacian a₀ p = 0 := by
  let J' : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ !![a₀ q, -1; -1, 0]
  have hRmat : (fun q ↦ q.1 • ((J' q)⁻¹ * partialRMat J' q)) =
      fun q ↦ !![0, 0; -(q.1 * partialR a₀ q), 0] := by
    ext q i j
    have hdet : (J' q).det = -1 := by simp [J', Matrix.det_fin_two_of]
    have h00 : partialR (fun s ↦ J' s 0 0) q = partialR a₀ q := rfl
    have h01 : partialR (fun s ↦ J' s 0 1) q = 0 := by simp [J', partialR_def]
    have h10 : partialR (fun s ↦ J' s 1 0) q = 0 := by simp [J', partialR_def]
    have h11 : partialR (fun s ↦ J' s 1 1) q = 0 := by simp [J', partialR_def]
    rw [inv_fin_two, hdet]
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, partialRMat_apply,
          smul_eq_mul]
        try rw [h00]
        try rw [h01]
        try rw [h10]
        try rw [h11]
        simp [J']
  have hZmat : (fun q ↦ (J' q)⁻¹ * partialZMat J' q) =
      fun q ↦ !![0, 0; -partialZ a₀ q, 0] := by
    ext q i j
    have hdet : (J' q).det = -1 := by simp [J', Matrix.det_fin_two_of]
    have h00 : partialZ (fun s ↦ J' s 0 0) q = partialZ a₀ q := rfl
    have h01 : partialZ (fun s ↦ J' s 0 1) q = 0 := by simp [J', partialZ_def]
    have h10 : partialZ (fun s ↦ J' s 1 0) q = 0 := by simp [J', partialZ_def]
    have h11 : partialZ (fun s ↦ J' s 1 1) q = 0 := by simp [J', partialZ_def]
    rw [inv_fin_two, hdet]
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, partialZMat_apply,
          smul_eq_mul]
        try rw [h00]
        try rw [h01]
        try rw [h10]
        try rw [h11]
        simp [J']
  have haR_diff : DifferentiableAt ℝ (partialR a₀) p := differentiableAt_partialR_of_contDiff ha
  have haZ_diff : DifferentiableAt ℝ (partialZ a₀) p := differentiableAt_partialZ_of_contDiff ha
  have hY : yangOp J' p = !![0, 0; -cylLaplacian a₀ p, 0] := by
    rw [yangOp_def, hRmat, hZmat]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp [partialR_def, partialZ_def]
    · simp [partialR_def, partialZ_def]
    · have hR : partialR (fun q ↦ -(q.1 * partialR a₀ q)) p =
          -(1 * partialR a₀ p + p.1 * partialR (partialR a₀) p) := by
        rw [partialR_def]
        exact (((hasDerivAt_id p.1).mul (hasDerivAt_sliceR_real haR_diff)).neg).deriv
      have hZ : partialZ (fun q ↦ -partialZ a₀ q) p = -partialZ (partialZ a₀) p := by
        rw [partialZ_def]
        exact (hasDerivAt_sliceZ_real haZ_diff).neg.deriv
      simp only [Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hR, hZ, cylLaplacian_def]
      field_simp [hr]
      ring
    · simp [partialR_def, partialZ_def]
  change yangOp J' p = 0 ↔ cylLaplacian a₀ p = 0
  rw [hY]
  constructor
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_eq_zero] at h10
    exact h10
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

end

end

end Papers.arxiv_2411_02096
