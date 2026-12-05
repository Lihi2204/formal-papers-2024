module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import PaperLib.Geometry.Riemannian.WarpedSurface
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kerr Outer Horizon Curvature and Isometric Embeddability Threshold

Formalization (in Lean 4 with standard Lean axioms) of the Kerr outer event horizon Gaussian
curvature and $\mathbb{R}^3$ isometric embeddability analysis in Section 3.4 (line 370) and
Figure 4 (`Kerr-QLM.pdf`, lines 410–416) of Zhao, Yau, and Andersson, *"A proposal of quasi-local
mass for 2-surfaces of timelike mean curvature"* (`arXiv:2407.00593v1`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `kerrOuterHorizon`, `kerrHorizonGaussCurvature`, `kerrHorizonArcLength`,
  `kerrHorizonCoordHomeomorph`, `kerrCutoff`, `kerrHorizonProfile`, `kerrHorizonWarp`,
  `hasSectionalCurvatureAt_kerrHorizonWarp`.
* `kerrHorizonGaussCurvature_pos_iff`, `kerrHorizonGaussCurvature_slow_pos`,
  `kerrHorizonGaussCurvature_fast_pole_neg`.

## Source correspondence

* `Main.tex` (`arXiv:2407.00593v1`), Section 3.4 (line 370) and
  Figure 4 (`Kerr-QLM.pdf`, lines 410–416): Kerr horizon Gaussian curvature, warped-cylinder
  realization via `TauCeti.Manifold.warpedCylinderMetric`, positivity threshold
  $|a| < (\sqrt{3}/2)M$, and $a = M/2$ vs. $a = (9/10)M$ witnesses.

-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2407_00593

local instance instFactTwoPiPosKH : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩

/-! ### Section 4: Kerr Horizon Gaussian Curvature & $\mathbb{R}^3$ Isometric Embeddability -/

section KerrHorizon

/-- Outer event horizon radius `r_+ = M + √(M² - a²)` of a Kerr black hole of mass `M` and
specific angular momentum `a`. -/
def kerrOuterHorizon (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Intrinsic Gaussian curvature of the Kerr outer event horizon at polar angle `θ`:
`K(θ) = (r_+² + a²)(r_+² - 3a² cos² θ) / (r_+² + a² cos² θ)³`. -/
def kerrHorizonGaussCurvature (M a θ : ℝ) : ℝ :=
  let rPlus := kerrOuterHorizon M a
  (rPlus ^ 2 + a ^ 2) * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) /
    (rPlus ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3

theorem kerrOuterHorizon_def (M a : ℝ) :
    kerrOuterHorizon M a = M + Real.sqrt (M ^ 2 - a ^ 2) := rfl

theorem kerrHorizonGaussCurvature_def (M a θ : ℝ) :
    kerrHorizonGaussCurvature M a θ =
      (kerrOuterHorizon M a ^ 2 + a ^ 2) *
          (kerrOuterHorizon M a ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) /
        (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3 := rfl

private theorem kerrOuterHorizon_pos {M : ℝ} (hM : 0 < M) (a : ℝ) :
    0 < kerrOuterHorizon M a := by
  rw [kerrOuterHorizon_def]
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

/-- Meridional arc-length coordinate `x(θ) = ∫_{π/2}^θ √(r_+² + a² cos² t) dt` on the Kerr outer
horizon. -/
def kerrHorizonArcLength (M a θ : ℝ) : ℝ :=
  ∫ t in (Real.pi / 2)..θ, Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos t ^ 2)

private theorem contDiff_kerrIntegrand {M : ℝ} (hM : 0 < M) (a : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦
      Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos t ^ 2)) := by
  have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  have hinner : ContDiff ℝ ∞ (fun t : ℝ ↦ kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos t ^ 2) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.pow 2))
  refine hinner.sqrt fun t ↦ ?_
  have : 0 < kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos t ^ 2 := by positivity
  exact this.ne'

/-- Derivative of `kerrHorizonArcLength M a` with respect to `θ`:
`x'(θ) = √(r_+² + a² cos² θ)`. -/
theorem hasDerivAt_kerrHorizonArcLength {M : ℝ} (hM : 0 < M) (a θ : ℝ) :
    HasDerivAt (kerrHorizonArcLength M a)
      (Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos θ ^ 2)) θ :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_kerrIntegrand hM a).continuous.intervalIntegrable _ _)
    ((contDiff_kerrIntegrand hM a).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_kerrIntegrand hM a).continuous.continuousAt

/-- `kerrHorizonArcLength M a` is `C^∞` on `ℝ` for `M > 0`. -/
theorem contDiff_kerrHorizonArcLength {M : ℝ} (hM : 0 < M) (a : ℝ) :
    ContDiff ℝ ∞ (kerrHorizonArcLength M a) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun θ ↦
      (hasDerivAt_kerrHorizonArcLength hM a θ).differentiableAt
  | succ n _ =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun θ ↦ (hasDerivAt_kerrHorizonArcLength hM a θ).differentiableAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    have hderiv : deriv (kerrHorizonArcLength M a) = fun θ : ℝ ↦
        Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos θ ^ 2) :=
      funext fun θ ↦ (hasDerivAt_kerrHorizonArcLength hM a θ).deriv
    rw [hderiv]
    exact (contDiff_kerrIntegrand hM a).of_le (WithTop.coe_le_coe.mpr le_top)

/-- `kerrHorizonArcLength M a` is strictly increasing on `ℝ` for `M > 0`. -/
theorem strictMono_kerrHorizonArcLength {M : ℝ} (hM : 0 < M) (a : ℝ) :
    StrictMono (kerrHorizonArcLength M a) := by
  refine strictMono_of_deriv_pos fun θ ↦ ?_
  rw [(hasDerivAt_kerrHorizonArcLength hM a θ).deriv]
  have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  exact Real.sqrt_pos.mpr (by positivity)

/-- `kerrHorizonArcLength M a` is surjective onto `ℝ` for `M > 0`. -/
theorem surjective_kerrHorizonArcLength {M : ℝ} (hM : 0 < M) (a : ℝ) :
    Function.Surjective (kerrHorizonArcLength M a) := by
  have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  have hbound : ∀ t : ℝ, kerrOuterHorizon M a ≤
      Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos t ^ 2) := fun t ↦
    calc kerrOuterHorizon M a
        = Real.sqrt (kerrOuterHorizon M a ^ 2) := (Real.sqrt_sq hrp.le).symm
      _ ≤ Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos t ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hge : ∀ θ : ℝ, Real.pi / 2 ≤ θ →
      kerrOuterHorizon M a * (θ - Real.pi / 2) ≤ kerrHorizonArcLength M a θ := fun θ hθ ↦ by
    rw [kerrHorizonArcLength]
    have hconst : ∫ _ in (Real.pi / 2)..θ, kerrOuterHorizon M a =
        kerrOuterHorizon M a * (θ - Real.pi / 2) := by simp [mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hθ intervalIntegrable_const
      ((contDiff_kerrIntegrand hM a).continuous.intervalIntegrable _ _) fun t _ ↦ hbound t
  have hle : ∀ θ : ℝ, θ ≤ Real.pi / 2 →
      kerrHorizonArcLength M a θ ≤ kerrOuterHorizon M a * (θ - Real.pi / 2) := fun θ hθ ↦ by
    rw [kerrHorizonArcLength, intervalIntegral.integral_symm]
    have hconst : ∫ _ in θ..(Real.pi / 2), kerrOuterHorizon M a =
        kerrOuterHorizon M a * (Real.pi / 2 - θ) := by simp [mul_comm]
    have hmono : (∫ _ in θ..(Real.pi / 2), kerrOuterHorizon M a) ≤
        ∫ t in θ..(Real.pi / 2), Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos t ^ 2) :=
      intervalIntegral.integral_mono_on hθ intervalIntegrable_const
        ((contDiff_kerrIntegrand hM a).continuous.intervalIntegrable _ _) fun t _ ↦ hbound t
    rw [hconst] at hmono
    linarith
  have htop : Tendsto (kerrHorizonArcLength M a) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (Real.pi / 2) |>.mono fun θ hθ ↦ hge θ hθ)
      (Tendsto.pos_mul_atTop hrp tendsto_const_nhds
        (tendsto_atTop_add_const_right atTop _ tendsto_id))
  have hbot : Tendsto (kerrHorizonArcLength M a) atBot atBot :=
    tendsto_atBot_mono' atBot (eventually_le_atBot (Real.pi / 2) |>.mono fun θ hθ ↦ hle θ hθ)
      (Tendsto.pos_mul_atBot hrp tendsto_const_nhds
        (tendsto_atBot_add_const_right atBot _ tendsto_id))
  exact (contDiff_kerrHorizonArcLength hM a).continuous.surjective htop hbot

/-- Global homeomorphism `x : ℝ ≃ₜ ℝ` defined by the Kerr meridional arc-length coordinate. -/
def kerrHorizonCoordHomeomorph (M a : ℝ) (hM : 0 < M) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (kerrHorizonArcLength M a)
    (strictMono_kerrHorizonArcLength hM a) (surjective_kerrHorizonArcLength hM a)).toHomeomorph

@[simp]
theorem kerrHorizonCoordHomeomorph_apply (M a : ℝ) (hM : 0 < M) (θ : ℝ) :
    kerrHorizonCoordHomeomorph M a hM θ = kerrHorizonArcLength M a θ := rfl

/-- The inverse coordinate map `θ(x)` of `kerrHorizonCoordHomeomorph M a hM` is `C^∞` on `ℝ`. -/
theorem contDiff_kerrHorizonCoordHomeomorph_symm (M a : ℝ) (hM : 0 < M) :
    ContDiff ℝ ∞ (kerrHorizonCoordHomeomorph M a hM).symm := by
  have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  refine (kerrHorizonCoordHomeomorph M a hM).contDiff_symm_deriv (f' := fun θ ↦
      Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos θ ^ 2))
    (fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    (fun θ ↦ hasDerivAt_kerrHorizonArcLength hM a θ)
    (contDiff_kerrHorizonArcLength hM a)

/-- Smooth cutoff function on `ℝ` built from `Real.smoothTransition`, equal to `1` on `[ε, π - ε]`
and vanishing outside `(ε / 2, π - ε / 2)`. -/
def kerrCutoff (ε θ : ℝ) : ℝ :=
  Real.smoothTransition ((θ - ε / 2) / (ε / 2)) *
    Real.smoothTransition ((Real.pi - ε / 2 - θ) / (ε / 2))

theorem contDiff_kerrCutoff (ε : ℝ) : ContDiff ℝ ∞ (kerrCutoff ε) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem kerrCutoff_nonneg (ε θ : ℝ) : 0 ≤ kerrCutoff ε θ :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem kerrCutoff_le_one (ε θ : ℝ) : kerrCutoff ε θ ≤ 1 := by
  dsimp only [kerrCutoff]
  simpa using mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one

theorem kerrCutoff_eq_one_of_mem_Icc {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Icc ε (Real.pi - ε)) :
    kerrCutoff ε θ = 1 := by
  have h1 : 1 ≤ (θ - ε / 2) / (ε / 2) := by
    rw [le_div_iff₀ (half_pos hε)]; linarith [hθ.1]
  have h2 : 1 ≤ (Real.pi - ε / 2 - θ) / (ε / 2) := by
    rw [le_div_iff₀ (half_pos hε)]; linarith [hθ.2]
  simp [kerrCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

theorem kerrCutoff_eq_zero_of_notMem_Ioo {ε θ : ℝ} (hε : 0 < ε)
    (hθ : θ ∉ Ioo (ε / 2) (Real.pi - ε / 2)) :
    kerrCutoff ε θ = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hθ
  rcases hθ with hle | hge
  · have h1 : (θ - ε / 2) / (ε / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp [kerrCutoff, Real.smoothTransition.zero_of_nonpos h1]
  · have h2 : (Real.pi - ε / 2 - θ) / (ε / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp [kerrCutoff, Real.smoothTransition.zero_of_nonpos h2]

/-- Smooth strictly positive Kerr horizon warping profile in polar angle `θ`, matching
`(r_+² + a²) sin θ / √(r_+² + a² cos² θ)` on `[ε, π - ε]` and `1` outside `(ε / 2, π - ε / 2)`. -/
def kerrHorizonProfile (M a ε θ : ℝ) : ℝ :=
  let rPlus := kerrOuterHorizon M a
  kerrCutoff ε θ * ((rPlus ^ 2 + a ^ 2) * Real.sin θ /
    Real.sqrt (rPlus ^ 2 + a ^ 2 * Real.cos θ ^ 2)) + (1 - kerrCutoff ε θ)

/-- Smooth strictly positive warping function `f(x)` on `ℝ` for the Kerr outer horizon metric
`dx² + f(x)² dφ²` in meridional arc-length coordinates `x = x(θ)`. -/
def kerrHorizonWarp (M a ε : ℝ) (hM : 0 < M) (x : ℝ) : ℝ :=
  kerrHorizonProfile M a ε ((kerrHorizonCoordHomeomorph M a hM).symm x)

/-- `kerrHorizonWarp M a ε hM` is `C^∞` on `ℝ` for `M > 0`. -/
theorem contDiff_kerrHorizonWarp (M a ε : ℝ) (hM : 0 < M) :
    ContDiff ℝ ∞ (kerrHorizonWarp M a ε hM) := by
  have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  have hprof : ContDiff ℝ ∞ (kerrHorizonProfile M a ε) := by
    refine ((contDiff_kerrCutoff ε).mul ?_).add (contDiff_const.sub (contDiff_kerrCutoff ε))
    refine (contDiff_const.mul Real.contDiff_sin).div (contDiff_kerrIntegrand hM a) fun θ ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  exact hprof.comp (contDiff_kerrHorizonCoordHomeomorph_symm M a hM)

/-- `kerrHorizonWarp M a ε hM` is strictly positive on `ℝ` for `0 < M` and `0 < ε`. -/
theorem kerrHorizonWarp_pos (M a ε : ℝ) (hM : 0 < M) (hε0 : 0 < ε) (x : ℝ) :
    0 < kerrHorizonWarp M a ε hM x := by
  set θ := (kerrHorizonCoordHomeomorph M a hM).symm x
  change 0 < kerrHorizonProfile M a ε θ
  by_cases hθ : θ ∈ Ioo (ε / 2) (Real.pi - ε / 2)
  · have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
    have hfrac : 0 < (kerrOuterHorizon M a ^ 2 + a ^ 2) * Real.sin θ /
        Real.sqrt (kerrOuterHorizon M a ^ 2 + a ^ 2 * Real.cos θ ^ 2) :=
      div_pos (mul_pos (by positivity) hsin) (Real.sqrt_pos.mpr (by positivity))
    have hc0 : 0 ≤ kerrCutoff ε θ := kerrCutoff_nonneg ε θ
    have hc1 : kerrCutoff ε θ ≤ 1 := kerrCutoff_le_one ε θ
    rcases hc0.eq_or_lt with hcz | hcp
    · simp [kerrHorizonProfile, ← hcz]
    · dsimp only [kerrHorizonProfile]
      linarith [mul_pos hcp hfrac]
  · rw [kerrHorizonProfile, kerrCutoff_eq_zero_of_notMem_Ioo hε0 hθ]
    norm_num

/-- **Kerr horizon sectional curvature theorem**: on
`WithMetric (warpedCylinderMetric (2π) (kerrHorizonWarp ...))`, the Levi–Civita sectional
curvature at `(x(θ), φ)` for any `θ ∈ (ε, π - ε)` equals the Kerr horizon Gaussian curvature
`kerrHorizonGaussCurvature M a θ`. -/
theorem hasSectionalCurvatureAt_kerrHorizonWarp {M a ε : ℝ} (hM : 0 < M)
    (hε0 : 0 < ε) {θ : ℝ} (hθ : θ ∈ Ioo ε (Real.pi - ε))
    (φ : WithMetric (flatAddCircleMetric (2 * Real.pi))) :
    let w := kerrHorizonWarp M a ε hM
    let hw := contDiff_kerrHorizonWarp M a ε hM
    let hw_pos := kerrHorizonWarp_pos M a ε hM hε0
    let g := warpedCylinderMetric (2 * Real.pi) w hw hw_pos
    let q : WithMetric g := WithMetric.toWithMetric g (kerrHorizonArcLength M a θ, φ)
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (WithMetric g)).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ))) q
      (kerrHorizonGaussCurvature M a θ) := by
  intro w hw hw_pos g q
  have hsec := hasSectionalCurvatureAt_warpedCylinderMetric (2 * Real.pi) w hw hw_pos q
  suffices hcurv : -deriv (deriv w) q.ofWithMetric.1 / w q.ofWithMetric.1 =
      kerrHorizonGaussCurvature M a θ by
    rwa [hcurv] at hsec
  set rPlus : ℝ := kerrOuterHorizon M a
  have hrp : 0 < rPlus := kerrOuterHorizon_pos hM a
  set R : ℝ := rPlus ^ 2 + a ^ 2
  have hR_pos : 0 < R := by positivity
  let sigmaSq : ℝ → ℝ := fun t ↦ rPlus ^ 2 + a ^ 2 * Real.cos t ^ 2
  have hSigma_pos : ∀ t : ℝ, 0 < sigmaSq t := fun t ↦ by positivity
  let sigma : ℝ → ℝ := fun t ↦ Real.sqrt (sigmaSq t)
  have hsigma_pos : ∀ t : ℝ, 0 < sigma t := fun t ↦ Real.sqrt_pos.mpr (hSigma_pos t)
  have hSigma_deriv : ∀ t : ℝ, HasDerivAt sigmaSq (-2 * a ^ 2 * Real.cos t * Real.sin t) t :=
    fun t ↦ by
      have hcos2 : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2)
          (2 * Real.cos t * (-Real.sin t)) t := by
        convert (Real.hasDerivAt_cos t).pow 2 using 1
        ring
      convert (hasDerivAt_const t (rPlus ^ 2)).add (hcos2.const_mul (a ^ 2)) using 1
      ring
  have hsigma_deriv : ∀ t : ℝ, HasDerivAt sigma (-a ^ 2 * Real.cos t * Real.sin t / sigma t) t :=
    fun t ↦ by
      convert (hSigma_deriv t).sqrt (hSigma_pos t).ne' using 1
      dsimp only [sigma]
      field_simp [(hsigma_pos t).ne']
  let g_tr : ℝ → ℝ := fun t ↦ R * Real.sin t / sigma t
  let h_tr : ℝ → ℝ := fun t ↦ R ^ 2 * Real.cos t / sigmaSq t ^ 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g_tr (h_tr t * sigma t) t := fun t ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ R * Real.sin s) (R * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul R
    convert hnum.div (hsigma_deriv t) (hsigma_pos t).ne' using 1
    have hsigma_sq : sigma t ^ 2 = sigmaSq t := Real.sq_sqrt (hSigma_pos t).le
    have hSigma_id : sigmaSq t + a ^ 2 * Real.sin t ^ 2 = R := by
      dsimp only [sigmaSq, R]
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      nlinarith
    dsimp only [h_tr]
    symm
    calc (R * Real.cos t * sigma t -
            R * Real.sin t * (-a ^ 2 * Real.cos t * Real.sin t / sigma t)) / sigma t ^ 2
        = R * Real.cos t * (sigma t ^ 2 + a ^ 2 * Real.sin t ^ 2) /
            (sigma t ^ 2 * sigma t) := by
            field_simp [(hsigma_pos t).ne']; ring
      _ = R * Real.cos t * R / (sigmaSq t * sigma t) := by rw [hsigma_sq, hSigma_id]
      _ = R ^ 2 * Real.cos t * sigma t / (sigmaSq t * sigma t ^ 2) := by
            field_simp [(hsigma_pos t).ne', (hSigma_pos t).ne']
      _ = R ^ 2 * Real.cos t / sigmaSq t ^ 2 * sigma t := by
            rw [hsigma_sq]; ring
  have hh_deriv : ∀ t : ℝ, HasDerivAt h_tr
      (-R ^ 2 * Real.sin t * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos t ^ 2) / sigmaSq t ^ 3) t :=
    fun t ↦ by
      have hnum : HasDerivAt (fun s : ℝ ↦ R ^ 2 * Real.cos s) (R ^ 2 * (-Real.sin t)) t :=
        (Real.hasDerivAt_cos t).const_mul (R ^ 2)
      have hden : HasDerivAt (fun s : ℝ ↦ sigmaSq s ^ 2)
          (2 * sigmaSq t * (-2 * a ^ 2 * Real.cos t * Real.sin t)) t := by
        convert (hSigma_deriv t).pow 2 using 1
        ring
      convert hnum.div hden (pow_ne_zero 2 (hSigma_pos t).ne') using 1
      have hSigma_sub : -sigmaSq t + 4 * a ^ 2 * Real.cos t ^ 2 =
          -(rPlus ^ 2 - 3 * a ^ 2 * Real.cos t ^ 2) := by
        dsimp only [sigmaSq]; ring
      field_simp [(hSigma_pos t).ne']
      nlinarith [hSigma_sub]
  have hw_eq_on : ∀ t ∈ Ioo ε (Real.pi - ε), w (kerrHorizonArcLength M a t) = g_tr t := by
    intro t ht
    have hsymm : (kerrHorizonCoordHomeomorph M a hM).symm (kerrHorizonArcLength M a t) = t :=
      (kerrHorizonCoordHomeomorph M a hM).left_inv t
    dsimp only [w, kerrHorizonWarp, kerrHorizonProfile, g_tr, R, sigma, sigmaSq, rPlus]
    rw [hsymm, kerrCutoff_eq_one_of_mem_Icc hε0 ⟨ht.1.le, ht.2.le⟩]
    ring
  have hdw_eq_on : ∀ t ∈ Ioo ε (Real.pi - ε), deriv w (kerrHorizonArcLength M a t) = h_tr t := by
    intro t ht
    have hev : (w ∘ kerrHorizonArcLength M a) =ᶠ[𝓝 t] g_tr := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hw_eq_on s hs
    have hw_diff : Differentiable ℝ w :=
      (hw.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero
    have hcomp := (hw_diff (kerrHorizonArcLength M a t)).hasDerivAt.comp t
      (hasDerivAt_kerrHorizonArcLength hM a t)
    have heq_d : deriv w (kerrHorizonArcLength M a t) * sigma t = h_tr t * sigma t :=
      (hcomp.congr_of_eventuallyEq hev.symm).unique (hg_deriv t)
    exact mul_right_cancel₀ (hsigma_pos t).ne' heq_d
  have hev_dw : (deriv w ∘ kerrHorizonArcLength M a) =ᶠ[𝓝 θ] h_tr := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with s hs; exact hdw_eq_on s hs
  have hdw_diff : Differentiable ℝ (deriv w) := by
    have hw2 : ContDiff ℝ ((1 : ℕ) + 1) w :=
      hw.of_le (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact (contDiff_succ_iff_deriv.mp hw2).2.2.differentiable one_ne_zero
  have hcomp2 := (hdw_diff (kerrHorizonArcLength M a θ)).hasDerivAt.comp θ
    (hasDerivAt_kerrHorizonArcLength hM a θ)
  have heq_d2 : deriv (deriv w) (kerrHorizonArcLength M a θ) * sigma θ =
      -R ^ 2 * Real.sin θ * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / sigmaSq θ ^ 3 :=
    (hcomp2.congr_of_eventuallyEq hev_dw.symm).unique (hh_deriv θ)
  have hd2_val : deriv (deriv w) (kerrHorizonArcLength M a θ) =
      -R ^ 2 * Real.sin θ * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) /
        (sigmaSq θ ^ 3 * sigma θ) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 3 (hSigma_pos θ).ne') (hsigma_pos θ).ne')]
    calc deriv (deriv w) (kerrHorizonArcLength M a θ) * (sigmaSq θ ^ 3 * sigma θ)
        = (deriv (deriv w) (kerrHorizonArcLength M a θ) * sigma θ) * sigmaSq θ ^ 3 := by ring
      _ = (-R ^ 2 * Real.sin θ * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / sigmaSq θ ^ 3) *
            sigmaSq θ ^ 3 := by rw [heq_d2]
      _ = -R ^ 2 * Real.sin θ * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) :=
          div_mul_cancel₀ _ (pow_ne_zero 3 (hSigma_pos θ).ne')
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (hε0.trans hθ.1) (by linarith [hθ.2])
  have hq1 : q.ofWithMetric.1 = kerrHorizonArcLength M a θ := rfl
  rw [hq1, hd2_val, hw_eq_on θ hθ]
  dsimp only [g_tr]
  rw [kerrHorizonGaussCurvature_def]
  change -(-R ^ 2 * Real.sin θ * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) /
      (sigmaSq θ ^ 3 * sigma θ)) / (R * Real.sin θ / sigma θ) =
    R * (rPlus ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / sigmaSq θ ^ 3
  field_simp [(hSigma_pos θ).ne', (hsigma_pos θ).ne', hR_pos.ne', hsin_pos.ne']

/-- **Kerr horizon positivity equivalence**: for `0 < M` and `|a| < M`, the Kerr horizon Gaussian
curvature is strictly positive everywhere iff `r_+² > 3a²`, iff `|a| < (√3 / 2) M`. -/
theorem kerrHorizonGaussCurvature_pos_iff {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    ((∀ θ : ℝ, 0 < kerrHorizonGaussCurvature M a θ) ↔ 3 * a ^ 2 < kerrOuterHorizon M a ^ 2) ∧
      (3 * a ^ 2 < kerrOuterHorizon M a ^ 2 ↔ |a| < Real.sqrt 3 / 2 * M) := by
  have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  have hMa : 0 < M ^ 2 - a ^ 2 := by nlinarith [abs_lt.mp ha]
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hMa.le
  constructor
  · constructor
    · intro h
      have h0 := h 0
      rw [kerrHorizonGaussCurvature_def, Real.cos_zero] at h0
      have hden : 0 < (kerrOuterHorizon M a ^ 2 + a ^ 2 * 1 ^ 2) ^ 3 := by positivity
      have hnum : 0 < (kerrOuterHorizon M a ^ 2 + a ^ 2) *
          (kerrOuterHorizon M a ^ 2 - 3 * a ^ 2 * 1 ^ 2) := (div_pos_iff_of_pos_right hden).mp h0
      have hsub : 0 < kerrOuterHorizon M a ^ 2 - 3 * a ^ 2 * 1 ^ 2 :=
        (mul_pos_iff_of_pos_left (by positivity)).mp hnum
      linarith
    · intro hlt θ
      rw [kerrHorizonGaussCurvature_def]
      have hcos : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
      have hsub : 0 < kerrOuterHorizon M a ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2 := by
        nlinarith [sq_nonneg a]
      refine div_pos (mul_pos (by positivity) hsub) (pow_pos (by positivity) 3)
  · have hrp_sq : kerrOuterHorizon M a ^ 2 =
        2 * M ^ 2 - a ^ 2 + 2 * M * Real.sqrt (M ^ 2 - a ^ 2) := by
      rw [kerrOuterHorizon_def]; nlinarith [hsq]
    have hiff1 : 3 * a ^ 2 < kerrOuterHorizon M a ^ 2 ↔
        2 * a ^ 2 - M ^ 2 < M * Real.sqrt (M ^ 2 - a ^ 2) := by
      rw [hrp_sq]; constructor <;> intro h <;> linarith
    rw [hiff1]
    have hs3 : (Real.sqrt 3 / 2 * M) ^ 2 = 3 / 4 * M ^ 2 := by
      have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; nlinarith [this]
    rcases le_or_gt (2 * a ^ 2 - M ^ 2) 0 with hle | hgt
    · refine ⟨fun _ ↦ ?_, fun _ ↦ lt_of_le_of_lt hle (mul_pos hM (Real.sqrt_pos.mpr hMa))⟩
      have habs_sq : |a| ^ 2 < (Real.sqrt 3 / 2 * M) ^ 2 := by rw [sq_abs, hs3]; nlinarith
      exact (sq_lt_sq₀ (abs_nonneg a) (by positivity)).mp habs_sq
    · have ha0 : a ≠ 0 := by rintro rfl; nlinarith [sq_nonneg M]
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
      have hrhs_pos : 0 < M * Real.sqrt (M ^ 2 - a ^ 2) := mul_pos hM (Real.sqrt_pos.mpr hMa)
      constructor
      · intro hlt
        have hsq_lt : (2 * a ^ 2 - M ^ 2) ^ 2 < (M * Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos hgt, abs_of_pos hrhs_pos]; exact hlt)
        rw [mul_pow, hsq] at hsq_lt
        have h4 : 4 * a ^ 2 < 3 * M ^ 2 := by nlinarith
        have habs_sq : |a| ^ 2 < (Real.sqrt 3 / 2 * M) ^ 2 := by rw [sq_abs, hs3]; linarith
        exact (sq_lt_sq₀ (abs_nonneg a) (by positivity)).mp habs_sq
      · intro habs
        have habs_sq : |a| ^ 2 < (Real.sqrt 3 / 2 * M) ^ 2 :=
          (sq_lt_sq₀ (abs_nonneg a) (by positivity)).mpr habs
        rw [sq_abs, hs3] at habs_sq
        have h4 : 4 * a ^ 2 < 3 * M ^ 2 := by linarith
        have hsq_lt : (2 * a ^ 2 - M ^ 2) ^ 2 < (M * Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 := by
          rw [mul_pow, hsq]; nlinarith
        have h1 := sq_lt_sq.mp hsq_lt
        rwa [abs_of_pos hgt, abs_of_pos hrhs_pos] at h1

/-- Slowly rotating Kerr witness (`a = M / 2`, `M > 0`): Gaussian curvature is strictly positive
at every polar angle `θ`. -/
theorem kerrHorizonGaussCurvature_slow_pos {M : ℝ} (hM : 0 < M) (θ : ℝ) :
    0 < kerrHorizonGaussCurvature M (M / 2) θ := by
  have ha : |M / 2| < M := by rw [abs_of_pos (half_pos hM)]; linarith
  have hs3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt : |M / 2| < Real.sqrt 3 / 2 * M := by rw [abs_of_pos (half_pos hM)]; nlinarith
  exact (kerrHorizonGaussCurvature_pos_iff hM ha).1.mpr
    ((kerrHorizonGaussCurvature_pos_iff hM ha).2.mpr hlt) θ

/-- Rapidly rotating Kerr witness (`a = (9 / 10) M`, `M > 0`): Gaussian curvature is strictly
negative at the north pole `θ = 0`. -/
theorem kerrHorizonGaussCurvature_fast_pole_neg {M : ℝ} (hM : 0 < M) :
    kerrHorizonGaussCurvature M ((9 / 10) * M) 0 < 0 := by
  set a : ℝ := (9 / 10) * M
  have ha_pos : 0 < a := by positivity
  have hMa : 0 < M ^ 2 - a ^ 2 := by dsimp only [a]; nlinarith
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hMa.le
  have hgt : 0 < 2 * a ^ 2 - M ^ 2 := by dsimp only [a]; nlinarith
  have hsq_gt : (M * Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 < (2 * a ^ 2 - M ^ 2) ^ 2 := by
    rw [mul_pow, hsq]; dsimp only [a]; nlinarith
  have hlt : M * Real.sqrt (M ^ 2 - a ^ 2) < 2 * a ^ 2 - M ^ 2 := by
    have h1 := sq_lt_sq.mp hsq_gt
    rwa [abs_of_pos (mul_pos hM (Real.sqrt_pos.mpr hMa)), abs_of_pos hgt] at h1
  have hrp_lt : kerrOuterHorizon M a ^ 2 < 3 * a ^ 2 := by
    rw [kerrOuterHorizon_def]; nlinarith [hsq]
  rw [kerrHorizonGaussCurvature_def, Real.cos_zero]
  have hrp : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    (pow_pos (by positivity) 3)

end KerrHorizon

end Papers.arxiv_2407_00593

end
