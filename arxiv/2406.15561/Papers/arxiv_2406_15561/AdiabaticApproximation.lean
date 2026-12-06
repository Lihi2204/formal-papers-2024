module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coghi, "Current fluctuations of a
   self-interacting diffusion on a ring", arXiv:2406.15561 (v1),
   https://arxiv.org/abs/2406.15561v1, DOI: https://doi.org/10.1088/1751-8121/ad9788. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2406_15561.Defs
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Basic

/-!
# Adiabatic Approximation, Bloch–Fourier Recurrence, and O(2) Symmetry

Formalization of the adiabatic Markov approximation, zero-moment Brownian reduction and current
large deviation principle, Bloch–Fourier tridiagonal eigenvalue recurrence, and `O(2)` rotational
symmetry from `arXiv:2406.15561v1`.

## Main declarations

* `isProbabilityMeasure_of_isAdiabaticProcess`, `adiabatic_zeroMoments_eq_brownian`,
  `adiabatic_zeroMoments_current_hasLaw`, `adiabatic_zeroMoments_scgf`,
  `adiabatic_zeroMoments_rateFunction`, `adiabatic_zeroMoments_hasLDP`,
  `adiabatic_zeroMoments_concentration`: self-repelling adiabatic reduction (`α₁ = α₂ = 0`) to
  rescaled Brownian motion, Gaussian current law, SCGF, quadratic rate function, full LDP via
  Gärtner–Ellis, `L^2` concentration, and asymptotic variance `D`.
* `tiltedGenerator_cexp`, `tiltedGenerator_fourierSeries_eq`,
  `tiltedGenerator_eigenproblem_iff_tridRec`: Fourier mode action of `tiltedGenerator` and
  exact equivalence between the Bloch–Fourier eigenproblem and the three-term tridiagonal
  recurrence.
* `tridExtension`, `truncatedTridiagMatrix`, `isTridiagonal_truncatedTridiagMatrix`,
  `truncatedTridiagMatrix_mulVec_apply`, `truncatedTridiagMatrix_det_eq_zero_iff`,
  `truncatedTridiagMatrix_leadingMinor_det_add_two`, `truncatedTridiagMatrix_det_eq_add_two`,
  `interiorCore_truncatedTridiagMatrix`: truncated `(2N + 1) × (2N + 1)` tridiagonal matrix,
  kernel characterization via vanishing determinant, and three-term determinant recurrence.
* `tiltedGenerator_rot_conjugacy`, `tiltedGenerator_rot_eigenproblem_iff`,
  `tiltedGenerator_rot_eigenvalue_iff`, `tiltedGenerator_o2_eigenvalue_iff`,
  `truncatedTridiagMatrix_rot_det`, `truncatedTridiagMatrix_o2_det`,
  `tiltedGenerator_neg_k_symm`, `tiltedGenerator_neg_k_eigenvalue_iff`,
  `isAdiabaticProcess_rot_shift`, `isAdiabaticProcess_rot_shift_iff`,
  `isAdiabaticProcess_o2_reduction`: analytical `O(2)` rotational invariance of the tilted
  generator, its eigenfunctions/eigenvalues, the truncated tridiagonal determinant, the `k ↦ -k`
  reflection symmetry, the adiabatic SDE, and `currentObservable`.

## Source correspondence

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`):
  - §2.3 Eq. (30) (`:348`): `adiabatic_zeroMoments_concentration`.
  - §3.1 Eqs. (33)–(39) (`:376–438`): `adiabatic_zeroMoments_eq_brownian` through
    `adiabatic_zeroMoments_hasLDP`, `tiltedGenerator_cexp` through
    `truncatedTridiagMatrix_det_eq_add_two`.
  - §4.1 Eq. (90) & `:749–753`: `adiabatic_zeroMoments_concentration` (asymptotic variance `D`)
    and `tiltedGenerator_rot_conjugacy` through `isAdiabaticProcess_o2_reduction` (`O(2)`
    and `k ↦ -k` symmetries).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Real Topology NNReal ENNReal

namespace Papers.arxiv_2406_15561

/-! ### Self-repelling adiabatic reduction, Brownian current LDP, and concentration -/

/-- Any measure supporting an `IsAdiabaticProcess` is a probability measure. -/
theorem isProbabilityMeasure_of_isAdiabaticProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D α₁ α₂ : ℝ}
    (h : IsAdiabaticProcess P W θ c D α₁ α₂) :
    IsProbabilityMeasure P :=
  (((isAdiabaticProcess_iff P W θ c D α₁ α₂).mp h).2.1.toIsPreBrownianReal.hasLaw_eval 0
    ).isProbabilityMeasure

/-- Non-vacuity witness for `IsAdiabaticProcess`: for any real Brownian motion `(W, P)` and
`0 < D`, the rescaled process `θ t ω = √D W_t(ω)` solves the zero-moment adiabatic SDE
(`α₁ = α₂ = 0`). -/
theorem exists_isAdiabaticProcess_zeroMoments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : ProbabilityTheory.IsBrownianReal W P)
    (c : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ θ : ℝ → Ω → ℝ, IsAdiabaticProcess P W θ c D 0 0 := by
  have _ : IsProbabilityMeasure P := (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let θ : ℝ → Ω → ℝ := fun t ω ↦ Real.sqrt D * W t.toNNReal ω
  refine ⟨θ, (isAdiabaticProcess_iff P W θ c D 0 0).mpr ⟨hD, hW, ?_, ?_, ?_, ?_⟩⟩
  · intro t _
    exact (hW.toIsPreBrownianReal.hasLaw_eval t.toNNReal).aemeasurable.const_mul (Real.sqrt D)
  · filter_upwards [hW.cont] with ω hω
    exact continuous_const.mul (hω.comp continuous_real_toNNReal)
  · intro s t
    have h0 : θ 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hW0
      simp [θ, Real.toNNReal_zero, hW0]
    exact (ProbabilityTheory.indepFun_const_left (0 : ℝ) (fun ω ↦ W t ω - W s ω)).congr
      h0.symm Filter.EventuallyEq.rfl
  · filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hW0 t ht
    have h0 : θ 0 ω = 0 := by simp [θ, Real.toNNReal_zero, hW0]
    have h1 : θ t ω = Real.sqrt D * W ⟨t, ht⟩ ω :=
      congrArg (fun x : ℝ≥0 ↦ Real.sqrt D * W x ω) (Subtype.ext (Real.coe_toNNReal t ht))
    simp only [zero_mul, sub_self, mul_zero, intervalIntegral.integral_zero, add_zero]
    rw [h0, h1, zero_add]

/-- Second derivative of the zero-moment adiabatic SCGF `λ_a(k) = D k² / 2` at `k = 0` equals the
diffusion coefficient `D` (`σ_a² = λ_a''(0) = D`, `:751`). -/
theorem adiabatic_zeroMoments_asymptoticVariance (D : ℝ) :
    deriv (deriv (fun k : ℝ ↦ D * k ^ 2 / 2)) 0 = D := by
  have hd1 : deriv (fun k : ℝ ↦ D * k ^ 2 / 2) = fun k : ℝ ↦ D * k := by
    ext k
    exact (((hasDerivAt_pow 2 k).const_mul D).div_const 2).congr_deriv (by ring) |>.deriv
  rw [hd1]
  simp

/-- When `α₁ = 0` and `α₂ = 0`, `IsAdiabaticProcess` reduces a.e. to `θ t ω = θ 0 ω + √D W_t`
and `currentObservable (fun s ↦ θ s ω) t = √D W_t / t` for `t > 0`. -/
theorem adiabatic_zeroMoments_eq_brownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D : ℝ}
    (h : IsAdiabaticProcess P W θ c D 0 0) :
    ∀ᵐ ω ∂P,
      (∀ (t : ℝ) (ht : 0 ≤ t), θ t ω = θ 0 ω + Real.sqrt D * W ⟨t, ht⟩ ω) ∧
      (∀ (t : ℝ) (ht : 0 < t),
        currentObservable (fun s ↦ θ s ω) t = Real.sqrt D * W ⟨t, ht.le⟩ ω / t) := by
  obtain ⟨_, _, _, _, _, hSDE⟩ := (isAdiabaticProcess_iff P W θ c D 0 0).mp h
  filter_upwards [hSDE] with ω hω
  have hθ : ∀ (t : ℝ) (ht : 0 ≤ t), θ t ω = θ 0 ω + Real.sqrt D * W ⟨t, ht⟩ ω := by
    intro t ht
    have h1 := hω t ht
    simp only [zero_mul, sub_self, mul_zero, intervalIntegral.integral_zero, add_zero] at h1
    exact h1
  refine ⟨hθ, fun t ht ↦ ?_⟩
  rw [currentObservable_apply, hθ t ht.le, add_sub_cancel_left]

private lemma adiabatic_zeroMoments_current_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D t : ℝ}
    (ht : 0 < t) (h : IsAdiabaticProcess P W θ c D 0 0) :
    (fun ω ↦ currentObservable (fun s ↦ θ s ω) t) =ᵐ[P]
      fun ω ↦ (Real.sqrt D / t) * W ⟨t, ht.le⟩ ω := by
  filter_upwards [adiabatic_zeroMoments_eq_brownian h] with ω hω
  rw [hω.2 t ht]
  ring

/-- For `0 < D`, `0 < t`, and `α₁ = α₂ = 0`, the current observable `Ω_t` has Gaussian law
`𝒩(0, D / t)`. -/
theorem adiabatic_zeroMoments_current_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D t : ℝ}
    (hD : 0 < D) (ht : 0 < t) (h : IsAdiabaticProcess P W θ c D 0 0) :
    HasLaw (fun ω ↦ currentObservable (fun s ↦ θ s ω) t)
      (gaussianReal 0 ⟨D / t, div_nonneg hD.le ht.le⟩) P := by
  obtain ⟨_, hW, _, _, _, _⟩ := (isAdiabaticProcess_iff P W θ c D 0 0).mp h
  let t₀ : ℝ≥0 := ⟨t, ht.le⟩
  let v : ℝ≥0 := ⟨D / t, div_nonneg hD.le ht.le⟩
  have hW_sub : HasLaw (W t₀ - W 0) (gaussianReal 0 t₀) P := by
    have hn : nndist (t₀ : ℝ) (0 : ℝ) = t₀ := by
      apply Subtype.ext
      change |t - 0| = t
      rw [sub_zero, abs_of_nonneg ht.le]
    simpa [hn] using hW.toIsPreBrownianReal.hasLaw_sub t₀ 0
  have hW_t : HasLaw (W t₀) (gaussianReal 0 t₀) P := by
    refine hW_sub.congr ?_
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    change W t₀ ω = W t₀ ω - W 0 ω
    rw [h0, sub_zero]
  let s : ℝ≥0 := ⟨(Real.sqrt D / t) ^ 2, sq_nonneg _⟩
  have hscaled : HasLaw (fun ω ↦ (Real.sqrt D / t) * W t₀ ω)
      (gaussianReal ((Real.sqrt D / t) * 0) (s * t₀)) P :=
    gaussianReal_const_mul hW_t (Real.sqrt D / t)
  have hvar : s * t₀ = v := by
    apply Subtype.ext
    change (s : ℝ) * (t₀ : ℝ) = (v : ℝ)
    have hs : (s : ℝ) = (Real.sqrt D / t) ^ 2 := rfl
    have ht0 : (t₀ : ℝ) = t := rfl
    have hv : (v : ℝ) = D / t := rfl
    rw [hs, ht0, hv, div_pow, Real.sq_sqrt hD.le]
    field_simp [ht.ne']
  rw [mul_zero, hvar] at hscaled
  exact hscaled.congr (adiabatic_zeroMoments_current_ae_eq ht h)

/-- Exact MGF, scaled CGF, limiting SCGF `λ_a(k) = D k² / 2`, and asymptotic variance
`λ_a''(0) = D` for the zero-moment adiabatic process (`0 < D`). -/
theorem adiabatic_zeroMoments_scgf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D : ℝ}
    (hD : 0 < D) (h : IsAdiabaticProcess P W θ c D 0 0) :
    (∀ t > 0, ∀ k : ℝ,
      ∫ ω, Real.exp (t * k * currentObservable (fun s ↦ θ s ω) t) ∂P =
        Real.exp (D * k ^ 2 / 2 * t)) ∧
    (∀ t > 0, ∀ k : ℝ,
      (1 / t) * Real.log (∫ ω, Real.exp (t * k * currentObservable (fun s ↦ θ s ω) t) ∂P) =
        D * k ^ 2 / 2) ∧
    (∀ k : ℝ,
      Tendsto
        (fun t : ℝ ↦ (1 / t) *
          Real.log (∫ ω, Real.exp (t * k * currentObservable (fun s ↦ θ s ω) t) ∂P))
        atTop (𝓝 (D * k ^ 2 / 2))) ∧
    deriv (deriv (fun k : ℝ ↦ D * k ^ 2 / 2)) 0 = D := by
  have hmgf : ∀ t > 0, ∀ k : ℝ,
      ∫ ω, Real.exp (t * k * currentObservable (fun s ↦ θ s ω) t) ∂P =
        Real.exp (D * k ^ 2 / 2 * t) := by
    intro t ht k
    let v : ℝ≥0 := ⟨D / t, div_nonneg hD.le ht.le⟩
    have hv : (v : ℝ) = D / t := rfl
    have hlaw : HasLaw (fun ω ↦ currentObservable (fun s ↦ θ s ω) t)
        (gaussianReal 0 v) P := adiabatic_zeroMoments_current_hasLaw hD ht h
    have hm := mgf_gaussianReal hlaw (t * k)
    change ∫ ω, Real.exp (t * k * currentObservable (fun s ↦ θ s ω) t) ∂P =
      Real.exp (0 * (t * k) + (v : ℝ) * (t * k) ^ 2 / 2) at hm
    rw [hm, hv]
    congr 1
    field_simp [ht.ne']
    ring
  have hcgf : ∀ t > 0, ∀ k : ℝ,
      (1 / t) * Real.log (∫ ω, Real.exp (t * k * currentObservable (fun s ↦ θ s ω) t) ∂P) =
        D * k ^ 2 / 2 := by
    intro t ht k
    rw [hmgf t ht k, Real.log_exp]
    field_simp [ht.ne']
  have hlim : ∀ k : ℝ,
      Tendsto
        (fun t : ℝ ↦ (1 / t) *
          Real.log (∫ ω, Real.exp (t * k * currentObservable (fun s ↦ θ s ω) t) ∂P))
        atTop (𝓝 (D * k ^ 2 / 2)) := by
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hcgf t ht k).symm
  have hderiv1 : deriv (fun k : ℝ ↦ D * k ^ 2 / 2) = fun k : ℝ ↦ D * k := by
    ext k
    have hd : HasDerivAt (fun x : ℝ ↦ D * x ^ 2 / 2) (D * k) k := by
      simpa [mul_assoc] using (((hasDerivAt_pow 2 k).const_mul D).div_const 2).congr_deriv
        (by ring)
    exact hd.deriv
  have hderiv2 : deriv (deriv (fun k : ℝ ↦ D * k ^ 2 / 2)) 0 = D := by
    rw [hderiv1]
    simp
  exact ⟨hmgf, hcgf, hlim, hderiv2⟩

/-- Explicit quadratic rate function `I_a(ω) = ω² / (2D)` via `gartnerEllisRate_quadratic`. -/
theorem adiabatic_zeroMoments_rateFunction {D : ℝ} (hD : 0 < D) (ω : ℝ) :
    gartnerEllisRate (fun k : ℝ ↦ D * k ^ 2 / 2) ω = ENNReal.ofReal (ω ^ 2 / (2 * D)) := by
  simpa using gartnerEllisRate_quadratic 0 hD ω

/-- Full large deviation principle for the zero-moment adiabatic current observable `Ω_{n+1}` at
speed `(n + 1)⁻¹` with good rate function `x ↦ x² / (2D)`. -/
theorem adiabatic_zeroMoments_hasLDP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D : ℝ}
    (hD : 0 < D) (h : IsAdiabaticProcess P W θ c D 0 0) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ currentObservable (fun s ↦ θ s ω) (n + 1)))
      (fun x ↦ ENNReal.ofReal (x ^ 2 / (2 * D))) := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
  let v : ℕ → ℝ≥0 := fun n ↦ ⟨D / ((n : ℝ) + 1), div_nonneg hD.le (by positivity)⟩
  let μ : ℕ → Measure ℝ := fun n ↦ P.map (fun ω ↦ currentObservable (fun s ↦ θ s ω) (n + 1))
  let Λ : ℝ → ℝ := fun k ↦ D * k ^ 2 / 2
  have hv (n : ℕ) : (v n : ℝ) = D / ((n : ℝ) + 1) := rfl
  have hμ_eq (n : ℕ) : μ n = gaussianReal 0 (v n) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simpa [μ, v] using (adiabatic_zeroMoments_current_hasLaw hD hn h).map_eq
  have hprob (n : ℕ) : IsProbabilityMeasure (μ n) := by
    rw [hμ_eq n]
    exact instIsProbabilityMeasureGaussianReal 0 (v n)
  have hε_pos : ∀ᶠ n in atTop, 0 < ε n := Eventually.of_forall fun n ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hint (k : ℝ) :
      ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ Real.exp ((k / (ε n : ℝ)) * x)) (μ n) :=
    Eventually.of_forall fun n ↦ by
      rw [hμ_eq n]
      exact integrable_exp_mul_gaussianReal _
  have hcgf (k : ℝ) :
      Tendsto (fun n ↦ (ε n : ℝ) * cgf id (μ n) (k / (ε n : ℝ))) atTop (𝓝 (Λ k)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (v n)) (μ n) := by
      rw [hμ_eq n]
      exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
    rw [cgf_gaussianReal hlaw, hv n]
    dsimp only [ε, Λ]
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, zero_mul,
      zero_add]
    field_simp [hn.ne']
  have hrate : gartnerEllisRate Λ = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / (2 * D)) := by
    ext x
    exact adiabatic_zeroMoments_rateFunction hD x
  rw [← hrate]
  exact hasLDP_of_tendsto_cgf hε_pos hε_tendsto (by fun_prop) hint hcgf

/-- Exact `L^2` decay and asymptotic variance `lim_{t → ∞} t Var(Ω_t) = D` for the zero-moment
adiabatic current observable. -/
theorem adiabatic_zeroMoments_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D : ℝ}
    (hD : 0 < D) (h : IsAdiabaticProcess P W θ c D 0 0) :
    Tendsto (fun t : ℝ ↦ ∫ ω, currentObservable (fun s ↦ θ s ω) t ^ 2 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t * variance (fun ω ↦ currentObservable (fun s ↦ θ s ω) t) P)
        atTop (𝓝 D) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isAdiabaticProcess h
  have hvar (t : ℝ) (ht : 0 < t) :
      variance (fun ω ↦ currentObservable (fun s ↦ θ s ω) t) P = D / t := by
    let v : ℝ≥0 := ⟨D / t, div_nonneg hD.le ht.le⟩
    have hlaw : HasLaw (fun ω ↦ currentObservable (fun s ↦ θ s ω) t)
        (gaussianReal 0 v) P := adiabatic_zeroMoments_current_hasLaw hD ht h
    rw [hlaw.variance_eq, variance_id_gaussianReal]
    rfl
  have hsq (t : ℝ) (ht : 0 < t) :
      ∫ ω, currentObservable (fun s ↦ θ s ω) t ^ 2 ∂P = D / t := by
    let v : ℝ≥0 := ⟨D / t, div_nonneg hD.le ht.le⟩
    have hlaw : HasLaw (fun ω ↦ currentObservable (fun s ↦ θ s ω) t)
        (gaussianReal 0 v) P := adiabatic_zeroMoments_current_hasLaw hD ht h
    have hint0 : P[fun ω ↦ currentObservable (fun s ↦ θ s ω) t] = 0 := by
      rw [hlaw.integral_eq, integral_id_gaussianReal]
    rw [← variance_of_integral_eq_zero hlaw.aemeasurable hint0, hvar t ht]
  refine ⟨?_, ?_⟩
  · refine ((tendsto_const_nhds (x := D)).div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hsq t ht).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hvar t ht, mul_div_cancel₀ _ ht.ne']

/-! ### Tilted generator and Bloch–Fourier tridiagonal recurrence -/

private lemma norm_cexp_int_mul_I_ring (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * θ)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private lemma hasDerivAt_cexp_int_term (a : ℂ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (fun ϑ : ℝ ↦ a * Complex.exp (Complex.I * (n : ℂ) * ϑ))
      (a * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ)) θ := by
  have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * (n : ℂ) * z) (Complex.I * (n : ℂ)) (θ : ℂ) := by
    simpa using (hasDerivAt_id (θ : ℂ)).const_mul (Complex.I * (n : ℂ))
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (((Complex.hasDerivAt_exp _).comp (θ : ℂ) hlin).comp_ofReal).const_mul a

private lemma deriv_cexp_int_mul (m : ℤ) (θ : ℝ) :
    deriv (fun ϑ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * ϑ)) θ =
      Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * θ) := by
  simpa using (hasDerivAt_cexp_int_term 1 m θ).deriv

private lemma deriv_deriv_cexp_int_mul (m : ℤ) (θ : ℝ) :
    deriv (deriv (fun ϑ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * ϑ))) θ =
      -((m : ℂ) ^ 2) * Complex.exp (Complex.I * (m : ℂ) * θ) := by
  rw [show deriv (fun ϑ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * ϑ)) =
      fun ϑ : ℝ ↦ Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * ϑ) from
    funext fun ϑ ↦ deriv_cexp_int_mul m ϑ]
  have hd := (hasDerivAt_cexp_int_term (Complex.I * (m : ℂ)) m θ).deriv
  rw [hd, show (Complex.I * (m : ℂ)) * (Complex.I * (m : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * θ) =
      (Complex.I * Complex.I) * (m : ℂ) ^ 2 * Complex.exp (Complex.I * (m : ℂ) * θ) by ring,
    Complex.I_mul_I]
  ring

/-- Action of `tiltedGenerator` on the Fourier mode `θ ↦ exp (i m θ)`. -/
theorem tiltedGenerator_cexp (c D α₁ α₂ k : ℝ) (m : ℤ) (θ : ℝ) :
    tiltedGenerator c D α₁ α₂ k (fun ϑ ↦ Complex.exp (Complex.I * (m : ℂ) * ϑ)) θ =
      tridCoeffSub c α₁ α₂ k (m + 1) * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * θ) +
      tridCoeffDiag D k 0 m * Complex.exp (Complex.I * (m : ℂ) * θ) +
      tridCoeffSup c α₁ α₂ k (m - 1) * Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * θ) := by
  have hdrift :
      ((2 * c * (Real.cos θ * α₂ - Real.sin θ * α₁) : ℝ) : ℂ) =
        ((c : ℂ) * (α₂ : ℂ) + (c : ℂ) * (α₁ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (θ : ℂ)) +
          ((c : ℂ) * (α₂ : ℂ) - (c : ℂ) * (α₁ : ℂ) * Complex.I) *
            Complex.exp (-Complex.I * (θ : ℂ)) := by
    push_cast
    rw [Complex.cos, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring
  have hexp_add :
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_sub :
      Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc1 :
      ((c : ℂ) * (α₂ : ℂ) + (c : ℂ) * (α₁ : ℂ) * Complex.I) * (Complex.I * (m : ℂ) + (k : ℂ)) =
        tridCoeffSub c α₁ α₂ k (m + 1) := by
    rw [tridCoeffSub_apply]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (c : ℂ) * (α₁ : ℂ) * (m : ℂ) * hI2
  have hc2 :
      ((D / 2 : ℝ) : ℂ) * (-((m : ℂ) ^ 2) + 2 * (k : ℂ) * (Complex.I * (m : ℂ)) + (k : ℂ) ^ 2) =
        tridCoeffDiag D k 0 m := by
    rw [tridCoeffDiag_apply]
    push_cast
    ring
  have hc3 :
      ((c : ℂ) * (α₂ : ℂ) - (c : ℂ) * (α₁ : ℂ) * Complex.I) * (Complex.I * (m : ℂ) + (k : ℂ)) =
        tridCoeffSup c α₁ α₂ k (m - 1) := by
    rw [tridCoeffSup_apply]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(c : ℂ) * (α₁ : ℂ) * (m : ℂ) * hI2
  rw [tiltedGenerator_apply, deriv_cexp_int_mul m θ, deriv_deriv_cexp_int_mul m θ, hdrift,
    ← hc1, ← hc2, ← hc3]
  have h1 :
      (((c : ℂ) * α₂ + c * α₁ * Complex.I) * Complex.exp (Complex.I * θ) +
        (c * α₂ - c * α₁ * Complex.I) * Complex.exp (-Complex.I * θ)) *
        (Complex.I * m * Complex.exp (Complex.I * m * θ) + k * Complex.exp (Complex.I * m * θ)) =
      ((c * α₂ + c * α₁ * Complex.I) * (Complex.I * m + k)) *
          (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * m * θ)) +
        ((c * α₂ - c * α₁ * Complex.I) * (Complex.I * m + k)) *
          (Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * m * θ)) := by ring
  have h2 :
      ((D / 2 : ℝ) : ℂ) * (-((m : ℂ) ^ 2) * Complex.exp (Complex.I * m * θ) +
          2 * k * (Complex.I * m * Complex.exp (Complex.I * m * θ)) +
          k ^ 2 * Complex.exp (Complex.I * m * θ)) =
        ((D / 2 : ℝ) : ℂ) * (-((m : ℂ) ^ 2) + 2 * k * (Complex.I * m) + k ^ 2) *
          Complex.exp (Complex.I * m * θ) := by ring
  rw [h1, h2, hexp_add, hexp_sub]
  ring

private lemma deriv_fourierSeries_cexp {b : ℤ → ℂ} (hb0 : Summable fun n : ℤ ↦ ‖b n‖)
    (hb1 : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖b n‖) :
    deriv (fun ϑ : ℝ ↦ ∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * ϑ)) =
      fun ϑ : ℝ ↦ ∑' n : ℤ, b n * (Complex.I * (n : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * ϑ) := by
  ext ϑ
  exact (hasDerivAt_tsum hb1 (y₀ := (0 : ℝ))
    (g := fun n (s : ℝ) ↦ b n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)))
    (g' := fun n (s : ℝ) ↦ b n * (Complex.I * (n : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * s))
    (fun n s ↦ hasDerivAt_cexp_int_term (b n) n s)
    (fun n s ↦ by
      rw [norm_mul, norm_mul, norm_cexp_int_mul_I_ring, mul_one, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_intCast, mul_comm])
    (Summable.of_norm_bounded hb0 fun n ↦ by
      rw [norm_mul, norm_cexp_int_mul_I_ring, mul_one]) ϑ).deriv

private lemma secondDeriv_fourierSeries_cexp {b : ℤ → ℂ} (hb0 : Summable fun n : ℤ ↦ ‖b n‖)
    (hb1 : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖b n‖)
    (hb2 : Summable fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖b n‖) :
    deriv (deriv (fun ϑ : ℝ ↦ ∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * ϑ))) =
      fun ϑ : ℝ ↦ ∑' n : ℤ, b n * -((n : ℂ) ^ 2) *
        Complex.exp (Complex.I * (n : ℂ) * ϑ) := by
  rw [deriv_fourierSeries_cexp hb0 hb1,
    deriv_fourierSeries_cexp (b := fun n ↦ b n * (Complex.I * (n : ℂ)))
      (by simpa [norm_mul, Complex.norm_I, Complex.norm_intCast, mul_comm] using hb1)
      (by
        convert hb2 using 1
        ext n
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ← sq_abs (n : ℝ)]
        ring)]
  ext ϑ
  refine tsum_congr fun n ↦ ?_
  rw [show b n * (Complex.I * (n : ℂ)) * (Complex.I * (n : ℂ)) =
      b n * ((Complex.I * Complex.I) * (n : ℂ) ^ 2) by ring, Complex.I_mul_I]
  ring

private lemma summable_norm_moments {b : ℤ → ℂ}
    (hb : Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) * ‖b n‖)) :
    Summable (fun n : ℤ ↦ ‖b n‖) ∧
      Summable (fun n : ℤ ↦ |(n : ℝ)| * ‖b n‖) ∧
      Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖b n‖) := by
  have hb0 : Summable (fun n : ℤ ↦ ‖b n‖) := hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg (n : ℝ)])
  have hb1 : Summable (fun n : ℤ ↦ |(n : ℝ)| * ‖b n‖) := hb.of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ mul_le_mul_of_nonneg_right
      (by nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]) (norm_nonneg _)
  have hb2 : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖b n‖) := hb.of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact ⟨hb0, hb1, hb2⟩

private lemma summable_trid_terms (c D α₁ α₂ k : ℝ) (lam : ℂ) (θ : ℝ) {b : ℤ → ℂ}
    (hb : Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) * ‖b n‖)) :
    Summable (fun m : ℤ ↦
      tridCoeffSub c α₁ α₂ k (m + 1) * b m * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * θ)) ∧
    Summable (fun m : ℤ ↦
      tridCoeffDiag D k lam m * b m * Complex.exp (Complex.I * (m : ℂ) * θ)) ∧
    Summable (fun m : ℤ ↦
      tridCoeffSup c α₁ α₂ k (m - 1) * b m *
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * θ)) := by
  have hquad (m : ℤ) : |(m : ℝ)| + |k| ≤ (1 + |k|) * (1 + (m : ℝ) ^ 2) := by
    have hm1 : |(m : ℝ)| ≤ 1 + (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
    have hm0 : (1 : ℝ) ≤ 1 + (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
    nlinarith [abs_nonneg k]
  have hsub : Summable (fun m : ℤ ↦
      tridCoeffSub c α₁ α₂ k (m + 1) * b m *
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * θ)) := by
    refine Summable.of_norm_bounded (hb.const_smul ((|c * α₂| + |c * α₁|) * (1 + |k|)))
      fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_int_mul_I_ring, mul_one, tridCoeffSub_apply]
    have h1 : (c : ℂ) * (α₂ : ℂ) * (Complex.I * ((m + 1 - 1 : ℤ) : ℂ) + (k : ℂ)) =
        ((c * α₂ : ℝ) : ℂ) * (Complex.I * (m : ℂ) + (k : ℂ)) := by push_cast; ring
    have h2 : (c : ℂ) * (α₁ : ℂ) * (((1 - (m + 1) : ℤ) : ℂ) + Complex.I * (k : ℂ)) =
        ((c * α₁ : ℝ) : ℂ) * (-(m : ℂ) + Complex.I * (k : ℂ)) := by push_cast; ring
    have hbd : ‖((c * α₂ : ℝ) : ℂ) * (Complex.I * (m : ℂ) + (k : ℂ)) +
        ((c * α₁ : ℝ) : ℂ) * (-(m : ℂ) + Complex.I * (k : ℂ))‖ ≤
        ((|c * α₂| + |c * α₁|) * (1 + |k|)) * (1 + (m : ℝ) ^ 2) := by
      have hn3 : ‖Complex.I * (m : ℂ) + (k : ℂ)‖ ≤ |(m : ℝ)| + |k| := by
        refine (norm_add_le _ _).trans ?_
        simp [Complex.norm_I, Complex.norm_real]
      have hn4 : ‖-(m : ℂ) + Complex.I * (k : ℂ)‖ ≤ |(m : ℝ)| + |k| := by
        refine (norm_add_le _ _).trans ?_
        simp [Complex.norm_I, Complex.norm_real]
      calc ‖((c * α₂ : ℝ) : ℂ) * (Complex.I * (m : ℂ) + (k : ℂ)) +
            ((c * α₁ : ℝ) : ℂ) * (-(m : ℂ) + Complex.I * (k : ℂ))‖
        _ ≤ |c * α₂| * ‖Complex.I * (m : ℂ) + (k : ℂ)‖ +
            |c * α₁| * ‖-(m : ℂ) + Complex.I * (k : ℂ)‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
                simp [Complex.norm_real]
        _ ≤ |c * α₂| * (|(m : ℝ)| + |k|) + |c * α₁| * (|(m : ℝ)| + |k|) := by gcongr
        _ ≤ (|c * α₂| + |c * α₁|) * ((1 + |k|) * (1 + (m : ℝ) ^ 2)) := by
              rw [← add_mul]
              exact mul_le_mul_of_nonneg_left (hquad m) (by positivity)
        _ = ((|c * α₂| + |c * α₁|) * (1 + |k|)) * (1 + (m : ℝ) ^ 2) := by ring
    rw [h1, h2]
    simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hbd (norm_nonneg (b m))
  have hdiag : Summable (fun m : ℤ ↦
      tridCoeffDiag D k lam m * b m * Complex.exp (Complex.I * (m : ℂ) * θ)) := by
    refine Summable.of_norm_bounded
      (hb.const_smul (|D / 2| + |k| * |D| + |D / 2 * k ^ 2| + ‖lam‖)) fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_int_mul_I_ring, mul_one, tridCoeffDiag_apply]
    have hbd : ‖-((D / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2 + (k : ℂ) * (D : ℂ) * Complex.I * (m : ℂ) +
        ((D / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - lam‖ ≤
        (|D / 2| + |k| * |D| + |D / 2 * k ^ 2| + ‖lam‖) * (1 + (m : ℝ) ^ 2) := by
      have hm1 : |(m : ℝ)| ≤ 1 + (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
      have hm0 : (1 : ℝ) ≤ 1 + (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
      have hm2 : (m : ℝ) ^ 2 ≤ 1 + (m : ℝ) ^ 2 := by linarith
      calc ‖-((D / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2 + (k : ℂ) * (D : ℂ) * Complex.I * (m : ℂ) +
            ((D / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - lam‖
        _ ≤ ‖-((D / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2 + (k : ℂ) * (D : ℂ) * Complex.I * (m : ℂ) +
            ((D / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2‖ + ‖lam‖ := norm_sub_le _ _
        _ ≤ ‖-((D / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2‖ + ‖(k : ℂ) * (D : ℂ) * Complex.I * (m : ℂ)‖ +
            ‖((D / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2‖ + ‖lam‖ := by
              gcongr
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = |D / 2| * (m : ℝ) ^ 2 + |k| * |D| * |(m : ℝ)| + |D / 2 * k ^ 2| + ‖lam‖ := by
              have h1 : ‖-((D / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2‖ = |D / 2| * (m : ℝ) ^ 2 := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
                  Complex.norm_intCast, sq_abs]
              have h2 : ‖(k : ℂ) * (D : ℂ) * Complex.I * (m : ℂ)‖ = |k| * |D| * |(m : ℝ)| := by
                simp [Complex.norm_I, Complex.norm_real, Complex.norm_intCast]
              have h3 : ‖((D / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2‖ = |D / 2 * k ^ 2| := by
                rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
                  Real.norm_eq_abs]
              rw [h1, h2, h3]
        _ ≤ |D / 2| * (1 + (m : ℝ) ^ 2) + |k| * |D| * (1 + (m : ℝ) ^ 2) +
            |D / 2 * k ^ 2| * (1 + (m : ℝ) ^ 2) + ‖lam‖ * (1 + (m : ℝ) ^ 2) := by
              have h3' : |D / 2 * k ^ 2| ≤ |D / 2 * k ^ 2| * (1 + (m : ℝ) ^ 2) :=
                le_mul_of_one_le_right (abs_nonneg _) hm0
              have h4' : ‖lam‖ ≤ ‖lam‖ * (1 + (m : ℝ) ^ 2) :=
                le_mul_of_one_le_right (norm_nonneg _) hm0
              have h1' : |D / 2| * (m : ℝ) ^ 2 ≤ |D / 2| * (1 + (m : ℝ) ^ 2) := by gcongr
              have h2' : |k| * |D| * |(m : ℝ)| ≤ |k| * |D| * (1 + (m : ℝ) ^ 2) := by gcongr
              linarith
        _ = _ := by ring
    simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hbd (norm_nonneg (b m))
  have hsup : Summable (fun m : ℤ ↦
      tridCoeffSup c α₁ α₂ k (m - 1) * b m *
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * θ)) := by
    refine Summable.of_norm_bounded (hb.const_smul ((|c * α₂| + |c * α₁|) * (1 + |k|)))
      fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_int_mul_I_ring, mul_one, tridCoeffSup_apply]
    have h1 : (c : ℂ) * (α₂ : ℂ) * (Complex.I * ((m - 1 + 1 : ℤ) : ℂ) + (k : ℂ)) =
        ((c * α₂ : ℝ) : ℂ) * (Complex.I * (m : ℂ) + (k : ℂ)) := by push_cast; ring
    have h2 : (c : ℂ) * (α₁ : ℂ) * (((m - 1 + 1 : ℤ) : ℂ) - Complex.I * (k : ℂ)) =
        ((c * α₁ : ℝ) : ℂ) * ((m : ℂ) - Complex.I * (k : ℂ)) := by push_cast; ring
    have hbd : ‖((c * α₂ : ℝ) : ℂ) * (Complex.I * (m : ℂ) + (k : ℂ)) +
        ((c * α₁ : ℝ) : ℂ) * ((m : ℂ) - Complex.I * (k : ℂ))‖ ≤
        ((|c * α₂| + |c * α₁|) * (1 + |k|)) * (1 + (m : ℝ) ^ 2) := by
      have hn3 : ‖Complex.I * (m : ℂ) + (k : ℂ)‖ ≤ |(m : ℝ)| + |k| := by
        refine (norm_add_le _ _).trans ?_
        simp [Complex.norm_I, Complex.norm_real]
      have hn4 : ‖(m : ℂ) - Complex.I * (k : ℂ)‖ ≤ |(m : ℝ)| + |k| := by
        refine (norm_sub_le _ _).trans ?_
        simp [Complex.norm_I, Complex.norm_real]
      calc ‖((c * α₂ : ℝ) : ℂ) * (Complex.I * (m : ℂ) + (k : ℂ)) +
            ((c * α₁ : ℝ) : ℂ) * ((m : ℂ) - Complex.I * (k : ℂ))‖
        _ ≤ |c * α₂| * ‖Complex.I * (m : ℂ) + (k : ℂ)‖ +
            |c * α₁| * ‖(m : ℂ) - Complex.I * (k : ℂ)‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
                simp [Complex.norm_real]
        _ ≤ |c * α₂| * (|(m : ℝ)| + |k|) + |c * α₁| * (|(m : ℝ)| + |k|) := by gcongr
        _ ≤ (|c * α₂| + |c * α₁|) * ((1 + |k|) * (1 + (m : ℝ) ^ 2)) := by
              rw [← add_mul]
              exact mul_le_mul_of_nonneg_left (hquad m) (by positivity)
        _ = ((|c * α₂| + |c * α₁|) * (1 + |k|)) * (1 + (m : ℝ) ^ 2) := by ring
    rw [h1, h2]
    simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hbd (norm_nonneg (b m))
  exact ⟨hsub, hdiag, hsup⟩

/-- Action of `tiltedGenerator - lam` on a convergent Fourier series
`r_k(θ) = ∑' n : ℤ, b n * exp (i n θ)`. -/
theorem tiltedGenerator_fourierSeries_eq (c D α₁ α₂ k : ℝ) (lam : ℂ) (θ : ℝ)
    {b : ℤ → ℂ} (hb : Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) * ‖b n‖)) :
    tiltedGenerator c D α₁ α₂ k
        (fun ϑ ↦ ∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * ϑ)) θ -
      lam * (∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ)) =
      ∑' n : ℤ,
        (tridCoeffSub c α₁ α₂ k n * b (n - 1) + tridCoeffDiag D k lam n * b n +
          tridCoeffSup c α₁ α₂ k n * b (n + 1)) *
        Complex.exp (Complex.I * (n : ℂ) * θ) := by
  obtain ⟨hb0, hb1, hb2⟩ := summable_norm_moments hb
  have hbs : Summable (fun n : ℤ ↦ b n * Complex.exp (Complex.I * (n : ℂ) * θ)) :=
    Summable.of_norm_bounded hb0 fun n ↦ by rw [norm_mul, norm_cexp_int_mul_I_ring, mul_one]
  have hds : Summable (fun n : ℤ ↦ b n * (Complex.I * (n : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * θ)) :=
    Summable.of_norm_bounded hb1 fun n ↦ by
      rw [norm_mul, norm_mul, norm_cexp_int_mul_I_ring, mul_one, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_intCast, mul_comm]
  have hd2s : Summable (fun n : ℤ ↦ b n * -((n : ℂ) ^ 2) *
      Complex.exp (Complex.I * (n : ℂ) * θ)) :=
    Summable.of_norm_bounded hb2 fun n ↦ by
      rw [norm_mul, norm_mul, norm_cexp_int_mul_I_ring, mul_one, norm_neg, norm_pow,
        Complex.norm_intCast, sq_abs, mul_comm]
  let drift : ℂ := ((2 * c * (Real.cos θ * α₂ - Real.sin θ * α₁) : ℝ) : ℂ)
  have hterm1 :
      drift * ((∑' n : ℤ, b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ)) +
          (k : ℂ) * (∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ))) =
        ∑' m : ℤ, drift * (b m * (Complex.I * (m : ℂ) + (k : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * θ)) := by
    have hkbs_term : Summable (fun n : ℤ ↦ (k : ℂ) *
        (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) := hbs.mul_left (k : ℂ)
    have hk_eq : (k : ℂ) * ∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ) =
        ∑' n : ℤ, (k : ℂ) * (b n * Complex.exp (Complex.I * (n : ℂ) * θ)) := tsum_mul_left.symm
    have hadd_eq :
        (∑' n : ℤ, b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ)) +
          (∑' n : ℤ, (k : ℂ) * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) =
          ∑' n : ℤ, (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ) +
            (k : ℂ) * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) :=
      (Summable.tsum_add hds hkbs_term).symm
    have hmul_eq :
        drift * ∑' n : ℤ, (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ) +
            (k : ℂ) * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) =
          ∑' n : ℤ, drift * (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ) +
            (k : ℂ) * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) := tsum_mul_left.symm
    rw [hk_eq, hadd_eq, hmul_eq]
    refine tsum_congr fun m ↦ ?_
    ring
  have h1s : Summable (fun m : ℤ ↦ drift * (b m * (Complex.I * (m : ℂ) + (k : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * θ))) := by
    have hsum1 := (hds.add (hbs.mul_left (k : ℂ))).mul_left drift
    refine hsum1.congr fun m ↦ ?_
    ring
  have hterm2 :
      ((D / 2 : ℝ) : ℂ) *
          ((∑' n : ℤ, b n * -((n : ℂ) ^ 2) * Complex.exp (Complex.I * (n : ℂ) * θ)) +
            2 * (k : ℂ) * (∑' n : ℤ, b n * (Complex.I * (n : ℂ)) *
              Complex.exp (Complex.I * (n : ℂ) * θ)) +
            (k : ℂ) ^ 2 * (∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ))) =
        ∑' m : ℤ, ((D / 2 : ℝ) : ℂ) *
          (b m * (-((m : ℂ) ^ 2) + 2 * (k : ℂ) * (Complex.I * (m : ℂ)) + (k : ℂ) ^ 2) *
            Complex.exp (Complex.I * (m : ℂ) * θ)) := by
    have h2k : Summable (fun n : ℤ ↦ (2 * (k : ℂ)) *
        (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ))) :=
      hds.mul_left (2 * (k : ℂ))
    have hk2 : Summable (fun n : ℤ ↦ (k : ℂ) ^ 2 *
        (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) := hbs.mul_left ((k : ℂ) ^ 2)
    have h2k_eq : 2 * (k : ℂ) *
        (∑' n : ℤ, b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ)) =
        ∑' n : ℤ, (2 * (k : ℂ)) *
          (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ)) :=
      tsum_mul_left.symm
    have hk2_eq : (k : ℂ) ^ 2 * (∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ)) =
        ∑' n : ℤ, (k : ℂ) ^ 2 * (b n * Complex.exp (Complex.I * (n : ℂ) * θ)) :=
      tsum_mul_left.symm
    have hadd12 :
        (∑' n : ℤ, b n * -((n : ℂ) ^ 2) * Complex.exp (Complex.I * (n : ℂ) * θ)) +
          (∑' n : ℤ, (2 * (k : ℂ)) *
            (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ))) =
          ∑' n : ℤ, (b n * -((n : ℂ) ^ 2) * Complex.exp (Complex.I * (n : ℂ) * θ) +
            (2 * (k : ℂ)) *
              (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ))) :=
      (Summable.tsum_add hd2s h2k).symm
    have hadd123 :
        (∑' n : ℤ, (b n * -((n : ℂ) ^ 2) * Complex.exp (Complex.I * (n : ℂ) * θ) +
            (2 * (k : ℂ)) *
              (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ)))) +
          (∑' n : ℤ, (k : ℂ) ^ 2 * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) =
          ∑' n : ℤ, ((b n * -((n : ℂ) ^ 2) * Complex.exp (Complex.I * (n : ℂ) * θ) +
            (2 * (k : ℂ)) *
              (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ))) +
            (k : ℂ) ^ 2 * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) :=
      (Summable.tsum_add (hd2s.add h2k) hk2).symm
    have hmul_eq :
        ((D / 2 : ℝ) : ℂ) * ∑' n : ℤ,
            ((b n * -((n : ℂ) ^ 2) * Complex.exp (Complex.I * (n : ℂ) * θ) +
              (2 * (k : ℂ)) *
                (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ))) +
              (k : ℂ) ^ 2 * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) =
          ∑' n : ℤ, ((D / 2 : ℝ) : ℂ) *
            ((b n * -((n : ℂ) ^ 2) * Complex.exp (Complex.I * (n : ℂ) * θ) +
              (2 * (k : ℂ)) *
                (b n * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * θ))) +
              (k : ℂ) ^ 2 * (b n * Complex.exp (Complex.I * (n : ℂ) * θ))) :=
      tsum_mul_left.symm
    rw [h2k_eq, hk2_eq, hadd12, hadd123, hmul_eq]
    refine tsum_congr fun m ↦ ?_
    ring
  have h2s : Summable (fun m : ℤ ↦ ((D / 2 : ℝ) : ℂ) *
      (b m * (-((m : ℂ) ^ 2) + 2 * (k : ℂ) * (Complex.I * (m : ℂ)) + (k : ℂ) ^ 2) *
        Complex.exp (Complex.I * (m : ℂ) * θ))) := by
    have hsum2 := ((hd2s.add (hds.mul_left (2 * (k : ℂ)))).add
      (hbs.mul_left ((k : ℂ) ^ 2))).mul_left ((D / 2 : ℝ) : ℂ)
    refine hsum2.congr fun m ↦ ?_
    ring
  have hterm3 :
      lam * (∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ)) =
        ∑' m : ℤ, lam * (b m * Complex.exp (Complex.I * (m : ℂ) * θ)) :=
    tsum_mul_left.symm
  have h3s : Summable (fun m : ℤ ↦ lam * (b m * Complex.exp (Complex.I * (m : ℂ) * θ))) :=
    hbs.mul_left lam
  rw [tiltedGenerator_apply, secondDeriv_fourierSeries_cexp hb0 hb1 hb2,
    deriv_fourierSeries_cexp hb0 hb1]
  change drift * _ + _ - _ = _
  rw [hterm1, hterm2, hterm3, ← Summable.tsum_add h1s h2s, ← Summable.tsum_sub (h1s.add h2s) h3s]
  have hsum_comb :
      (∑' m : ℤ,
        (drift * (b m * (Complex.I * (m : ℂ) + (k : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * θ)) +
          ((D / 2 : ℝ) : ℂ) *
            (b m * (-((m : ℂ) ^ 2) + 2 * (k : ℂ) * (Complex.I * (m : ℂ)) + (k : ℂ) ^ 2) *
              Complex.exp (Complex.I * (m : ℂ) * θ)) -
          lam * (b m * Complex.exp (Complex.I * (m : ℂ) * θ)))) =
      ∑' m : ℤ, b m *
        (tiltedGenerator c D α₁ α₂ k (fun ϑ ↦ Complex.exp (Complex.I * (m : ℂ) * ϑ)) θ -
          lam * Complex.exp (Complex.I * (m : ℂ) * θ)) := by
    refine tsum_congr fun m ↦ ?_
    rw [tiltedGenerator_apply, deriv_cexp_int_mul m θ, deriv_deriv_cexp_int_mul m θ]
    dsimp only [drift]
    ring
  rw [hsum_comb]
  obtain ⟨hsub, hdiag, hsup⟩ := summable_trid_terms c D α₁ α₂ k lam θ hb
  have hsplit :
      (∑' m : ℤ, b m *
        (tiltedGenerator c D α₁ α₂ k (fun ϑ ↦ Complex.exp (Complex.I * (m : ℂ) * ϑ)) θ -
          lam * Complex.exp (Complex.I * (m : ℂ) * θ))) =
      (∑' m : ℤ, tridCoeffSub c α₁ α₂ k (m + 1) * b m *
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * θ)) +
      (∑' m : ℤ, tridCoeffDiag D k lam m * b m * Complex.exp (Complex.I * (m : ℂ) * θ)) +
      (∑' m : ℤ, tridCoeffSup c α₁ α₂ k (m - 1) * b m *
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * θ)) := by
    rw [← Summable.tsum_add hsub hdiag, ← Summable.tsum_add (hsub.add hdiag) hsup]
    refine tsum_congr fun m ↦ ?_
    rw [tiltedGenerator_cexp c D α₁ α₂ k m θ, tridCoeffDiag_apply, tridCoeffDiag_apply]
    ring
  rw [hsplit]
  have hshift_sub :
      (∑' m : ℤ, tridCoeffSub c α₁ α₂ k (m + 1) * b m *
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * θ)) =
      ∑' n : ℤ, tridCoeffSub c α₁ α₂ k n * b (n - 1) *
        Complex.exp (Complex.I * (n : ℂ) * θ) := by
    refine (tsum_congr fun m ↦ ?_).trans ((Equiv.addRight (1 : ℤ)).tsum_eq
      (fun n : ℤ ↦ tridCoeffSub c α₁ α₂ k n * b (n - 1) *
        Complex.exp (Complex.I * (n : ℂ) * θ)))
    simp
  have hshift_sup :
      (∑' m : ℤ, tridCoeffSup c α₁ α₂ k (m - 1) * b m *
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * θ)) =
      ∑' n : ℤ, tridCoeffSup c α₁ α₂ k n * b (n + 1) *
        Complex.exp (Complex.I * (n : ℂ) * θ) := by
    refine (tsum_congr fun m ↦ ?_).trans ((Equiv.subRight (1 : ℤ)).tsum_eq
      (fun n : ℤ ↦ tridCoeffSup c α₁ α₂ k n * b (n + 1) *
        Complex.exp (Complex.I * (n : ℂ) * θ)))
    simp
  have hsub' : Summable (fun n : ℤ ↦ tridCoeffSub c α₁ α₂ k n * b (n - 1) *
      Complex.exp (Complex.I * (n : ℂ) * θ)) := by
    rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
    exact hsub.congr fun m ↦ by simp
  have hsup' : Summable (fun n : ℤ ↦ tridCoeffSup c α₁ α₂ k n * b (n + 1) *
      Complex.exp (Complex.I * (n : ℂ) * θ)) := by
    rw [← (Equiv.subRight (1 : ℤ)).summable_iff]
    exact hsup.congr fun m ↦ by simp
  rw [hshift_sub, hshift_sup, ← Summable.tsum_add hsub' hdiag,
    ← Summable.tsum_add (hsub'.add hdiag) hsup']
  refine tsum_congr fun n ↦ ?_
  ring

private lemma integral_cexp_int_mul_I_ring (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (n : ℂ) * θ) =
      if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp [Complex.real_smul]
  · rw [show (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ)) =
        fun θ : ℝ ↦ Complex.exp ((Complex.I * (n : ℂ)) * (θ : ℂ)) by ext; ring_nf,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)),
      show (Complex.I * (n : ℂ)) * ((2 * π : ℝ) : ℂ) =
        (n : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div]

private lemma fourier_tsum_eq_zero_iff {a : ℤ → ℂ} (ha : Summable (fun n : ℤ ↦ ‖a n‖)) :
    (∀ θ : ℝ, ∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * θ) = 0) ↔ ∀ n : ℤ, a n = 0 := by
  refine ⟨fun h θm ↦ ?_, fun h θ ↦ by simp [h]⟩
  have hint (n : ℤ) :
      IntegrableOn (fun θ : ℝ ↦ a n * Complex.exp (Complex.I * ((n - θm : ℤ) : ℂ) * θ))
        (Ioc 0 (2 * π)) volume :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)).1
  have hswap :
      (∫ θ in (0 : ℝ)..(2 * π),
        (∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * θ)) *
          Complex.exp (-Complex.I * (θm : ℂ) * θ)) =
      ∑' n : ℤ, a n *
        ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * ((n - θm : ℤ) : ℂ) * θ) := by
    have hrewrite :
        (fun θ : ℝ ↦ (∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * θ)) *
          Complex.exp (-Complex.I * (θm : ℂ) * θ)) =
        fun θ : ℝ ↦ ∑' n : ℤ, a n * Complex.exp (Complex.I * ((n - θm : ℤ) : ℂ) * θ) := by
      ext θ
      rw [← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hrewrite, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      (integral_tsum_of_summable_integral_norm hint <|
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun n ↦ (setIntegral_mono_on (hint n).norm
            (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
            fun θ _ ↦ by
              rw [norm_mul, norm_cexp_int_mul_I_ring, mul_one]).trans_eq
            (by simp [Real.volume_real_Ioc_of_le Real.two_pi_pos.le]))
          (ha.const_smul (2 * π))).symm]
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_const_mul]
  have hzero :
      (∫ θ in (0 : ℝ)..(2 * π),
        (∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * θ)) *
          Complex.exp (-Complex.I * (θm : ℂ) * θ)) = 0 := by
    simp [h]
  rw [hzero] at hswap
  have hsingle :
      (∑' n : ℤ, a n *
        ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * ((n - θm : ℤ) : ℂ) * θ)) =
      a θm * (2 * π : ℂ) := by
    rw [tsum_eq_single θm]
    · rw [integral_cexp_int_mul_I_ring]
      simp
    · intro n hn
      rw [integral_cexp_int_mul_I_ring,
        ite_eq_right_iff.mpr fun h ↦ absurd h (sub_ne_zero.mpr hn), mul_zero]
  rw [hsingle] at hswap
  exact mul_eq_zero.mp hswap.symm |>.resolve_right
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- Equivalence between the Bloch–Fourier eigenproblem `L_k r_k = λ r_k` and the infinite
three-term tridiagonal recurrence over `ℤ`. -/
theorem tiltedGenerator_eigenproblem_iff_tridRec (c D α₁ α₂ k : ℝ) (lam : ℂ)
    {b : ℤ → ℂ} (hb : Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) * ‖b n‖)) :
    (∀ θ : ℝ,
      tiltedGenerator c D α₁ α₂ k
          (fun ϑ ↦ ∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * ϑ)) θ =
        lam * (∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ))) ↔
    ∀ n : ℤ,
      tridCoeffSub c α₁ α₂ k n * b (n - 1) + tridCoeffDiag D k lam n * b n +
        tridCoeffSup c α₁ α₂ k n * b (n + 1) = 0 := by
  have hLHS :
      (∀ θ : ℝ,
        tiltedGenerator c D α₁ α₂ k
            (fun ϑ ↦ ∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * ϑ)) θ =
          lam * (∑' n : ℤ, b n * Complex.exp (Complex.I * (n : ℂ) * θ))) ↔
      ∀ θ : ℝ, ∑' n : ℤ,
        (tridCoeffSub c α₁ α₂ k n * b (n - 1) + tridCoeffDiag D k lam n * b n +
          tridCoeffSup c α₁ α₂ k n * b (n + 1)) *
        Complex.exp (Complex.I * (n : ℂ) * θ) = 0 := by
    refine forall_congr' fun θ ↦ ?_
    rw [← sub_eq_zero, tiltedGenerator_fourierSeries_eq c D α₁ α₂ k lam θ hb]
  rw [hLHS]
  obtain ⟨hsub, hdiag, hsup⟩ := summable_trid_terms c D α₁ α₂ k lam 0 hb
  have hsub' : Summable (fun n : ℤ ↦ ‖tridCoeffSub c α₁ α₂ k n * b (n - 1)‖) := by
    rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
    exact hsub.norm.congr fun m ↦ by simp
  have hdiag' : Summable (fun n : ℤ ↦ ‖tridCoeffDiag D k lam n * b n‖) :=
    hdiag.norm.congr fun m ↦ by simp
  have hsup' : Summable (fun n : ℤ ↦ ‖tridCoeffSup c α₁ α₂ k n * b (n + 1)‖) := by
    rw [← (Equiv.subRight (1 : ℤ)).summable_iff]
    exact hsup.norm.congr fun m ↦ by simp
  have hnorm : Summable (fun n : ℤ ↦
      ‖tridCoeffSub c α₁ α₂ k n * b (n - 1) + tridCoeffDiag D k lam n * b n +
        tridCoeffSup c α₁ α₂ k n * b (n + 1)‖) :=
    ((hsub'.add hdiag').add hsup').of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact fourier_tsum_eq_zero_iff hnorm

/-- Zero-padded `ℤ → ℂ` extension of a finite vector `v : Fin (2 * N + 1) → ℂ` indexed by
`n = (i : ℤ) - N`. -/
@[nolint defsWithUnderscore]
def tridExtension (N : ℕ) (v : Fin (2 * N + 1) → ℂ) (n : ℤ) : ℂ :=
  if h : -(N : ℤ) ≤ n ∧ n ≤ N then v ⟨(n + N).toNat, by omega⟩ else 0

/-- Function-level unfolding of `tridExtension`. -/
theorem tridExtension_def (N : ℕ) (v : Fin (2 * N + 1) → ℂ) :
    tridExtension N v = fun n : ℤ ↦
      if h : -(N : ℤ) ≤ n ∧ n ≤ N then v ⟨(n + N).toNat, by omega⟩ else 0 := by rfl

/-- Pointwise evaluation of `tridExtension`. -/
@[simp] theorem tridExtension_apply (N : ℕ) (v : Fin (2 * N + 1) → ℂ) (n : ℤ) :
    tridExtension N v n =
      if h : -(N : ℤ) ≤ n ∧ n ≤ N then v ⟨(n + N).toNat, by omega⟩ else 0 := by rfl

/-- Evaluation of `tridExtension N v` at `(i : ℤ) - N` recovers `v i`. -/
theorem tridExtension_fin (N : ℕ) (v : Fin (2 * N + 1) → ℂ) (i : Fin (2 * N + 1)) :
    tridExtension N v ((i : ℤ) - N) = v i := by
  rw [tridExtension_apply]
  split_ifs with h
  · congr 1
    ext
    simp [sub_add_cancel]
  · exfalso
    exact h (by omega)

/-- Truncated `(2N + 1) × (2N + 1)` Bloch–Fourier tridiagonal matrix indexing `-N ≤ n ≤ N` via
`n = (i : ℤ) - N`. -/
@[nolint defsWithUnderscore]
def truncatedTridiagMatrix (c D α₁ α₂ k : ℝ) (lam : ℂ) (N : ℕ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ :=
  Matrix.tridiagonalMatrix
    (fun j ↦ tridCoeffSub c α₁ α₂ k ((j + 1 : ℤ) - N))
    (fun i ↦ tridCoeffDiag D k lam ((i : ℤ) - N))
    (fun i ↦ tridCoeffSup c α₁ α₂ k ((i : ℤ) - N))
    (2 * N + 1)

/-- Function-level unfolding of `truncatedTridiagMatrix`. -/
theorem truncatedTridiagMatrix_def (c D α₁ α₂ k : ℝ) (lam : ℂ) (N : ℕ) :
    truncatedTridiagMatrix c D α₁ α₂ k lam N =
      Matrix.tridiagonalMatrix
        (fun j ↦ tridCoeffSub c α₁ α₂ k ((j + 1 : ℤ) - N))
        (fun i ↦ tridCoeffDiag D k lam ((i : ℤ) - N))
        (fun i ↦ tridCoeffSup c α₁ α₂ k ((i : ℤ) - N))
        (2 * N + 1) := by rfl

/-- Entrywise evaluation of `truncatedTridiagMatrix`. -/
@[simp] theorem truncatedTridiagMatrix_apply (c D α₁ α₂ k : ℝ) (lam : ℂ) (N : ℕ)
    (i j : Fin (2 * N + 1)) :
    truncatedTridiagMatrix c D α₁ α₂ k lam N i j =
      if (i : ℕ) = j then tridCoeffDiag D k lam ((i : ℤ) - N)
      else if (i : ℕ) + 1 = j then tridCoeffSup c α₁ α₂ k ((i : ℤ) - N)
      else if (i : ℕ) = (j : ℕ) + 1 then tridCoeffSub c α₁ α₂ k ((i : ℤ) - N)
      else 0 := by
  rw [truncatedTridiagMatrix_def, Matrix.tridiagonalMatrix_apply]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · congr 2; omega
  · rfl

/-- `truncatedTridiagMatrix` satisfies `Matrix.IsTridiagonal`. -/
@[simp] theorem isTridiagonal_truncatedTridiagMatrix
    (c D α₁ α₂ k : ℝ) (lam : ℂ) (N : ℕ) :
    (truncatedTridiagMatrix c D α₁ α₂ k lam N).IsTridiagonal :=
  Matrix.isTridiagonal_tridiagonalMatrix _ _ _ _

/-- Action of `truncatedTridiagMatrix` on a vector `v : Fin (2 * N + 1) → ℂ` expresses the
truncated three-term recurrence at `n = (i : ℤ) - N` with zero boundary conditions outside
`[-N, N]`. -/
theorem truncatedTridiagMatrix_mulVec_apply (c D α₁ α₂ k : ℝ) (lam : ℂ) (N : ℕ)
    (v : Fin (2 * N + 1) → ℂ) (i : Fin (2 * N + 1)) :
    (truncatedTridiagMatrix c D α₁ α₂ k lam N).mulVec v i =
      tridCoeffSub c α₁ α₂ k ((i : ℤ) - N) * tridExtension N v ((i : ℤ) - N - 1) +
        tridCoeffDiag D k lam ((i : ℤ) - N) * tridExtension N v ((i : ℤ) - N) +
        tridCoeffSup c α₁ α₂ k ((i : ℤ) - N) * tridExtension N v ((i : ℤ) - N + 1) := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hdiag :
      (∑ j : Fin (2 * N + 1),
        (if (i : ℕ) = j then tridCoeffDiag D k lam ((i : ℤ) - N) else 0) * v j) =
      tridCoeffDiag D k lam ((i : ℤ) - N) * tridExtension N v ((i : ℤ) - N) := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, tridExtension_fin]
    · intro j _ hne
      have hne' : (i : ℕ) ≠ j := fun h ↦ hne (Fin.ext h.symm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsub :
      (∑ j : Fin (2 * N + 1),
        (if (i : ℕ) = (j : ℕ) + 1 then tridCoeffSub c α₁ α₂ k ((i : ℤ) - N) else 0) * v j) =
      tridCoeffSub c α₁ α₂ k ((i : ℤ) - N) * tridExtension N v ((i : ℤ) - N - 1) := by
    by_cases hi : (i : ℕ) = 0
    · rw [Finset.sum_eq_zero]
      · rw [tridExtension_apply]
        split_ifs with h
        · exfalso; omega
        · rw [mul_zero]
      · intro j _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]
    · let jm : Fin (2 * N + 1) := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single jm]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [jm]; omega) h, tridExtension_apply]
        split_ifs with h
        · congr 2; ext; dsimp [jm]; omega
        · exfalso; exact h (by omega)
      · intro j _ hne
        have hne' : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hne (Fin.ext (by dsimp [jm]; omega))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ jm) hmem
  have hsup :
      (∑ j : Fin (2 * N + 1),
        (if (i : ℕ) + 1 = j then tridCoeffSup c α₁ α₂ k ((i : ℤ) - N) else 0) * v j) =
      tridCoeffSup c α₁ α₂ k ((i : ℤ) - N) * tridExtension N v ((i : ℤ) - N + 1) := by
    by_cases hi : (i : ℕ) = 2 * N
    · rw [Finset.sum_eq_zero]
      · rw [tridExtension_apply]
        split_ifs with h
        · exfalso; omega
        · rw [mul_zero]
      · intro j _; have hj := j.isLt
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]
    · let jp : Fin (2 * N + 1) := ⟨(i : ℕ) + 1, by omega⟩
      rw [Finset.sum_eq_single jp]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [jp]) h, tridExtension_apply]
        split_ifs with h
        · congr 2; ext; dsimp [jp]; omega
        · exfalso; exact h (by omega)
      · intro j _ hne
        have hne' : (i : ℕ) + 1 ≠ j := fun h ↦ hne (Fin.ext (by dsimp [jp]; omega))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ jp) hmem
  have hsum :
      (∑ j : Fin (2 * N + 1), truncatedTridiagMatrix c D α₁ α₂ k lam N i j * v j) =
      (∑ j : Fin (2 * N + 1),
        (if (i : ℕ) = (j : ℕ) + 1 then tridCoeffSub c α₁ α₂ k ((i : ℤ) - N) else 0) * v j) +
      (∑ j : Fin (2 * N + 1),
        (if (i : ℕ) = j then tridCoeffDiag D k lam ((i : ℤ) - N) else 0) * v j) +
      (∑ j : Fin (2 * N + 1),
        (if (i : ℕ) + 1 = j then tridCoeffSup c α₁ α₂ k ((i : ℤ) - N) else 0) * v j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [truncatedTridiagMatrix_apply]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [hsum, hsub, hdiag, hsup]

/-- Necessary and sufficient determinant criterion for a nontrivial kernel of
`truncatedTridiagMatrix`. -/
theorem truncatedTridiagMatrix_det_eq_zero_iff (c D α₁ α₂ k : ℝ) (lam : ℂ) (N : ℕ) :
    (truncatedTridiagMatrix c D α₁ α₂ k lam N).det = 0 ↔
      ∃ v : Fin (2 * N + 1) → ℂ, v ≠ 0 ∧
        (truncatedTridiagMatrix c D α₁ α₂ k lam N).mulVec v = 0 := by
  have hdet : (truncatedTridiagMatrix c D α₁ α₂ k lam N).det = 0 ↔
      ¬ IsUnit (truncatedTridiagMatrix c D α₁ α₂ k lam N) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [hdet, ← Matrix.mulVec_injective_iff_isUnit, Function.Injective]
  push Not
  refine ⟨fun ⟨u, v, huv, hne⟩ ↦ ⟨u - v, sub_ne_zero.mpr hne, by rw [Matrix.mulVec_sub, huv,
    sub_self]⟩, fun ⟨v, hv, hmul⟩ ↦ ⟨v, 0, by simpa using hmul, hv⟩⟩

/-- Three-term determinant recurrence for leading principal minors of `truncatedTridiagMatrix`. -/
theorem truncatedTridiagMatrix_leadingMinor_det_add_two
    (c D α₁ α₂ k : ℝ) (lam : ℂ) (N m : ℕ) :
    let sub := fun j : ℕ ↦ tridCoeffSub c α₁ α₂ k ((j + 1 : ℤ) - N)
    let diag := fun i : ℕ ↦ tridCoeffDiag D k lam ((i : ℤ) - N)
    let sup := fun i : ℕ ↦ tridCoeffSup c α₁ α₂ k ((i : ℤ) - N)
    (Matrix.tridiagonalMatrix sub diag sup (m + 2)).det =
      diag (m + 1) * (Matrix.tridiagonalMatrix sub diag sup (m + 1)).det -
        sub m * sup m * (Matrix.tridiagonalMatrix sub diag sup m).det :=
  Matrix.det_tridiagonalMatrix_add_two _ _ _ m

/-- Determinant recurrence for `truncatedTridiagMatrix` (`1 ≤ N`) via its `2N × 2N` and
`(2N - 1) × (2N - 1)` leading principal minors. -/
theorem truncatedTridiagMatrix_det_eq_add_two
    (c D α₁ α₂ k : ℝ) (lam : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    let sub := fun j : ℕ ↦ tridCoeffSub c α₁ α₂ k ((j + 1 : ℤ) - N)
    let diag := fun i : ℕ ↦ tridCoeffDiag D k lam ((i : ℤ) - N)
    let sup := fun i : ℕ ↦ tridCoeffSup c α₁ α₂ k ((i : ℤ) - N)
    (truncatedTridiagMatrix c D α₁ α₂ k lam N).det =
      tridCoeffDiag D k lam N *
          (Matrix.tridiagonalMatrix sub diag sup (2 * N)).det -
        tridCoeffSub c α₁ α₂ k N * tridCoeffSup c α₁ α₂ k (N - 1) *
          (Matrix.tridiagonalMatrix sub diag sup (2 * N - 1)).det := by
  intro sub diag sup
  have hrec := truncatedTridiagMatrix_leadingMinor_det_add_two c D α₁ α₂ k lam N (2 * N - 1)
  have hsz2 : 2 * N - 1 + 2 = 2 * N + 1 := by omega
  have hsz1 : 2 * N - 1 + 1 = 2 * N := by omega
  have hdiag_idx : ((2 * N : ℕ) : ℤ) - N = N := by omega
  have hsub_idx : (((2 * N - 1 : ℕ) + 1 : ℤ) - N) = N := by omega
  have hsup_idx : (((2 * N - 1 : ℕ) : ℤ) - N) = (N : ℤ) - 1 := by omega
  rw [hsz2, hsz1] at hrec
  rw [truncatedTridiagMatrix_def]
  change (Matrix.tridiagonalMatrix sub diag sup (2 * N + 1)).det = _
  rw [hrec]
  dsimp only [sub, diag, sup]
  rw [hdiag_idx, hsub_idx, hsup_idx]

/-- Interior core of the `(2(N + 1) + 1)`-dimensional truncated matrix equals the
`(2N + 1)`-matrix. -/
@[simp] theorem interiorCore_truncatedTridiagMatrix
    (c D α₁ α₂ k : ℝ) (lam : ℂ) (N : ℕ) :
    Matrix.interiorCore (truncatedTridiagMatrix c D α₁ α₂ k lam (N + 1)) =
      truncatedTridiagMatrix c D α₁ α₂ k lam N := by
  ext i j
  rw [Matrix.interiorCore_apply, truncatedTridiagMatrix_apply, truncatedTridiagMatrix_apply]
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; push_cast; ring)

/-! ### O(2) rotational symmetry of the tilted generator and adiabatic process -/

/-- Exact rotational conjugacy of `tiltedGenerator` under `(α₁, α₂) = (r cos ψ, r sin ψ)` and
phase shift `g θ = f (θ - ψ)`. -/
theorem tiltedGenerator_rot_conjugacy (c D r ψ k : ℝ) (f : ℝ → ℂ) (θ : ℝ) :
    tiltedGenerator c D (r * Real.cos ψ) (r * Real.sin ψ) k (fun ϑ ↦ f (ϑ - ψ)) θ =
      tiltedGenerator c D r 0 k f (θ - ψ) := by
  have hd1 : deriv (fun ϑ ↦ f (ϑ - ψ)) θ = deriv f (θ - ψ) :=
    deriv_comp_sub_const f ψ θ
  have hd2 : deriv (deriv (fun ϑ ↦ f (ϑ - ψ))) θ = deriv (deriv f) (θ - ψ) := by
    rw [show deriv (fun ϑ ↦ f (ϑ - ψ)) = fun ϑ ↦ deriv f (ϑ - ψ) from
      funext fun ϑ ↦ deriv_comp_sub_const f ψ ϑ]
    exact deriv_comp_sub_const (deriv f) ψ θ
  have hdrift : Real.cos θ * (r * Real.sin ψ) - Real.sin θ * (r * Real.cos ψ) =
      Real.cos (θ - ψ) * 0 - Real.sin (θ - ψ) * r := by
    rw [Real.sin_sub]
    ring
  rw [tiltedGenerator_apply, tiltedGenerator_apply, hd1, hd2, hdrift]

/-- Pointwise eigenproblem equivalence under `O(2)` phase rotation. -/
theorem tiltedGenerator_rot_eigenproblem_iff (c D r ψ k : ℝ) (lam : ℂ) (f : ℝ → ℂ) :
    (∀ θ : ℝ, tiltedGenerator c D (r * Real.cos ψ) (r * Real.sin ψ) k
        (fun ϑ ↦ f (ϑ - ψ)) θ = lam * f (θ - ψ)) ↔
      (∀ θ : ℝ, tiltedGenerator c D r 0 k f θ = lam * f θ) := by
  refine ⟨fun h θ ↦ ?_, fun h θ ↦ ?_⟩
  · have hθ := h (θ + ψ)
    rw [tiltedGenerator_rot_conjugacy] at hθ
    simpa [add_sub_cancel_right] using hθ
  · rw [tiltedGenerator_rot_conjugacy]
    exact h (θ - ψ)

/-- Exact eigenvalue and `C²` bounded periodic eigenfunction invariance between `(r cos ψ, r sin ψ)`
and `(r, 0)`. -/
theorem tiltedGenerator_rot_eigenvalue_iff (c D r ψ k : ℝ) (lam : ℂ) :
    (∃ g : ℝ → ℂ, ContDiff ℝ 2 g ∧ Function.Periodic g (2 * π) ∧
        BddAbove (Set.range (‖g ·‖)) ∧ (∃ θ, g θ ≠ 0) ∧
        (∀ θ, tiltedGenerator c D (r * Real.cos ψ) (r * Real.sin ψ) k g θ = lam * g θ)) ↔
      (∃ f : ℝ → ℂ, ContDiff ℝ 2 f ∧ Function.Periodic f (2 * π) ∧
        BddAbove (Set.range (‖f ·‖)) ∧ (∃ θ, f θ ≠ 0) ∧
        (∀ θ, tiltedGenerator c D r 0 k f θ = lam * f θ)) := by
  constructor
  · rintro ⟨g, hcd, hper, hbdd, ⟨θ₀, hne⟩, heig⟩
    refine ⟨fun ϑ ↦ g (ϑ + ψ), hcd.comp (contDiff_id.add contDiff_const), fun ϑ ↦ ?_, ?_,
      ⟨θ₀ - ψ, ?_⟩, ?_⟩
    · simpa [add_right_comm] using hper (ϑ + ψ)
    · obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, by rintro _ ⟨ϑ, rfl⟩; exact hM ⟨ϑ + ψ, rfl⟩⟩
    · simpa [sub_add_cancel] using hne
    · rw [← tiltedGenerator_rot_eigenproblem_iff c D r ψ k lam]
      simpa [sub_add_cancel] using heig
  · rintro ⟨f, hcd, hper, hbdd, ⟨θ₀, hne⟩, heig⟩
    refine ⟨fun ϑ ↦ f (ϑ - ψ), hcd.comp (contDiff_id.sub contDiff_const), fun ϑ ↦ ?_, ?_,
      ⟨θ₀ + ψ, ?_⟩, ?_⟩
    · simpa [add_sub_right_comm] using hper (ϑ - ψ)
    · obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, by rintro _ ⟨ϑ, rfl⟩; exact hM ⟨ϑ - ψ, rfl⟩⟩
    · simpa [add_sub_cancel_right] using hne
    · exact (tiltedGenerator_rot_eigenproblem_iff c D r ψ k lam f).mpr heig

private lemma polar_circle_coords {r α₁ α₂ : ℝ} (hr : 0 ≤ r)
    (hcirc : α₁ ^ 2 + α₂ ^ 2 = r ^ 2) :
    ∃ ψ : ℝ, α₁ = r * Real.cos ψ ∧ α₂ = r * Real.sin ψ := by
  let z : ℂ := ⟨α₁, α₂⟩
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, ← sq, hcirc, Real.sqrt_sq hr]
  exact ⟨z.arg, by simpa [z, hnorm] using (Complex.norm_mul_cos_arg z).symm,
    by simpa [z, hnorm] using (Complex.norm_mul_sin_arg z).symm⟩

/-- Exact eigenvalue and `C²` bounded periodic eigenfunction invariance across the full `O(2)`
circle `α₁² + α₂² = r²` (`0 ≤ r`). -/
theorem tiltedGenerator_o2_eigenvalue_iff {c D r α₁ α₂ k : ℝ} (hr : 0 ≤ r)
    (hcirc : α₁ ^ 2 + α₂ ^ 2 = r ^ 2) (lam : ℂ) :
    (∃ g : ℝ → ℂ, ContDiff ℝ 2 g ∧ Function.Periodic g (2 * π) ∧
        BddAbove (Set.range (‖g ·‖)) ∧ (∃ θ, g θ ≠ 0) ∧
        (∀ θ, tiltedGenerator c D α₁ α₂ k g θ = lam * g θ)) ↔
      (∃ f : ℝ → ℂ, ContDiff ℝ 2 f ∧ Function.Periodic f (2 * π) ∧
        BddAbove (Set.range (‖f ·‖)) ∧ (∃ θ, f θ ≠ 0) ∧
        (∀ θ, tiltedGenerator c D r 0 k f θ = lam * f θ)) := by
  obtain ⟨ψ, rfl, rfl⟩ := polar_circle_coords hr hcirc
  exact tiltedGenerator_rot_eigenvalue_iff c D r ψ k lam

private lemma tridCoeffSub_rot (c r ψ k : ℝ) (n : ℤ) :
    tridCoeffSub c (r * Real.cos ψ) (r * Real.sin ψ) k n =
      Complex.exp (-(ψ : ℂ) * Complex.I) * tridCoeffSub c r 0 k n := by
  rw [tridCoeffSub_apply, tridCoeffSub_apply]
  have hexp : Complex.exp (-(ψ : ℂ) * Complex.I) =
      ((Real.cos ψ : ℝ) : ℂ) - ((Real.sin ψ : ℝ) : ℂ) * Complex.I := by
    rw [show -(ψ : ℂ) * Complex.I = (((-ψ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (c : ℂ) * (r : ℂ) * Complex.sin (ψ : ℂ) * (k : ℂ) * hI2

private lemma tridCoeffSup_rot (c r ψ k : ℝ) (n : ℤ) :
    tridCoeffSup c (r * Real.cos ψ) (r * Real.sin ψ) k n =
      Complex.exp ((ψ : ℂ) * Complex.I) * tridCoeffSup c r 0 k n := by
  rw [tridCoeffSup_apply, tridCoeffSup_apply]
  have hexp : Complex.exp ((ψ : ℂ) * Complex.I) =
      ((Real.cos ψ : ℝ) : ℂ) + ((Real.sin ψ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (c : ℂ) * (r : ℂ) * Complex.sin (ψ : ℂ) * (k : ℂ) * hI2

private lemma diagonal_mul_diagonal_apply {n : Type*} [Fintype n] [DecidableEq n]
    (d₁ d₂ : n → ℂ) (M : Matrix n n ℂ) (i j : n) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) i j = d₁ i * M i j * d₂ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hk; simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Invariance of the truncated Bloch–Fourier tridiagonal determinant under `O(2)` phase rotation
`(α₁, α₂) = (r cos ψ, r sin ψ)` (`:431`, `:751`). -/
theorem truncatedTridiagMatrix_rot_det (c D r ψ k : ℝ) (lam : ℂ) (N : ℕ) :
    (truncatedTridiagMatrix c D (r * Real.cos ψ) (r * Real.sin ψ) k lam N).det =
      (truncatedTridiagMatrix c D r 0 k lam N).det := by
  let u : Fin (2 * N + 1) → ℂ := fun i ↦ Complex.exp (-(i : ℂ) * (ψ : ℂ) * Complex.I)
  let U : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ := Matrix.diagonal u
  let V : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ := Matrix.diagonal (fun i ↦ (u i)⁻¹)
  have hUV : U * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [U, V, Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
      · exact mul_zero _
    · intro k _ hk
      simp [U, hk.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hconj :
      U * truncatedTridiagMatrix c D r 0 k lam N * V =
        truncatedTridiagMatrix c D (r * Real.cos ψ) (r * Real.sin ψ) k lam N := by
    ext i j
    rw [diagonal_mul_diagonal_apply, truncatedTridiagMatrix_apply, truncatedTridiagMatrix_apply]
    split_ifs with h1 h2 h3
    · have hij : i = j := Fin.ext h1
      subst hij
      have hu : u i * (u i)⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
      calc u i * tridCoeffDiag D k lam ((i : ℤ) - N) * (u i)⁻¹
          = (u i * (u i)⁻¹) * tridCoeffDiag D k lam ((i : ℤ) - N) := by ring
        _ = tridCoeffDiag D k lam ((i : ℤ) - N) := by rw [hu, one_mul]
    · have hu : u i * (u j)⁻¹ = Complex.exp ((ψ : ℂ) * Complex.I) := by
        dsimp only [u]
        rw [← Complex.exp_neg, ← Complex.exp_add]
        congr 1
        have hj : (j : ℂ) = (i : ℂ) + 1 := by exact_mod_cast h2.symm
        rw [hj]
        ring
      calc u i * tridCoeffSup c r 0 k ((i : ℤ) - N) * (u j)⁻¹
          = (u i * (u j)⁻¹) * tridCoeffSup c r 0 k ((i : ℤ) - N) := by ring
        _ = tridCoeffSup c (r * Real.cos ψ) (r * Real.sin ψ) k ((i : ℤ) - N) := by
            rw [hu, ← tridCoeffSup_rot]
    · have hu : u i * (u j)⁻¹ = Complex.exp (-(ψ : ℂ) * Complex.I) := by
        dsimp only [u]
        rw [← Complex.exp_neg, ← Complex.exp_add]
        congr 1
        have hi : (i : ℂ) = (j : ℂ) + 1 := by exact_mod_cast h3
        rw [hi]
        ring
      calc u i * tridCoeffSub c r 0 k ((i : ℤ) - N) * (u j)⁻¹
          = (u i * (u j)⁻¹) * tridCoeffSub c r 0 k ((i : ℤ) - N) := by ring
        _ = tridCoeffSub c (r * Real.cos ψ) (r * Real.sin ψ) k ((i : ℤ) - N) := by
            rw [hu, ← tridCoeffSub_rot]
    · simp
  calc (truncatedTridiagMatrix c D (r * Real.cos ψ) (r * Real.sin ψ) k lam N).det
      = (U * truncatedTridiagMatrix c D r 0 k lam N * V).det := by rw [hconj]
    _ = U.det * (truncatedTridiagMatrix c D r 0 k lam N).det * V.det := by
        rw [Matrix.det_mul, Matrix.det_mul]
    _ = (U * V).det * (truncatedTridiagMatrix c D r 0 k lam N).det := by
        rw [Matrix.det_mul]
        ring
    _ = (truncatedTridiagMatrix c D r 0 k lam N).det := by
        rw [hUV, Matrix.det_one, one_mul]

/-- Invariance of the truncated Bloch–Fourier tridiagonal determinant across the full `O(2)`
circle `α₁² + α₂² = r²` (`0 ≤ r`) (`:431`, `:751`). -/
theorem truncatedTridiagMatrix_o2_det {c D r α₁ α₂ k : ℝ} (hr : 0 ≤ r)
    (hcirc : α₁ ^ 2 + α₂ ^ 2 = r ^ 2) (lam : ℂ) (N : ℕ) :
    (truncatedTridiagMatrix c D α₁ α₂ k lam N).det =
      (truncatedTridiagMatrix c D r 0 k lam N).det := by
  obtain ⟨ψ, rfl, rfl⟩ := polar_circle_coords hr hcirc
  exact truncatedTridiagMatrix_rot_det c D r ψ k lam N

private lemma deriv_comp_neg_complex (f : ℝ → ℂ) (θ : ℝ) :
    deriv (fun ϑ ↦ f (-ϑ)) θ = -deriv f (-θ) := by
  by_cases hg : DifferentiableAt ℝ f (-θ)
  · have hd := HasDerivAt.scomp θ hg.hasDerivAt (hasDerivAt_neg θ)
    simpa [Function.comp_def] using hd.deriv
  · have hneg : ¬ DifferentiableAt ℝ (fun ϑ ↦ f (-ϑ)) θ := by
      intro h
      have hback : DifferentiableAt ℝ (fun s ↦ f (-(-s))) (-θ) :=
        DifferentiableAt.comp (x := -θ) (g := fun ϑ ↦ f (-ϑ)) (f := fun s : ℝ ↦ -s)
          (by simpa using h) (hasDerivAt_neg (-θ)).differentiableAt
      have heq : (fun s : ℝ ↦ f (-(-s))) = f := funext fun s ↦ by simp
      rw [heq] at hback
      exact hg hback
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hneg, neg_zero]

private lemma deriv_neg_fun (g : ℝ → ℂ) (θ : ℝ) :
    deriv (fun ϑ ↦ -g ϑ) θ = -deriv g θ := by
  by_cases hg : DifferentiableAt ℝ g θ
  · exact hg.hasDerivAt.neg.deriv
  · have hng : ¬ DifferentiableAt ℝ (fun ϑ ↦ -g ϑ) θ := by
      intro h
      have hback : DifferentiableAt ℝ (fun ϑ ↦ -(-g ϑ)) θ := h.neg
      have heq : (fun ϑ ↦ -(-g ϑ)) = g := funext fun ϑ ↦ neg_neg _
      rw [heq] at hback
      exact hg hback
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, neg_zero]

/-- Reflection symmetry `k ↦ -k`, `θ ↦ -θ`, `α₂ ↦ -α₂` of the tilted generator `tiltedGenerator`. -/
theorem tiltedGenerator_neg_k_symm (c D α₁ α₂ k : ℝ) (f : ℝ → ℂ) (θ : ℝ) :
    tiltedGenerator c D α₁ α₂ (-k) (fun ϑ ↦ f (-ϑ)) θ =
      tiltedGenerator c D α₁ (-α₂) k f (-θ) := by
  have hd1 : deriv (fun ϑ ↦ f (-ϑ)) θ = -deriv f (-θ) := deriv_comp_neg_complex f θ
  have hd2 : deriv (deriv (fun ϑ ↦ f (-ϑ))) θ = deriv (deriv f) (-θ) := by
    rw [show deriv (fun ϑ ↦ f (-ϑ)) = fun ϑ ↦ -deriv f (-ϑ) from
      funext fun ϑ ↦ deriv_comp_neg_complex f ϑ,
      deriv_neg_fun, deriv_comp_neg_complex (deriv f) θ, neg_neg]
  rw [tiltedGenerator_apply, tiltedGenerator_apply, hd1, hd2, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma tiltedGenerator_neg_k_imp (c D r k : ℝ) (lam : ℂ)
    (h : ∃ g : ℝ → ℂ, ContDiff ℝ 2 g ∧ Function.Periodic g (2 * π) ∧
      BddAbove (Set.range (‖g ·‖)) ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, tiltedGenerator c D r 0 (-k) g θ = lam * g θ) :
    ∃ f : ℝ → ℂ, ContDiff ℝ 2 f ∧ Function.Periodic f (2 * π) ∧
      BddAbove (Set.range (‖f ·‖)) ∧ (∃ θ, f θ ≠ 0) ∧
      ∀ θ, tiltedGenerator c D r 0 k f θ = lam * f θ := by
  rcases h with ⟨g, hcd, hper, hbdd, ⟨θ₀, hne⟩, heig⟩
  refine ⟨fun ϑ ↦ g (-ϑ), hcd.comp contDiff_neg, fun ϑ ↦ ?_, ?_, ⟨-θ₀, ?_⟩, fun θ ↦ ?_⟩
  · have hp := hper (-(ϑ + 2 * π))
    rw [show -(ϑ + 2 * π) + 2 * π = -ϑ by ring] at hp
    exact hp.symm
  · obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨ϑ, rfl⟩; exact hM ⟨-ϑ, rfl⟩⟩
  · simpa using hne
  · have hsym := tiltedGenerator_neg_k_symm c D r 0 (-k) g θ
    rw [neg_neg, neg_zero] at hsym
    rw [hsym, heig (-θ)]

/-- Eigenvalue and `C²` bounded periodic eigenfunction symmetry under `k ↦ -k` when `α₂ = 0`. -/
theorem tiltedGenerator_neg_k_eigenvalue_iff (c D r k : ℝ) (lam : ℂ) :
    (∃ g : ℝ → ℂ, ContDiff ℝ 2 g ∧ Function.Periodic g (2 * π) ∧
        BddAbove (Set.range (‖g ·‖)) ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, tiltedGenerator c D r 0 (-k) g θ = lam * g θ) ↔
      (∃ f : ℝ → ℂ, ContDiff ℝ 2 f ∧ Function.Periodic f (2 * π) ∧
        BddAbove (Set.range (‖f ·‖)) ∧ (∃ θ, f θ ≠ 0) ∧
        ∀ θ, tiltedGenerator c D r 0 k f θ = lam * f θ) :=
  ⟨tiltedGenerator_neg_k_imp c D r k lam, fun h ↦
    tiltedGenerator_neg_k_imp c D r (-k) lam (by simpa using h)⟩

/-- Rotational shift of the adiabatic SDE: if `θ` solves `IsAdiabaticProcess` at
`(r cos ψ, r sin ψ)`, then `θ_rot t ω := θ t ω - ψ` solves `IsAdiabaticProcess` at `(r, 0)`
with identical `currentObservable`. -/
theorem isAdiabaticProcess_rot_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D r ψ : ℝ}
    (h : IsAdiabaticProcess P W θ c D (r * Real.cos ψ) (r * Real.sin ψ)) :
    IsAdiabaticProcess P W (fun t ω ↦ θ t ω - ψ) c D r 0 ∧
      ∀ ω t, currentObservable (fun s ↦ θ s ω - ψ) t = currentObservable (fun s ↦ θ s ω) t := by
  obtain ⟨hD, hW, hmeas, hcont, hindep, hSDE⟩ :=
    (isAdiabaticProcess_iff P W θ c D (r * Real.cos ψ) (r * Real.sin ψ)).mp h
  refine ⟨(isAdiabaticProcess_iff P W (fun t ω ↦ θ t ω - ψ) c D r 0).mpr
      ⟨hD, hW, fun t ht ↦ (hmeas t ht).sub_const ψ,
        hcont.mono fun ω hω ↦ hω.sub continuous_const,
        fun s t ↦ (hindep s t).comp (measurable_id.sub_const ψ) measurable_id, ?_⟩,
    fun ω t ↦ by simp [currentObservable_apply]⟩
  filter_upwards [hSDE] with ω hω t ht
  rw [hω t ht]
  have hint :
      (∫ s in (0 : ℝ)..t, 2 * c * ((r * Real.sin ψ) * Real.cos (θ s ω) -
        (r * Real.cos ψ) * Real.sin (θ s ω))) =
      ∫ s in (0 : ℝ)..t, 2 * c * (0 * Real.cos (θ s ω - ψ) - r * Real.sin (θ s ω - ψ)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Real.sin_sub]
    ring
  rw [hint]
  ring

/-- Equivalence of `IsAdiabaticProcess` under `O(2)` phase shift `θ ↦ θ - ψ`. -/
theorem isAdiabaticProcess_rot_shift_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (θ : ℝ → Ω → ℝ) (c D r ψ : ℝ) :
    IsAdiabaticProcess P W θ c D (r * Real.cos ψ) (r * Real.sin ψ) ↔
      IsAdiabaticProcess P W (fun t ω ↦ θ t ω - ψ) c D r 0 := by
  refine ⟨fun h ↦ (isAdiabaticProcess_rot_shift h).1, fun h ↦ ?_⟩
  obtain ⟨hD, hW, hmeas, hcont, hindep, hSDE⟩ :=
    (isAdiabaticProcess_iff P W (fun t ω ↦ θ t ω - ψ) c D r 0).mp h
  refine (isAdiabaticProcess_iff P W θ c D (r * Real.cos ψ) (r * Real.sin ψ)).mpr
    ⟨hD, hW, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [show θ t = fun ω ↦ (θ t ω - ψ) + ψ from funext fun ω ↦ by ring]
    exact (hmeas t ht).add_const ψ
  · filter_upwards [hcont] with ω hω
    rw [show (fun t ↦ θ t ω) = fun t ↦ (θ t ω - ψ) + ψ from funext fun t ↦ by ring]
    exact hω.add continuous_const
  · intro s t
    rw [show θ 0 = (fun x ↦ x + ψ) ∘ fun ω ↦ θ 0 ω - ψ from funext fun ω ↦ by simp,
      show (fun ω ↦ W t ω - W s ω) = id ∘ fun ω ↦ W t ω - W s ω from rfl]
    exact (hindep s t).comp (measurable_id.add_const ψ) measurable_id
  · filter_upwards [hSDE] with ω hω t ht
    have h1 := hω t ht
    have hint :
        (∫ s in (0 : ℝ)..t, 2 * c * (0 * Real.cos (θ s ω - ψ) - r * Real.sin (θ s ω - ψ))) =
        ∫ s in (0 : ℝ)..t, 2 * c * ((r * Real.sin ψ) * Real.cos (θ s ω) -
          (r * Real.cos ψ) * Real.sin (θ s ω)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Real.sin_sub]
      ring
    rw [hint] at h1
    linarith

/-- For any `(α₁, α₂)` on the circle `α₁² + α₂² = r²` (`0 ≤ r`), there exists `ψ` such that
`θ t ω - ψ` solves the reduced `(r, 0)` adiabatic SDE with identical `currentObservable`. -/
theorem isAdiabaticProcess_o2_reduction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {θ : ℝ → Ω → ℝ} {c D r α₁ α₂ : ℝ}
    (hr : 0 ≤ r) (hcirc : α₁ ^ 2 + α₂ ^ 2 = r ^ 2)
    (h : IsAdiabaticProcess P W θ c D α₁ α₂) :
    ∃ ψ : ℝ, IsAdiabaticProcess P W (fun t ω ↦ θ t ω - ψ) c D r 0 ∧
      ∀ ω t, currentObservable (fun s ↦ θ s ω - ψ) t = currentObservable (fun s ↦ θ s ω) t := by
  obtain ⟨ψ, rfl, rfl⟩ := polar_circle_coords hr hcirc
  exact ⟨ψ, isAdiabaticProcess_rot_shift h⟩

end Papers.arxiv_2406_15561
