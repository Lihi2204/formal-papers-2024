module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19018.SeriesCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergent Infinite-Series PDE Solutions

Formalization of the convergent infinite-series counterparts (`∑' i, ...`) of the general
separated modal-sum solutions to the homogeneous and non-homogeneous bilayer
convection-diffusion-reaction-source PDE systems in Sections 3 and 6 of Guillermo Federico
Umbricht, Diana Rubio, and Domingo Alberto Tarzia, *Bilayer one-dimensional
Convection-Diffusion-Reaction-Source problem. Analytical and numerical solution*,
`arXiv:2410.19018v1` (DOI: `10.1016/j.ijthermalsci.2024.109471`), under standard Lean axioms.

## Main declarations

- `PhysicalParams.hasSummableSpatialModes_of_abs_le`: comparison principle for
  `HasSummableSpatialModes`.
- `PhysicalParams.homogeneous_series_isAdvRemovedSolution`,
  `PhysicalParams.homogeneous_series_isDimensionlessSolution`,
  `PhysicalParams.homogeneous_series_isDimensionalSolution`: classical PDE satisfaction of
  convergent homogeneous modal series (`\eqref{SepVar1}`, `\eqref{Sol}`).
- `PhysicalParams.consistency_zero_resistance_homogeneous_series_solution`: zero-resistance
  continuous-interface reduction for convergent homogeneous series (`\eqref{Sol2}`,
  `\eqref{Aux1bis2}`).
- `PhysicalParams.nonhomogeneous_series_isAdvRemovedSolution`,
  `PhysicalParams.nonhomogeneous_series_isAdvRemovedSolution_of_bounds`,
  `PhysicalParams.nonhomogeneous_series_isDimensionlessSolution`,
  `PhysicalParams.nonhomogeneous_series_isDimensionalSolution`: classical PDE satisfaction of
  convergent non-homogeneous modal series (`\eqref{SolNoHomegeneo2}`, `\eqref{Fuenteenserie}`,
  `\eqref{solEDO}`).
- `PhysicalParams.initialCoeffK_tsum_series`,
  `PhysicalParams.jointSourceCoeff_tsum_series`,
  `PhysicalParams.nonhomogeneous_joint_projection_series_isAdvRemovedSolution`: weighted bilayer
  Fourier projection recovery and full infinite-series PDE satisfaction (`\eqref{CI}`).

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 3 (`\eqref{SepVar1}`, `\eqref{Sol}`, `\eqref{SolNoHomegeneo2}`,
    `\eqref{Fuenteenserie}`, `\eqref{solEDO}`, `\eqref{CI}`, lines 410--559): infinite-series
    PDE solution theorems.
  - Section 6 (`\eqref{Sol2}`, `\eqref{Aux1bis2}`, lines 823--896):
    `consistency_zero_resistance_homogeneous_series_solution`.
-/

namespace Papers.arxiv_2410_19018

public section

namespace PhysicalParams

/-! ### Comparison Helper and Homogeneous Infinite-Series PDE Solutions -/

/-- Comparison principle for `HasSummableSpatialModes`: if `|c' i| ≤ |c i|` for every mode `i`,
then uniform spatial `C²` M-test convergence with weights `c` transfers to `c'`. -/
theorem hasSummableSpatialModes_of_abs_le {ι : Type*} {a b : ℝ} {f : ι → ℝ → ℝ}
    {c c' : ι → ℝ} (hle : ∀ i, |c' i| ≤ |c i|) (hsm : HasSummableSpatialModes a b f c) :
    HasSummableSpatialModes a b f c' := by
  rcases hsm with ⟨⟨u₀, hu₀, h0⟩, ⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
  have hmul : ∀ i z, |c' i * z| ≤ |c i * z| := fun i z ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hle i) (abs_nonneg z)
  exact ⟨⟨u₀, hu₀, fun i y hy ↦ (hmul i _).trans (h0 i y hy)⟩,
    ⟨u₁, hu₁, fun i y hy ↦ (hmul i _).trans (h1 i y hy)⟩,
    ⟨u₂, hu₂, fun i y hy ↦ (hmul i _).trans (h2 i y hy)⟩⟩

/-- **Section 3 & 6 Homogeneous Infinite-Series PDE Solution (`\eqref{SepVar1}`, `\eqref{Sol}`,
`\eqref{Sol2}`)**:
For any countable or arbitrary family of Sturm-Liouville eigenpairs `(lam i, f₁ i, f₂ i)` satisfying
uniform spatial `C²` M-test convergence with initial weights `K`, the convergent homogeneous modal
series solves `IsAdvRemovedSolution 0 0`. -/
theorem homogeneous_series_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hs₁ : HasSummableSpatialModes 0 p.lBar f₁ K)
    (hs₂ : HasSummableSpatialModes p.lBar 1 f₂ K) :
    p.IsAdvRemovedSolution 0 0
      (fun y ↦ ∑' i, K i * f₁ i y)
      (fun y ↦ ∑' i, K i * f₂ i y)
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y)
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y) := by
  let g : ι → ℝ → ℝ := fun i τ ↦ K i * Real.exp (-lam i ^ 2 * τ)
  have hgd : ∀ i, ∀ τ > 0, HasDerivAt (g i) (-lam i ^ 2 * g i τ + 0) τ := by
    intro i τ _
    have hexp : HasDerivAt (fun t ↦ Real.exp (-lam i ^ 2 * t))
        (Real.exp (-lam i ^ 2 * τ) * (-lam i ^ 2)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-lam i ^ 2)).exp
    convert hexp.const_mul (K i) using 1
    dsimp only [g]
    ring
  have hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * f₁ i y) := fun y hy ↦ by
    rcases hs₁.1 with ⟨u₀, hu₀, h0⟩
    exact .of_norm_bounded hu₀ fun i ↦ by simpa [Real.norm_eq_abs] using h0 i y hy
  have hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * f₂ i y) := fun y hy ↦ by
    rcases hs₂.1 with ⟨u₀, hu₀, h0⟩
    exact .of_norm_bounded hu₀ fun i ↦ by simpa [Real.norm_eq_abs] using h0 i y hy
  have hsol := p.isAdvRemovedSolution_series lam f₁ f₂ g g 0 K
    (fun _ ↦ continuousOn_const) heig (fun _ _ ↦ rfl) hgd hgd
    (fun i ↦ by simp [g]) (fun i ↦ by simp [g]) hk₁ hk₂
    (fun τ hτ ↦ hasSummableSpatialModes_exp_decay 0 p.lBar f₁ lam K (le_of_lt hτ) hs₁)
    (fun τ hτ ↦ hasSummableSpatialModes_exp_decay p.lBar 1 f₂ lam K (le_of_lt hτ) hs₂)
    (by simpa only [Pi.zero_apply, add_zero] using
      hasSummableTimeModes_exp_decay 0 p.lBar f₁ lam K hs₁)
    (by simpa only [Pi.zero_apply, add_zero] using
      hasSummableTimeModes_exp_decay p.lBar 1 f₂ lam K hs₂)
  simpa only [g, Pi.zero_apply, zero_mul, tsum_zero,
    show (fun _ _ : ℝ ↦ (0 : ℝ)) = 0 from rfl] using hsol

/-- **Homogeneous Infinite-Series Dimensionless PDE Solution (`\eqref{Def_w}`, `\eqref{Sol}`)**:
Pullback of `homogeneous_series_isAdvRemovedSolution` via `isDimensionlessSolution_of_advRemoved`
yielding a classical solution to `IsDimensionlessSolution 0 0`. -/
theorem homogeneous_series_isDimensionlessSolution {ι : Type*} (p : PhysicalParams)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hs₁ : HasSummableSpatialModes 0 p.lBar f₁ K)
    (hs₂ : HasSummableSpatialModes p.lBar 1 f₂ K) :
    p.IsDimensionlessSolution 0 0
      (fun y ↦ Real.exp (p.chi1 * y) * ∑' i, K i * f₁ i y)
      (fun y ↦ Real.exp (p.chi2 * y) * ∑' i, K i * f₂ i y)
      (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y))
      (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y)) := by
  have h := isDimensionlessSolution_of_advRemoved p 0 0 _ _ _ _
    (p.homogeneous_series_isAdvRemovedSolution lam f₁ f₂ K heig hs₁ hs₂)
  simpa only [show ∀ c : ℝ, thetaOfAdvRemoved c 0 = 0 from
    fun c ↦ funext₂ fun _ _ ↦ by simp [thetaOfAdvRemoved_def]] using h

/-- **Homogeneous Infinite-Series Dimensional PDE Solution (`\eqref{Aux0}`, `\eqref{Def_w}`,
`\eqref{Sol}`)**:
Pullback of `homogeneous_series_isAdvRemovedSolution` via `isDimensionalSolution_of_advRemoved`
yielding a classical solution to `IsDimensionalSolution 0 0`. -/
theorem homogeneous_series_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hs₁ : HasSummableSpatialModes 0 p.lBar f₁ K)
    (hs₂ : HasSummableSpatialModes p.lBar 1 f₂ K) :
    p.IsDimensionalSolution 0 0
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * ∑' i, K i * f₁ i (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * ∑' i, K i * f₂ i (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y))) := by
  have h := isDimensionalSolution_of_advRemoved p 0 0 _ _ _ _
    (p.homogeneous_series_isAdvRemovedSolution lam f₁ f₂ K heig hs₁ hs₂)
  simpa only [show ∀ c : ℝ, (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) *
      thetaOfAdvRemoved c 0 (p.yOfX x) (p.tauOfT t)) = 0 from
    fun c ↦ funext₂ fun _ _ ↦ by simp [thetaOfAdvRemoved_def]] using h

/-- **Section 6 Zero-Resistance Homogeneous Infinite-Series Dimensional Solution (`\eqref{Sol2}`,
`\eqref{Aux1bis2}`)**:
When `s₁ = s₂ = 0` and `p.R = 0`, the dimensional infinite-series solution satisfies
`IsDimensionalSolution 0 0` and exhibits continuous interface temperature `T₂(l, t) = T₁(l, t)`. -/
theorem consistency_zero_resistance_homogeneous_series_solution {ι : Type*} (p : PhysicalParams)
    (hR : p.R = 0) (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hs₁ : HasSummableSpatialModes 0 p.lBar f₁ K)
    (hs₂ : HasSummableSpatialModes p.lBar 1 f₂ K) :
    let T₁ := p.tempOfTheta (thetaOfAdvRemoved p.chi1
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y))
    let T₂ := p.tempOfTheta (thetaOfAdvRemoved p.chi2
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y))
    p.IsDimensionalSolution 0 0
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * ∑' i, K i * f₁ i (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * ∑' i, K i * f₂ i (p.yOfX x)))
      T₁ T₂ ∧
      ∀ t > 0, T₂ p.l t = T₁ p.l t := by
  have hsol := p.homogeneous_series_isDimensionalSolution lam f₁ f₂ K heig hs₁ hs₂
  refine ⟨hsol, fun t ht ↦ ?_⟩
  have hjump := ((isDimensionalSolution_def p 0 0 _ _ _ _).mp hsol).2.2.2.2.2.2.1 t ht
  rw [hR, zero_mul, add_zero] at hjump
  exact hjump

/-! ### Non-Homogeneous Infinite-Series PDE Solutions (`\eqref{SolNoHomegeneo2}`,
  `\eqref{solEDO}`) -/

/-- **Section 3 Non-Homogeneous Infinite-Series PDE Solution (`\eqref{SolNoHomegeneo2}`,
`\eqref{solEDO}`)**:
For continuous modal source amplitudes `S i` and compatible spatial frequencies
`lam i ^ 2 + ψ₁ = \bar{\alpha} \omega₁ i ^ 2`, `lam i ^ 2 + ψ₂ = \omega₂ i ^ 2`, under uniform
spatial `C²` and temporal `C¹` M-test convergence, the convergent infinite series formed with
`modalCoeffA` and `modalCoeffB` solves `IsAdvRemovedSolution`. -/
theorem nonhomogeneous_series_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i, Continuous (S i))
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hω₁ : ∀ i, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i, lam i ^ 2 + p.psi2 = ω₂ i ^ 2)
    (hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * f₁ i y))
    (hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * f₂ i y))
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar f₁
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 f₂
      (fun i ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ + S i τ) f₁)
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ + S i τ) f₂) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑' i, S i τ * f₁ i y)
      (fun y τ ↦ ∑' i, S i τ * f₂ i y)
      (fun y ↦ ∑' i, K i * f₁ i y)
      (fun y ↦ ∑' i, K i * f₂ i y)
      (fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y)
      (fun y τ ↦ ∑' i, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y) := by
  refine p.isAdvRemovedSolution_series lam f₁ f₂
    (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ)
    (fun i τ ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ)
    S K (fun i ↦ (hS i).continuousOn) heig ?_ ?_ ?_ (fun i ↦ modalCoeffA_zero _ _ _ _ _)
    (fun i ↦ modalCoeffB_zero _ _ _ _) hk₁ hk₂ hs₁ hs₂ ht₁ ht₂
  · intro i τ
    have he1 : p.psi1 - p.alphaBar * ω₁ i ^ 2 = -lam i ^ 2 := by linarith [hω₁ i]
    have he2 : p.psi2 - ω₂ i ^ 2 = -lam i ^ 2 := by linarith [hω₂ i]
    have he1' : p.alphaBar * ω₁ i ^ 2 - p.psi1 = lam i ^ 2 := by linarith [hω₁ i]
    have he2' : ω₂ i ^ 2 - p.psi2 = lam i ^ 2 := by linarith [hω₂ i]
    simp only [modalCoeffA_def, modalCoeffB_def, he1, he2, he1', he2']
  · intro i τ _
    have he1 : p.psi1 - p.alphaBar * ω₁ i ^ 2 = -lam i ^ 2 := by linarith [hω₁ i]
    simpa only [he1] using modalCoeffA_hasDerivAt p.psi1 p.alphaBar (ω₁ i) (K i) (hS i) τ
  · intro i τ _
    have he2 : p.psi2 - ω₂ i ^ 2 = -lam i ^ 2 := by linarith [hω₂ i]
    simpa only [he2] using modalCoeffB_hasDerivAt p.psi2 (ω₂ i) (K i) (hS i) τ

/-- **Weierstrass M-Test Sufficiency for Non-Homogeneous Infinite-Series Solutions**:
Derives the spatial and temporal M-test convergence hypotheses of
`nonhomogeneous_series_isAdvRemovedSolution` from uniform source bounds `|S i s| ≤ M_S i`,
positive squared eigenvalues `0 < lam i ^ 2`, spatial modes for `|K i| + M_S i / lam i ^ 2`,
and summable time-derivative bounds `((lam i ^ 2 * |K i| + 2 * M_S i) * M₁ i)` / `M₂ i`. -/
theorem nonhomogeneous_series_isAdvRemovedSolution_of_bounds {ι : Type*} (p : PhysicalParams)
    (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (M_S M₁ M₂ : ι → ℝ)
    (hS : ∀ i, Continuous (S i))
    (hS_bound : ∀ i s, |S i s| ≤ M_S i)
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hlam : ∀ i, 0 < lam i ^ 2)
    (hω₁ : ∀ i, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i, lam i ^ 2 + p.psi2 = ω₂ i ^ 2)
    (hsm₁ : HasSummableSpatialModes 0 p.lBar f₁ (fun i ↦ |K i| + M_S i / lam i ^ 2))
    (hsm₂ : HasSummableSpatialModes p.lBar 1 f₂ (fun i ↦ |K i| + M_S i / lam i ^ 2))
    (hf₁ : ∀ i, ∀ y ∈ Set.Ioo 0 p.lBar, |f₁ i y| ≤ M₁ i)
    (hf₂ : ∀ i, ∀ y ∈ Set.Ioo p.lBar 1, |f₂ i y| ≤ M₂ i)
    (hdt₁ : Summable (fun i ↦ (lam i ^ 2 * |K i| + 2 * M_S i) * M₁ i))
    (hdt₂ : Summable (fun i ↦ (lam i ^ 2 * |K i| + 2 * M_S i) * M₂ i)) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑' i, S i τ * f₁ i y)
      (fun y τ ↦ ∑' i, S i τ * f₂ i y)
      (fun y ↦ ∑' i, K i * f₁ i y)
      (fun y ↦ ∑' i, K i * f₂ i y)
      (fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y)
      (fun y τ ↦ ∑' i, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y) := by
  have hM_nonneg : ∀ i, 0 ≤ M_S i := fun i ↦ (abs_nonneg (S i 0)).trans (hS_bound i 0)
  have hC_nonneg : ∀ i, 0 ≤ |K i| + M_S i / lam i ^ 2 := fun i ↦
    add_nonneg (abs_nonneg _) (div_nonneg (hM_nonneg i) (le_of_lt (hlam i)))
  have hA_le : ∀ i, ∀ τ ≥ (0 : ℝ),
      |modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ| ≤ |K i| + M_S i / lam i ^ 2 :=
    fun i τ hτ ↦ modalCoeffA_abs_le_of_bound p.psi1 p.alphaBar (ω₁ i) (K i) (hlam i) (hω₁ i)
      (hS i) (hS_bound i) hτ
  have hB_le : ∀ i, ∀ τ ≥ (0 : ℝ),
      |modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ| ≤ |K i| + M_S i / lam i ^ 2 :=
    fun i τ hτ ↦ modalCoeffB_abs_le_of_bound p.psi2 (ω₂ i) (K i) (hlam i) (hω₂ i)
      (hS i) (hS_bound i) hτ
  have hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar f₁
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ) := fun τ hτ ↦
    hasSummableSpatialModes_of_abs_le
      (fun i ↦ (hA_le i τ (le_of_lt hτ)).trans_eq (abs_of_nonneg (hC_nonneg i)).symm) hsm₁
  have hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 f₂
      (fun i ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ) := fun τ hτ ↦
    hasSummableSpatialModes_of_abs_le
      (fun i ↦ (hB_le i τ (le_of_lt hτ)).trans_eq (abs_of_nonneg (hC_nonneg i)).symm) hsm₂
  have hM₁_nn : ∀ i, 0 ≤ M₁ i := fun i ↦
    (abs_nonneg _).trans (hf₁ i (p.lBar / 2) ⟨half_pos p.lBar_pos, half_lt_self p.lBar_pos⟩)
  have hM₂_nn : ∀ i, 0 ≤ M₂ i := fun i ↦
    (abs_nonneg _).trans (hf₂ i ((p.lBar + 1) / 2)
      ⟨by linarith [p.lBar_lt_one], by linarith [p.lBar_lt_one]⟩)
  have hA'_le : ∀ i, ∀ τ ≥ (0 : ℝ),
      |-lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ + S i τ| ≤
        lam i ^ 2 * |K i| + 2 * M_S i := fun i τ hτ ↦ by
    calc |-lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ + S i τ|
      _ ≤ |-lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ| + |S i τ| :=
          abs_add_le _ _
      _ = lam i ^ 2 * |modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ| + |S i τ| := by
          rw [abs_mul, abs_neg, abs_of_pos (hlam i)]
      _ ≤ lam i ^ 2 * (|K i| + M_S i / lam i ^ 2) + M_S i :=
          add_le_add (mul_le_mul_of_nonneg_left (hA_le i τ hτ) (le_of_lt (hlam i)))
            (hS_bound i τ)
      _ = lam i ^ 2 * |K i| + 2 * M_S i := by
          rw [mul_add, mul_div_cancel₀ _ (ne_of_gt (hlam i))]; ring
  have hB'_le : ∀ i, ∀ τ ≥ (0 : ℝ),
      |-lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ + S i τ| ≤
        lam i ^ 2 * |K i| + 2 * M_S i := fun i τ hτ ↦ by
    calc |-lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ + S i τ|
      _ ≤ |-lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ| + |S i τ| :=
          abs_add_le _ _
      _ = lam i ^ 2 * |modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ| + |S i τ| := by
          rw [abs_mul, abs_neg, abs_of_pos (hlam i)]
      _ ≤ lam i ^ 2 * (|K i| + M_S i / lam i ^ 2) + M_S i :=
          add_le_add (mul_le_mul_of_nonneg_left (hB_le i τ hτ) (le_of_lt (hlam i)))
            (hS_bound i τ)
      _ = lam i ^ 2 * |K i| + 2 * M_S i := by
          rw [mul_add, mul_div_cancel₀ _ (ne_of_gt (hlam i))]; ring
  have htm₁_part2 := hasSummableTimeModes_of_mode_bound 0 p.lBar (fun _ _ ↦ 0)
    (fun i τ ↦ -lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ + S i τ) f₁ M₁
    hf₁ fun τ₀ hτ₀ ↦
      ⟨⟨0, summable_zero, fun i _ _ ↦ by simp⟩,
        ⟨_, hdt₁, fun i τ hτ ↦
          mul_le_mul_of_nonneg_right (hA'_le i τ (le_trans (le_of_lt hτ₀) hτ)) (hM₁_nn i)⟩⟩
  have htm₂_part2 := hasSummableTimeModes_of_mode_bound p.lBar 1 (fun _ _ ↦ 0)
    (fun i τ ↦ -lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ + S i τ) f₂ M₂
    hf₂ fun τ₀ hτ₀ ↦
      ⟨⟨0, summable_zero, fun i _ _ ↦ by simp⟩,
        ⟨_, hdt₂, fun i τ hτ ↦
          mul_le_mul_of_nonneg_right (hB'_le i τ (le_trans (le_of_lt hτ₀) hτ)) (hM₂_nn i)⟩⟩
  have ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ + S i τ) f₁ := by
    intro τ₀ hτ₀
    rcases hsm₁.1 with ⟨u₀, hu₀, h0⟩
    refine ⟨⟨u₀, hu₀, fun i τ hτ y hy ↦ ?_⟩, (htm₁_part2 τ₀ hτ₀).2⟩
    have hτ_nn : 0 ≤ τ := le_trans (le_of_lt hτ₀) hτ
    calc |modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y|
      _ = |modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ| * |f₁ i y| := abs_mul _ _
      _ ≤ (|K i| + M_S i / lam i ^ 2) * |f₁ i y| :=
          mul_le_mul_of_nonneg_right (hA_le i τ hτ_nn) (abs_nonneg _)
      _ = |(|K i| + M_S i / lam i ^ 2) * f₁ i y| := by
          rw [abs_mul, abs_of_nonneg (hC_nonneg i)]
      _ ≤ u₀ i := h0 i y (Set.Ioo_subset_Icc_self hy)
  have ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ + S i τ) f₂ := by
    intro τ₀ hτ₀
    rcases hsm₂.1 with ⟨u₀, hu₀, h0⟩
    refine ⟨⟨u₀, hu₀, fun i τ hτ y hy ↦ ?_⟩, (htm₂_part2 τ₀ hτ₀).2⟩
    have hτ_nn : 0 ≤ τ := le_trans (le_of_lt hτ₀) hτ
    calc |modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y|
      _ = |modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ| * |f₂ i y| := abs_mul _ _
      _ ≤ (|K i| + M_S i / lam i ^ 2) * |f₂ i y| :=
          mul_le_mul_of_nonneg_right (hB_le i τ hτ_nn) (abs_nonneg _)
      _ = |(|K i| + M_S i / lam i ^ 2) * f₂ i y| := by
          rw [abs_mul, abs_of_nonneg (hC_nonneg i)]
      _ ≤ u₀ i := h0 i y (Set.Ioo_subset_Icc_self hy)
  have hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * f₁ i y) := fun y hy ↦ by
    rcases hsm₁.1 with ⟨u₀, hu₀, h0⟩
    refine .of_norm_bounded hu₀ fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |K i| * |f₁ i y|
      _ ≤ (|K i| + M_S i / lam i ^ 2) * |f₁ i y| :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (div_nonneg (hM_nonneg i) (le_of_lt (hlam i)))) (abs_nonneg _)
      _ = |(|K i| + M_S i / lam i ^ 2) * f₁ i y| := by
          rw [abs_mul, abs_of_nonneg (hC_nonneg i)]
      _ ≤ u₀ i := h0 i y hy
  have hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * f₂ i y) := fun y hy ↦ by
    rcases hsm₂.1 with ⟨u₀, hu₀, h0⟩
    refine .of_norm_bounded hu₀ fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |K i| * |f₂ i y|
      _ ≤ (|K i| + M_S i / lam i ^ 2) * |f₂ i y| :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (div_nonneg (hM_nonneg i) (le_of_lt (hlam i)))) (abs_nonneg _)
      _ = |(|K i| + M_S i / lam i ^ 2) * f₂ i y| := by
          rw [abs_mul, abs_of_nonneg (hC_nonneg i)]
      _ ≤ u₀ i := h0 i y hy
  exact p.nonhomogeneous_series_isAdvRemovedSolution lam ω₁ ω₂ f₁ f₂ K S hS heig hω₁ hω₂
    hk₁ hk₂ hs₁ hs₂ ht₁ ht₂

/-- **Non-Homogeneous Infinite-Series Dimensionless PDE Solution (`\eqref{Def_w}`,
`\eqref{SolNoHomegeneo2}`)**:
Pullback of `nonhomogeneous_series_isAdvRemovedSolution` via `isDimensionlessSolution_of_advRemoved`
yielding a classical solution to `IsDimensionlessSolution`. -/
theorem nonhomogeneous_series_isDimensionlessSolution {ι : Type*} (p : PhysicalParams)
    (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i, Continuous (S i))
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hω₁ : ∀ i, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i, lam i ^ 2 + p.psi2 = ω₂ i ^ 2)
    (hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * f₁ i y))
    (hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * f₂ i y))
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar f₁
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 f₂
      (fun i ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ + S i τ) f₁)
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ + S i τ) f₂) :
    p.IsDimensionlessSolution
      (thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑' i, S i τ * f₁ i y))
      (thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑' i, S i τ * f₂ i y))
      (fun y ↦ Real.exp (p.chi1 * y) * ∑' i, K i * f₁ i y)
      (fun y ↦ Real.exp (p.chi2 * y) * ∑' i, K i * f₂ i y)
      (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y))
      (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑' i, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y)) :=
  isDimensionlessSolution_of_advRemoved p _ _ _ _ _ _
    (p.nonhomogeneous_series_isAdvRemovedSolution lam ω₁ ω₂ f₁ f₂ K S hS heig hω₁ hω₂
      hk₁ hk₂ hs₁ hs₂ ht₁ ht₂)

/-- **Non-Homogeneous Infinite-Series Dimensional PDE Solution (`\eqref{Aux0}`,
`\eqref{SolNoHomegeneo2}`)**:
Pullback of `nonhomogeneous_series_isAdvRemovedSolution` via `isDimensionalSolution_of_advRemoved`
yielding a classical solution to `IsDimensionalSolution`. -/
theorem nonhomogeneous_series_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i, Continuous (S i))
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hω₁ : ∀ i, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i, lam i ^ 2 + p.psi2 = ω₂ i ^ 2)
    (hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * f₁ i y))
    (hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * f₂ i y))
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar f₁
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 f₂
      (fun i ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ + S i τ) f₁)
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ + S i τ) f₂) :
    let sBar₁ := thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑' i, S i τ * f₁ i y)
    let sBar₂ := thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑' i, S i τ * f₂ i y)
    p.IsDimensionalSolution
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₁ (p.yOfX x) (p.tauOfT t))
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₂ (p.yOfX x) (p.tauOfT t))
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * ∑' i, K i * f₁ i (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * ∑' i, K i * f₂ i (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑' i, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y))) :=
  isDimensionalSolution_of_advRemoved p _ _ _ _ _ _
    (p.nonhomogeneous_series_isAdvRemovedSolution lam ω₁ ω₂ f₁ f₂ K S hS heig hω₁ hω₂
      hk₁ hk₂ hs₁ hs₂ ht₁ ht₂)

/-! ### Infinite-Series Weighted Fourier Projections and Joint-Projection Solution -/

/-- **Initial Fourier Coefficient Recovery for Infinite Series (`\eqref{CI}`)**:
For a countable orthogonal family of Sturm-Liouville eigenpairs `(lam i, f₁ i, f₂ i)` with pairwise
distinct `lam i ^ 2`, projecting the uniformly dominated series
`Θ₁₀ = ∑' i, c i * f₁ i` and `Θ₂₀ = ∑' i, c i * f₂ i` via `initialCoeffK` recovers `c k` for
every `k` with nonzero weighted norm squared. -/
theorem initialCoeffK_tsum_series {ι : Type*} [Countable ι] (p : PhysicalParams)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (c : ι → ℝ)
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hdist : ∀ i j, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    {k : ι} (hnorm : p.bilayerNormSq (f₁ k) (f₂ k) ≠ 0)
    (hb1 : ∃ w₁ : ι → ℝ, Summable w₁ ∧ ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |c i * f₁ i y| ≤ w₁ i)
    (hb2 : ∃ w₂ : ι → ℝ, Summable w₂ ∧ ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |c i * f₂ i y| ≤ w₂ i) :
    p.initialCoeffK (f₁ k) (f₂ k)
        (fun y ↦ ∑' i, c i * f₁ i y) (fun y ↦ ∑' i, c i * f₂ i y) = c k := by
  rw [initialCoeffK_def,
    p.bilayerInner_tsum_left c f₁ f₂
      (fun i ↦ (heig i).1.continuous.continuousOn)
      (fun i ↦ (heig i).2.1.continuous.continuousOn)
      (heig k).1.continuous.continuousOn
      (heig k).2.1.continuous.continuousOn hb1 hb2]
  have hsum :
      ∑' i, c i * p.bilayerInner (f₁ i) (f₂ i) (f₁ k) (f₂ k) =
        c k * p.bilayerNormSq (f₁ k) (f₂ k) := by
    rw [tsum_eq_single k]
    · rw [bilayerNormSq_def]
    · intro i hik
      rw [p.sturmLiouville_bilayer_orthogonality (heig i) (heig k) (hdist i k hik), mul_zero]
  rw [hsum]
  exact mul_div_cancel_right₀ (c k) hnorm

/-- **Weighted Bilayer Source Coefficient Recovery for Infinite Series**:
For a countable orthogonal family of Sturm-Liouville eigenpairs `(lam i, f₁ i, f₂ i)` with pairwise
distinct `lam i ^ 2`, projecting the uniformly dominated source series
`sHat₁ y τ = ∑' i, d i τ * f₁ i y`, `sHat₂ y τ = ∑' i, d i τ * f₂ i y` via `jointSourceCoeff`
recovers `d k τ` for every `k` with nonzero weighted norm squared. -/
theorem jointSourceCoeff_tsum_series {ι : Type*} [Countable ι] (p : PhysicalParams)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (d : ι → ℝ → ℝ)
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hdist : ∀ i j, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    {k : ι} (hnorm : p.bilayerNormSq (f₁ k) (f₂ k) ≠ 0) (τ : ℝ)
    (hb1 : ∃ w₁ : ι → ℝ, Summable w₁ ∧ ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |d i τ * f₁ i y| ≤ w₁ i)
    (hb2 : ∃ w₂ : ι → ℝ, Summable w₂ ∧ ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |d i τ * f₂ i y| ≤ w₂ i) :
    p.jointSourceCoeff (f₁ k) (f₂ k)
      (fun y t ↦ ∑' i, d i t * f₁ i y) (fun y t ↦ ∑' i, d i t * f₂ i y) τ = d k τ :=
  p.initialCoeffK_tsum_series lam f₁ f₂ (fun i ↦ d i τ) heig hdist hnorm hb1 hb2

/-- **Full Joint-Projection Infinite-Series PDE Solution (`\eqref{SolNoHomegeneo2}`,
`\eqref{solEDO}`, `\eqref{CI}`)**:
When the initial data `(Θ₁₀, Θ₂₀)` and sources `(sHat₁, sHat₂)` are given by convergent modal
series over a countable orthogonal eigenfamily `(lam i, f₁ i, f₂ i)` with continuous modal source
weights `d i`, `initialCoeffK` and `jointSourceCoeff` yield an exact classical infinite-series
solution to `IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀`. -/
theorem nonhomogeneous_joint_projection_series_isAdvRemovedSolution {ι : Type*} [Countable ι]
    (p : PhysicalParams) (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ)
    (c : ι → ℝ) (d : ι → ℝ → ℝ)
    (hd : ∀ i, Continuous (d i))
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hdist : ∀ i j, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    (hnorm : ∀ i, p.bilayerNormSq (f₁ i) (f₂ i) ≠ 0)
    (hω₁ : ∀ i, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i, lam i ^ 2 + p.psi2 = ω₂ i ^ 2)
    (hc₁ : ∃ w₁ : ι → ℝ, Summable w₁ ∧ ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |c i * f₁ i y| ≤ w₁ i)
    (hc₂ : ∃ w₂ : ι → ℝ, Summable w₂ ∧ ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |c i * f₂ i y| ≤ w₂ i)
    (hd₁ : ∀ τ : ℝ, ∃ w₁ : ι → ℝ, Summable w₁ ∧
      ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |d i τ * f₁ i y| ≤ w₁ i)
    (hd₂ : ∀ τ : ℝ, ∃ w₂ : ι → ℝ, Summable w₂ ∧
      ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |d i τ * f₂ i y| ≤ w₂ i)
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar f₁
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (c i) (d i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 f₂
      (fun i ↦ modalCoeffB p.psi2 (ω₂ i) (c i) (d i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (c i) (d i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffA p.psi1 p.alphaBar (ω₁ i) (c i) (d i) τ + d i τ) f₁)
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (ω₂ i) (c i) (d i) τ)
      (fun i τ ↦ -lam i ^ 2 * modalCoeffB p.psi2 (ω₂ i) (c i) (d i) τ + d i τ) f₂) :
    let Θ₁₀ := fun y ↦ ∑' i, c i * f₁ i y
    let Θ₂₀ := fun y ↦ ∑' i, c i * f₂ i y
    let sHat₁ := fun y τ ↦ ∑' i, d i τ * f₁ i y
    let sHat₂ := fun y τ ↦ ∑' i, d i τ * f₂ i y
    let K := fun i ↦ p.initialCoeffK (f₁ i) (f₂ i) Θ₁₀ Θ₂₀
    let S := fun i ↦ p.jointSourceCoeff (f₁ i) (f₂ i) sHat₁ sHat₂
    p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀
      (fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y)
      (fun y τ ↦ ∑' i, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y) := by
  dsimp only
  have hK : ∀ i,
      p.initialCoeffK (f₁ i) (f₂ i)
          (fun y ↦ ∑' j, c j * f₁ j y) (fun y ↦ ∑' j, c j * f₂ j y) = c i :=
    fun i ↦ p.initialCoeffK_tsum_series lam f₁ f₂ c heig hdist (hnorm i) hc₁ hc₂
  have hS_eq : ∀ i,
      p.jointSourceCoeff (f₁ i) (f₂ i)
          (fun y t ↦ ∑' j, d j t * f₁ j y) (fun y t ↦ ∑' j, d j t * f₂ j y) = d i :=
    fun i ↦ funext fun τ ↦
      p.jointSourceCoeff_tsum_series lam f₁ f₂ d heig hdist (hnorm i) τ (hd₁ τ) (hd₂ τ)
  have hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ c i * f₁ i y) := fun y hy ↦ by
    rcases hc₁ with ⟨w₁, hw₁, hb1⟩
    exact Summable.of_norm_bounded hw₁ fun i ↦ by simpa [Real.norm_eq_abs] using hb1 i y hy
  have hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ c i * f₂ i y) := fun y hy ↦ by
    rcases hc₂ with ⟨w₂, hw₂, hb2⟩
    exact Summable.of_norm_bounded hw₂ fun i ↦ by simpa [Real.norm_eq_abs] using hb2 i y hy
  have hsol := p.nonhomogeneous_series_isAdvRemovedSolution lam ω₁ ω₂ f₁ f₂ c d
    hd heig hω₁ hω₂ hk₁ hk₂ hs₁ hs₂ ht₁ ht₂
  have hΘ1 :
      (fun y τ ↦ ∑' i,
          modalCoeffA p.psi1 p.alphaBar (ω₁ i)
            (p.initialCoeffK (f₁ i) (f₂ i)
              (fun y' ↦ ∑' j, c j * f₁ j y') (fun y' ↦ ∑' j, c j * f₂ j y'))
            (p.jointSourceCoeff (f₁ i) (f₂ i)
              (fun y' t ↦ ∑' j, d j t * f₁ j y') (fun y' t ↦ ∑' j, d j t * f₂ j y'))
            τ * f₁ i y) =
      (fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (c i) (d i) τ * f₁ i y) := by
    ext y τ
    exact tsum_congr fun i ↦ by rw [hK i, hS_eq i]
  have hΘ2 :
      (fun y τ ↦ ∑' i,
          modalCoeffB p.psi2 (ω₂ i)
            (p.initialCoeffK (f₁ i) (f₂ i)
              (fun y' ↦ ∑' j, c j * f₁ j y') (fun y' ↦ ∑' j, c j * f₂ j y'))
            (p.jointSourceCoeff (f₁ i) (f₂ i)
              (fun y' t ↦ ∑' j, d j t * f₁ j y') (fun y' t ↦ ∑' j, d j t * f₂ j y'))
            τ * f₂ i y) =
      (fun y τ ↦ ∑' i, modalCoeffB p.psi2 (ω₂ i) (c i) (d i) τ * f₂ i y) := by
    ext y τ
    exact tsum_congr fun i ↦ by rw [hK i, hS_eq i]
  rwa [hΘ1, hΘ2]

end PhysicalParams

end

end Papers.arxiv_2410_19018
