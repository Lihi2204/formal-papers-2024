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

public import Papers.arxiv_2410_19018.Spectral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite Modal-Sum PDE Solutions

Formalization of the finite separated modal-sum solutions to the homogeneous and non-homogeneous
bilayer convection-diffusion-reaction-source PDE systems in Sections 3 and 6 of Guillermo
Federico Umbricht, Diana Rubio, and Domingo Alberto Tarzia, *Bilayer one-dimensional
Convection-Diffusion-Reaction-Source problem. Analytical and numerical solution*,
`arXiv:2410.19018v1` (DOI: `10.1016/j.ijthermalsci.2024.109471`), under standard Lean axioms.
For convergent infinite-series counterparts under Weierstrass M-test bounds, see
`SeriesSolution.lean` and `SpectralSeries.lean`.

## Main declarations

- `Papers.arxiv_2410_19018.PhysicalParams.homogeneous_modal_sum_isAdvRemovedSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.homogeneous_modal_sum_isDimensionlessSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.homogeneous_modal_sum_isDimensionalSolution`:
  classical PDE satisfaction of finite homogeneous modal expansions
  (`\eqref{SepVar1}`, `\eqref{Sol}`).
- `Papers.arxiv_2410_19018.PhysicalParams.consistency_zero_resistance_homogeneous_solution`:
  zero-resistance continuous-interface reduction (`\eqref{Sol2}`, `\eqref{Aux1bis2}`).
- `Papers.arxiv_2410_19018.PhysicalParams.nonhomogeneous_modal_sum_isAdvRemovedSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.nonhomogeneous_modal_sum_isDimensionlessSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.nonhomogeneous_modal_sum_isDimensionalSolution`:
  classical PDE satisfaction of finite non-homogeneous modal expansions (`\eqref{SolNoHomegeneo2}`,
  `\eqref{Fuenteenserie}`, `\eqref{solEDO}`).
- `Papers.arxiv_2410_19018.PhysicalParams.jointSourceCoeff_modal_sum`,
  `Papers.arxiv_2410_19018.PhysicalParams.nonhomogeneous_joint_projection_isAdvRemovedSolution`:
  weighted bilayer source projection recovery and full PDE satisfaction (`\eqref{CI}`).
- `Papers.arxiv_2410_19018.PhysicalParams.spectral_bilayerNormSq_pos`,
  `Papers.arxiv_2410_19018.PhysicalParams.spectral_homogeneous_isAdvRemovedSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.spectral_homogeneous_isDimensionlessSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.spectral_homogeneous_isDimensionalSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.spectral_nonhomogeneous_isAdvRemovedSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.spectral_nonhomogeneous_isDimensionalSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.spectral_joint_projection_isAdvRemovedSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.spectral_tan_isAdvRemovedSolution`:
  spectral eigenfunction instantiations for finite modal sums.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 3 (`\eqref{SepVar1}`, `\eqref{Sol}`, `\eqref{SolNoHomegeneo2}`,
    `\eqref{Fuenteenserie}`, `\eqref{solEDO}`, `\eqref{CI}`, lines 410--559): finite modal-sum
    PDE solution theorems.
  - Section 6 (`\eqref{Sol2}`, `\eqref{Aux1bis2}`, lines 823--896):
    `consistency_zero_resistance_homogeneous_solution`.
-/

namespace Papers.arxiv_2410_19018

public section

namespace PhysicalParams

private lemma contDiff2_differentiable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f := by
  simpa using hf.differentiable_iteratedDeriv 0 (by norm_num)

private lemma contDiff2_differentiable_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  simpa using hf.differentiable_iteratedDeriv 1 (by norm_num)

private lemma hasDerivAt_finset_sum_mul {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    HasDerivAt (fun y' ↦ ∑ i ∈ s, c i * f i y') (∑ i ∈ s, c i * deriv (f i) y) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const y (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).hasDerivAt.const_mul (c a)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum_mul_time {ι : Type*} (s : Finset ι)
    (g g' : ι → ℝ → ℝ) (f : ι → ℝ → ℝ) (y τ : ℝ)
    (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i τ) τ) :
    HasDerivAt (fun τ' ↦ ∑ i ∈ s, g i τ' * f i y) (∑ i ∈ s, g' i τ * f i y) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const τ (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hg a (Finset.mem_insert_self a s)).mul_const (f a y)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma isDimensionlessSolution_of_advRemoved (p : PhysicalParams)
    (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (Θ₁₀ Θ₂₀ : ℝ → ℝ) (Θ₁ Θ₂ : ℝ → ℝ → ℝ)
    (h : p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀ Θ₁ Θ₂) :
    p.IsDimensionlessSolution
      (thetaOfAdvRemoved p.chi1 sHat₁)
      (thetaOfAdvRemoved p.chi2 sHat₂)
      (fun y ↦ Real.exp (p.chi1 * y) * Θ₁₀ y)
      (fun y ↦ Real.exp (p.chi2 * y) * Θ₂₀ y)
      (thetaOfAdvRemoved p.chi1 Θ₁)
      (thetaOfAdvRemoved p.chi2 Θ₂) := by
  rw [p.dimensionless_iff_advRemoved]
  have hs : ∀ c (u : ℝ → ℝ → ℝ),
      advRemovedSource c (thetaOfAdvRemoved c u) = u := fun c u ↦ by
    ext y τ
    simp only [advRemovedSource_def, thetaOfAdvRemoved_def, mul_comm (Real.exp (c * y)),
      mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have hi : ∀ c (u₀ : ℝ → ℝ),
      advRemovedInit c (fun y ↦ Real.exp (c * y) * u₀ y) = u₀ := fun c u₀ ↦ by
    ext y
    simp only [advRemovedInit_def, mul_comm (Real.exp (c * y)), mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  rw [hs, hs, hi, hi,
    show advRemovedOfTheta p.chi1 (thetaOfAdvRemoved p.chi1 Θ₁) = Θ₁ from
      funext₂ fun y τ ↦ advRemovedOfTheta_thetaOfAdvRemoved p.chi1 _ y τ,
    show advRemovedOfTheta p.chi2 (thetaOfAdvRemoved p.chi2 Θ₂) = Θ₂ from
      funext₂ fun y τ ↦ advRemovedOfTheta_thetaOfAdvRemoved p.chi2 _ y τ]
  exact h

private lemma isDimensionalSolution_of_advRemoved (p : PhysicalParams)
    (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (Θ₁₀ Θ₂₀ : ℝ → ℝ) (Θ₁ Θ₂ : ℝ → ℝ → ℝ)
    (h : p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀ Θ₁ Θ₂) :
    let sBar₁ := thetaOfAdvRemoved p.chi1 sHat₁
    let sBar₂ := thetaOfAdvRemoved p.chi2 sHat₂
    p.IsDimensionalSolution
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₁ (p.yOfX x) (p.tauOfT t))
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₂ (p.yOfX x) (p.tauOfT t))
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * Θ₁₀ (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * Θ₂₀ (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1 Θ₁))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2 Θ₂)) := by
  dsimp only
  rw [p.dimensional_iff_dimensionless]
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  have hs : ∀ u : ℝ → ℝ → ℝ,
      p.dimlessSource (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * u (p.yOfX x) (p.tauOfT t)) = u := by
    intro u; ext y τ; simp only [dimlessSource_def, yOfX_xOfY, tauOfT_tOfTau]; field_simp
  have hi : ∀ c (u₀ : ℝ → ℝ),
      p.dimlessInit (fun x ↦ p.T_r * (Real.exp (c * p.yOfX x) * u₀ (p.yOfX x))) =
        fun y ↦ Real.exp (c * y) * u₀ y := by
    intro c u₀; ext y; simp [dimlessInit_def, mul_div_cancel_left₀ _ hTr]
  rw [hs, hs, hi, hi,
    show p.thetaOfTemp (p.tempOfTheta (thetaOfAdvRemoved p.chi1 Θ₁)) =
      thetaOfAdvRemoved p.chi1 Θ₁ from funext₂ fun y τ ↦ p.thetaOfTemp_tempOfTheta _ y τ,
    show p.thetaOfTemp (p.tempOfTheta (thetaOfAdvRemoved p.chi2 Θ₂)) =
      thetaOfAdvRemoved p.chi2 Θ₂ from funext₂ fun y τ ↦ p.thetaOfTemp_tempOfTheta _ y τ]
  exact isDimensionlessSolution_of_advRemoved p sHat₁ sHat₂ Θ₁₀ Θ₂₀ Θ₁ Θ₂ h

private lemma isAdvRemovedSolution_modal_sum {ι : Type*} (p : PhysicalParams) (s : Finset ι)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (A B S : ι → ℝ → ℝ) (K : ι → ℝ)
    (hS : ∀ i ∈ s, ContinuousOn (S i) (Set.Ioi 0))
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hAB : ∀ i ∈ s, ∀ τ : ℝ, A i τ = B i τ)
    (hAd : ∀ i ∈ s, ∀ τ > 0, HasDerivAt (A i) (-lam i ^ 2 * A i τ + S i τ) τ)
    (hBd : ∀ i ∈ s, ∀ τ > 0, HasDerivAt (B i) (-lam i ^ 2 * B i τ + S i τ) τ)
    (hA0 : ∀ i ∈ s, A i 0 = K i)
    (hB0 : ∀ i ∈ s, B i 0 = K i) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑ i ∈ s, S i τ * f₁ i y)
      (fun y τ ↦ ∑ i ∈ s, S i τ * f₂ i y)
      (fun y ↦ ∑ i ∈ s, K i * f₁ i y)
      (fun y ↦ ∑ i ∈ s, K i * f₂ i y)
      (fun y τ ↦ ∑ i ∈ s, A i τ * f₁ i y)
      (fun y τ ↦ ∑ i ∈ s, B i τ * f₂ i y) := by
  classical
  have h1d : ∀ τ y, HasDerivAt (fun y' ↦ ∑ i ∈ s, A i τ * f₁ i y')
      (∑ i ∈ s, A i τ * deriv (f₁ i) y) y := fun τ y ↦
    hasDerivAt_finset_sum_mul s (fun i ↦ A i τ) f₁ y
      fun i hi ↦ contDiff2_differentiable (heig i hi).1 y
  have h2d : ∀ τ y, HasDerivAt (fun y' ↦ ∑ i ∈ s, B i τ * f₂ i y')
      (∑ i ∈ s, B i τ * deriv (f₂ i) y) y := fun τ y ↦
    hasDerivAt_finset_sum_mul s (fun i ↦ B i τ) f₂ y
      fun i hi ↦ contDiff2_differentiable (heig i hi).2.1 y
  have h1d_eq : ∀ τ, deriv (fun y' ↦ ∑ i ∈ s, A i τ * f₁ i y') =
      fun y ↦ ∑ i ∈ s, A i τ * deriv (f₁ i) y := fun τ ↦ funext fun y ↦ (h1d τ y).deriv
  have h2d_eq : ∀ τ, deriv (fun y' ↦ ∑ i ∈ s, B i τ * f₂ i y') =
      fun y ↦ ∑ i ∈ s, B i τ * deriv (f₂ i) y := fun τ ↦ funext fun y ↦ (h2d τ y).deriv
  have h1d2 : ∀ τ y, HasDerivAt (fun y' ↦ deriv (fun y'' ↦ ∑ i ∈ s, A i τ * f₁ i y'') y')
      (∑ i ∈ s, A i τ * deriv (deriv (f₁ i)) y) y := by
    intro τ y
    rw [h1d_eq τ]
    exact hasDerivAt_finset_sum_mul s (fun i ↦ A i τ) (fun i ↦ deriv (f₁ i)) y
      fun i hi ↦ contDiff2_differentiable_deriv (heig i hi).1 y
  have h2d2 : ∀ τ y, HasDerivAt (fun y' ↦ deriv (fun y'' ↦ ∑ i ∈ s, B i τ * f₂ i y'') y')
      (∑ i ∈ s, B i τ * deriv (deriv (f₂ i)) y) y := by
    intro τ y
    rw [h2d_eq τ]
    exact hasDerivAt_finset_sum_mul s (fun i ↦ B i τ) (fun i ↦ deriv (f₂ i)) y
      fun i hi ↦ contDiff2_differentiable_deriv (heig i hi).2.1 y
  have h1t : ∀ y τ, 0 < τ → HasDerivAt (fun τ' ↦ ∑ i ∈ s, A i τ' * f₁ i y)
      (∑ i ∈ s, (-lam i ^ 2 * A i τ + S i τ) * f₁ i y) τ := fun y τ hτ ↦
    hasDerivAt_finset_sum_mul_time s A (fun i t ↦ -lam i ^ 2 * A i t + S i t) f₁ y τ
      fun i hi ↦ hAd i hi τ hτ
  have h2t : ∀ y τ, 0 < τ → HasDerivAt (fun τ' ↦ ∑ i ∈ s, B i τ' * f₂ i y)
      (∑ i ∈ s, (-lam i ^ 2 * B i τ + S i τ) * f₂ i y) τ := fun y τ hτ ↦
    hasDerivAt_finset_sum_mul_time s B (fun i t ↦ -lam i ^ 2 * B i t + S i t) f₂ y τ
      fun i hi ↦ hBd i hi τ hτ
  rw [isAdvRemovedSolution_def, isLayerSmooth_def, isLayerSmooth_def]
  refine ⟨⟨fun τ _ ↦ Differentiable.differentiableOn fun y ↦ (h1d τ y).differentiableAt,
      fun τ _ ↦ (ContDiff.sum fun i hi ↦ contDiff_const.mul (heig i hi).1).contDiffOn,
      fun y _ ↦ ?_⟩,
    ⟨fun τ _ ↦ Differentiable.differentiableOn fun y ↦ (h2d τ y).differentiableAt,
      fun τ _ ↦ (ContDiff.sum fun i hi ↦ contDiff_const.mul (heig i hi).2.1).contDiffOn,
      fun y _ ↦ ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun τ' hτ' ↦ (h1t y τ' hτ').differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    simp only [contDiffOn_zero]
    refine (continuousOn_finsetSum s fun i hi ↦ ?_).congr fun τ' hτ' ↦ (h1t y τ' hτ').deriv
    have hAc : ContinuousOn (A i) (Set.Ioi 0) := DifferentiableOn.continuousOn
      fun τ' hτ' ↦ (hAd i hi τ' hτ').differentiableAt.differentiableWithinAt
    exact ((continuousOn_const.mul hAc).add (hS i hi)).mul continuousOn_const
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun τ' hτ' ↦ (h2t y τ' hτ').differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    simp only [contDiffOn_zero]
    refine (continuousOn_finsetSum s fun i hi ↦ ?_).congr fun τ' hτ' ↦ (h2t y τ' hτ').deriv
    have hBc : ContinuousOn (B i) (Set.Ioi 0) := DifferentiableOn.continuousOn
      fun τ' hτ' ↦ (hBd i hi τ' hτ').differentiableAt.differentiableWithinAt
    exact ((continuousOn_const.mul hBc).add (hS i hi)).mul continuousOn_const
  · intro y hy τ hτ
    rw [(h1t y τ hτ).deriv, (h1d2 τ y).deriv]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hode := (heig i hi).2.2.1 y hy
    linear_combination -A i τ * hode
  · intro y hy τ hτ
    rw [(h2t y τ hτ).deriv, (h2d2 τ y).deriv]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hode := (heig i hi).2.2.2.1 y hy
    linear_combination -B i τ * hode
  · intro τ _
    rw [derivWithin_Icc_eq_deriv p.lBar_pos ⟨le_refl 0, le_of_lt p.lBar_pos⟩
        (h1d τ 0).differentiableAt, (h1d τ 0).deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(heig i hi).2.2.2.2.1]
    ring
  · intro τ _
    rw [derivWithin_Icc_eq_deriv p.lBar_lt_one ⟨le_of_lt p.lBar_lt_one, le_refl 1⟩
        (h2d τ 1).differentiableAt, (h2d τ 1).deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(heig i hi).2.2.2.2.2.1]
    ring
  · intro τ _
    rw [derivWithin_Icc_eq_deriv p.lBar_pos ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩
        (h1d τ p.lBar).differentiableAt, (h1d τ p.lBar).deriv, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hAB i hi τ, (heig i hi).2.2.2.2.2.2.1]
    ring
  · intro τ _
    rw [derivWithin_Icc_eq_deriv p.lBar_lt_one ⟨le_refl p.lBar, le_of_lt p.lBar_lt_one⟩
        (h2d τ p.lBar).differentiableAt,
      derivWithin_Icc_eq_deriv p.lBar_pos ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩
        (h1d τ p.lBar).differentiableAt,
      (h2d τ p.lBar).deriv, (h1d τ p.lBar).deriv,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hAB i hi τ, (heig i hi).2.2.2.2.2.2.2]
    ring
  · intro y _
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hA0 i hi]
  · intro y _
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hB0 i hi]

/-! ### General Finite Modal-Sum PDE Theorems -/

/-- **Section 3 & 6 Homogeneous Modal-Sum PDE Solution (`\eqref{SepVar1}`, `\eqref{Sol}`,
`\eqref{Sol2}`)**:
For any finite family of Sturm-Liouville eigenpairs `(lam i, f₁ i, f₂ i)` (`i ∈ s`), the finite
separated modal sum solves the homogeneous advection-removed system `IsAdvRemovedSolution 0 0`. -/
theorem homogeneous_modal_sum_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i)) :
    p.IsAdvRemovedSolution 0 0
      (fun y ↦ ∑ i ∈ s, K i * f₁ i y)
      (fun y ↦ ∑ i ∈ s, K i * f₂ i y)
      (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y)
      (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y) := by
  let g : ι → ℝ → ℝ := fun i τ ↦ K i * Real.exp (-lam i ^ 2 * τ)
  have hgd : ∀ i ∈ s, ∀ τ > 0, HasDerivAt (g i) (-lam i ^ 2 * g i τ + 0) τ := by
    intro i _ τ _
    have hexp : HasDerivAt (fun t ↦ Real.exp (-lam i ^ 2 * t))
        (Real.exp (-lam i ^ 2 * τ) * (-lam i ^ 2)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-lam i ^ 2)).exp
    convert hexp.const_mul (K i) using 1
    dsimp only [g]
    ring
  have hsol := isAdvRemovedSolution_modal_sum p s lam f₁ f₂ g g 0 K
    (fun _ _ ↦ continuousOn_const) heig (fun _ _ _ ↦ rfl) hgd hgd
    (fun i _ ↦ by simp [g]) (fun i _ ↦ by simp [g])
  simpa only [g, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    show (fun _ _ : ℝ ↦ (0 : ℝ)) = 0 from rfl] using hsol

/-- **Homogeneous Dimensionless PDE Solution (`\eqref{Def_w}`, `\eqref{Sol}`)**:
Pullback of `homogeneous_modal_sum_isAdvRemovedSolution` via `dimensionless_iff_advRemoved`
yielding a classical solution to `IsDimensionlessSolution 0 0`. -/
theorem homogeneous_modal_sum_isDimensionlessSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i)) :
    p.IsDimensionlessSolution 0 0
      (fun y ↦ Real.exp (p.chi1 * y) * ∑ i ∈ s, K i * f₁ i y)
      (fun y ↦ Real.exp (p.chi2 * y) * ∑ i ∈ s, K i * f₂ i y)
      (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y))
      (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y)) := by
  have h := isDimensionlessSolution_of_advRemoved p 0 0 _ _ _ _
    (p.homogeneous_modal_sum_isAdvRemovedSolution s lam f₁ f₂ K heig)
  simpa only [show ∀ c : ℝ, thetaOfAdvRemoved c 0 = 0 from
    fun c ↦ funext₂ fun _ _ ↦ by simp [thetaOfAdvRemoved_def]] using h

/-- **Homogeneous Dimensional PDE Solution (`\eqref{Aux0}`, `\eqref{Def_w}`, `\eqref{Sol}`)**:
Pullback of `homogeneous_modal_sum_isDimensionlessSolution` via `dimensional_iff_dimensionless`
yielding a classical solution to `IsDimensionalSolution 0 0`. -/
theorem homogeneous_modal_sum_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i)) :
    p.IsDimensionalSolution 0 0
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * ∑ i ∈ s, K i * f₁ i (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * ∑ i ∈ s, K i * f₂ i (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y))) := by
  have h := isDimensionalSolution_of_advRemoved p 0 0 _ _ _ _
    (p.homogeneous_modal_sum_isAdvRemovedSolution s lam f₁ f₂ K heig)
  simpa only [show ∀ c : ℝ, (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) *
      thetaOfAdvRemoved c 0 (p.yOfX x) (p.tauOfT t)) = 0 from
    fun c ↦ funext₂ fun _ _ ↦ by simp [thetaOfAdvRemoved_def]] using h

/-- **Section 6 Zero-Resistance Homogeneous Dimensional Solution (`\eqref{Sol2}`,
`\eqref{Aux1bis2}`)**:
When `s₁ = s₂ = 0` and `p.R = 0`, the dimensional modal-sum solution satisfies
`IsDimensionalSolution 0 0` and exhibits continuous interface temperature `T₂(l, t) = T₁(l, t)`. -/
theorem consistency_zero_resistance_homogeneous_solution {ι : Type*} (p : PhysicalParams)
    (hR : p.R = 0) (s : Finset ι) (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ)
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i)) :
    let T₁ := p.tempOfTheta (thetaOfAdvRemoved p.chi1
      (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₁ i y))
    let T₂ := p.tempOfTheta (thetaOfAdvRemoved p.chi2
      (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * f₂ i y))
    p.IsDimensionalSolution 0 0
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * ∑ i ∈ s, K i * f₁ i (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * ∑ i ∈ s, K i * f₂ i (p.yOfX x)))
      T₁ T₂ ∧
      ∀ t > 0, T₂ p.l t = T₁ p.l t := by
  have hsol := p.homogeneous_modal_sum_isDimensionalSolution s lam f₁ f₂ K heig
  refine ⟨hsol, fun t ht ↦ ?_⟩
  have hjump := ((isDimensionalSolution_def p 0 0 _ _ _ _).mp hsol).2.2.2.2.2.2.1 t ht
  rw [hR, zero_mul, add_zero] at hjump
  exact hjump

/-- **Section 3 Non-Homogeneous Modal-Sum PDE Solution (`\eqref{SolNoHomegeneo2}`,
`\eqref{solEDO}`)**:
For continuous modal source amplitudes `S i` and compatible spatial frequencies
`lam i ^ 2 + ψ₁ = \bar{\alpha} \omega₁ i ^ 2`, `lam i ^ 2 + ψ₂ = \omega₂ i ^ 2`, the finite
modal sum formed with `modalCoeffA` and `modalCoeffB` solves the advection-removed system
`IsAdvRemovedSolution` for the finite modal source and initial condition. -/
theorem nonhomogeneous_modal_sum_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i ∈ s, Continuous (S i))
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hω₁ : ∀ i ∈ s, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i ∈ s, lam i ^ 2 + p.psi2 = ω₂ i ^ 2) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑ i ∈ s, S i τ * f₁ i y)
      (fun y τ ↦ ∑ i ∈ s, S i τ * f₂ i y)
      (fun y ↦ ∑ i ∈ s, K i * f₁ i y)
      (fun y ↦ ∑ i ∈ s, K i * f₂ i y)
      (fun y τ ↦ ∑ i ∈ s, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y)
      (fun y τ ↦ ∑ i ∈ s, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y) := by
  refine isAdvRemovedSolution_modal_sum p s lam f₁ f₂
    (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ)
    (fun i τ ↦ modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ)
    S K (fun i hi ↦ (hS i hi).continuousOn) heig ?_ ?_ ?_ (fun i _ ↦ modalCoeffA_zero _ _ _ _ _)
    (fun i _ ↦ modalCoeffB_zero _ _ _ _)
  · intro i hi τ
    have he1 : p.psi1 - p.alphaBar * ω₁ i ^ 2 = -lam i ^ 2 := by linarith [hω₁ i hi]
    have he2 : p.psi2 - ω₂ i ^ 2 = -lam i ^ 2 := by linarith [hω₂ i hi]
    have he1' : p.alphaBar * ω₁ i ^ 2 - p.psi1 = lam i ^ 2 := by linarith [hω₁ i hi]
    have he2' : ω₂ i ^ 2 - p.psi2 = lam i ^ 2 := by linarith [hω₂ i hi]
    simp only [modalCoeffA_def, modalCoeffB_def, he1, he2, he1', he2']
  · intro i hi τ _
    have he1 : p.psi1 - p.alphaBar * ω₁ i ^ 2 = -lam i ^ 2 := by linarith [hω₁ i hi]
    simpa only [he1] using modalCoeffA_hasDerivAt p.psi1 p.alphaBar (ω₁ i) (K i) (hS i hi) τ
  · intro i hi τ _
    have he2 : p.psi2 - ω₂ i ^ 2 = -lam i ^ 2 := by linarith [hω₂ i hi]
    simpa only [he2] using modalCoeffB_hasDerivAt p.psi2 (ω₂ i) (K i) (hS i hi) τ

/-- **Non-Homogeneous Dimensionless PDE Solution (`\eqref{Def_w}`, `\eqref{SolNoHomegeneo2}`)**:
Pullback of `nonhomogeneous_modal_sum_isAdvRemovedSolution` via `dimensionless_iff_advRemoved`
yielding a classical solution to `IsDimensionlessSolution`. -/
theorem nonhomogeneous_modal_sum_isDimensionlessSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i ∈ s, Continuous (S i))
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hω₁ : ∀ i ∈ s, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i ∈ s, lam i ^ 2 + p.psi2 = ω₂ i ^ 2) :
    p.IsDimensionlessSolution
      (thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑ i ∈ s, S i τ * f₁ i y))
      (thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑ i ∈ s, S i τ * f₂ i y))
      (fun y ↦ Real.exp (p.chi1 * y) * ∑ i ∈ s, K i * f₁ i y)
      (fun y ↦ Real.exp (p.chi2 * y) * ∑ i ∈ s, K i * f₂ i y)
      (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑ i ∈ s, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y))
      (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑ i ∈ s, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y)) :=
  isDimensionlessSolution_of_advRemoved p _ _ _ _ _ _
    (p.nonhomogeneous_modal_sum_isAdvRemovedSolution s lam ω₁ ω₂ f₁ f₂ K S hS heig hω₁ hω₂)

/-- **Non-Homogeneous Dimensional PDE Solution (`\eqref{Aux0}`, `\eqref{SolNoHomegeneo2}`)**:
Pullback of `nonhomogeneous_modal_sum_isDimensionlessSolution` via `dimensional_iff_dimensionless`
yielding a classical solution to `IsDimensionalSolution`. -/
theorem nonhomogeneous_modal_sum_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i ∈ s, Continuous (S i))
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hω₁ : ∀ i ∈ s, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i ∈ s, lam i ^ 2 + p.psi2 = ω₂ i ^ 2) :
    let sBar₁ := thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑ i ∈ s, S i τ * f₁ i y)
    let sBar₂ := thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑ i ∈ s, S i τ * f₂ i y)
    p.IsDimensionalSolution
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₁ (p.yOfX x) (p.tauOfT t))
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₂ (p.yOfX x) (p.tauOfT t))
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * ∑ i ∈ s, K i * f₁ i (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * ∑ i ∈ s, K i * f₂ i (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑ i ∈ s, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑ i ∈ s, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y))) :=
  isDimensionalSolution_of_advRemoved p _ _ _ _ _ _
    (p.nonhomogeneous_modal_sum_isAdvRemovedSolution s lam ω₁ ω₂ f₁ f₂ K S hS heig hω₁ hω₂)

/-- **Weighted Bilayer Source Coefficient Recovery**:
For a finite orthogonal family of Sturm-Liouville eigenpairs `(lam i, f₁ i, f₂ i)` (`i ∈ s`)
with pairwise distinct `lam i ^ 2`, projecting the finite modal source
`sHat₁ y τ = ∑ i ∈ s, d i τ * f₁ i y`, `sHat₂ y τ = ∑ i ∈ s, d i τ * f₂ i y` via
`jointSourceCoeff` recovers `d k τ` for every `k ∈ s` with nonzero weighted norm squared. -/
theorem jointSourceCoeff_modal_sum {ι : Type*} (p : PhysicalParams) (s : Finset ι)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (d : ι → ℝ → ℝ)
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    {k : ι} (hk : k ∈ s) (hnorm : p.bilayerNormSq (f₁ k) (f₂ k) ≠ 0) (τ : ℝ) :
    p.jointSourceCoeff (f₁ k) (f₂ k)
      (fun y t ↦ ∑ i ∈ s, d i t * f₁ i y) (fun y t ↦ ∑ i ∈ s, d i t * f₂ i y) τ = d k τ := by
  classical
  rw [jointSourceCoeff_def,
    p.bilayerInner_sum_left s (fun i ↦ d i τ) f₁ f₂
      (fun i hi ↦ (heig i hi).1.continuous.continuousOn)
      (fun i hi ↦ (heig i hi).2.1.continuous.continuousOn)
      (heig k hk).1.continuous.continuousOn
      (heig k hk).2.1.continuous.continuousOn]
  have hsum :
      ∑ i ∈ s, d i τ * p.bilayerInner (f₁ i) (f₂ i) (f₁ k) (f₂ k) =
        d k τ * p.bilayerNormSq (f₁ k) (f₂ k) := by
    rw [Finset.sum_eq_single k]
    · rw [bilayerNormSq_def]
    · intro i hi hik
      rw [p.sturmLiouville_bilayer_orthogonality (heig i hi) (heig k hk) (hdist i hi k hk hik),
        mul_zero]
    · intro hnot
      exact absurd hk hnot
  rw [hsum]
  exact mul_div_cancel_right₀ (d k τ) hnorm

/-- **Full Joint-Projection PDE Solution (`\eqref{SolNoHomegeneo2}`, `\eqref{solEDO}`,
`\eqref{CI}`)**:
When the initial data `(Θ₁₀, Θ₂₀)` and sources `(sHat₁, sHat₂)` lie in the finite span of an
orthogonal eigenfamily `(lam i, f₁ i, f₂ i)` (`i ∈ s`) with continuous modal source weights
`d i`, `initialCoeffK` and `jointSourceCoeff` yield an exact classical solution to
`IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀`. -/
theorem nonhomogeneous_joint_projection_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam ω₁ ω₂ : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ)
    (c : ι → ℝ) (d : ι → ℝ → ℝ)
    (hd : ∀ i ∈ s, Continuous (d i))
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    (hnorm : ∀ i ∈ s, p.bilayerNormSq (f₁ i) (f₂ i) ≠ 0)
    (hω₁ : ∀ i ∈ s, lam i ^ 2 + p.psi1 = p.alphaBar * ω₁ i ^ 2)
    (hω₂ : ∀ i ∈ s, lam i ^ 2 + p.psi2 = ω₂ i ^ 2) :
    let Θ₁₀ := fun y ↦ ∑ i ∈ s, c i * f₁ i y
    let Θ₂₀ := fun y ↦ ∑ i ∈ s, c i * f₂ i y
    let sHat₁ := fun y τ ↦ ∑ i ∈ s, d i τ * f₁ i y
    let sHat₂ := fun y τ ↦ ∑ i ∈ s, d i τ * f₂ i y
    let K := fun i ↦ p.initialCoeffK (f₁ i) (f₂ i) Θ₁₀ Θ₂₀
    let S := fun i ↦ p.jointSourceCoeff (f₁ i) (f₂ i) sHat₁ sHat₂
    p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀
      (fun y τ ↦ ∑ i ∈ s, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (K i) (S i) τ * f₁ i y)
      (fun y τ ↦ ∑ i ∈ s, modalCoeffB p.psi2 (ω₂ i) (K i) (S i) τ * f₂ i y) := by
  dsimp only
  have hK : ∀ i ∈ s,
      p.initialCoeffK (f₁ i) (f₂ i)
          (fun y ↦ ∑ j ∈ s, c j * f₁ j y) (fun y ↦ ∑ j ∈ s, c j * f₂ j y) = c i :=
    fun i hi ↦ p.initialCoeffK_modal_sum s lam f₁ f₂ c heig hdist hi (hnorm i hi)
  have hS_eq : ∀ i ∈ s,
      p.jointSourceCoeff (f₁ i) (f₂ i)
          (fun y t ↦ ∑ j ∈ s, d j t * f₁ j y) (fun y t ↦ ∑ j ∈ s, d j t * f₂ j y) = d i :=
    fun i hi ↦ funext fun τ ↦
      p.jointSourceCoeff_modal_sum s lam f₁ f₂ d heig hdist hi (hnorm i hi) τ
  have hsol := p.nonhomogeneous_modal_sum_isAdvRemovedSolution s lam ω₁ ω₂ f₁ f₂ c d
    hd heig hω₁ hω₂
  have hΘ1 :
      (fun y τ ↦ ∑ i ∈ s,
          modalCoeffA p.psi1 p.alphaBar (ω₁ i)
            (p.initialCoeffK (f₁ i) (f₂ i)
              (fun y' ↦ ∑ j ∈ s, c j * f₁ j y') (fun y' ↦ ∑ j ∈ s, c j * f₂ j y'))
            (p.jointSourceCoeff (f₁ i) (f₂ i)
              (fun y' t ↦ ∑ j ∈ s, d j t * f₁ j y') (fun y' t ↦ ∑ j ∈ s, d j t * f₂ j y'))
            τ * f₁ i y) =
      (fun y τ ↦ ∑ i ∈ s, modalCoeffA p.psi1 p.alphaBar (ω₁ i) (c i) (d i) τ * f₁ i y) := by
    ext y τ
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hK i hi, hS_eq i hi]
  have hΘ2 :
      (fun y τ ↦ ∑ i ∈ s,
          modalCoeffB p.psi2 (ω₂ i)
            (p.initialCoeffK (f₁ i) (f₂ i)
              (fun y' ↦ ∑ j ∈ s, c j * f₁ j y') (fun y' ↦ ∑ j ∈ s, c j * f₂ j y'))
            (p.jointSourceCoeff (f₁ i) (f₂ i)
              (fun y' t ↦ ∑ j ∈ s, d j t * f₁ j y') (fun y' t ↦ ∑ j ∈ s, d j t * f₂ j y'))
            τ * f₂ i y) =
      (fun y τ ↦ ∑ i ∈ s, modalCoeffB p.psi2 (ω₂ i) (c i) (d i) τ * f₂ i y) := by
    ext y τ
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hK i hi, hS_eq i hi]
  rwa [hΘ1, hΘ2]

/-! ### Spectral Eigenfunction Instantiations -/

/-- Strict positivity of the weighted bilayer norm squared for the canonical spectral eigenmode
`(spatialMode1 lam, regSpatialMode2 lam)` whenever `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`,
`\lambda^2 + \psi₁ > 0`, and `\lambda^2 + \psi₂ > 0`. -/
theorem spectral_bilayerNormSq_pos (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) {lam : ℝ}
    (h1 : 0 < lam ^ 2 + p.psi1) (h2 : 0 < lam ^ 2 + p.psi2) :
    0 < p.bilayerNormSq (p.spatialMode1 lam) (p.regSpatialMode2 lam) := by
  have heig := p.regSpatialModes_interior_and_interface h1 h2
  have hw : 0 < p.varphi * p.phi - p.eta * p.mu :=
    (div_pos_iff_of_pos_right p.alphaBar_pos).mp (p.weight_det_pos hdet)
  have h0 : p.spatialMode1 lam 0 = 1 := by simp [spatialMode1_def]
  have hcont0 : ContinuousAt (p.spatialMode1 lam) 0 := heig.1.continuous.continuousAt
  have hev : ∀ᶠ y in nhds (0 : ℝ), p.spatialMode1 lam y ≠ 0 :=
    hcont0.eventually_ne (by rw [h0]; exact one_ne_zero)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hneδ⟩
  set y₀ := min (δ / 2) (p.lBar / 2)
  have hy₀_pos : 0 < y₀ := lt_min (half_pos hδ) (half_pos p.lBar_pos)
  have hy₀_lt : y₀ < p.lBar :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self p.lBar_pos)
  have hy₀_dist : dist y₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  exact p.bilayerNormSq_pos hw heig.1.continuous.continuousOn heig.2.1.continuous.continuousOn
    (Or.inl ⟨y₀, ⟨hy₀_pos, hy₀_lt⟩, hneδ hy₀_dist⟩)

/-- **Spectral Homogeneous Modal-Sum Advection-Removed PDE Solution**:
Finite linear combinations of `(spatialMode1 (lam i), regSpatialMode2 (lam i))` at roots
`charFn (lam i) = 0` solve `IsAdvRemovedSolution 0 0`. -/
theorem spectral_homogeneous_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (K : ι → ℝ)
    (h1 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i ∈ s, p.charFn (lam i) = 0) :
    p.IsAdvRemovedSolution 0 0
      (fun y ↦ ∑ i ∈ s, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ ∑ i ∈ s, K i * p.regSpatialMode2 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * p.regSpatialMode2 (lam i) y) :=
  p.homogeneous_modal_sum_isAdvRemovedSolution s lam
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) K
    fun i hi ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i hi) (h2 i hi) (hroot i hi)

/-- **Spectral Homogeneous Modal-Sum Dimensionless PDE Solution**:
Pullback of `spectral_homogeneous_isAdvRemovedSolution` to `IsDimensionlessSolution 0 0`. -/
theorem spectral_homogeneous_isDimensionlessSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (K : ι → ℝ)
    (h1 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i ∈ s, p.charFn (lam i) = 0) :
    p.IsDimensionlessSolution 0 0
      (fun y ↦ Real.exp (p.chi1 * y) * ∑ i ∈ s, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ Real.exp (p.chi2 * y) * ∑ i ∈ s, K i * p.regSpatialMode2 (lam i) y)
      (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * p.spatialMode1 (lam i) y))
      (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * p.regSpatialMode2 (lam i) y)) :=
  p.homogeneous_modal_sum_isDimensionlessSolution s lam
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) K
    fun i hi ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i hi) (h2 i hi) (hroot i hi)

/-- **Spectral Homogeneous Modal-Sum Dimensional PDE Solution**:
Full dimensional PDE satisfaction (`IsDimensionalSolution 0 0`) for finite modal sums over roots
of `charFn`. -/
theorem spectral_homogeneous_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (K : ι → ℝ)
    (h1 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i ∈ s, p.charFn (lam i) = 0) :
    p.IsDimensionalSolution 0 0
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) *
        ∑ i ∈ s, K i * p.spatialMode1 (lam i) (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) *
        ∑ i ∈ s, K i * p.regSpatialMode2 (lam i) (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * p.spatialMode1 (lam i) y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑ i ∈ s, K i * Real.exp (-lam i ^ 2 * τ) * p.regSpatialMode2 (lam i) y))) :=
  p.homogeneous_modal_sum_isDimensionalSolution s lam
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) K
    fun i hi ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i hi) (h2 i hi) (hroot i hi)

/-- **Spectral Non-Homogeneous Modal-Sum Advection-Removed PDE Solution**:
Finite non-homogeneous modal sums on `(spatialMode1 (lam i), regSpatialMode2 (lam i))` at roots
`charFn (lam i) = 0` solve `IsAdvRemovedSolution`. -/
theorem spectral_nonhomogeneous_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i ∈ s, Continuous (S i))
    (h1 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i ∈ s, p.charFn (lam i) = 0) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑ i ∈ s, S i τ * p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s, S i τ * p.regSpatialMode2 (lam i) y)
      (fun y ↦ ∑ i ∈ s, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ ∑ i ∈ s, K i * p.regSpatialMode2 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ *
          p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ *
          p.regSpatialMode2 (lam i) y) :=
  p.nonhomogeneous_modal_sum_isAdvRemovedSolution s lam
    (fun i ↦ p.omega1 (lam i)) (fun i ↦ p.omega2 (lam i))
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) K S hS
    (fun i hi ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i hi) (h2 i hi) (hroot i hi))
    (fun i hi ↦ (p.alphaBar_mul_omega1_sq (le_of_lt (h1 i hi))).symm)
    (fun i hi ↦ (p.omega2_sq (le_of_lt (h2 i hi))).symm)

/-- **Spectral Non-Homogeneous Modal-Sum Dimensional PDE Solution**:
Full dimensional PDE satisfaction for non-homogeneous finite modal sums on
`(spatialMode1 (lam i), regSpatialMode2 (lam i))`. -/
theorem spectral_nonhomogeneous_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i ∈ s, Continuous (S i))
    (h1 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i ∈ s, p.charFn (lam i) = 0) :
    let sBar₁ := thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑ i ∈ s, S i τ * p.spatialMode1 (lam i) y)
    let sBar₂ := thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑ i ∈ s, S i τ * p.regSpatialMode2 (lam i) y)
    p.IsDimensionalSolution
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₁ (p.yOfX x) (p.tauOfT t))
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₂ (p.yOfX x) (p.tauOfT t))
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) *
        ∑ i ∈ s, K i * p.spatialMode1 (lam i) (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) *
        ∑ i ∈ s, K i * p.regSpatialMode2 (lam i) (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑ i ∈ s,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ *
          p.spatialMode1 (lam i) y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑ i ∈ s,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ *
          p.regSpatialMode2 (lam i) y))) :=
  p.nonhomogeneous_modal_sum_isDimensionalSolution s lam
    (fun i ↦ p.omega1 (lam i)) (fun i ↦ p.omega2 (lam i))
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) K S hS
    (fun i hi ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i hi) (h2 i hi) (hroot i hi))
    (fun i hi ↦ (p.alphaBar_mul_omega1_sq (le_of_lt (h1 i hi))).symm)
    (fun i hi ↦ (p.omega2_sq (le_of_lt (h2 i hi))).symm)

/-- **Spectral Joint-Projection Non-Homogeneous PDE Solution (`\eqref{SolNoHomegeneo2}`,
`\eqref{CI}`)**:
When `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`, for any finite distinct-eigenvalue family of roots of
`charFn`, the Fourier projections `initialCoeffK` and `jointSourceCoeff` yield an exact classical
solution to `IsAdvRemovedSolution`. -/
theorem spectral_joint_projection_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) (s : Finset ι) (lam : ι → ℝ)
    (c : ι → ℝ) (d : ι → ℝ → ℝ)
    (hd : ∀ i ∈ s, Continuous (d i))
    (h1 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i ∈ s, p.charFn (lam i) = 0)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → lam i ^ 2 ≠ lam j ^ 2) :
    let f₁ : ι → ℝ → ℝ := fun i ↦ p.spatialMode1 (lam i)
    let f₂ : ι → ℝ → ℝ := fun i ↦ p.regSpatialMode2 (lam i)
    let Θ₁₀ := fun y ↦ ∑ i ∈ s, c i * f₁ i y
    let Θ₂₀ := fun y ↦ ∑ i ∈ s, c i * f₂ i y
    let sHat₁ := fun y τ ↦ ∑ i ∈ s, d i τ * f₁ i y
    let sHat₂ := fun y τ ↦ ∑ i ∈ s, d i τ * f₂ i y
    let K := fun i ↦ p.initialCoeffK (f₁ i) (f₂ i) Θ₁₀ Θ₂₀
    let S := fun i ↦ p.jointSourceCoeff (f₁ i) (f₂ i) sHat₁ sHat₂
    p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀
      (fun y τ ↦ ∑ i ∈ s,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ * f₁ i y)
      (fun y τ ↦ ∑ i ∈ s,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ * f₂ i y) :=
  p.nonhomogeneous_joint_projection_isAdvRemovedSolution s lam
    (fun i ↦ p.omega1 (lam i)) (fun i ↦ p.omega2 (lam i))
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) c d hd
    (fun i hi ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i hi) (h2 i hi) (hroot i hi))
    hdist
    (fun i hi ↦ ne_of_gt (p.spectral_bilayerNormSq_pos hdet (h1 i hi) (h2 i hi)))
    (fun i hi ↦ (p.alphaBar_mul_omega1_sq (le_of_lt (h1 i hi))).symm)
    (fun i hi ↦ (p.omega2_sq (le_of_lt (h2 i hi))).symm)

/-- **Spectral Non-Homogeneous Solution via `\tan(\omega_2(\lambda)) = r(\lambda)`
(`\eqref{Tang}`, `\eqref{OtroAuxbis}`)**:
Away from tangent and interface-cosine poles, finite modal sums built from the original
`spatialMode2` at roots of `qFun (lam i) = rFun (lam i)` solve `IsAdvRemovedSolution`. -/
theorem spectral_tan_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (s : Finset ι) (lam : ι → ℝ) (K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i ∈ s, Continuous (S i))
    (h1 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i ∈ s, 0 < lam i ^ 2 + p.psi2)
    (hcosl : ∀ i ∈ s, Real.cos (p.omega2 (lam i) * p.lBar) ≠ 0)
    (hcos1 : ∀ i ∈ s, Real.cos (p.omega2 (lam i)) ≠ 0)
    (hden : ∀ i ∈ s, p.biBar2 * p.modalB (lam i) + p.omega2 (lam i) * p.modalA (lam i) ≠ 0)
    (htan : ∀ i ∈ s, p.qFun (lam i) = p.rFun (lam i)) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑ i ∈ s, S i τ * p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s, S i τ * p.spatialMode2 (lam i) y)
      (fun y ↦ ∑ i ∈ s, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ ∑ i ∈ s, K i * p.spatialMode2 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ *
          p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑ i ∈ s,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ *
          p.spatialMode2 (lam i) y) :=
  p.nonhomogeneous_modal_sum_isAdvRemovedSolution s lam
    (fun i ↦ p.omega1 (lam i)) (fun i ↦ p.omega2 (lam i))
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.spatialMode2 (lam i)) K S hS
    (fun i hi ↦ (p.sturmLiouville_iff_tan_eq (h1 i hi) (h2 i hi) (hcosl i hi)
      (hcos1 i hi) (hden i hi)).mpr (htan i hi))
    (fun i hi ↦ (p.alphaBar_mul_omega1_sq (le_of_lt (h1 i hi))).symm)
    (fun i hi ↦ (p.omega2_sq (le_of_lt (h2 i hi))).symm)

end PhysicalParams

end

end Papers.arxiv_2410_19018
