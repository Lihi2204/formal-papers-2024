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
public import Papers.arxiv_2410_19018.EigenvalueExistence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergent Spectral Infinite-Series PDE Solutions and Non-Vacuity

Formalization of the convergent infinite-series spectral PDE solutions (`\eqref{Sol}`,
`\eqref{SolNoHomegeneo2}`, `\eqref{solEDO}`, `\eqref{CI}`, `\eqref{Tang}`, `\eqref{OtroAuxbis}`)
in Sections 3 and 4 of Guillermo Federico Umbricht, Diana Rubio, and Domingo Alberto Tarzia,
*Bilayer one-dimensional Convection-Diffusion-Reaction-Source problem. Analytical and numerical
solution*, `arXiv:2410.19018v1` (DOI: `10.1016/j.ijthermalsci.2024.109471`), together with an
unconditional construction of an unbounded strictly increasing eigenvalue sequence and everywhere-
nonzero convergent homogeneous and non-homogeneous infinite-series solutions, under standard Lean
axioms.

## Main declarations

- `PhysicalParams.spectral_homogeneous_series_isAdvRemovedSolution`,
  `PhysicalParams.spectral_homogeneous_series_isAdvRemovedSolution_of_summable`,
  `PhysicalParams.spectral_homogeneous_series_isDimensionlessSolution`,
  `PhysicalParams.spectral_homogeneous_series_isDimensionalSolution`:
  convergent infinite-series solutions to the homogeneous bilayer CDRS system.
- `PhysicalParams.spectral_nonhomogeneous_series_isAdvRemovedSolution`,
  `PhysicalParams.spectral_nonhomogeneous_series_isDimensionalSolution`,
  `PhysicalParams.spectral_joint_projection_series_isAdvRemovedSolution`,
  `PhysicalParams.spectral_tan_series_isAdvRemovedSolution`:
  convergent infinite-series non-homogeneous, joint-projection, and tangent-form PDE solutions.
- `PhysicalParams.exists_strictMono_eigenvalue_seq`,
  `PhysicalParams.exists_nontrivial_homogeneous_spectral_series_solution`,
  `PhysicalParams.exists_nontrivial_nonhomogeneous_spectral_series_solution`:
  unconditional construction of unbounded strictly increasing eigenvalue sequences and everywhere-
  positive convergent infinite-series solutions proving non-vacuity of all convergence hypotheses.
- `feAlCase1_nontrivial_homogeneous_series_solution`,
  `cuPbCase2_nontrivial_homogeneous_series_solution`:
  Section 4 Case 1 (`Fe–Al`) and Case 2 (`Cu–Pb`) infinite-series solution witnesses.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 3 (`\eqref{Sol}`, `\eqref{SolNoHomegeneo2}`, `\eqref{solEDO}`, `\eqref{CI}`,
    `\eqref{Tang}`, lines 410--559): convergent infinite-series spectral PDE solutions.
  - Section 4 (`\eqref{Tangbis}`--`\eqref{OtroAuxbis}`, Case 1, Case 2, Tables `\ref{PPC1}`--
    `\ref{PPC2}`, lines 560--714): `exists_strictMono_eigenvalue_seq` and case-study witnesses.
-/

namespace Papers.arxiv_2410_19018

public section

namespace PhysicalParams

/-! ### Private Helpers -/

private lemma regSpatial_bilayerNormSq_pos (p : PhysicalParams)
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

private lemma homogeneous_eigenpair_series_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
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
  have ht₁ : HasSummableTimeModes 0 p.lBar g
      (fun i τ ↦ -lam i ^ 2 * g i τ + (0 : ι → ℝ → ℝ) i τ) f₁ := by
    simpa only [Pi.zero_apply, add_zero] using
      hasSummableTimeModes_exp_decay 0 p.lBar f₁ lam K hs₁
  have ht₂ : HasSummableTimeModes p.lBar 1 g
      (fun i τ ↦ -lam i ^ 2 * g i τ + (0 : ι → ℝ → ℝ) i τ) f₂ := by
    simpa only [Pi.zero_apply, add_zero] using
      hasSummableTimeModes_exp_decay p.lBar 1 f₂ lam K hs₂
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
    ht₁ ht₂
  simpa only [g, Pi.zero_apply, zero_mul, tsum_zero,
    show (fun _ _ : ℝ ↦ (0 : ℝ)) = 0 from rfl] using hsol

private lemma nonhomogeneous_eigenpair_series_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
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
    S K (fun i ↦ (hS i).continuousOn) heig ?_ ?_ ?_
    (fun i ↦ modalCoeffA_zero _ _ _ _ _) (fun i ↦ modalCoeffB_zero _ _ _ _)
    hk₁ hk₂ hs₁ hs₂ ht₁ ht₂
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

private lemma spectral_bilayerInner_tsum_eq {ι : Type*} [Countable ι] (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) (lam a : ι → ℝ)
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1) (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hdist : ∀ i j, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    (hb₁ : ∃ w₁ : ι → ℝ, Summable w₁ ∧
      ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |a i * p.spatialMode1 (lam i) y| ≤ w₁ i)
    (hb₂ : ∃ w₂ : ι → ℝ, Summable w₂ ∧
      ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |a i * p.regSpatialMode2 (lam i) y| ≤ w₂ i)
    (i : ι) :
    p.bilayerInner (fun y ↦ ∑' j, a j * p.spatialMode1 (lam j) y)
        (fun y ↦ ∑' j, a j * p.regSpatialMode2 (lam j) y)
        (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i)) /
      p.bilayerNormSq (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i)) = a i := by
  have heig : ∀ j, p.IsSturmLiouvilleEigenpair (lam j)
      (p.spatialMode1 (lam j)) (p.regSpatialMode2 (lam j)) :=
    fun j ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 j) (h2 j) (hroot j)
  rw [p.bilayerInner_tsum_left a (fun j ↦ p.spatialMode1 (lam j))
    (fun j ↦ p.regSpatialMode2 (lam j))
    (fun j ↦ (heig j).1.continuous.continuousOn)
    (fun j ↦ (heig j).2.1.continuous.continuousOn)
    (heig i).1.continuous.continuousOn (heig i).2.1.continuous.continuousOn hb₁ hb₂]
  have hsum : ∑' j, a j * p.bilayerInner (p.spatialMode1 (lam j)) (p.regSpatialMode2 (lam j))
      (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i)) =
      a i * p.bilayerNormSq (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i)) := by
    rw [tsum_eq_single i]
    · rw [bilayerNormSq_def]
    · intro j hji
      rw [p.sturmLiouville_bilayer_orthogonality (heig j) (heig i) (hdist j i hji), mul_zero]
  rw [hsum]
  exact mul_div_cancel_right₀ (a i)
    (ne_of_gt (p.regSpatial_bilayerNormSq_pos hdet (h1 i) (h2 i)))

/-! ### Convergent Infinite-Series Spectral PDE Solutions -/

/-- **Spectral Homogeneous Infinite-Series Advection-Removed PDE Solution (`\eqref{Sol}`)**:
Infinite modal series of `(spatialMode1 (lam i), regSpatialMode2 (lam i))` at roots
`charFn (lam i) = 0` solve `IsAdvRemovedSolution 0 0` under uniform spatial `C²` convergence. -/
theorem spectral_homogeneous_series_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (lam K : ι → ℝ)
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hs₁ : HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i)) K)
    (hs₂ : HasSummableSpatialModes p.lBar 1 (fun i ↦ p.regSpatialMode2 (lam i)) K) :
    p.IsAdvRemovedSolution 0 0
      (fun y ↦ ∑' i, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ ∑' i, K i * p.regSpatialMode2 (lam i) y)
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.regSpatialMode2 (lam i) y) :=
  p.homogeneous_eigenpair_series_isAdvRemovedSolution lam
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) K
    (fun i ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i) (h2 i) (hroot i)) hs₁ hs₂

/-- **Spectral Homogeneous Infinite-Series Advection-Removed Solution from Trigonometric Bounds**:
Explicit Weierstrass M-test variant of `spectral_homogeneous_series_isAdvRemovedSolution` taking
the four summable trigonometric majorant conditions. -/
theorem spectral_homogeneous_series_isAdvRemovedSolution_of_summable {ι : Type*}
    (p : PhysicalParams) (lam K : ι → ℝ)
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hc0₁ : Summable (fun i ↦ |K i| * (1 + |p.biBar1| / p.omega1 (lam i))))
    (hc2₁ : Summable (fun i ↦ |K i| * p.omega1 (lam i) ^ 2 *
      (1 + |p.biBar1| / p.omega1 (lam i))))
    (hc0₂ : Summable (fun i ↦ |K i| * (|p.regModalA (lam i)| + |p.modalB (lam i)|)))
    (hc2₂ : Summable (fun i ↦ |K i| * p.omega2 (lam i) ^ 2 *
      (|p.regModalA (lam i)| + |p.modalB (lam i)|))) :
    p.IsAdvRemovedSolution 0 0
      (fun y ↦ ∑' i, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ ∑' i, K i * p.regSpatialMode2 (lam i) y)
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.regSpatialMode2 (lam i) y) :=
  p.spectral_homogeneous_series_isAdvRemovedSolution lam K h1 h2 hroot
    (p.hasSummableSpatialModes_spatialMode1 lam K hc0₁ hc2₁)
    (p.hasSummableSpatialModes_regSpatialMode2 lam K hc0₂ hc2₂)

/-- **Spectral Homogeneous Infinite-Series Dimensionless PDE Solution (`\eqref{Sol}`)**:
Pullback of `spectral_homogeneous_series_isAdvRemovedSolution` to `IsDimensionlessSolution 0 0`.
-/
theorem spectral_homogeneous_series_isDimensionlessSolution {ι : Type*} (p : PhysicalParams)
    (lam K : ι → ℝ)
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hs₁ : HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i)) K)
    (hs₂ : HasSummableSpatialModes p.lBar 1 (fun i ↦ p.regSpatialMode2 (lam i)) K) :
    p.IsDimensionlessSolution 0 0
      (fun y ↦ Real.exp (p.chi1 * y) * ∑' i, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ Real.exp (p.chi2 * y) * ∑' i, K i * p.regSpatialMode2 (lam i) y)
      (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.spatialMode1 (lam i) y))
      (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.regSpatialMode2 (lam i) y)) := by
  have h := p.isDimensionlessSolution_of_advRemoved 0 0 _ _ _ _
    (p.spectral_homogeneous_series_isAdvRemovedSolution lam K h1 h2 hroot hs₁ hs₂)
  simpa only [show ∀ c : ℝ, thetaOfAdvRemoved c 0 = 0 from
    fun c ↦ funext₂ fun _ _ ↦ by simp [thetaOfAdvRemoved_def]] using h

/-- **Spectral Homogeneous Infinite-Series Dimensional PDE Solution (`\eqref{Sol}`)**:
Full dimensional PDE satisfaction (`IsDimensionalSolution 0 0`) for convergent infinite modal
series over roots of `charFn`. -/
theorem spectral_homogeneous_series_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (lam K : ι → ℝ)
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hs₁ : HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i)) K)
    (hs₂ : HasSummableSpatialModes p.lBar 1 (fun i ↦ p.regSpatialMode2 (lam i)) K) :
    p.IsDimensionalSolution 0 0
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) *
        ∑' i, K i * p.spatialMode1 (lam i) (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) *
        ∑' i, K i * p.regSpatialMode2 (lam i) (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.spatialMode1 (lam i) y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2
        (fun y τ ↦ ∑' i, K i * Real.exp (-lam i ^ 2 * τ) * p.regSpatialMode2 (lam i) y))) := by
  have h := p.isDimensionalSolution_of_advRemoved 0 0 _ _ _ _
    (p.spectral_homogeneous_series_isAdvRemovedSolution lam K h1 h2 hroot hs₁ hs₂)
  simpa only [show ∀ c : ℝ, (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) *
      thetaOfAdvRemoved c 0 (p.yOfX x) (p.tauOfT t)) = 0 from
    fun c ↦ funext₂ fun _ _ ↦ by simp [thetaOfAdvRemoved_def]] using h

/-- **Spectral Non-Homogeneous Infinite-Series Advection-Removed PDE Solution
(`\eqref{SolNoHomegeneo2}`, `\eqref{solEDO}`)**:
Convergent infinite non-homogeneous modal series on
`(spatialMode1 (lam i), regSpatialMode2 (lam i))` at roots `charFn (lam i) = 0` solve
`IsAdvRemovedSolution`. -/
theorem spectral_nonhomogeneous_series_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (lam K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i, Continuous (S i))
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * p.spatialMode1 (lam i) y))
    (hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * p.regSpatialMode2 (lam i) y))
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i))
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 (fun i ↦ p.regSpatialMode2 (lam i))
      (fun i ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ + S i τ)
      (fun i ↦ p.spatialMode1 (lam i)))
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ + S i τ)
      (fun i ↦ p.regSpatialMode2 (lam i))) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑' i, S i τ * p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑' i, S i τ * p.regSpatialMode2 (lam i) y)
      (fun y ↦ ∑' i, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ ∑' i, K i * p.regSpatialMode2 (lam i) y)
      (fun y τ ↦ ∑' i,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ *
          p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑' i,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ *
          p.regSpatialMode2 (lam i) y) :=
  p.nonhomogeneous_eigenpair_series_isAdvRemovedSolution lam
    (fun i ↦ p.omega1 (lam i)) (fun i ↦ p.omega2 (lam i))
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.regSpatialMode2 (lam i)) K S hS
    (fun i ↦ p.isSturmLiouvilleEigenpair_of_charFn_eq_zero (h1 i) (h2 i) (hroot i))
    (fun i ↦ (p.alphaBar_mul_omega1_sq (le_of_lt (h1 i))).symm)
    (fun i ↦ (p.omega2_sq (le_of_lt (h2 i))).symm) hk₁ hk₂ hs₁ hs₂ ht₁ ht₂

/-- **Spectral Non-Homogeneous Infinite-Series Dimensional PDE Solution
(`\eqref{SolNoHomegeneo2}`, `\eqref{solEDO}`)**:
Full dimensional PDE satisfaction for convergent infinite non-homogeneous modal series on
`(spatialMode1 (lam i), regSpatialMode2 (lam i))`. -/
theorem spectral_nonhomogeneous_series_isDimensionalSolution {ι : Type*} (p : PhysicalParams)
    (lam K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i, Continuous (S i))
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * p.spatialMode1 (lam i) y))
    (hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * p.regSpatialMode2 (lam i) y))
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i))
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 (fun i ↦ p.regSpatialMode2 (lam i))
      (fun i ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ + S i τ)
      (fun i ↦ p.spatialMode1 (lam i)))
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ + S i τ)
      (fun i ↦ p.regSpatialMode2 (lam i))) :
    let sBar₁ := thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑' i, S i τ * p.spatialMode1 (lam i) y)
    let sBar₂ := thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑' i, S i τ * p.regSpatialMode2 (lam i) y)
    p.IsDimensionalSolution
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₁ (p.yOfX x) (p.tauOfT t))
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₂ (p.yOfX x) (p.tauOfT t))
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) *
        ∑' i, K i * p.spatialMode1 (lam i) (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) *
        ∑' i, K i * p.regSpatialMode2 (lam i) (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1 (fun y τ ↦ ∑' i,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ *
          p.spatialMode1 (lam i) y)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2 (fun y τ ↦ ∑' i,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ *
          p.regSpatialMode2 (lam i) y))) :=
  p.isDimensionalSolution_of_advRemoved _ _ _ _ _ _
    (p.spectral_nonhomogeneous_series_isAdvRemovedSolution lam K S hS h1 h2 hroot
      hk₁ hk₂ hs₁ hs₂ ht₁ ht₂)

/-- **Spectral Joint-Projection Infinite-Series Non-Homogeneous PDE Solution
(`\eqref{SolNoHomegeneo2}`, `\eqref{CI}`)**:
When `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`, for any countable distinct-eigenvalue family of roots
of `charFn`, dominated-convergence orthogonality (`bilayerInner_tsum_left`) recovers the initial
and source coefficients via `initialCoeffK` and `jointSourceCoeff`, yielding an exact classical
infinite-series solution to `IsAdvRemovedSolution`. -/
theorem spectral_joint_projection_series_isAdvRemovedSolution {ι : Type*} [Countable ι]
    (p : PhysicalParams) (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) (lam : ι → ℝ)
    (c : ι → ℝ) (d : ι → ℝ → ℝ)
    (hd : ∀ i, Continuous (d i))
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hroot : ∀ i, p.charFn (lam i) = 0)
    (hdist : ∀ i j, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    (hc₁ : ∃ w₁ : ι → ℝ, Summable w₁ ∧
      ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |c i * p.spatialMode1 (lam i) y| ≤ w₁ i)
    (hc₂ : ∃ w₂ : ι → ℝ, Summable w₂ ∧
      ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |c i * p.regSpatialMode2 (lam i) y| ≤ w₂ i)
    (hd₁ : ∀ τ : ℝ, ∃ w₁ : ι → ℝ, Summable w₁ ∧
      ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |d i τ * p.spatialMode1 (lam i) y| ≤ w₁ i)
    (hd₂ : ∀ τ : ℝ, ∃ w₂ : ι → ℝ, Summable w₂ ∧
      ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |d i τ * p.regSpatialMode2 (lam i) y| ≤ w₂ i)
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i))
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (c i) (d i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 (fun i ↦ p.regSpatialMode2 (lam i))
      (fun i ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (c i) (d i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (c i) (d i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (c i) (d i) τ + d i τ)
      (fun i ↦ p.spatialMode1 (lam i)))
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (c i) (d i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffB p.psi2 (p.omega2 (lam i)) (c i) (d i) τ + d i τ)
      (fun i ↦ p.regSpatialMode2 (lam i))) :
    let f₁ : ι → ℝ → ℝ := fun i ↦ p.spatialMode1 (lam i)
    let f₂ : ι → ℝ → ℝ := fun i ↦ p.regSpatialMode2 (lam i)
    let Θ₁₀ := fun y ↦ ∑' i, c i * f₁ i y
    let Θ₂₀ := fun y ↦ ∑' i, c i * f₂ i y
    let sHat₁ := fun y τ ↦ ∑' i, d i τ * f₁ i y
    let sHat₂ := fun y τ ↦ ∑' i, d i τ * f₂ i y
    let K := fun i ↦ p.initialCoeffK (f₁ i) (f₂ i) Θ₁₀ Θ₂₀
    let S := fun i ↦ p.jointSourceCoeff (f₁ i) (f₂ i) sHat₁ sHat₂
    p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀
      (fun y τ ↦ ∑' i,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ * f₁ i y)
      (fun y τ ↦ ∑' i,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ * f₂ i y) := by
  dsimp only
  have hK : ∀ i, p.initialCoeffK (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i))
      (fun y ↦ ∑' j, c j * p.spatialMode1 (lam j) y)
      (fun y ↦ ∑' j, c j * p.regSpatialMode2 (lam j) y) = c i := fun i ↦ by
    rw [initialCoeffK_def]
    exact p.spectral_bilayerInner_tsum_eq hdet lam c h1 h2 hroot hdist hc₁ hc₂ i
  have hS : ∀ i, p.jointSourceCoeff (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i))
      (fun y t ↦ ∑' j, d j t * p.spatialMode1 (lam j) y)
      (fun y t ↦ ∑' j, d j t * p.regSpatialMode2 (lam j) y) = d i := fun i ↦ funext fun τ ↦ by
    rw [jointSourceCoeff_def]
    exact p.spectral_bilayerInner_tsum_eq hdet lam (fun j ↦ d j τ) h1 h2 hroot hdist
      (hd₁ τ) (hd₂ τ) i
  have hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ c i * p.spatialMode1 (lam i) y) :=
    fun y hy ↦ by
      rcases hc₁ with ⟨w₁, hw₁, h1'⟩
      exact .of_norm_bounded hw₁ fun i ↦ by simpa [Real.norm_eq_abs] using h1' i y hy
  have hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ c i * p.regSpatialMode2 (lam i) y) :=
    fun y hy ↦ by
      rcases hc₂ with ⟨w₂, hw₂, h2'⟩
      exact .of_norm_bounded hw₂ fun i ↦ by simpa [Real.norm_eq_abs] using h2' i y hy
  have hsol := p.spectral_nonhomogeneous_series_isAdvRemovedSolution lam c d hd h1 h2 hroot
    hk₁ hk₂ hs₁ hs₂ ht₁ ht₂
  have h1eq : (fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i))
      (p.initialCoeffK (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i))
        (fun y' ↦ ∑' j, c j * p.spatialMode1 (lam j) y')
        (fun y' ↦ ∑' j, c j * p.regSpatialMode2 (lam j) y'))
      (p.jointSourceCoeff (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i))
        (fun y' t ↦ ∑' j, d j t * p.spatialMode1 (lam j) y')
        (fun y' t ↦ ∑' j, d j t * p.regSpatialMode2 (lam j) y')) τ *
      p.spatialMode1 (lam i) y) =
      fun y τ ↦ ∑' i, modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (c i) (d i) τ *
        p.spatialMode1 (lam i) y := by
    ext y τ
    exact tsum_congr fun i ↦ by rw [hK i, hS i]
  have h2eq : (fun y τ ↦ ∑' i, modalCoeffB p.psi2 (p.omega2 (lam i))
      (p.initialCoeffK (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i))
        (fun y' ↦ ∑' j, c j * p.spatialMode1 (lam j) y')
        (fun y' ↦ ∑' j, c j * p.regSpatialMode2 (lam j) y'))
      (p.jointSourceCoeff (p.spatialMode1 (lam i)) (p.regSpatialMode2 (lam i))
        (fun y' t ↦ ∑' j, d j t * p.spatialMode1 (lam j) y')
        (fun y' t ↦ ∑' j, d j t * p.regSpatialMode2 (lam j) y')) τ *
      p.regSpatialMode2 (lam i) y) =
      fun y τ ↦ ∑' i, modalCoeffB p.psi2 (p.omega2 (lam i)) (c i) (d i) τ *
        p.regSpatialMode2 (lam i) y := by
    ext y τ
    exact tsum_congr fun i ↦ by rw [hK i, hS i]
  rwa [h1eq, h2eq]

/-- **Spectral Non-Homogeneous Infinite-Series Solution via `\tan(\omega_2(\lambda)) = r(\lambda)`
(`\eqref{Tang}`, `\eqref{OtroAuxbis}`)**:
Away from tangent and interface-cosine poles, convergent infinite modal series built from the
original `spatialMode2` at roots of `qFun (lam i) = rFun (lam i)` solve `IsAdvRemovedSolution`. -/
theorem spectral_tan_series_isAdvRemovedSolution {ι : Type*} (p : PhysicalParams)
    (lam K : ι → ℝ) (S : ι → ℝ → ℝ)
    (hS : ∀ i, Continuous (S i))
    (h1 : ∀ i, 0 < lam i ^ 2 + p.psi1)
    (h2 : ∀ i, 0 < lam i ^ 2 + p.psi2)
    (hcosl : ∀ i, Real.cos (p.omega2 (lam i) * p.lBar) ≠ 0)
    (hcos1 : ∀ i, Real.cos (p.omega2 (lam i)) ≠ 0)
    (hden : ∀ i, p.biBar2 * p.modalB (lam i) + p.omega2 (lam i) * p.modalA (lam i) ≠ 0)
    (htan : ∀ i, p.qFun (lam i) = p.rFun (lam i))
    (hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * p.spatialMode1 (lam i) y))
    (hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * p.spatialMode2 (lam i) y))
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i))
      (fun i ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 (fun i ↦ p.spatialMode2 (lam i))
      (fun i ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar
      (fun i τ ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ + S i τ)
      (fun i ↦ p.spatialMode1 (lam i)))
    (ht₂ : HasSummableTimeModes p.lBar 1
      (fun i τ ↦ modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ)
      (fun i τ ↦ -lam i ^ 2 *
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ + S i τ)
      (fun i ↦ p.spatialMode2 (lam i))) :
    p.IsAdvRemovedSolution
      (fun y τ ↦ ∑' i, S i τ * p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑' i, S i τ * p.spatialMode2 (lam i) y)
      (fun y ↦ ∑' i, K i * p.spatialMode1 (lam i) y)
      (fun y ↦ ∑' i, K i * p.spatialMode2 (lam i) y)
      (fun y τ ↦ ∑' i,
        modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam i)) (K i) (S i) τ *
          p.spatialMode1 (lam i) y)
      (fun y τ ↦ ∑' i,
        modalCoeffB p.psi2 (p.omega2 (lam i)) (K i) (S i) τ *
          p.spatialMode2 (lam i) y) :=
  p.nonhomogeneous_eigenpair_series_isAdvRemovedSolution lam
    (fun i ↦ p.omega1 (lam i)) (fun i ↦ p.omega2 (lam i))
    (fun i ↦ p.spatialMode1 (lam i)) (fun i ↦ p.spatialMode2 (lam i)) K S hS
    (fun i ↦ (p.sturmLiouville_iff_tan_eq (h1 i) (h2 i) (hcosl i)
      (hcos1 i) (hden i)).mpr (htan i))
    (fun i ↦ (p.alphaBar_mul_omega1_sq (le_of_lt (h1 i))).symm)
    (fun i ↦ (p.omega2_sq (le_of_lt (h2 i))).symm) hk₁ hk₂ hs₁ hs₂ ht₁ ht₂

/-! ### Unbounded Eigenvalue Sequence and Non-Vacuity Witnesses -/

/-- **Unconditional Unbounded Strictly Increasing Eigenvalue Sequence**:
Whenever `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`, recursion on `exists_infinite_real_eigenvalues`
yields a strictly increasing sequence `lam : ℕ → ℝ` satisfying `n + 1 ≤ lam n`, dispersion
positivity, `charFn (lam n) = 0`, and `IsSturmLiouvilleEigenpair` for every `n : ℕ`. -/
theorem exists_strictMono_eigenvalue_seq (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) :
    ∃ lam : ℕ → ℝ,
      StrictMono lam ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ lam n) ∧
      (∀ n, 0 < lam n ^ 2 + p.psi1) ∧
      (∀ n, 0 < lam n ^ 2 + p.psi2) ∧
      (∀ n, p.charFn (lam n) = 0) ∧
      (∀ n, p.IsSturmLiouvilleEigenpair (lam n)
        (p.spatialMode1 (lam n)) (p.regSpatialMode2 (lam n))) := by
  classical
  let step : ℝ → ℝ := fun M ↦ Classical.choose (p.exists_infinite_real_eigenvalues hdet M)
  have hstep : ∀ M : ℝ, M < step M ∧ 0 < step M ^ 2 + p.psi1 ∧ 0 < step M ^ 2 + p.psi2 ∧
      p.charFn (step M) = 0 ∧
      p.IsSturmLiouvilleEigenpair (step M)
        (p.spatialMode1 (step M)) (p.regSpatialMode2 (step M)) :=
    fun M ↦ Classical.choose_spec (p.exists_infinite_real_eigenvalues hdet M)
  let lam : ℕ → ℝ := Nat.rec (step 1) (fun n prev ↦ step (max prev ((n : ℝ) + 2)))
  have hsucc : ∀ n : ℕ, lam n < lam (n + 1) := fun n ↦
    lt_of_le_of_lt (le_max_left _ _) (hstep (max (lam n) ((n : ℝ) + 2))).1
  have hbound : ∀ n : ℕ, (n : ℝ) + 1 ≤ lam n := by
    intro n
    cases n with
    | zero =>
      simp only [lam, Nat.cast_zero, zero_add]
      exact le_of_lt (hstep 1).1
    | succ k =>
      have hk := (hstep (max (lam k) ((k : ℝ) + 2))).1
      have hge : (k : ℝ) + 2 ≤ max (lam k) ((k : ℝ) + 2) := le_max_right _ _
      push_cast
      linarith only [hk, hge]
  have hprop : ∀ n : ℕ, 0 < lam n ^ 2 + p.psi1 ∧ 0 < lam n ^ 2 + p.psi2 ∧
      p.charFn (lam n) = 0 ∧
      p.IsSturmLiouvilleEigenpair (lam n)
        (p.spatialMode1 (lam n)) (p.regSpatialMode2 (lam n)) := by
    intro n
    cases n with
    | zero => exact (hstep 1).2
    | succ k => exact (hstep (max (lam k) ((k : ℝ) + 2))).2
  exact ⟨lam, strictMono_nat_of_lt_succ hsucc, hbound,
    fun n ↦ (hprop n).1, fun n ↦ (hprop n).2.1, fun n ↦ (hprop n).2.2.1,
    fun n ↦ (hprop n).2.2.2⟩

private noncomputable def spectralModeWeight (p : PhysicalParams) (l : ℝ) : ℝ :=
  (1 + p.omega1 l ^ 2 + p.omega2 l ^ 2) *
    (1 + |p.biBar1| / p.omega1 l + |p.regModalA l| + |p.modalB l|) *
    (1 + l ^ 2)

private lemma summable_half_pow : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma spectralModeWeight_pos (p : PhysicalParams) (l : ℝ) :
    0 < p.spectralModeWeight l := by
  have hω1 : 0 ≤ p.omega1 l := by rw [omega1_def]; exact Real.sqrt_nonneg _
  have h1 : 0 < 1 + p.omega1 l ^ 2 + p.omega2 l ^ 2 := by positivity
  have h2 : 0 < 1 + |p.biBar1| / p.omega1 l + |p.regModalA l| + |p.modalB l| := by positivity
  have h3 : 0 < 1 + l ^ 2 := by positivity
  exact mul_pos (mul_pos h1 h2) h3

private lemma spectral_spatialMode1_abs_le (p : PhysicalParams) (l y : ℝ) :
    |p.spatialMode1 l y| ≤ 1 + |p.biBar1| / p.omega1 l := by
  have hω1 : 0 ≤ p.omega1 l := by rw [omega1_def]; exact Real.sqrt_nonneg _
  rw [spatialMode1_def]
  calc |Real.cos (p.omega1 l * y) + (p.biBar1 / p.omega1 l) * Real.sin (p.omega1 l * y)|
    _ ≤ |Real.cos (p.omega1 l * y)| + |(p.biBar1 / p.omega1 l) * Real.sin (p.omega1 l * y)| :=
        abs_add_le _ _
    _ = |Real.cos (p.omega1 l * y)| + |p.biBar1 / p.omega1 l| * |Real.sin (p.omega1 l * y)| := by
        rw [abs_mul]
    _ ≤ 1 + |p.biBar1 / p.omega1 l| * 1 := add_le_add (Real.abs_cos_le_one _)
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = 1 + |p.biBar1| / p.omega1 l := by rw [mul_one, abs_div, abs_of_nonneg hω1]

private lemma spectral_regSpatialMode2_abs_le (p : PhysicalParams) (l y : ℝ) :
    |p.regSpatialMode2 l y| ≤ |p.regModalA l| + |p.modalB l| := by
  have hdef : p.regSpatialMode2 l y =
      p.regModalA l * Real.cos (p.omega2 l * y) + p.modalB l * Real.sin (p.omega2 l * y) := rfl
  rw [hdef]
  calc |p.regModalA l * Real.cos (p.omega2 l * y) + p.modalB l * Real.sin (p.omega2 l * y)|
    _ ≤ |p.regModalA l * Real.cos (p.omega2 l * y)| +
          |p.modalB l * Real.sin (p.omega2 l * y)| := abs_add_le _ _
    _ = |p.regModalA l| * |Real.cos (p.omega2 l * y)| +
          |p.modalB l| * |Real.sin (p.omega2 l * y)| := by rw [abs_mul, abs_mul]
    _ ≤ |p.regModalA l| * 1 + |p.modalB l| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = |p.regModalA l| + |p.modalB l| := by ring

private lemma spectral_weight_div_le (p : PhysicalParams) (l a b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ha1 : a ≤ 1 + p.omega1 l ^ 2 + p.omega2 l ^ 2)
    (hb1 : b ≤ 1 + |p.biBar1| / p.omega1 l + |p.regModalA l| + |p.modalB l|)
    (hc1 : c ≤ 1 + l ^ 2) (m : ℝ) (hm : 0 ≤ m) :
    (m / p.spectralModeWeight l) * (a * b * c) ≤ m := by
  have hω1 : 0 ≤ p.omega1 l := by rw [omega1_def]; exact Real.sqrt_nonneg _
  have hden := p.spectralModeWeight_pos l
  have hprod : a * b * c ≤ p.spectralModeWeight l :=
    mul_le_mul (mul_le_mul ha1 hb1 hb (by positivity)) hc1 hc (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left hprod hm

private lemma spectral_hasSummableSpatialModes1_of_bound (p : PhysicalParams) (lam a : ℕ → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n))) :
    HasSummableSpatialModes 0 p.lBar (fun n ↦ p.spatialMode1 (lam n)) a := by
  have hω1_nn : ∀ n, 0 ≤ p.omega1 (lam n) := fun n ↦ by
    rw [omega1_def]; exact Real.sqrt_nonneg _
  have hsumM : Summable (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) := summable_half_pow.mul_left M
  have hc0 : Summable (fun n ↦ |a n| * (1 + |p.biBar1| / p.omega1 (lam n))) :=
    hsumM.of_nonneg_of_le
      (fun n ↦ mul_nonneg (abs_nonneg _) (by have := hω1_nn n; positivity))
      (fun n ↦ by
        have hb : 0 ≤ 1 + |p.biBar1| / p.omega1 (lam n) := by have := hω1_nn n; positivity
        have hmul := mul_le_mul_of_nonneg_right (ha n) hb
        have hle := p.spectral_weight_div_le (lam n) 1 (1 + |p.biBar1| / p.omega1 (lam n)) 1
          hb zero_le_one
          (by have := sq_nonneg (p.omega1 (lam n)); have := sq_nonneg (p.omega2 (lam n)); linarith)
          (by linarith [abs_nonneg (p.regModalA (lam n)), abs_nonneg (p.modalB (lam n))])
          (by linarith [sq_nonneg (lam n)]) (M * (1 / 2 : ℝ) ^ n) (by positivity)
        refine hmul.trans ?_
        rwa [one_mul, mul_one, mul_div_assoc] at hle)
  have hc2 : Summable (fun n ↦ |a n| * p.omega1 (lam n) ^ 2 *
      (1 + |p.biBar1| / p.omega1 (lam n))) :=
    hsumM.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (by have := hω1_nn n; positivity))
      (fun n ↦ by
        have hb : 0 ≤ 1 + |p.biBar1| / p.omega1 (lam n) := by have := hω1_nn n; positivity
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha n) (sq_nonneg (p.omega1 (lam n)))) hb
        have hle := p.spectral_weight_div_le (lam n) (p.omega1 (lam n) ^ 2)
          (1 + |p.biBar1| / p.omega1 (lam n)) 1 hb zero_le_one
          (by linarith [sq_nonneg (p.omega2 (lam n))])
          (by linarith [abs_nonneg (p.regModalA (lam n)), abs_nonneg (p.modalB (lam n))])
          (by linarith [sq_nonneg (lam n)]) (M * (1 / 2 : ℝ) ^ n) (by positivity)
        refine hmul.trans ?_
        have heq : M * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) * p.omega1 (lam n) ^ 2 *
            (1 + |p.biBar1| / p.omega1 (lam n)) =
            (M * (1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) *
              (p.omega1 (lam n) ^ 2 * (1 + |p.biBar1| / p.omega1 (lam n)) * 1) := by ring
        rwa [heq])
  exact p.hasSummableSpatialModes_spatialMode1 lam a hc0 hc2

private lemma spectral_hasSummableSpatialModes2_of_bound (p : PhysicalParams) (lam a : ℕ → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n))) :
    HasSummableSpatialModes p.lBar 1 (fun n ↦ p.regSpatialMode2 (lam n)) a := by
  have hω1_nn : ∀ n, 0 ≤ p.omega1 (lam n) := fun n ↦ by
    rw [omega1_def]; exact Real.sqrt_nonneg _
  have hsumM : Summable (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) := summable_half_pow.mul_left M
  have hc0 : Summable (fun n ↦ |a n| * (|p.regModalA (lam n)| + |p.modalB (lam n)|)) :=
    hsumM.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (by positivity))
      (fun n ↦ by
        have hb : 0 ≤ |p.regModalA (lam n)| + |p.modalB (lam n)| := by positivity
        have hmul := mul_le_mul_of_nonneg_right (ha n) hb
        have hle := p.spectral_weight_div_le (lam n) 1
          (|p.regModalA (lam n)| + |p.modalB (lam n)|) 1 hb zero_le_one
          (by have := sq_nonneg (p.omega1 (lam n)); have := sq_nonneg (p.omega2 (lam n)); linarith)
          (by have := hω1_nn n; linarith [div_nonneg (abs_nonneg p.biBar1) this])
          (by linarith [sq_nonneg (lam n)]) (M * (1 / 2 : ℝ) ^ n) (by positivity)
        refine hmul.trans ?_
        rwa [one_mul, mul_one, mul_div_assoc] at hle)
  have hc2 : Summable (fun n ↦ |a n| * p.omega2 (lam n) ^ 2 *
      (|p.regModalA (lam n)| + |p.modalB (lam n)|)) :=
    hsumM.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by positivity))
      (fun n ↦ by
        have hb : 0 ≤ |p.regModalA (lam n)| + |p.modalB (lam n)| := by positivity
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha n) (sq_nonneg (p.omega2 (lam n)))) hb
        have hle := p.spectral_weight_div_le (lam n) (p.omega2 (lam n) ^ 2)
          (|p.regModalA (lam n)| + |p.modalB (lam n)|) 1 hb zero_le_one
          (by linarith [sq_nonneg (p.omega1 (lam n))])
          (by have := hω1_nn n; linarith [div_nonneg (abs_nonneg p.biBar1) this])
          (by linarith [sq_nonneg (lam n)]) (M * (1 / 2 : ℝ) ^ n) (by positivity)
        refine hmul.trans ?_
        have heq : M * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) * p.omega2 (lam n) ^ 2 *
            (|p.regModalA (lam n)| + |p.modalB (lam n)|) =
            (M * (1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) *
              (p.omega2 (lam n) ^ 2 * (|p.regModalA (lam n)| + |p.modalB (lam n)|) * 1) := by
          ring
        rwa [heq])
  exact p.hasSummableSpatialModes_regSpatialMode2 lam a hc0 hc2

private lemma spectral_hasSummableTimeModes1_of_bound (p : PhysicalParams) (lam : ℕ → ℝ)
    (A A' : ℕ → ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ n τ, 0 ≤ τ → |A n τ| ≤ M * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)))
    (hA' : ∀ n τ, 0 ≤ τ →
      |A' n τ| ≤ M * (1 + lam n ^ 2) * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n))) :
    HasSummableTimeModes 0 p.lBar A A' (fun n ↦ p.spatialMode1 (lam n)) := by
  have hω1_nn : ∀ n, 0 ≤ p.omega1 (lam n) := fun n ↦ by
    rw [omega1_def]; exact Real.sqrt_nonneg _
  have hsumM : Summable (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) := summable_half_pow.mul_left M
  refine hasSummableTimeModes_of_mode_bound 0 p.lBar A A' _
    (fun n ↦ 1 + |p.biBar1| / p.omega1 (lam n))
    (fun n y _ ↦ p.spectral_spatialMode1_abs_le (lam n) y) fun τ₀ hτ₀ ↦ ⟨?_, ?_⟩
  · refine ⟨fun n ↦ M * (1 / 2 : ℝ) ^ n, hsumM, fun n τ hτ ↦ ?_⟩
    have hb : 0 ≤ 1 + |p.biBar1| / p.omega1 (lam n) := by have := hω1_nn n; positivity
    have hmul := mul_le_mul_of_nonneg_right (hA n τ (le_trans (le_of_lt hτ₀) hτ)) hb
    have hle := p.spectral_weight_div_le (lam n) 1 (1 + |p.biBar1| / p.omega1 (lam n)) 1
      hb zero_le_one
      (by have := sq_nonneg (p.omega1 (lam n)); have := sq_nonneg (p.omega2 (lam n)); linarith)
      (by linarith [abs_nonneg (p.regModalA (lam n)), abs_nonneg (p.modalB (lam n))])
      (by linarith [sq_nonneg (lam n)]) (M * (1 / 2 : ℝ) ^ n) (by positivity)
    refine hmul.trans ?_
    rwa [one_mul, mul_one, mul_div_assoc] at hle
  · refine ⟨fun n ↦ M * (1 / 2 : ℝ) ^ n, hsumM, fun n τ hτ ↦ ?_⟩
    have hb : 0 ≤ 1 + |p.biBar1| / p.omega1 (lam n) := by have := hω1_nn n; positivity
    have hmul := mul_le_mul_of_nonneg_right (hA' n τ (le_trans (le_of_lt hτ₀) hτ)) hb
    have hle := p.spectral_weight_div_le (lam n) 1 (1 + |p.biBar1| / p.omega1 (lam n))
      (1 + lam n ^ 2) hb (by positivity)
      (by have := sq_nonneg (p.omega1 (lam n)); have := sq_nonneg (p.omega2 (lam n)); linarith)
      (by linarith [abs_nonneg (p.regModalA (lam n)), abs_nonneg (p.modalB (lam n))])
      le_rfl (M * (1 / 2 : ℝ) ^ n) (by positivity)
    refine hmul.trans ?_
    have heq : M * (1 + lam n ^ 2) * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) *
        (1 + |p.biBar1| / p.omega1 (lam n)) =
        (M * (1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) *
          (1 * (1 + |p.biBar1| / p.omega1 (lam n)) * (1 + lam n ^ 2)) := by ring
    rwa [heq]

private lemma spectral_hasSummableTimeModes2_of_bound (p : PhysicalParams) (lam : ℕ → ℝ)
    (B B' : ℕ → ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ n τ, 0 ≤ τ → |B n τ| ≤ M * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)))
    (hB' : ∀ n τ, 0 ≤ τ →
      |B' n τ| ≤ M * (1 + lam n ^ 2) * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n))) :
    HasSummableTimeModes p.lBar 1 B B' (fun n ↦ p.regSpatialMode2 (lam n)) := by
  have hω1_nn : ∀ n, 0 ≤ p.omega1 (lam n) := fun n ↦ by
    rw [omega1_def]; exact Real.sqrt_nonneg _
  have hsumM : Summable (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) := summable_half_pow.mul_left M
  refine hasSummableTimeModes_of_mode_bound p.lBar 1 B B' _
    (fun n ↦ |p.regModalA (lam n)| + |p.modalB (lam n)|)
    (fun n y _ ↦ p.spectral_regSpatialMode2_abs_le (lam n) y) fun τ₀ hτ₀ ↦ ⟨?_, ?_⟩
  · refine ⟨fun n ↦ M * (1 / 2 : ℝ) ^ n, hsumM, fun n τ hτ ↦ ?_⟩
    have hb : 0 ≤ |p.regModalA (lam n)| + |p.modalB (lam n)| := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hB n τ (le_trans (le_of_lt hτ₀) hτ)) hb
    have hle := p.spectral_weight_div_le (lam n) 1
      (|p.regModalA (lam n)| + |p.modalB (lam n)|) 1 hb zero_le_one
      (by have := sq_nonneg (p.omega1 (lam n)); have := sq_nonneg (p.omega2 (lam n)); linarith)
      (by have := hω1_nn n; linarith [div_nonneg (abs_nonneg p.biBar1) this])
      (by linarith [sq_nonneg (lam n)]) (M * (1 / 2 : ℝ) ^ n) (by positivity)
    refine hmul.trans ?_
    rwa [one_mul, mul_one, mul_div_assoc] at hle
  · refine ⟨fun n ↦ M * (1 / 2 : ℝ) ^ n, hsumM, fun n τ hτ ↦ ?_⟩
    have hb : 0 ≤ |p.regModalA (lam n)| + |p.modalB (lam n)| := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hB' n τ (le_trans (le_of_lt hτ₀) hτ)) hb
    have hle := p.spectral_weight_div_le (lam n) 1
      (|p.regModalA (lam n)| + |p.modalB (lam n)|) (1 + lam n ^ 2)
      hb (by positivity)
      (by have := sq_nonneg (p.omega1 (lam n)); have := sq_nonneg (p.omega2 (lam n)); linarith)
      (by have := hω1_nn n; linarith [div_nonneg (abs_nonneg p.biBar1) this])
      le_rfl (M * (1 / 2 : ℝ) ^ n) (by positivity)
    refine hmul.trans ?_
    have heq : M * (1 + lam n ^ 2) * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) *
        (|p.regModalA (lam n)| + |p.modalB (lam n)|) =
        (M * (1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) *
          (1 * (|p.regModalA (lam n)| + |p.modalB (lam n)|) * (1 + lam n ^ 2)) := by ring
    rwa [heq]

/-- **Unconditional Everywhere-Positive Homogeneous Infinite-Series Solution**:
Whenever `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`, there exist an unbounded strictly increasing
eigenvalue sequence `lam : ℕ → ℝ` and strictly positive modal coefficients `K : ℕ → ℝ` (`0 < K n`
for all `n`) whose infinite series solves the full dimensional homogeneous bilayer CDRS problem
`IsDimensionalSolution 0 0`. -/
theorem exists_nontrivial_homogeneous_spectral_series_solution (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) :
    ∃ (lam K : ℕ → ℝ),
      StrictMono lam ∧
      (∀ n, p.charFn (lam n) = 0) ∧
      (∀ n, 0 < K n) ∧
      p.IsDimensionalSolution 0 0
        (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) *
          ∑' n, K n * p.spatialMode1 (lam n) (p.yOfX x)))
        (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) *
          ∑' n, K n * p.regSpatialMode2 (lam n) (p.yOfX x)))
        (p.tempOfTheta (thetaOfAdvRemoved p.chi1
          (fun y τ ↦ ∑' n, K n * Real.exp (-lam n ^ 2 * τ) * p.spatialMode1 (lam n) y)))
        (p.tempOfTheta (thetaOfAdvRemoved p.chi2
          (fun y τ ↦ ∑' n, K n * Real.exp (-lam n ^ 2 * τ) * p.regSpatialMode2 (lam n) y))) := by
  obtain ⟨lam, hmono, _, h1, h2, hroot, _⟩ := p.exists_strictMono_eigenvalue_seq hdet
  let K : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)
  have hK_pos : ∀ n, 0 < K n := fun n ↦ div_pos (by positivity) (p.spectralModeWeight_pos (lam n))
  have hK_bd : ∀ n, |K n| ≤ 1 * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) := fun n ↦ by
    rw [one_mul, abs_of_pos (hK_pos n)]
  exact ⟨lam, K, hmono, hroot, hK_pos,
    p.spectral_homogeneous_series_isDimensionalSolution lam K h1 h2 hroot
      (p.spectral_hasSummableSpatialModes1_of_bound lam K 1 zero_le_one hK_bd)
      (p.spectral_hasSummableSpatialModes2_of_bound lam K 1 zero_le_one hK_bd)⟩

/-- **Unconditional Everywhere-Positive Non-Homogeneous Joint-Projection Infinite-Series Solution**:
Whenever `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`, there exist an unbounded strictly increasing
eigenvalue sequence `lam : ℕ → ℝ`, strictly positive initial weights `c : ℕ → ℝ`, and strictly
positive continuous source weights `d : ℕ → ℝ → ℝ` whose weighted Fourier projections
`initialCoeffK` and `jointSourceCoeff` yield an exact classical infinite-series solution to
`IsAdvRemovedSolution`. -/
theorem exists_nontrivial_nonhomogeneous_spectral_series_solution (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) :
    ∃ (lam c : ℕ → ℝ) (d : ℕ → ℝ → ℝ),
      StrictMono lam ∧
      (∀ n, p.charFn (lam n) = 0) ∧
      (∀ n, 0 < c n) ∧
      (∀ n τ, 0 < d n τ) ∧
      (∀ n, Continuous (d n)) ∧
      let f₁ : ℕ → ℝ → ℝ := fun n ↦ p.spatialMode1 (lam n)
      let f₂ : ℕ → ℝ → ℝ := fun n ↦ p.regSpatialMode2 (lam n)
      let Θ₁₀ := fun y ↦ ∑' n, c n * f₁ n y
      let Θ₂₀ := fun y ↦ ∑' n, c n * f₂ n y
      let sHat₁ := fun y τ ↦ ∑' n, d n τ * f₁ n y
      let sHat₂ := fun y τ ↦ ∑' n, d n τ * f₂ n y
      let K := fun n ↦ p.initialCoeffK (f₁ n) (f₂ n) Θ₁₀ Θ₂₀
      let S := fun n ↦ p.jointSourceCoeff (f₁ n) (f₂ n) sHat₁ sHat₂
      p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀
        (fun y τ ↦ ∑' n,
          modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (K n) (S n) τ * f₁ n y)
        (fun y τ ↦ ∑' n,
          modalCoeffB p.psi2 (p.omega2 (lam n)) (K n) (S n) τ * f₂ n y) := by
  obtain ⟨lam, hmono, hlb, h1, h2, hroot, _⟩ := p.exists_strictMono_eigenvalue_seq hdet
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)
  let d : ℕ → ℝ → ℝ := fun n _ ↦ c n
  have hc_pos : ∀ n, 0 < c n := fun n ↦ div_pos (by positivity) (p.spectralModeWeight_pos (lam n))
  have hd_cont : ∀ n, Continuous (d n) := fun _ ↦ continuous_const
  have hlam_ge1 : ∀ n, 1 ≤ lam n := fun n ↦ by
    linarith only [hlb n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlam_sq_ge1 : ∀ n, 1 ≤ lam n ^ 2 := fun n ↦ by nlinarith [hlam_ge1 n]
  have hlam_sq_pos : ∀ n, 0 < lam n ^ 2 := fun n ↦ by linarith [hlam_sq_ge1 n]
  have hdist : ∀ i j, i ≠ j → lam i ^ 2 ≠ lam j ^ 2 := by
    intro i j hij hsq
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact absurd hsq (ne_of_lt (sq_lt_sq' (by linarith [hmono hlt, hlam_ge1 i]) (hmono hlt)))
    · exact absurd hsq.symm
        (ne_of_lt (sq_lt_sq' (by linarith [hmono hlt, hlam_ge1 j]) (hmono hlt)))
  have hA_le : ∀ n τ, 0 ≤ τ →
      |modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (c n) (d n) τ| ≤ 2 * c n := by
    intro n τ hτ
    calc |modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (c n) (d n) τ|
      _ ≤ |c n| + c n / lam n ^ 2 := modalCoeffA_abs_le_of_bound p.psi1 p.alphaBar
          (p.omega1 (lam n)) (c n) (hlam_sq_pos n)
          (p.alphaBar_mul_omega1_sq (le_of_lt (h1 n))).symm (hd_cont n)
          (fun _ ↦ le_of_eq (abs_of_pos (hc_pos n))) hτ
      _ ≤ c n + c n := add_le_add (le_of_eq (abs_of_pos (hc_pos n)))
          (div_le_self (le_of_lt (hc_pos n)) (hlam_sq_ge1 n))
      _ = 2 * c n := by ring
  have hB_le : ∀ n τ, 0 ≤ τ →
      |modalCoeffB p.psi2 (p.omega2 (lam n)) (c n) (d n) τ| ≤ 2 * c n := by
    intro n τ hτ
    calc |modalCoeffB p.psi2 (p.omega2 (lam n)) (c n) (d n) τ|
      _ ≤ |c n| + c n / lam n ^ 2 := modalCoeffB_abs_le_of_bound p.psi2 (p.omega2 (lam n)) (c n)
          (hlam_sq_pos n) (p.omega2_sq (le_of_lt (h2 n))).symm (hd_cont n)
          (fun _ ↦ le_of_eq (abs_of_pos (hc_pos n))) hτ
      _ ≤ c n + c n := add_le_add (le_of_eq (abs_of_pos (hc_pos n)))
          (div_le_self (le_of_lt (hc_pos n)) (hlam_sq_ge1 n))
      _ = 2 * c n := by ring
  have hA'_le : ∀ n τ, 0 ≤ τ →
      |-lam n ^ 2 * modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (c n) (d n) τ + d n τ| ≤
        2 * (1 + lam n ^ 2) * c n := by
    intro n τ hτ
    calc |-lam n ^ 2 * modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (c n) (d n) τ + d n τ|
      _ ≤ |-lam n ^ 2 * modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (c n) (d n) τ| +
            |d n τ| := abs_add_le _ _
      _ = lam n ^ 2 * |modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (c n) (d n) τ| + c n := by
          rw [abs_mul, abs_neg, abs_pow, sq_abs, abs_of_pos (hc_pos n)]
      _ ≤ lam n ^ 2 * (2 * c n) + c n :=
          add_le_add (mul_le_mul_of_nonneg_left (hA_le n τ hτ) (sq_nonneg (lam n))) le_rfl
      _ ≤ 2 * (1 + lam n ^ 2) * c n := by linarith [hc_pos n]
  have hB'_le : ∀ n τ, 0 ≤ τ →
      |-lam n ^ 2 * modalCoeffB p.psi2 (p.omega2 (lam n)) (c n) (d n) τ + d n τ| ≤
        2 * (1 + lam n ^ 2) * c n := by
    intro n τ hτ
    calc |-lam n ^ 2 * modalCoeffB p.psi2 (p.omega2 (lam n)) (c n) (d n) τ + d n τ|
      _ ≤ |-lam n ^ 2 * modalCoeffB p.psi2 (p.omega2 (lam n)) (c n) (d n) τ| +
            |d n τ| := abs_add_le _ _
      _ = lam n ^ 2 * |modalCoeffB p.psi2 (p.omega2 (lam n)) (c n) (d n) τ| + c n := by
          rw [abs_mul, abs_neg, abs_pow, sq_abs, abs_of_pos (hc_pos n)]
      _ ≤ lam n ^ 2 * (2 * c n) + c n :=
          add_le_add (mul_le_mul_of_nonneg_left (hB_le n τ hτ) (sq_nonneg (lam n))) le_rfl
      _ ≤ 2 * (1 + lam n ^ 2) * c n := by linarith [hc_pos n]
  have hc_bd : ∀ n, |c n| ≤ 1 * ((1 / 2 : ℝ) ^ n / p.spectralModeWeight (lam n)) := fun n ↦ by
    rw [one_mul, abs_of_pos (hc_pos n)]
  have hc_b1 := (p.spectral_hasSummableSpatialModes1_of_bound lam c 1 zero_le_one hc_bd).1
  have hc_b2 := (p.spectral_hasSummableSpatialModes2_of_bound lam c 1 zero_le_one hc_bd).1
  have hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar (fun n ↦ p.spatialMode1 (lam n))
      (fun n ↦ modalCoeffA p.psi1 p.alphaBar (p.omega1 (lam n)) (c n) (d n) τ) :=
    fun τ hτ ↦ p.spectral_hasSummableSpatialModes1_of_bound lam _ 2 (by norm_num)
      fun n ↦ hA_le n τ (le_of_lt hτ)
  have hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 (fun n ↦ p.regSpatialMode2 (lam n))
      (fun n ↦ modalCoeffB p.psi2 (p.omega2 (lam n)) (c n) (d n) τ) :=
    fun τ hτ ↦ p.spectral_hasSummableSpatialModes2_of_bound lam _ 2 (by norm_num)
      fun n ↦ hB_le n τ (le_of_lt hτ)
  have ht₁ := p.spectral_hasSummableTimeModes1_of_bound lam _ _ 2 (by norm_num) hA_le hA'_le
  have ht₂ := p.spectral_hasSummableTimeModes2_of_bound lam _ _ 2 (by norm_num) hB_le hB'_le
  exact ⟨lam, c, d, hmono, hroot, hc_pos, fun n _ ↦ hc_pos n, hd_cont,
    p.spectral_joint_projection_series_isAdvRemovedSolution hdet lam c d hd_cont h1 h2 hroot hdist
      hc_b1 hc_b2 (fun _ ↦ hc_b1) (fun _ ↦ hc_b2) hs₁ hs₂ ht₁ ht₂⟩

private lemma det_pos_of_vel1_nonneg (p : PhysicalParams) (hβ₁ : 0 ≤ p.β₁) :
    0 < 1 + p.RBar * p.pe1 / p.alphaBar := by
  have hpe1 : 0 ≤ p.pe1 := mul_nonneg (div_nonneg (le_of_lt p.hL) (le_of_lt p.hα₂)) hβ₁
  have hterm : 0 ≤ p.RBar * p.pe1 / p.alphaBar :=
    div_nonneg (mul_nonneg p.RBar_nonneg hpe1) (le_of_lt p.alphaBar_pos)
  linarith

end PhysicalParams

/-! ### Section 4 Case Studies (`Fe–Al` and `Cu–Pb` Homogeneous Infinite-Series Witnesses) -/

/-- **Section 4 Case 1 (`Fe–Al`) Homogeneous Infinite-Series Witness**:
Existence of a strictly increasing eigenvalue sequence `lam : ℕ → ℝ` and strictly positive modal
coefficients `K : ℕ → ℝ` yielding a full dimensional infinite-series solution to
`IsDimensionalSolution 0 0` for `feAlCase1Params`. -/
theorem feAlCase1_nontrivial_homogeneous_series_solution :
    ∃ (lam K : ℕ → ℝ),
      StrictMono lam ∧
      (∀ n, feAlCase1Params.charFn (lam n) = 0) ∧
      (∀ n, 0 < K n) ∧
      feAlCase1Params.IsDimensionalSolution 0 0
        (fun x ↦ feAlCase1Params.T_r * (Real.exp (feAlCase1Params.chi1 * feAlCase1Params.yOfX x) *
          ∑' n, K n * feAlCase1Params.spatialMode1 (lam n) (feAlCase1Params.yOfX x)))
        (fun x ↦ feAlCase1Params.T_r * (Real.exp (feAlCase1Params.chi2 * feAlCase1Params.yOfX x) *
          ∑' n, K n * feAlCase1Params.regSpatialMode2 (lam n) (feAlCase1Params.yOfX x)))
        (feAlCase1Params.tempOfTheta (PhysicalParams.thetaOfAdvRemoved feAlCase1Params.chi1
          (fun y τ ↦ ∑' n, K n * Real.exp (-lam n ^ 2 * τ) *
            feAlCase1Params.spatialMode1 (lam n) y)))
        (feAlCase1Params.tempOfTheta (PhysicalParams.thetaOfAdvRemoved feAlCase1Params.chi2
          (fun y τ ↦ ∑' n, K n * Real.exp (-lam n ^ 2 * τ) *
            feAlCase1Params.regSpatialMode2 (lam n) y))) :=
  feAlCase1Params.exists_nontrivial_homogeneous_spectral_series_solution
    (feAlCase1Params.det_pos_of_vel1_nonneg (by change (0 : ℝ) ≤ 1 / 1000; norm_num))

/-- **Section 4 Case 2 (`Cu–Pb`) Homogeneous Infinite-Series Witness**:
Existence of a strictly increasing eigenvalue sequence `lam : ℕ → ℝ` and strictly positive modal
coefficients `K : ℕ → ℝ` yielding a full dimensional infinite-series solution to
`IsDimensionalSolution 0 0` for `cuPbCase2Params`. -/
theorem cuPbCase2_nontrivial_homogeneous_series_solution :
    ∃ (lam K : ℕ → ℝ),
      StrictMono lam ∧
      (∀ n, cuPbCase2Params.charFn (lam n) = 0) ∧
      (∀ n, 0 < K n) ∧
      cuPbCase2Params.IsDimensionalSolution 0 0
        (fun x ↦ cuPbCase2Params.T_r * (Real.exp (cuPbCase2Params.chi1 * cuPbCase2Params.yOfX x) *
          ∑' n, K n * cuPbCase2Params.spatialMode1 (lam n) (cuPbCase2Params.yOfX x)))
        (fun x ↦ cuPbCase2Params.T_r * (Real.exp (cuPbCase2Params.chi2 * cuPbCase2Params.yOfX x) *
          ∑' n, K n * cuPbCase2Params.regSpatialMode2 (lam n) (cuPbCase2Params.yOfX x)))
        (cuPbCase2Params.tempOfTheta (PhysicalParams.thetaOfAdvRemoved cuPbCase2Params.chi1
          (fun y τ ↦ ∑' n, K n * Real.exp (-lam n ^ 2 * τ) *
            cuPbCase2Params.spatialMode1 (lam n) y)))
        (cuPbCase2Params.tempOfTheta (PhysicalParams.thetaOfAdvRemoved cuPbCase2Params.chi2
          (fun y τ ↦ ∑' n, K n * Real.exp (-lam n ^ 2 * τ) *
            cuPbCase2Params.regSpatialMode2 (lam n) y))) :=
  cuPbCase2Params.exists_nontrivial_homogeneous_spectral_series_solution
    (cuPbCase2Params.det_pos_of_vel1_nonneg (by change (0 : ℝ) ≤ 2 / 1000; norm_num))

end

end Papers.arxiv_2410_19018
