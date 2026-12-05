module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koya Sakakibara, "Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis", arXiv:2408.00212 (2024-07-31), https://arxiv.org/abs/2408.00212v1. Original
paper copyright (c) 2024 Koya Sakakibara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_00212/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Dipole Simulation Method (DSM) and DSM-QR Foundations

This module formalizes the foundational definitions and Section 2–3 derivations of
Koya Sakakibara, *Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis* (`arXiv:2408.00212v1`, `main.tex`).

1. **DSM dipole kernel and potential approximation**: the directional derivative
   `dsmBasisKernel ζ ν z` of the planar Newtonian kernel `TauCeti.planarNewtonianKernel` with
   respect to the spatial variable `z` in direction `ν`, its complex real-part formula
   `-(2π)⁻¹ Re(ν / (z - ζ))`, harmonicity off the pole `ζ`, and harmonicity of finite
   linear combinations `dsmPotentialApprox`.
2. **Uniformly distributed points on concentric circles**: singular angles `singularAngle`,
   collocation angles `collocAngle`, singular points `dsmSingularPt`, unit outward dipole
   moments `dsmDipoleMoment`, and collocation points `dsmCollocPt`, together with sphere
   membership and closed-ball avoidance for `0 ≤ ρ < R`.
3. **Polar series expansion of the DSM kernel**: geometric-series and Fourier expansions in
   polar coordinates `z = r exp(i θ)` and `ζ = R exp(i φ)` for `0 ≤ r < R`, as well as the
   scaled `κ = ρ / R`, `s = r / ρ` factorization for `0 < ρ < R` and `0 ≤ r ≤ ρ`.
4. **General DSM-QR matrices, basis functions, and collocation system**: the trigonometric
   interpolation matrix `dsmBMatrix`, diagonal scaling matrices `dsmDMatrix` and
   `dsmDLeadingMatrix`, harmonic basis vectors `dsmFVec` and `dsmFComplex`, QR-stabilized
   basis maps `dsmBasisFromR` and `dsmBasisComplexFromR` (including `Qᵀ Q = 1` cancellation and
   global harmonicity), collocation matrix `dsmCollocMatrixFromR`, and right-hand side
   `dsmBoundaryRhs`.

## Main declarations

- `dsmBasisKernel`, `dsmBasisKernel_eq_neg_div_pi_re`, `harmonicAt_dsmBasisKernel`,
  `harmonicOnNhd_dsmBasisKernel`, `dsmPotentialApprox`, `harmonicOnNhd_dsmPotentialApprox`:
  dipole basis kernel, complex real-part formula, harmonicity, and DSM approximate potentials.
- `singularAngle`, `collocAngle`, `dsmSingularPt`, `dsmDipoleMoment`, `dsmCollocPt`:
  concentric circular point and dipole-moment arrangements.
- `hasSum_dsmBasisKernel_polar`, `hasSum_dsmBasisKernel_polar_expanded`,
  `hasSum_dsmBasisKernel_polar_scaled`: polar series expansions of the DSM dipole kernel.
- `dsmBMatrix`, `dsmDMatrix`, `dsmDLeadingMatrix`, `dsmFVec`, `dsmFComplex`, `dsmBasisFromR`,
  `dsmBasisComplexFromR`, `dsmBasisMatrix_qr_cancel`, `dsmCollocMatrixFromR`, `dsmBoundaryRhs`:
  DSM-QR matrix factorization, harmonic basis functions, and collocation system.

## Source correspondence

- Section 1 (`lines 183–192`): `collocAngle`, `singularAngle`, `dsmCollocPt`, `dsmSingularPt`.
- Section 2 (`\label{sec:DSM}`, `\eqref{eq:DLP}`, `lines 254–301`): `dsmBasisKernel`,
  `dsmPotentialApprox`, `harmonicOnNhd_dsmPotentialApprox`.
- Section 3 (`\label{sec:DSM-QR}`, `\eqref{eq:DSM-basis}`, `lines 302–384`):
  `dsmSingularPt`, `dsmDipoleMoment`, `dsmBasisKernel_eq_neg_div_pi_re`,
  `hasSum_dsmBasisKernel_polar`, `hasSum_dsmBasisKernel_polar_expanded`,
  `hasSum_dsmBasisKernel_polar_scaled`, `tendsto_dsmBMatrix_mul_dsmDMatrix_mulVec_dsmFVec`.
- Section 3 (`\eqref{eq:DSM-QR_basis}`, `\eqref{eq:DSM-QR_collocaiton-equation-matrix}`,
  `lines 386–439`): `dsmBMatrix`, `dsmDMatrix`, `dsmDLeadingMatrix`, `dsmFVec`, `dsmFComplex`,
  `dsmBasisFromR`, `dsmBasisComplexFromR`, `dsmBasisMatrix_qr_cancel`, `dsmCollocMatrixFromR`,
  `dsmBoundaryRhs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00212

open Complex Filter InnerProductSpace Matrix Metric Set Topology
open scoped ComplexConjugate RealInnerProductSpace

private lemma harmonicAt_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → ℂ → F) {z : ℂ} (hf : ∀ i ∈ s, HarmonicAt (f i) z) :
    HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : HarmonicAt (f a) z := hf a (Finset.mem_insert_self a s)
    have hs' : HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = f a + fun w ↦ ∑ i ∈ s, f i w := by
      ext w
      simp [Finset.sum_insert ha]
    rw [heq]
    exact ha'.add hs'

/-! ### 1. DSM dipole kernel and approximate potentials -/

section DipoleKernel

/-- The dipole-type method of fundamental solutions (DSM) basis kernel with pole `ζ` and dipole
moment `ν`, defined as the directional Fréchet derivative of the translated planar Newtonian
kernel `w ↦ TauCeti.planarNewtonianKernel (w - ζ)` at `z` in direction `ν`. -/
noncomputable def dsmBasisKernel (ζ ν z : ℂ) : ℝ :=
  fderiv ℝ (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - ζ)) z ν

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmBasisKernel`. -/
theorem dsmBasisKernel_def (ζ ν z : ℂ) :
    dsmBasisKernel ζ ν z =
      fderiv ℝ (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (w - ζ)) z ν :=
  rfl

@[simp, grind =]
theorem dsmBasisKernel_apply (ζ ν z : ℂ) :
    dsmBasisKernel ζ ν z =
      -((2 * Real.pi)⁻¹ * (‖z - ζ‖ ^ 2)⁻¹ * ⟪z - ζ, ν⟫_ℝ) := by
  rw [dsmBasisKernel_def, TauCeti.fderiv_planarNewtonianKernel_sub_apply]
  ring

/-- Away from the pole `ζ`, the DSM dipole kernel equals `-(2π)⁻¹ Re(ν / (z - ζ))`. -/
theorem dsmBasisKernel_eq_neg_div_pi_re {ζ ν z : ℂ} (hz : z ≠ ζ) :
    dsmBasisKernel ζ ν z = -(2 * Real.pi)⁻¹ * (ν / (z - ζ)).re := by
  have hsub : z - ζ ≠ 0 := sub_ne_zero.mpr hz
  have hnorm : ‖z - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hsub)
  have hdiv : (ν / (z - ζ)).re = ⟪z - ζ, ν⟫_ℝ / ‖z - ζ‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, ← mul_assoc,
      mul_comm (ν * starRingEnd ℂ (z - ζ)), Complex.re_ofReal_mul, ← Complex.inner,
      div_eq_mul_inv, mul_comm (⟪z - ζ, ν⟫_ℝ)]
  rw [dsmBasisKernel_apply, hdiv]
  field_simp [hnorm]

/-- The DSM dipole kernel `z ↦ dsmBasisKernel ζ ν z` is harmonic at every point `z ≠ ζ`. -/
theorem harmonicAt_dsmBasisKernel {ζ ν z : ℂ} (hz : z ≠ ζ) :
    HarmonicAt (dsmBasisKernel ζ ν) z := by
  let g : ℂ → ℂ := fun w ↦ -((2 * Real.pi : ℂ)⁻¹ * (ν / (w - ζ)))
  have hg : AnalyticAt ℂ g z := by
    have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - ζ) z :=
      analyticAt_id.sub analyticAt_const
    have hdiv : AnalyticAt ℂ (fun w : ℂ ↦ ν / (w - ζ)) z :=
      analyticAt_const.div hsub (sub_ne_zero.mpr hz)
    exact (analyticAt_const.mul hdiv).neg
  have heq : (fun w ↦ (g w).re) =ᶠ[𝓝 z] dsmBasisKernel ζ ν := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [dsmBasisKernel_eq_neg_div_pi_re hw]
    simp [g]
  exact (harmonicAt_congr_nhds heq).mp hg.harmonicAt_re

/-- The DSM dipole kernel `z ↦ dsmBasisKernel ζ ν z` is harmonic on the complement of its pole
`{ζ}ᶜ`. -/
theorem harmonicOnNhd_dsmBasisKernel (ζ ν : ℂ) :
    HarmonicOnNhd (dsmBasisKernel ζ ν) {ζ}ᶜ :=
  fun _ hz ↦ harmonicAt_dsmBasisKernel (Set.mem_compl_singleton_iff.mp hz)

/-- The DSM dipole kernel `z ↦ dsmBasisKernel ζ ν z` is continuous away from its pole `ζ`. -/
theorem continuousOn_dsmBasisKernel (ζ ν : ℂ) :
    ContinuousOn (dsmBasisKernel ζ ν) {ζ}ᶜ :=
  (harmonicOnNhd_dsmBasisKernel ζ ν).continuousOn

/-- Finite linear combination of DSM dipole kernels:
`u^{(N)}(z) = ∑ k, Q k * dsmBasisKernel (ζ k) (ν k) z`. -/
noncomputable def dsmPotentialApprox {N : ℕ} (ζ ν : Fin N → ℂ) (Q : Fin N → ℝ) (z : ℂ) : ℝ :=
  ∑ k : Fin N, Q k * dsmBasisKernel (ζ k) (ν k) z

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmPotentialApprox`. -/
theorem dsmPotentialApprox_def {N : ℕ} (ζ ν : Fin N → ℂ) (Q : Fin N → ℝ) (z : ℂ) :
    dsmPotentialApprox ζ ν Q z = ∑ k : Fin N, Q k * dsmBasisKernel (ζ k) (ν k) z :=
  rfl

/-- Every DSM approximate potential is harmonic at any point avoiding all singular poles `ζ k`. -/
theorem harmonicAt_dsmPotentialApprox {N : ℕ} {ζ ν : Fin N → ℂ} (Q : Fin N → ℝ) {z : ℂ}
    (hz : z ∈ (Set.range ζ)ᶜ) :
    HarmonicAt (dsmPotentialApprox ζ ν Q) z := by
  have heq : dsmPotentialApprox ζ ν Q =
      fun w ↦ ∑ k : Fin N, Q k • dsmBasisKernel (ζ k) (ν k) w := by
    ext w
    simp only [dsmPotentialApprox_def, smul_eq_mul]
  rw [heq]
  refine harmonicAt_finset_sum Finset.univ _ fun k _ ↦ ?_
  have hzk : z ≠ ζ k := fun h ↦ hz ⟨k, h.symm⟩
  exact (harmonicAt_dsmBasisKernel hzk).const_smul

/-- Every DSM approximate potential is harmonic on the complement of the singular poles
`(Set.range ζ)ᶜ`. -/
theorem harmonicOnNhd_dsmPotentialApprox {N : ℕ} (ζ ν : Fin N → ℂ) (Q : Fin N → ℝ) :
    HarmonicOnNhd (dsmPotentialApprox ζ ν Q) (Set.range ζ)ᶜ :=
  fun _ hz ↦ harmonicAt_dsmPotentialApprox Q hz

/-- If all singular poles satisfy `ρ ≤ ‖ζ k‖`, then the DSM approximate potential is harmonic on
the open disk `Metric.ball 0 ρ`. -/
theorem harmonicOnNhd_dsmPotentialApprox_ball {N : ℕ} {ζ ν : Fin N → ℂ} (Q : Fin N → ℝ)
    {ρ : ℝ} (hζ : ∀ k, ρ ≤ ‖ζ k‖) :
    HarmonicOnNhd (dsmPotentialApprox ζ ν Q) (Metric.ball 0 ρ) := by
  refine (harmonicOnNhd_dsmPotentialApprox ζ ν Q).mono fun z hz ⟨k, hk⟩ ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hlt : ‖ζ k‖ < ρ := hk ▸ hz
  exact absurd (hζ k) (not_le_of_gt hlt)

/-- If all singular poles lie strictly outside the closed disk of radius `ρ` (`∀ k, ρ < ‖ζ k‖`),
then the DSM approximate potential is harmonic on `Metric.ball 0 ρ` and continuous on its
closure. -/
theorem harmonicContOnCl_dsmPotentialApprox_ball {N : ℕ} {ζ ν : Fin N → ℂ} (Q : Fin N → ℝ)
    {ρ : ℝ} (hζ : ∀ k, ρ < ‖ζ k‖) :
    HarmonicContOnCl (dsmPotentialApprox ζ ν Q) (Metric.ball 0 ρ) := by
  refine ⟨harmonicOnNhd_dsmPotentialApprox_ball Q (fun k ↦ (hζ k).le), ?_⟩
  refine (harmonicOnNhd_dsmPotentialApprox ζ ν Q).continuousOn.mono fun z hz ⟨k, hk⟩ ↦ ?_
  have hz' : ‖z‖ ≤ ρ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall hz
  have hle : ‖ζ k‖ ≤ ρ := hk ▸ hz'
  exact absurd (hζ k) (not_lt_of_ge hle)

end DipoleKernel

/-! ### 2. Circular point and dipole-moment configurations -/

section CircularPoints

/-- Uniform angular coordinate `φ_k = 2π(k + 1) / N` for the `k`-th singular point. -/
noncomputable def singularAngle (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.pi * ((k : ℕ) + 1 : ℝ) / N

/-- Definitional formula for `Papers.arxiv_2408_00212.singularAngle`. -/
theorem singularAngle_def (N : ℕ) (k : Fin N) :
    singularAngle N k = 2 * Real.pi * ((k : ℕ) + 1 : ℝ) / N :=
  rfl

/-- Uniform angular coordinate `θ_j = 2π(j + 1) / P` for the `j`-th collocation point. -/
noncomputable def collocAngle (P : ℕ) (j : Fin P) : ℝ :=
  2 * Real.pi * ((j : ℕ) + 1 : ℝ) / P

/-- Definitional formula for `Papers.arxiv_2408_00212.collocAngle`. -/
theorem collocAngle_def (P : ℕ) (j : Fin P) :
    collocAngle P j = 2 * Real.pi * ((j : ℕ) + 1 : ℝ) / P :=
  rfl

/-- Singular point `ζ_k = R exp(i φ_k)` on the circle of radius `R`. -/
noncomputable def dsmSingularPt (R : ℝ) (N : ℕ) (k : Fin N) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * singularAngle N k)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmSingularPt`. -/
theorem dsmSingularPt_def (R : ℝ) (N : ℕ) (k : Fin N) :
    dsmSingularPt R N k = (R : ℂ) * Complex.exp (Complex.I * singularAngle N k) :=
  rfl

/-- Unit outward dipole moment `ν_k = exp(i φ_k)` at the `k`-th singular point. -/
noncomputable def dsmDipoleMoment (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp (Complex.I * singularAngle N k)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmDipoleMoment`. -/
theorem dsmDipoleMoment_def (N : ℕ) (k : Fin N) :
    dsmDipoleMoment N k = Complex.exp (Complex.I * singularAngle N k) :=
  rfl

/-- Collocation point `x_j = ρ exp(i θ_j)` on the boundary circle of radius `ρ`. -/
noncomputable def dsmCollocPt (ρ : ℝ) (P : ℕ) (j : Fin P) : ℂ :=
  (ρ : ℂ) * Complex.exp (Complex.I * collocAngle P j)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmCollocPt`. -/
theorem dsmCollocPt_def (ρ : ℝ) (P : ℕ) (j : Fin P) :
    dsmCollocPt ρ P j = (ρ : ℂ) * Complex.exp (Complex.I * collocAngle P j) :=
  rfl

@[simp, grind =]
theorem norm_dsmDipoleMoment (N : ℕ) (k : Fin N) : ‖dsmDipoleMoment N k‖ = 1 := by
  rw [dsmDipoleMoment_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp, grind =]
theorem norm_dsmSingularPt (R : ℝ) (N : ℕ) (k : Fin N) : ‖dsmSingularPt R N k‖ = |R| := by
  rw [dsmSingularPt_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `0 ≤ R`, the singular point `dsmSingularPt R N k` has norm `R`. -/
theorem norm_dsmSingularPt_of_nonneg {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (k : Fin N) :
    ‖dsmSingularPt R N k‖ = R := by
  rw [norm_dsmSingularPt, abs_of_nonneg hR]

@[simp, grind =]
theorem norm_dsmCollocPt (ρ : ℝ) (P : ℕ) (j : Fin P) : ‖dsmCollocPt ρ P j‖ = |ρ| := by
  rw [dsmCollocPt_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `0 ≤ ρ`, the collocation point `dsmCollocPt ρ P j` has norm `ρ`. -/
theorem norm_dsmCollocPt_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (P : ℕ) (j : Fin P) :
    ‖dsmCollocPt ρ P j‖ = ρ := by
  rw [norm_dsmCollocPt, abs_of_nonneg hρ]

/-- Every dipole moment `dsmDipoleMoment N k` lies on the unit circle `Metric.sphere 0 1`. -/
theorem dsmDipoleMoment_mem_sphere (N : ℕ) (k : Fin N) :
    dsmDipoleMoment N k ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_dsmDipoleMoment]

/-- For `0 ≤ R`, every singular point lies on `Metric.sphere 0 R`. -/
theorem dsmSingularPt_mem_sphere {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (k : Fin N) :
    dsmSingularPt R N k ∈ Metric.sphere (0 : ℂ) R := by
  rw [Metric.mem_sphere, dist_zero_right, norm_dsmSingularPt_of_nonneg hR]

/-- For `0 ≤ ρ`, every collocation point lies on `Metric.sphere 0 ρ`. -/
theorem dsmCollocPt_mem_sphere {ρ : ℝ} (hρ : 0 ≤ ρ) (P : ℕ) (j : Fin P) :
    dsmCollocPt ρ P j ∈ Metric.sphere (0 : ℂ) ρ := by
  rw [Metric.mem_sphere, dist_zero_right, norm_dsmCollocPt_of_nonneg hρ]

/-- For `0 ≤ ρ`, every collocation point lies in `Metric.closedBall 0 ρ`. -/
theorem dsmCollocPt_mem_closedBall {ρ : ℝ} (hρ : 0 ≤ ρ) (P : ℕ) (j : Fin P) :
    dsmCollocPt ρ P j ∈ Metric.closedBall (0 : ℂ) ρ :=
  Metric.sphere_subset_closedBall (dsmCollocPt_mem_sphere hρ P j)

/-- When `0 ≤ ρ < R`, every singular point lies outside the closed disk `Metric.closedBall 0 ρ`. -/
theorem dsmSingularPt_notMem_closedBall {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (N : ℕ) (k : Fin N) :
    dsmSingularPt R N k ∉ Metric.closedBall (0 : ℂ) ρ := by
  rw [Metric.mem_closedBall, dist_zero_right,
    norm_dsmSingularPt_of_nonneg (hρ.trans hρR.le)]
  exact not_le_of_gt hρR

/-- When `0 ≤ ρ < R`, no singular point coincides with any collocation point. -/
theorem dsmSingularPt_ne_dsmCollocPt {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (N P : ℕ) (k : Fin N) (j : Fin P) :
    dsmSingularPt R N k ≠ dsmCollocPt ρ P j := by
  intro h
  have hmem := dsmCollocPt_mem_closedBall hρ P j
  rw [← h] at hmem
  exact dsmSingularPt_notMem_closedBall hρ hρR N k hmem

/-- For `0 < R`, normalizing `dsmSingularPt R N k` yields `dsmDipoleMoment N k`. -/
theorem dsmSingularPt_div_norm {R : ℝ} (hR : 0 < R) (N : ℕ) (k : Fin N) :
    dsmSingularPt R N k / ‖dsmSingularPt R N k‖ = dsmDipoleMoment N k := by
  rw [norm_dsmSingularPt_of_nonneg hR.le, dsmSingularPt_def, dsmDipoleMoment_def]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [mul_div_cancel_left₀ _ hR']

/-- The dipole moment `dsmDipoleMoment N k` is `(exp (2πi / N)) ^ (k + 1)`. -/
theorem dsmDipoleMoment_eq_pow (N : ℕ) (k : Fin N) :
    dsmDipoleMoment N k = Complex.exp (2 * Real.pi * Complex.I / N) ^ ((k : ℕ) + 1) := by
  rw [dsmDipoleMoment_def, singularAngle_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The singular point `dsmSingularPt R N k` is `R * (exp (2πi / N)) ^ (k + 1)`. -/
theorem dsmSingularPt_eq_mul_pow (R : ℝ) (N : ℕ) (k : Fin N) :
    dsmSingularPt R N k =
      (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I / N) ^ ((k : ℕ) + 1) := by
  rw [dsmSingularPt_def, ← dsmDipoleMoment_def, dsmDipoleMoment_eq_pow]

/-- For `0 ≤ R`, a DSM approximate potential with singular points `dsmSingularPt R N` is
harmonic on `Metric.ball 0 R`. -/
theorem harmonicOnNhd_dsmPotentialApprox_disk {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (Q : Fin N → ℝ) :
    HarmonicOnNhd (dsmPotentialApprox (dsmSingularPt R N) (dsmDipoleMoment N) Q)
      (Metric.ball 0 R) :=
  harmonicOnNhd_dsmPotentialApprox_ball Q fun k ↦ by
    rw [norm_dsmSingularPt_of_nonneg hR]

/-- For `0 ≤ ρ < R`, a DSM approximate potential with singular points `dsmSingularPt R N` is
harmonic on `Metric.ball 0 ρ` and continuous on its closure. -/
theorem harmonicContOnCl_dsmPotentialApprox_disk {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (N : ℕ) (Q : Fin N → ℝ) :
    HarmonicContOnCl (dsmPotentialApprox (dsmSingularPt R N) (dsmDipoleMoment N) Q)
      (Metric.ball 0 ρ) :=
  harmonicContOnCl_dsmPotentialApprox_ball Q fun k ↦ by
    rw [norm_dsmSingularPt_of_nonneg (hρ.trans hρR.le)]
    exact hρR

end CircularPoints

/-! ### 3. Polar series expansion of the DSM dipole kernel -/

section PolarSeries

/-- Geometric-series Fourier expansion of the DSM dipole kernel in polar coordinates:
for `0 ≤ r < R`,
`dsmBasisKernel (R exp(iφ)) (exp(iφ)) (r exp(iθ)) = (2πR)⁻¹ ∑_{n≥0} (r/R)^n cos(n(θ - φ))`. -/
theorem hasSum_dsmBasisKernel_polar {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (θ φ : ℝ) :
    HasSum (fun n : ℕ ↦ (2 * Real.pi * R)⁻¹ * ((r / R) ^ n * Real.cos (n * (θ - φ))))
      (dsmBasisKernel ((R : ℂ) * Complex.exp (Complex.I * φ)) (Complex.exp (Complex.I * φ))
        ((r : ℂ) * Complex.exp (Complex.I * θ))) := by
  let ζ : ℂ := (R : ℂ) * Complex.exp (Complex.I * φ)
  let ν : ℂ := Complex.exp (Complex.I * φ)
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  let q : ℂ := ((r / R : ℝ) : ℂ) * Complex.exp (Complex.I * (θ - φ))
  have hζ_norm : ‖ζ‖ = R := by
    rw [show ζ = (R : ℂ) * Complex.exp (Complex.I * φ) from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_norm : ‖z‖ = r := by
    rw [show z = (r : ℂ) * Complex.exp (Complex.I * θ) from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr0, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hzζ : z ≠ ζ := by
    intro h
    have hnorm : ‖z‖ = ‖ζ‖ := congrArg norm h
    rw [hz_norm, hζ_norm] at hnorm
    exact hrR.ne hnorm
  have hq_norm : ‖q‖ < 1 := by
    rw [show q = ((r / R : ℝ) : ℂ) * Complex.exp (Complex.I * (θ - φ)) from rfl, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hR.le),
      ← Complex.ofReal_sub, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      div_lt_one hR]
    exact hrR
  have hζ_ne : ζ ≠ 0 := by
    rw [← norm_ne_zero_iff, hζ_norm]
    exact hR.ne'
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hq_eq : q = z / ζ := by
    have hexp : Complex.exp (Complex.I * ((θ : ℂ) - φ)) =
        Complex.exp (Complex.I * θ) / Complex.exp (Complex.I * φ) := by
      rw [← Complex.exp_sub, mul_sub]
    simp only [q, z, ζ, Complex.ofReal_div]
    rw [hexp, mul_div_mul_comm]
  have hsum_val : (((2 * Real.pi * R : ℝ)⁻¹ : ℂ) * (1 - q)⁻¹) =
      -(((2 * Real.pi : ℝ)⁻¹ : ℂ) * (ν / (z - ζ))) := by
    have hsub_ne : z - ζ ≠ 0 := sub_ne_zero.mpr hzζ
    have hinv : (1 - q)⁻¹ = -ζ / (z - ζ) := by
      rw [hq_eq, one_sub_div hζ_ne, inv_div, ← neg_sub z ζ, div_neg, neg_div]
    rw [hinv]
    have hζ_eq : ζ = (R : ℂ) * ν := rfl
    rw [hζ_eq]
    push_cast
    field_simp [hR_ne, hsub_ne]
  have hgeom := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left
    (((2 * Real.pi * R : ℝ)⁻¹ : ℂ))
  have hre := Complex.reCLM.hasSum hgeom
  rw [Complex.reCLM_apply, hsum_val] at hre
  have htarget : (-(((2 * Real.pi : ℝ)⁻¹ : ℂ) * (ν / (z - ζ)))).re =
      dsmBasisKernel ζ ν z := by
    rw [dsmBasisKernel_eq_neg_div_pi_re hzζ, Complex.neg_re, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, neg_mul]
  rw [htarget] at hre
  refine hre.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have hqpow : q ^ n =
      (((r / R) ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * (θ - φ) : ℝ) : ℂ)) := by
    simp only [q, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · push_cast
      rfl
    · congr 1
      push_cast
      ring
  rw [hqpow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, mul_assoc]

/-- Expanded Fourier series of the DSM dipole kernel separating the constant `n = 0` term:
for `0 ≤ r < R`,
`dsmBasisKernel (R exp(iφ)) (exp(iφ)) (r exp(iθ)) - (2πR)⁻¹` equals
`∑_{n≥0} (2πR)⁻¹ (r/R)^(n+1) (cos((n+1)θ) cos((n+1)φ) + sin((n+1)θ) sin((n+1)φ))`. -/
theorem hasSum_dsmBasisKernel_polar_expanded {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r)
    (hrR : r < R) (θ φ : ℝ) :
    HasSum (fun n : ℕ ↦ (2 * Real.pi * R)⁻¹ * ((r / R) ^ (n + 1) *
        (Real.cos ((n + 1 : ℝ) * θ) * Real.cos ((n + 1 : ℝ) * φ) +
          Real.sin ((n + 1 : ℝ) * θ) * Real.sin ((n + 1 : ℝ) * φ))))
      (dsmBasisKernel ((R : ℂ) * Complex.exp (Complex.I * φ)) (Complex.exp (Complex.I * φ))
        ((r : ℂ) * Complex.exp (Complex.I * θ)) - (2 * Real.pi * R)⁻¹) := by
  have hbase := (hasSum_nat_add_iff' 1).mpr (hasSum_dsmBasisKernel_polar hR hr0 hrR θ φ)
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero,
    mul_one] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hcos : Real.cos (((n + 1 : ℕ) : ℝ) * (θ - φ)) =
      Real.cos ((n + 1 : ℝ) * θ) * Real.cos ((n + 1 : ℝ) * φ) +
        Real.sin ((n + 1 : ℝ) * θ) * Real.sin ((n + 1 : ℝ) * φ) := by
    rw [show (((n + 1 : ℕ) : ℝ) * (θ - φ)) = (n + 1 : ℝ) * θ - (n + 1 : ℝ) * φ by
      push_cast; ring]
    exact Real.cos_sub _ _
  rw [hcos]

/-- `tsum` form of `hasSum_dsmBasisKernel_polar_expanded`. -/
theorem dsmBasisKernel_polar_eq_tsum {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (θ φ : ℝ) :
    dsmBasisKernel ((R : ℂ) * Complex.exp (Complex.I * φ)) (Complex.exp (Complex.I * φ))
        ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      (2 * Real.pi * R)⁻¹ * (1 + ∑' n : ℕ, (r / R) ^ (n + 1) *
        (Real.cos ((n + 1 : ℝ) * θ) * Real.cos ((n + 1 : ℝ) * φ) +
          Real.sin ((n + 1 : ℝ) * θ) * Real.sin ((n + 1 : ℝ) * φ))) := by
  have h := (hasSum_dsmBasisKernel_polar_expanded hR hr0 hrR θ φ).tsum_eq
  rw [mul_add, mul_one, ← tsum_mul_left, h]
  ring

/-- Scaled Fourier series of the DSM dipole kernel with `κ = ρ / R` and `s = r / ρ` for
`0 < ρ < R` and `0 ≤ r ≤ ρ`. -/
theorem hasSum_dsmBasisKernel_polar_scaled {ρ R r : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (θ φ : ℝ) :
    HasSum (fun n : ℕ ↦ (2 * Real.pi * R)⁻¹ * ((ρ / R) ^ (n + 1) *
        (Real.sin ((n + 1 : ℝ) * φ) * ((r / ρ) ^ (n + 1) * Real.sin ((n + 1 : ℝ) * θ)) +
          Real.cos ((n + 1 : ℝ) * φ) * ((r / ρ) ^ (n + 1) * Real.cos ((n + 1 : ℝ) * θ)))))
      (dsmBasisKernel ((R : ℂ) * Complex.exp (Complex.I * φ)) (Complex.exp (Complex.I * φ))
        ((r : ℂ) * Complex.exp (Complex.I * θ)) - (2 * Real.pi * R)⁻¹) := by
  have hbase := hasSum_dsmBasisKernel_polar_expanded (hρ.trans hρR) hr0 (hrρ.trans_lt hρR) θ φ
  refine hbase.congr_fun fun n ↦ ?_
  have hratio : r / R = (ρ / R) * (r / ρ) := by
    field_simp [hρ.ne']
  rw [hratio, mul_pow]
  ring

/-- `tsum` form of `hasSum_dsmBasisKernel_polar_scaled`. -/
theorem dsmBasisKernel_polar_scaled_eq_tsum {ρ R r : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (θ φ : ℝ) :
    dsmBasisKernel ((R : ℂ) * Complex.exp (Complex.I * φ)) (Complex.exp (Complex.I * φ))
        ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      (2 * Real.pi * R)⁻¹ * (1 + ∑' n : ℕ, (ρ / R) ^ (n + 1) *
        (Real.sin ((n + 1 : ℝ) * φ) * ((r / ρ) ^ (n + 1) * Real.sin ((n + 1 : ℝ) * θ)) +
          Real.cos ((n + 1 : ℝ) * φ) * ((r / ρ) ^ (n + 1) * Real.cos ((n + 1 : ℝ) * θ)))) := by
  have h := (hasSum_dsmBasisKernel_polar_scaled hρ hρR hr0 hrρ θ φ).tsum_eq
  rw [mul_add, mul_one, ← tsum_mul_left, h]
  ring

end PolarSeries

/-! ### 4. General DSM-QR matrices, basis functions, and collocation system -/

section DSMQRMatrices

/-- The trigonometric collocation-of-poles matrix `B ∈ ℝ^{N × (2M + 1)}` with entries
`1, sin φ_k, cos φ_k, …, sin(M φ_k), cos(M φ_k)` in row `k`. -/
noncomputable def dsmBMatrix (N M : ℕ) : Matrix (Fin N) (Fin (2 * M + 1)) ℝ :=
  Matrix.of fun k p ↦
    if p.val % 2 = 0 then Real.cos (((p.val + 1) / 2 : ℕ) * singularAngle N k)
    else Real.sin (((p.val + 1) / 2 : ℕ) * singularAngle N k)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmBMatrix`. -/
theorem dsmBMatrix_def (N M : ℕ) :
    dsmBMatrix N M = Matrix.of fun k p ↦
      if p.val % 2 = 0 then Real.cos (((p.val + 1) / 2 : ℕ) * singularAngle N k)
      else Real.sin (((p.val + 1) / 2 : ℕ) * singularAngle N k) :=
  rfl

@[simp, grind =]
theorem dsmBMatrix_apply (N M : ℕ) (k : Fin N) (p : Fin (2 * M + 1)) :
    dsmBMatrix N M k p =
      if p.val % 2 = 0 then Real.cos (((p.val + 1) / 2 : ℕ) * singularAngle N k)
      else Real.sin (((p.val + 1) / 2 : ℕ) * singularAngle N k) :=
  rfl

/-- The first column (index `0`) of `dsmBMatrix` is identically `1`. -/
theorem dsmBMatrix_col_zero (N M : ℕ) (k : Fin N) :
    dsmBMatrix N M k 0 = 1 := by
  simp [dsmBMatrix_apply]

/-- Diagonal scaling matrix `D = diag(1, κ, κ, …, κ^M, κ^M)` with `κ = ρ / R`. -/
noncomputable def dsmDMatrix (ρ R : ℝ) (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  Matrix.diagonal fun p ↦ (ρ / R) ^ ((p.val + 1) / 2)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmDMatrix`. -/
theorem dsmDMatrix_def (ρ R : ℝ) (M : ℕ) :
    dsmDMatrix ρ R M = Matrix.diagonal fun p ↦ (ρ / R) ^ ((p.val + 1) / 2) :=
  rfl

@[simp, grind =]
theorem dsmDMatrix_apply (ρ R : ℝ) (M : ℕ) (p q : Fin (2 * M + 1)) :
    dsmDMatrix ρ R M p q = if p = q then (ρ / R) ^ ((p.val + 1) / 2) else 0 := by
  rw [dsmDMatrix_def, Matrix.diagonal_apply]

/-- For `0 < ρ` and `0 < R`, `dsmDMatrix ρ R M` is a unit in
`Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ`. -/
theorem isUnit_dsmDMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (M : ℕ) :
    IsUnit (dsmDMatrix ρ R M) := by
  rw [dsmDMatrix_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro p
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (div_pos hρ hR).ne')

/-- The `N × N` leading principal submatrix `D_N = diag(1, κ, κ, …)` of `D`. -/
noncomputable def dsmDLeadingMatrix (ρ R : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ (ρ / R) ^ ((i.val + 1) / 2)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmDLeadingMatrix`. -/
theorem dsmDLeadingMatrix_def (ρ R : ℝ) (N : ℕ) :
    dsmDLeadingMatrix ρ R N = Matrix.diagonal fun i ↦ (ρ / R) ^ ((i.val + 1) / 2) :=
  rfl

@[simp, grind =]
theorem dsmDLeadingMatrix_apply (ρ R : ℝ) (N : ℕ) (i j : Fin N) :
    dsmDLeadingMatrix ρ R N i j = if i = j then (ρ / R) ^ ((i.val + 1) / 2) else 0 := by
  rw [dsmDLeadingMatrix_def, Matrix.diagonal_apply]

/-- When `N ≤ 2 * M + 1`, `dsmDLeadingMatrix ρ R N` coincides with the `N × N` leading
principal submatrix of `dsmDMatrix ρ R M`. -/
theorem dsmDLeadingMatrix_eq_submatrix {ρ R : ℝ} {M N : ℕ} (h : N ≤ 2 * M + 1) :
    dsmDLeadingMatrix ρ R N = (dsmDMatrix ρ R M).submatrix (Fin.castLE h) (Fin.castLE h) := by
  ext i j
  simp [dsmDLeadingMatrix_apply, dsmDMatrix_apply, Fin.ext_iff]

/-- For `0 < ρ` and `0 < R`, `dsmDLeadingMatrix ρ R N` is a unit in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem isUnit_dsmDLeadingMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (N : ℕ) :
    IsUnit (dsmDLeadingMatrix ρ R N) := by
  rw [dsmDLeadingMatrix_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (div_pos hρ hR).ne')

/-- Explicit formula for the inverse `(dsmDLeadingMatrix ρ R N)⁻¹` when `0 < ρ` and `0 < R`. -/
theorem inv_dsmDLeadingMatrix {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (N : ℕ) :
    (dsmDLeadingMatrix ρ R N)⁻¹ = Matrix.diagonal fun i ↦ (R / ρ) ^ ((i.val + 1) / 2) := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [dsmDLeadingMatrix_def, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · rw [← mul_pow]
    have hmul : (R / ρ) * (ρ / R) = 1 := by field_simp [hρ.ne', hR.ne']
    rw [hmul, one_pow]
  · rfl

/-- The harmonic polar basis vector `F(s, θ) = (1, s sin θ, s cos θ, …, s^M sin Mθ, s^M cos Mθ)^⊤`
in `ℝ^{2M + 1}`. -/
noncomputable def dsmFVec (M : ℕ) (s θ : ℝ) : Fin (2 * M + 1) → ℝ := fun p ↦
  if p.val % 2 = 0 then s ^ ((p.val + 1) / 2) * Real.cos (((p.val + 1) / 2 : ℕ) * θ)
  else s ^ ((p.val + 1) / 2) * Real.sin (((p.val + 1) / 2 : ℕ) * θ)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmFVec`. -/
theorem dsmFVec_def (M : ℕ) (s θ : ℝ) :
    dsmFVec M s θ = fun p ↦
      if p.val % 2 = 0 then s ^ ((p.val + 1) / 2) * Real.cos (((p.val + 1) / 2 : ℕ) * θ)
      else s ^ ((p.val + 1) / 2) * Real.sin (((p.val + 1) / 2 : ℕ) * θ) :=
  rfl

@[simp, grind =]
theorem dsmFVec_apply (M : ℕ) (s θ : ℝ) (p : Fin (2 * M + 1)) :
    dsmFVec M s θ p =
      if p.val % 2 = 0 then s ^ ((p.val + 1) / 2) * Real.cos (((p.val + 1) / 2 : ℕ) * θ)
      else s ^ ((p.val + 1) / 2) * Real.sin (((p.val + 1) / 2 : ℕ) * θ) :=
  rfl

/-- The zeroth entry of `dsmFVec M s θ` is identically `1`. -/
theorem dsmFVec_zero (M : ℕ) (s θ : ℝ) : dsmFVec M s θ 0 = 1 := by
  simp [dsmFVec_apply]

private lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ q ∈ Finset.range (2 * M), f q = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The matrix-vector product `(B D) *ᵥ F(r/ρ, θ)` equals the `(M + 1)`-term Fourier truncation
of the DSM dipole kernel expansion at each singular point `k`. -/
theorem dsmBMatrix_mul_dsmDMatrix_mulVec_dsmFVec (N M : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (R r θ : ℝ) (k : Fin N) :
    ((dsmBMatrix N M * dsmDMatrix ρ R M) *ᵥ dsmFVec M (r / ρ) θ) k =
      ∑ m ∈ Finset.range (M + 1),
        (r / R) ^ m * Real.cos ((m : ℝ) * (θ - singularAngle N k)) := by
  have hD : dsmDMatrix ρ R M *ᵥ dsmFVec M (r / ρ) θ =
      fun p ↦ (ρ / R) ^ ((p.val + 1) / 2) * dsmFVec M (r / ρ) θ p := by
    ext p
    rw [dsmDMatrix_def, Matrix.mulVec_diagonal]
  rw [← Matrix.mulVec_mulVec, hD]
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ p : Fin (2 * M + 1),
      dsmBMatrix N M k p * ((ρ / R) ^ ((p.val + 1) / 2) * dsmFVec M (r / ρ) θ p) =
        (if p.val % 2 = 0 then Real.cos (((p.val + 1) / 2 : ℕ) * singularAngle N k)
          else Real.sin (((p.val + 1) / 2 : ℕ) * singularAngle N k)) *
          ((ρ / R) ^ ((p.val + 1) / 2) *
            (if p.val % 2 = 0 then
                (r / ρ) ^ ((p.val + 1) / 2) * Real.cos (((p.val + 1) / 2 : ℕ) * θ)
              else (r / ρ) ^ ((p.val + 1) / 2) * Real.sin (((p.val + 1) / 2 : ℕ) * θ))) := by
    intro p
    rw [dsmBMatrix_apply, dsmFVec_apply]
  simp_rw [hterm]
  let g : ℕ → ℝ := fun q ↦
    (if q % 2 = 0 then Real.cos (((q + 1) / 2 : ℕ) * singularAngle N k)
      else Real.sin (((q + 1) / 2 : ℕ) * singularAngle N k)) *
      ((ρ / R) ^ ((q + 1) / 2) *
        (if q % 2 = 0 then (r / ρ) ^ ((q + 1) / 2) * Real.cos (((q + 1) / 2 : ℕ) * θ)
          else (r / ρ) ^ ((q + 1) / 2) * Real.sin (((q + 1) / 2 : ℕ) * θ)))
  have hfin : ∑ p : Fin (2 * M + 1), g p.val = ∑ q ∈ Finset.range (2 * M + 1), g q :=
    Fin.sum_univ_eq_sum_range g (2 * M + 1)
  change ∑ p : Fin (2 * M + 1), g p.val = _
  rw [hfin, add_comm (2 * M) 1, Finset.sum_range_add, Finset.sum_range_one, sum_range_two_mul]
  have hg0 : g 0 = (r / R) ^ 0 * Real.cos ((0 : ℕ) * (θ - singularAngle N k)) := by
    simp [g]
  have hgpair : ∀ m : ℕ, g (1 + 2 * m) + g (1 + (2 * m + 1)) =
      (r / R) ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * (θ - singularAngle N k)) := by
    intro m
    have hm1 : (1 + 2 * m) % 2 = 1 := by omega
    have hm2 : (1 + (2 * m + 1)) % 2 = 0 := by omega
    have hd1 : (1 + 2 * m + 1) / 2 = m + 1 := by omega
    have hd2 : (1 + (2 * m + 1) + 1) / 2 = m + 1 := by omega
    simp only [g, hm1, hm2, hd1, hd2, one_ne_zero, ↓reduceIte]
    have hratio : (ρ / R) ^ (m + 1) * (r / ρ) ^ (m + 1) = (r / R) ^ (m + 1) := by
      rw [← mul_pow]
      congr 1
      field_simp [hρ]
    have hcos : Real.cos (((m + 1 : ℕ) : ℝ) * (θ - singularAngle N k)) =
        Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * singularAngle N k) +
          Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * singularAngle N k) := by
      rw [mul_sub]
      exact Real.cos_sub _ _
    rw [hcos]
    calc
      Real.sin (((m + 1 : ℕ) : ℝ) * singularAngle N k) *
            ((ρ / R) ^ (m + 1) * ((r / ρ) ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ))) +
          Real.cos (((m + 1 : ℕ) : ℝ) * singularAngle N k) *
            ((ρ / R) ^ (m + 1) * ((r / ρ) ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)))
          = ((ρ / R) ^ (m + 1) * (r / ρ) ^ (m + 1)) *
              (Real.cos (((m + 1 : ℕ) : ℝ) * θ) *
                  Real.cos (((m + 1 : ℕ) : ℝ) * singularAngle N k) +
                Real.sin (((m + 1 : ℕ) : ℝ) * θ) *
                  Real.sin (((m + 1 : ℕ) : ℝ) * singularAngle N k)) := by
            ring
      _ = (r / R) ^ (m + 1) *
            (Real.cos (((m + 1 : ℕ) : ℝ) * θ) *
                Real.cos (((m + 1 : ℕ) : ℝ) * singularAngle N k) +
              Real.sin (((m + 1 : ℕ) : ℝ) * θ) *
                Real.sin (((m + 1 : ℕ) : ℝ) * singularAngle N k)) := by
            rw [hratio]
  rw [hg0]
  simp_rw [hgpair]
  rw [Finset.sum_range_succ', add_comm (∑ x ∈ Finset.range M, _)]

/-- As the truncation order `M → ∞`, `(2πR)⁻¹ ((B D) *ᵥ F(r/ρ, θ)) k` converges to the exact
DSM dipole kernel `dsmBasisKernel (dsmSingularPt R N k) (dsmDipoleMoment N k) (r exp(iθ))`. -/
theorem tendsto_dsmBMatrix_mul_dsmDMatrix_mulVec_dsmFVec {ρ R r : ℝ} (hρ : ρ ≠ 0)
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (N : ℕ) (k : Fin N) (θ : ℝ) :
    Tendsto
      (fun M : ℕ ↦
        (2 * Real.pi * R)⁻¹ * ((dsmBMatrix N M * dsmDMatrix ρ R M) *ᵥ dsmFVec M (r / ρ) θ) k)
      atTop
      (𝓝 (dsmBasisKernel (dsmSingularPt R N k) (dsmDipoleMoment N k)
        ((r : ℂ) * Complex.exp (Complex.I * θ)))) := by
  have hsum := (hasSum_dsmBasisKernel_polar hR hr0 hrR θ (singularAngle N k)).tendsto_sum_nat
  rw [← dsmSingularPt_def, ← dsmDipoleMoment_def] at hsum
  have hstep : Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
      (2 * Real.pi * R)⁻¹ * ((r / R) ^ i * Real.cos ((i : ℝ) * (θ - singularAngle N k))))
      atTop
      (𝓝 (dsmBasisKernel (dsmSingularPt R N k) (dsmDipoleMoment N k)
        ((r : ℂ) * Complex.exp (Complex.I * θ)))) :=
    hsum.comp (tendsto_add_atTop_nat 1)
  refine hstep.congr fun M ↦ ?_
  rw [dsmBMatrix_mul_dsmDMatrix_mulVec_dsmFVec N M hρ R r θ k, Finset.mul_sum]

/-- Complex-analytic harmonic basis vector `F_ℂ(z) ∈ ℝ^{2M + 1}` whose entries are `1` and the
real/imaginary parts of `(z / ρ)^m` for `m = 1, …, M`. -/
noncomputable def dsmFComplex (M : ℕ) (ρ : ℝ) (z : ℂ) : Fin (2 * M + 1) → ℝ := fun p ↦
  if p.val % 2 = 0 then ((z / ρ) ^ ((p.val + 1) / 2)).re
  else ((z / ρ) ^ ((p.val + 1) / 2)).im

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmFComplex`. -/
theorem dsmFComplex_def (M : ℕ) (ρ : ℝ) (z : ℂ) :
    dsmFComplex M ρ z = fun p ↦
      if p.val % 2 = 0 then ((z / ρ) ^ ((p.val + 1) / 2)).re
      else ((z / ρ) ^ ((p.val + 1) / 2)).im :=
  rfl

@[simp, grind =]
theorem dsmFComplex_apply (M : ℕ) (ρ : ℝ) (z : ℂ) (p : Fin (2 * M + 1)) :
    dsmFComplex M ρ z p =
      if p.val % 2 = 0 then ((z / ρ) ^ ((p.val + 1) / 2)).re
      else ((z / ρ) ^ ((p.val + 1) / 2)).im :=
  rfl

/-- In polar coordinates `z = r exp(i θ)` with `ρ ≠ 0`, `dsmFComplex M ρ z` reduces to
`dsmFVec M (r / ρ) θ`. -/
theorem dsmFComplex_polar {M : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (r θ : ℝ) :
    dsmFComplex M ρ ((r : ℂ) * Complex.exp (Complex.I * θ)) = dsmFVec M (r / ρ) θ := by
  ext p
  rw [dsmFComplex_apply, dsmFVec_apply]
  have hdiv : ((r : ℂ) * Complex.exp (Complex.I * θ)) / (ρ : ℂ) =
      ((r / ρ : ℝ) : ℂ) * Complex.exp (Complex.I * θ) := by
    refine (div_eq_iff (Complex.ofReal_ne_zero.mpr hρ)).mpr ?_
    rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_cancel₀ r hρ]
  have hpow : (((r : ℂ) * Complex.exp (Complex.I * θ)) / (ρ : ℂ)) ^ ((p.val + 1) / 2) =
      (((r / ρ) ^ ((p.val + 1) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((((p.val + 1) / 2 : ℕ) * θ : ℝ) : ℂ)) := by
    rw [hdiv, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · push_cast
      rfl
    · congr 1
      push_cast
      ring
  rw [hpow]
  split_ifs
  · rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

/-- `dsmFComplex M ρ` is globally continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_dsmFComplex (M : ℕ) (ρ : ℝ) : Continuous (dsmFComplex M ρ) := by
  refine continuous_pi fun p ↦ ?_
  simp only [dsmFComplex_apply]
  split_ifs <;> fun_prop

/-- Each coordinate `z ↦ dsmFComplex M ρ z p` is harmonic on all of `ℂ` when `ρ ≠ 0`. -/
theorem harmonicOnNhd_dsmFComplex_coord (M : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) (p : Fin (2 * M + 1)) :
    HarmonicOnNhd (fun z ↦ dsmFComplex M ρ z p) Set.univ := by
  intro z _
  have han : AnalyticAt ℂ (fun w : ℂ ↦ (w / (ρ : ℂ)) ^ ((p.val + 1) / 2)) z :=
    (analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.mpr hρ)).pow _
  simp only [dsmFComplex_apply]
  split_ifs
  · exact han.harmonicAt_re
  · exact han.harmonicAt_im

/-- The vector-valued map `dsmFComplex M ρ : ℂ → (Fin (2 * M + 1) → ℝ)` is harmonic on all
of `ℂ` when `ρ ≠ 0`. -/
theorem harmonicOnNhd_dsmFComplex (M : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HarmonicOnNhd (dsmFComplex M ρ) Set.univ := by
  intro z hz
  have heq : dsmFComplex M ρ = fun w ↦ ∑ p : Fin (2 * M + 1),
      (LinearMap.single ℝ (fun _ : Fin (2 * M + 1) ↦ ℝ) p).toContinuousLinearMap
        (dsmFComplex M ρ w p) := by
    ext w q
    simp only [Finset.sum_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.single_apply]
    simp [Pi.single_apply]
  rw [heq]
  refine harmonicAt_finset_sum Finset.univ _ fun p _ ↦ ?_
  exact (harmonicOnNhd_dsmFComplex_coord M hρ p z hz).comp_CLM
    (LinearMap.single ℝ (fun _ : Fin (2 * M + 1) ↦ ℝ) p).toContinuousLinearMap

/-- General DSM-QR basis vector `Ψ(s, θ) = D_N⁻¹ R D F(s, θ)` in polar coordinates. -/
noncomputable def dsmBasisFromR (ρ R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (s θ : ℝ) : Fin N → ℝ :=
  ((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M) *ᵥ dsmFVec M s θ

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmBasisFromR`. -/
theorem dsmBasisFromR_def (ρ R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (s θ : ℝ) :
    dsmBasisFromR ρ R M N Rmat s θ =
      ((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M) *ᵥ dsmFVec M s θ :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2408_00212.dsmBasisFromR`. -/
theorem dsmBasisFromR_apply (ρ R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (s θ : ℝ) (k : Fin N) :
    dsmBasisFromR ρ R M N Rmat s θ k =
      (((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M) *ᵥ dsmFVec M s θ) k :=
  rfl

/-- General DSM-QR basis vector `Ψ_ℂ(z) = D_N⁻¹ R D F_ℂ(z)` on the complex plane. -/
noncomputable def dsmBasisComplexFromR (ρ R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (z : ℂ) : Fin N → ℝ :=
  ((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M) *ᵥ dsmFComplex M ρ z

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmBasisComplexFromR`. -/
theorem dsmBasisComplexFromR_def (ρ R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (z : ℂ) :
    dsmBasisComplexFromR ρ R M N Rmat z =
      ((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M) *ᵥ dsmFComplex M ρ z :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2408_00212.dsmBasisComplexFromR`. -/
theorem dsmBasisComplexFromR_apply (ρ R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (z : ℂ) (k : Fin N) :
    dsmBasisComplexFromR ρ R M N Rmat z k =
      (((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M) *ᵥ dsmFComplex M ρ z) k :=
  rfl

/-- In polar coordinates `z = r exp(i θ)` with `ρ ≠ 0`, `dsmBasisComplexFromR` reduces to
`dsmBasisFromR` evaluated at `(r / ρ, θ)`. -/
theorem dsmBasisComplexFromR_polar {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (r θ : ℝ) :
    dsmBasisComplexFromR ρ R M N Rmat ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      dsmBasisFromR ρ R M N Rmat (r / ρ) θ := by
  rw [dsmBasisComplexFromR_def, dsmFComplex_polar hρ, dsmBasisFromR_def]

/-- `dsmBasisComplexFromR ρ R M N Rmat` is globally continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_dsmBasisComplexFromR (ρ R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) :
    Continuous (dsmBasisComplexFromR ρ R M N Rmat) := by
  have heq : dsmBasisComplexFromR ρ R M N Rmat =
      (Matrix.mulVecLin ((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M)) ∘
        dsmFComplex M ρ :=
    rfl
  rw [heq]
  exact ((Matrix.mulVecLin
    ((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M)).continuous_of_finiteDimensional).comp
    (continuous_dsmFComplex M ρ)

/-- For `ρ ≠ 0`, the vector-valued DSM-QR basis map `dsmBasisComplexFromR ρ R M N Rmat` is
harmonic on all of `ℂ`. -/
theorem harmonicOnNhd_dsmBasisComplexFromR {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) :
    HarmonicOnNhd (dsmBasisComplexFromR ρ R M N Rmat) Set.univ := by
  have heq : dsmBasisComplexFromR ρ R M N Rmat =
      ((Matrix.mulVecLin
        ((dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M)).toContinuousLinearMap) ∘
        dsmFComplex M ρ :=
    rfl
  rw [heq]
  exact (harmonicOnNhd_dsmFComplex M hρ).comp_CLM _

/-- For `ρ ≠ 0`, each coordinate basis function `z ↦ dsmBasisComplexFromR ρ R M N Rmat z k` is
harmonic on all of `ℂ`. -/
theorem harmonicOnNhd_dsmBasisComplexFromR_coord {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (k : Fin N) :
    HarmonicOnNhd (fun z ↦ dsmBasisComplexFromR ρ R M N Rmat z k) Set.univ :=
  (harmonicOnNhd_dsmBasisComplexFromR hρ R M N Rmat).comp_CLM
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k)

/-- For `ρ ≠ 0`, each coordinate basis function `z ↦ dsmBasisComplexFromR ρ R M N Rmat z k` is
harmonic on any set `s` and continuous on its closure. -/
theorem harmonicContOnCl_dsmBasisComplexFromR_coord {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (M N : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (k : Fin N) (s : Set ℂ) :
    HarmonicContOnCl (fun z ↦ dsmBasisComplexFromR ρ R M N Rmat z k) s :=
  ((harmonicOnNhd_dsmBasisComplexFromR_coord hρ R M N Rmat k).mono
    (Set.subset_univ _)).harmonicContOnCl

/-- Orthogonal QR factor cancellation (eq. 3.12): if `Qᵀ * Q = 1`, then
`D_N⁻¹ Qᵀ (Q R) D = D_N⁻¹ R D`. -/
theorem dsmBasisMatrix_qr_cancel {ρ R : ℝ} {M N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) :
    (dsmDLeadingMatrix ρ R N)⁻¹ * Qᵀ * (Q * Rmat) * dsmDMatrix ρ R M =
      (dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M := by
  calc
    (dsmDLeadingMatrix ρ R N)⁻¹ * Qᵀ * (Q * Rmat) * dsmDMatrix ρ R M
        = (dsmDLeadingMatrix ρ R N)⁻¹ * ((Qᵀ * Q) * Rmat) * dsmDMatrix ρ R M := by
          simp only [Matrix.mul_assoc]
    _ = (dsmDLeadingMatrix ρ R N)⁻¹ * Rmat * dsmDMatrix ρ R M := by
          rw [hQ, Matrix.one_mul]

/-- Orthogonal QR factor cancellation applied to the polar basis `dsmBasisFromR`. -/
theorem dsmBasisFromR_eq_of_qr {ρ R : ℝ} {M N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (s θ : ℝ) :
    ((dsmDLeadingMatrix ρ R N)⁻¹ * Qᵀ) *ᵥ
        (((Q * Rmat) * dsmDMatrix ρ R M) *ᵥ dsmFVec M s θ) =
      dsmBasisFromR ρ R M N Rmat s θ := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc ((dsmDLeadingMatrix ρ R N)⁻¹ * Qᵀ),
    dsmBasisMatrix_qr_cancel Q hQ Rmat, dsmBasisFromR_def]

/-- Orthogonal QR factor cancellation applied to the complex-plane basis `dsmBasisComplexFromR`. -/
theorem dsmBasisComplexFromR_eq_of_qr {ρ R : ℝ} {M N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (z : ℂ) :
    ((dsmDLeadingMatrix ρ R N)⁻¹ * Qᵀ) *ᵥ
        (((Q * Rmat) * dsmDMatrix ρ R M) *ᵥ dsmFComplex M ρ z) =
      dsmBasisComplexFromR ρ R M N Rmat z := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc ((dsmDLeadingMatrix ρ R N)⁻¹ * Qᵀ),
    dsmBasisMatrix_qr_cancel Q hQ Rmat, dsmBasisComplexFromR_def]

/-- Collocation coefficient matrix `G = (ψ_k(1, θ_j)) ∈ ℝ^{P × N}` constructed from the QR factor
`Rmat`. -/
noncomputable def dsmCollocMatrixFromR (ρ R : ℝ) (M N P : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun j k ↦ dsmBasisFromR ρ R M N Rmat 1 (collocAngle P j) k

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmCollocMatrixFromR`. -/
theorem dsmCollocMatrixFromR_def (ρ R : ℝ) (M N P : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) :
    dsmCollocMatrixFromR ρ R M N P Rmat =
      Matrix.of fun j k ↦ dsmBasisFromR ρ R M N Rmat 1 (collocAngle P j) k :=
  rfl

@[simp, grind =]
theorem dsmCollocMatrixFromR_apply (ρ R : ℝ) (M N P : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (j : Fin P) (k : Fin N) :
    dsmCollocMatrixFromR ρ R M N P Rmat j k =
      dsmBasisFromR ρ R M N Rmat 1 (collocAngle P j) k :=
  rfl

/-- For `ρ ≠ 0`, the `(j, k)` entry of `dsmCollocMatrixFromR` equals the `k`-th complex basis
function evaluated at the `j`-th collocation point `dsmCollocPt ρ P j`. -/
theorem dsmCollocMatrixFromR_eq_complex {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (M N P : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (j : Fin P) (k : Fin N) :
    dsmCollocMatrixFromR ρ R M N P Rmat j k =
      dsmBasisComplexFromR ρ R M N Rmat (dsmCollocPt ρ P j) k := by
  rw [dsmCollocMatrixFromR_apply, dsmCollocPt_def, dsmBasisComplexFromR_polar hρ, div_self hρ]

/-- Boundary data collocation right-hand side vector `f = (f(ρ exp(i θ_j))) ∈ ℝ^P`. -/
noncomputable def dsmBoundaryRhs (ρ : ℝ) (P : ℕ) (f : ℂ → ℝ) : Fin P → ℝ :=
  fun j ↦ f (dsmCollocPt ρ P j)

/-- Definitional formula for `Papers.arxiv_2408_00212.dsmBoundaryRhs`. -/
theorem dsmBoundaryRhs_def (ρ : ℝ) (P : ℕ) (f : ℂ → ℝ) :
    dsmBoundaryRhs ρ P f = fun j ↦ f (dsmCollocPt ρ P j) :=
  rfl

@[simp, grind =]
theorem dsmBoundaryRhs_apply (ρ : ℝ) (P : ℕ) (f : ℂ → ℝ) (j : Fin P) :
    dsmBoundaryRhs ρ P f j = f (dsmCollocPt ρ P j) :=
  rfl

/-- Equivalence between the collocation linear system `G c = f` and pointwise evaluation of
`∑ k, c_k ψ_k(x_j) = f(x_j)` at every collocation point when `ρ ≠ 0`. -/
theorem dsmCollocMatrixFromR_mulVec_eq_iff {ρ : ℝ} (hρ : ρ ≠ 0) (R : ℝ) (M N P : ℕ)
    (Rmat : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (c : Fin N → ℝ) (f : ℂ → ℝ) :
    dsmCollocMatrixFromR ρ R M N P Rmat *ᵥ c = dsmBoundaryRhs ρ P f ↔
      ∀ j : Fin P,
        ∑ k : Fin N, c k * dsmBasisComplexFromR ρ R M N Rmat (dsmCollocPt ρ P j) k =
          f (dsmCollocPt ρ P j) := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, dsmBoundaryRhs_apply]
  refine forall_congr' fun j ↦ ?_
  have hsum :
      (∑ k : Fin N, dsmCollocMatrixFromR ρ R M N P Rmat j k * c k) =
        ∑ k : Fin N, c k * dsmBasisComplexFromR ρ R M N Rmat (dsmCollocPt ρ P j) k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dsmCollocMatrixFromR_eq_complex hρ, mul_comm]
  rw [hsum]

end DSMQRMatrices

end Papers.arxiv_2408_00212
