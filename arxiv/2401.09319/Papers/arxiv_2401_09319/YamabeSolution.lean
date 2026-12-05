module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo and Paolo Salani,
   "Positive solutions of a critical equation in sub-Finsler geometry", arXiv:2401.09319 (v1),
   https://arxiv.org/abs/2401.09319v1, DOI: https://doi.org/10.1090/proc/17072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09319.ChainRule

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Positive Entire Solutions of the Sub-Finsler Yamabe Equation

Evaluates the anisotropic gradient energy and sub-Finsler Baouendi--Grushin operator on the
polynomial-gauge kernel `K(z, σ) = (ε² + Φ⁰(z)²)² + 16 Ψ⁰(σ)²`, proves that `K` solves the
`α = 1` auxiliary PDE with `A = 16 m ε²`, deduces the intertwining identity for `K^{1 / 4}`, and
proves the main theorem establishing that the two-parameter family `K_{ε, σ₀}` solves the
critical sub-Finsler Yamabe equation `mathscr{L}_{Φ, Ψ}(u) = -u^{(m + 2(k + 1)) / (m + 2(k - 1))}`
everywhere on `ℝ^m × ℝ^k`, together with concrete Euclidean and non-Riemannian instantiations.

## Main declarations

- **Kernel regularity & evaluation**: `differentiableAt_yamabeKernel_z`,
  `differentiableAt_yamabeKernel_sigma`, `differentiableAt_flux_z_yamabeKernel`,
  `differentiableAt_flux_sigma_yamabeKernel`, `baouendiGrushinGradSq_yamabeKernel`,
  `partialFinslerLaplacianZ_yamabeKernel`, `partialFinslerLaplacianSigma_yamabeKernel`,
  `baouendiGrushinFinsler_yamabeKernel`.
- **Auxiliary & main Yamabe theorems**: `yamabeKernel_solves_magicone`,
  `yamabeKernel_rpow_quarter_intertwining`, `yamabeSolution_zero_solves_yamabe`,
  `yamabeSolution_solves_yamabe`, `baouendiGrushinFinsler_yamabeSolutionUnscaled`.
- **Intended-domain witnesses**: `yamabeSolution_solves_yamabe_euclidean`,
  `yamabeSolution_solves_yamabe_ell4Norm2`.

## Source correspondence (`main.tex`, `arXiv:2401.09319v1`)

- `\label{L:yam3}`: `baouendiGrushinGradSq_yamabeKernel`.
- `\label{L:yam2}`, `\label{fBK}`: `partialFinslerLaplacianZ_yamabeKernel`,
  `partialFinslerLaplacianSigma_yamabeKernel`, `baouendiGrushinFinsler_yamabeKernel`.
- `\label{T:main}`, `\label{magicone}`: `yamabeKernel_solves_magicone`.
- `\label{yammyammy}`: `yamabeKernel_rpow_quarter_intertwining`.
- `\label{T:yam}`, `\label{yam}`: `yamabeSolution_zero_solves_yamabe`,
  `yamabeSolution_solves_yamabe`, `baouendiGrushinFinsler_yamabeSolutionUnscaled`.

## Formalization Notes

- In `\eqref{yam}` (line 434) and line 677, the numerator constant is written without the factor
  `m` that appears in `\eqref{yammyammy}` (line 673); `yamabeSolution_solves_yamabe` proves the
  critical PDE for the corrected profile `yamabeSolution`, and
  `baouendiGrushinFinsler_yamabeSolutionUnscaled` records the exact factor-`m` scaling relation
  satisfied by `yamabeSolutionUnscaled`.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2401_09319

/-! ### 1. Regularity and Explicit Computations for `yamabeKernel` -/

section KernelComputations

variable {m k : ℕ}

/-- `z' ↦ yamabeKernel Φ Ψ ε (z', σ)` is differentiable everywhere on `ℝ^m`. -/
theorem differentiableAt_yamabeKernel_z
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    DifferentiableAt ℝ (fun z' ↦ yamabeKernel Φ Ψ ε (z', σ)) z := by
  have hsq : DifferentiableAt ℝ (fun z' ↦ FinslerGeometry.dualNorm Φ z' ^ 2) z :=
    (hΦ.contDiff_sq_dualNorm.differentiable one_ne_zero).differentiableAt
  change DifferentiableAt ℝ (fun z' ↦
    (ε ^ 2 + FinslerGeometry.dualNorm Φ z' ^ 2) ^ 2 +
      16 * FinslerGeometry.dualNorm Ψ σ ^ 2) z
  exact (((differentiableAt_const (ε ^ 2)).add hsq).pow 2).add (differentiableAt_const _)

/-- `σ' ↦ yamabeKernel Φ Ψ ε (z, σ')` is differentiable everywhere on `ℝ^k`. -/
theorem differentiableAt_yamabeKernel_sigma
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (ε : ℝ) (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    DifferentiableAt ℝ (fun σ' ↦ yamabeKernel Φ Ψ ε (z, σ')) σ := by
  have hsq : DifferentiableAt ℝ (fun σ' ↦ FinslerGeometry.dualNorm Ψ σ' ^ 2) σ :=
    (hΨ.contDiff_sq_dualNorm.differentiable one_ne_zero).differentiableAt
  change DifferentiableAt ℝ (fun σ' ↦
    (ε ^ 2 + FinslerGeometry.dualNorm Φ z ^ 2) ^ 2 +
      16 * FinslerGeometry.dualNorm Ψ σ' ^ 2) σ
  exact (differentiableAt_const _).add (hsq.const_mul 16)

/-- The `z`-layer Finsler flux field of `yamabeKernel` is differentiable everywhere on `ℝ^m`
(including `z = 0`). -/
theorem differentiableAt_flux_z_yamabeKernel
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    DifferentiableAt ℝ
      (fun z' ↦ FinslerGeometry.legendreMap Φ (gradient (fun w ↦ yamabeKernel Φ Ψ ε (w, σ)) z'))
      z := by
  let g : ℝ → ℝ := fun t ↦ (ε ^ 2 + t) ^ 2 + 16 * FinslerGeometry.dualNorm Ψ σ ^ 2
  have hg : ContDiffAt ℝ 2 g (FinslerGeometry.dualNorm Φ z ^ 2) :=
    (((contDiffAt_const.add contDiffAt_id).pow 2).add contDiffAt_const)
  have heq : (fun w ↦ yamabeKernel Φ Ψ ε (w, σ)) =
      fun w ↦ g (FinslerGeometry.dualNorm Φ w ^ 2) := rfl
  rw [heq]
  exact hΦ.differentiableAt_legendreMap_gradient_comp_sq_dualNorm hΦ_rev hg

/-- The `σ`-layer Finsler flux field of `yamabeKernel` is differentiable everywhere on `ℝ^k`
(including `σ = 0`). -/
theorem differentiableAt_flux_sigma_yamabeKernel
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    DifferentiableAt ℝ
      (fun σ' ↦ FinslerGeometry.legendreMap Ψ (gradient (fun τ ↦ yamabeKernel Φ Ψ ε (z, τ)) σ'))
      σ := by
  let g : ℝ → ℝ := fun t ↦ (ε ^ 2 + FinslerGeometry.dualNorm Φ z ^ 2) ^ 2 + 16 * t
  have hg : ContDiffAt ℝ 2 g (FinslerGeometry.dualNorm Ψ σ ^ 2) :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have heq : (fun τ ↦ yamabeKernel Φ Ψ ε (z, τ)) =
      fun τ ↦ g (FinslerGeometry.dualNorm Ψ τ ^ 2) := rfl
  rw [heq]
  exact hΨ.differentiableAt_legendreMap_gradient_comp_sq_dualNorm hΨ_rev hg

/-- **Anisotropic Gradient Energy of `K`.** For `K(z, σ) = (ε² + Φ⁰(z)²)² + 16 Ψ⁰(σ)²`,
`Φ(∇_z K)² + (Φ⁰(z)² / 4) Ψ(∇_σ K)² = 16 Φ⁰(z)² K` everywhere on `ℝ^m × ℝ^k`. -/
theorem baouendiGrushinGradSq_yamabeKernel
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinGradSq Φ Ψ 1 (yamabeKernel Φ Ψ ε) p =
      16 * FinslerGeometry.dualNorm Φ p.1 ^ 2 * yamabeKernel Φ Ψ ε p := by
  let g₁ : ℝ → ℝ := fun t ↦ (ε ^ 2 + t) ^ 2 + 16 * FinslerGeometry.dualNorm Ψ p.2 ^ 2
  have hg₁_deriv : HasDerivAt g₁ (2 * (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2))
      (FinslerGeometry.dualNorm Φ p.1 ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ε ^ 2 + t) 1 (FinslerGeometry.dualNorm Φ p.1 ^ 2) := by
      simpa using (hasDerivAt_id (FinslerGeometry.dualNorm Φ p.1 ^ 2)).const_add (ε ^ 2)
    have h2 := (h1.pow 2).add_const (16 * FinslerGeometry.dualNorm Ψ p.2 ^ 2)
    convert h2 using 1; ring
  have hgrad_z : gradient (fun z' ↦ yamabeKernel Φ Ψ ε (z', p.2)) p.1 =
      (4 * (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2)) •
        FinslerGeometry.legendreInv Φ p.1 := by
    have hc := FinslerGeometry.gradient_comp_scalar
      (F := g₁) (u := fun z' ↦ FinslerGeometry.dualNorm Φ z' ^ 2) (x := p.1)
      hg₁_deriv.differentiableAt (hΦ.hasFDerivAt_sq_dualNorm p.1).differentiableAt
    change gradient (g₁ ∘ fun z' ↦ FinslerGeometry.dualNorm Φ z' ^ 2) p.1 = _
    rw [hc, hg₁_deriv.deriv, hΦ.gradient_sq_dualNorm p.1, smul_smul]
    congr 1; ring
  let g₂ : ℝ → ℝ := fun t ↦ (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2 + 16 * t
  have hg₂_deriv : HasDerivAt g₂ 16 (FinslerGeometry.dualNorm Ψ p.2 ^ 2) :=
    (((hasDerivAt_id (FinslerGeometry.dualNorm Ψ p.2 ^ 2)).const_mul 16).const_add
      ((ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) ^ 2)).congr_deriv (mul_one 16)
  have hgrad_σ : gradient (fun σ' ↦ yamabeKernel Φ Ψ ε (p.1, σ')) p.2 =
      (32 : ℝ) • FinslerGeometry.legendreInv Ψ p.2 := by
    have hc := FinslerGeometry.gradient_comp_scalar
      (F := g₂) (u := fun σ' ↦ FinslerGeometry.dualNorm Ψ σ' ^ 2) (x := p.2)
      hg₂_deriv.differentiableAt (hΨ.hasFDerivAt_sq_dualNorm p.2).differentiableAt
    change gradient (g₂ ∘ fun σ' ↦ FinslerGeometry.dualNorm Ψ σ' ^ 2) p.2 = _
    rw [hc, hg₂_deriv.deriv, hΨ.gradient_sq_dualNorm p.2, smul_smul]
    norm_num
  have hsc_nn : 0 ≤ 4 * (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) := by
    positivity [hΦ.dualNorm_nonneg p.1]
  have hΦ_val : Φ (gradient (fun z' ↦ yamabeKernel Φ Ψ ε (z', p.2)) p.1) =
      4 * (ε ^ 2 + FinslerGeometry.dualNorm Φ p.1 ^ 2) * FinslerGeometry.dualNorm Φ p.1 := by
    rw [hgrad_z, hΦ.smul_nonneg hsc_nn, hΦ.apply_legendreInv_eq_dualNorm]
  have hΨ_val : Ψ (gradient (fun σ' ↦ yamabeKernel Φ Ψ ε (p.1, σ')) p.2) =
      32 * FinslerGeometry.dualNorm Ψ p.2 := by
    rw [hgrad_σ, hΨ.smul_nonneg (by norm_num : (0 : ℝ) ≤ 32), hΨ.apply_legendreInv_eq_dualNorm]
  rw [baouendiGrushinGradSq_def, hΦ_val, hΨ_val, yamabeKernel_def]
  norm_num
  ring

/-- `z`-layer Finsler Laplacian of `K`: `Δ_Φ(K)(z, σ) = (4m + 8) Φ⁰(z)² + 4m ε²`. -/
theorem partialFinslerLaplacianZ_yamabeKernel
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (Ψ : EuclideanSpace ℝ (Fin k) → ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    partialFinslerLaplacianZ Φ (yamabeKernel Φ Ψ ε) z σ =
      (4 * (m : ℝ) + 8) * FinslerGeometry.dualNorm Φ z ^ 2 + 4 * (m : ℝ) * ε ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (ε ^ 2 + t) ^ 2 + 16 * FinslerGeometry.dualNorm Ψ σ ^ 2
  have hg : ContDiffAt ℝ 2 g (FinslerGeometry.dualNorm Φ z ^ 2) :=
    (((contDiffAt_const.add contDiffAt_id).pow 2).add contDiffAt_const)
  have hg1 : deriv g = fun t : ℝ ↦ 2 * (ε ^ 2 + t) := by
    funext t
    have h1 : HasDerivAt (fun s : ℝ ↦ ε ^ 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (ε ^ 2)
    have h2 := (h1.pow 2).add_const (16 * FinslerGeometry.dualNorm Ψ σ ^ 2)
    exact (h2.congr_deriv (by ring)).deriv
  have hg2 : deriv (deriv g) (FinslerGeometry.dualNorm Φ z ^ 2) = 2 := by
    rw [hg1]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (ε ^ 2 + t)) 2
        (FinslerGeometry.dualNorm Φ z ^ 2) := by
      simpa using ((hasDerivAt_id (FinslerGeometry.dualNorm Φ z ^ 2)).const_add (ε ^ 2)).const_mul 2
    exact h1.deriv
  rw [partialFinslerLaplacianZ_apply]
  change FinslerGeometry.finslerLaplacian Φ (fun w ↦ g (FinslerGeometry.dualNorm Φ w ^ 2)) z = _
  rw [hΦ.finslerLaplacian_comp_sq_dualNorm hΦ_rev hg, hg2, hg1]
  dsimp only
  ring

/-- `σ`-layer Finsler Laplacian of `K`: `Δ_Ψ(K)(z, σ) = 32 k`. -/
theorem partialFinslerLaplacianSigma_yamabeKernel
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin k)) :
    partialFinslerLaplacianSigma Ψ (yamabeKernel Φ Ψ ε) z σ = 32 * (k : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ (ε ^ 2 + FinslerGeometry.dualNorm Φ z ^ 2) ^ 2 + 16 * t
  have hg : ContDiffAt ℝ 2 g (FinslerGeometry.dualNorm Ψ σ ^ 2) :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hg1 : deriv g = fun _ : ℝ ↦ (16 : ℝ) := by
    funext t
    have h1 : HasDerivAt g 16 t :=
      (((hasDerivAt_id t).const_mul 16).const_add
        ((ε ^ 2 + FinslerGeometry.dualNorm Φ z ^ 2) ^ 2)).congr_deriv (mul_one 16)
    exact h1.deriv
  have hg2 : deriv (deriv g) (FinslerGeometry.dualNorm Ψ σ ^ 2) = 0 := by
    rw [hg1, deriv_const]
  rw [partialFinslerLaplacianSigma_apply]
  change FinslerGeometry.finslerLaplacian Ψ (fun τ ↦ g (FinslerGeometry.dualNorm Ψ τ ^ 2)) σ = _
  rw [hΨ.finslerLaplacian_comp_sq_dualNorm hΨ_rev hg, hg2, hg1]
  ring

/-- Sub-Finsler Baouendi--Grushin Laplacian of `K`:
`mathscr{L}_{Φ, Ψ}(K)(z, σ) = 4(m + 2k + 2) Φ⁰(z)² + 4m ε²`. -/
theorem baouendiGrushinFinsler_yamabeKernel
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ (yamabeKernel Φ Ψ ε) p =
      4 * ((m : ℝ) + 2 * (k : ℝ) + 2) * FinslerGeometry.dualNorm Φ p.1 ^ 2 +
        4 * (m : ℝ) * ε ^ 2 := by
  rw [baouendiGrushinFinsler_def,
    partialFinslerLaplacianZ_yamabeKernel hΦ hΦ_rev Ψ ε p.1 p.2,
    partialFinslerLaplacianSigma_yamabeKernel Φ hΨ hΨ_rev ε p.1 p.2]
  ring

end KernelComputations

/-! ### 2. Auxiliary PDE and Positive Entire Yamabe Solutions -/

section MainTheorems

variable {m k : ℕ}

/-- **Auxiliary PDE for `K`.** For `ε > 0`, `K(z, σ) = (ε² + Φ⁰(z)²)² + 16 Ψ⁰(σ)²` satisfies
`4 mathscr{L}_{Φ, Ψ}(K) = ((m + 2k + 2) / K) (Φ(∇_z K)² + (Φ⁰(z)² / 4) Ψ(∇_σ K)²) + 16 m ε²`. -/
theorem yamabeKernel_solves_magicone
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {ε : ℝ} (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    4 * baouendiGrushinFinsler Φ Ψ (yamabeKernel Φ Ψ ε) p =
      (((m : ℝ) + 2 * (k : ℝ) + 2) / yamabeKernel Φ Ψ ε p) *
        baouendiGrushinGradSq Φ Ψ 1 (yamabeKernel Φ Ψ ε) p +
      16 * (m : ℝ) * ε ^ 2 := by
  have hK_pos : 0 < yamabeKernel Φ Ψ ε p := yamabeKernel_pos Φ Ψ hε.ne' p
  rw [baouendiGrushinFinsler_yamabeKernel hΦ hΦ_rev hΨ hΨ_rev ε p,
    baouendiGrushinGradSq_yamabeKernel hΦ hΨ ε p]
  field_simp [hK_pos.ne']
  ring

/-- **Intertwining Identity for `ρ = K^{1 / 4}`.** For `ε > 0`,
`mathscr{L}_{Φ, Ψ}(ρ^{-(2(k - 1) + m)}) = -m(m + 2(k - 1)) ε² ρ^{-(2(k + 1) + m)}`. -/
theorem yamabeKernel_rpow_quarter_intertwining
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {ε : ℝ} (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    let ρ := fun q ↦ yamabeKernel Φ Ψ ε q ^ (1 / 4 : ℝ)
    baouendiGrushinFinsler Φ Ψ
        (fun q ↦ ρ q ^ (-(2 * ((k : ℝ) - 1) + (m : ℝ)))) p =
      -((m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2) *
        ρ p ^ (-(2 * ((k : ℝ) + 1) + (m : ℝ))) := by
  intro ρ
  have hmagic : 2 * ((1 : ℝ) + 1) * yamabeKernel Φ Ψ ε p *
      baouendiGrushinFinslerAlpha Φ Ψ 1 (yamabeKernel Φ Ψ ε) p =
      (homogeneousDim m k 1 + 2 * (1 : ℝ)) *
        baouendiGrushinGradSq Φ Ψ 1 (yamabeKernel Φ Ψ ε) p +
      (16 * (m : ℝ) * ε ^ 2) * yamabeKernel Φ Ψ ε p ^ (2 * (1 : ℝ) / ((1 : ℝ) + 1)) := by
    have hK_pos : 0 < yamabeKernel Φ Ψ ε p := yamabeKernel_pos Φ Ψ hε.ne' p
    have h1 := yamabeKernel_solves_magicone hΦ hΦ_rev hΨ hΨ_rev hε p
    have hm_mul := congrArg (fun t : ℝ ↦ yamabeKernel Φ Ψ ε p * t) h1
    rw [baouendiGrushinFinslerAlpha_one, homogeneousDim_one]
    have hdiv : yamabeKernel Φ Ψ ε p *
        (((m : ℝ) + 2 * (k : ℝ) + 2) / yamabeKernel Φ Ψ ε p *
          baouendiGrushinGradSq Φ Ψ 1 (yamabeKernel Φ Ψ ε) p) =
        ((m : ℝ) + 2 * (k : ℝ) + 2) *
          baouendiGrushinGradSq Φ Ψ 1 (yamabeKernel Φ Ψ ε) p := by
      field_simp [hK_pos.ne']
    have hexp : (2 * (1 : ℝ) / ((1 : ℝ) + 1)) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    linarith [hm_mul, hdiv]
  have hint := intertwining_of_magic_equation hΦ hΦ_rev hΨ hΨ_rev (α := 1)
    (A := 16 * (m : ℝ) * ε ^ 2) zero_lt_one (yamabeKernel_pos Φ Ψ hε.ne')
    (Eventually.of_forall fun z' ↦ differentiableAt_yamabeKernel_z hΦ Ψ ε z' p.2)
    (Eventually.of_forall fun σ' ↦ differentiableAt_yamabeKernel_sigma Φ hΨ ε p.1 σ')
    (differentiableAt_flux_z_yamabeKernel hΦ hΦ_rev Ψ ε p.1 p.2)
    (differentiableAt_flux_sigma_yamabeKernel Φ hΨ hΨ_rev ε p.1 p.2)
    hmagic
  have h14 : (1 / (2 * ((1 : ℝ) + 1))) = (1 / 4 : ℝ) := by norm_num
  have hq1 : -(homogeneousDim m k 1 - 2) = -(2 * ((k : ℝ) - 1) + (m : ℝ)) := by
    rw [homogeneousDim_one]; ring
  have hq2 : -(homogeneousDim m k 1 + 2) = -(2 * ((k : ℝ) + 1) + (m : ℝ)) := by
    rw [homogeneousDim_one]; ring
  have hcoeff : (16 * (m : ℝ) * ε ^ 2) * (homogeneousDim m k 1 - 2) / (4 * ((1 : ℝ) + 1) ^ 2) =
      (m : ℝ) * ((m : ℝ) + 2 * ((k : ℝ) - 1)) * ε ^ 2 := by
    rw [homogeneousDim_one]; ring
  rw [← baouendiGrushinFinslerAlpha_one]
  simpa only [ρ, h14, hq1, hq2, hcoeff] using hint

/-- Unshifted case (`σ₀ = 0`) of the main Yamabe theorem. -/
theorem yamabeSolution_zero_solves_yamabe (hm : 1 ≤ m) (hk : 1 ≤ k)
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {ε : ℝ} (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ (yamabeSolution Φ Ψ ε 0) p =
      -(yamabeSolution Φ Ψ ε 0 p ^
        (((m : ℝ) + 2 * ((k : ℝ) + 1)) / ((m : ℝ) + 2 * ((k : ℝ) - 1)))) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  set Qm2 : ℝ := (m : ℝ) + 2 * ((k : ℝ) - 1)
  set Qp2 : ℝ := (m : ℝ) + 2 * ((k : ℝ) + 1)
  have hQm2_pos : 0 < Qm2 := by dsimp only [Qm2]; linarith
  set lam : ℝ := (m : ℝ) * Qm2 * ε ^ 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  set C : ℝ := lam ^ (Qm2 / 4)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hlam_pos.le _
  have hfn : yamabeSolution Φ Ψ ε 0 =
      fun q ↦ C * (yamabeKernel Φ Ψ ε q ^ (1 / 4 : ℝ)) ^ (-(2 * ((k : ℝ) - 1) + (m : ℝ))) := by
    funext q
    have hKq : 0 < yamabeKernel Φ Ψ ε q := yamabeKernel_pos Φ Ψ hε.ne' q
    rw [yamabeSolution_zero_eq_const_mul_yamabeKernel_rpow hm hk Φ Ψ hε q,
      ← Real.rpow_mul hKq.le]
    dsimp only [C, lam, Qm2]
    congr 2; ring
  rw [hfn, baouendiGrushinFinsler_const_mul_nonneg hΦ hΨ hC_nn,
    yamabeKernel_rpow_quarter_intertwining hΦ hΦ_rev hΨ hΨ_rev hε p]
  have hKp : 0 < yamabeKernel Φ Ψ ε p := yamabeKernel_pos Φ Ψ hε.ne' p
  have hlhs : C * (-lam * (yamabeKernel Φ Ψ ε p ^ (1 / 4 : ℝ)) ^ (-(2 * ((k : ℝ) + 1) + (m : ℝ)))) =
      -(lam ^ (Qp2 / 4) * yamabeKernel Φ Ψ ε p ^ (-Qp2 / 4)) := by
    have hpow_lam : C * lam = lam ^ (Qp2 / 4) := by
      dsimp only [C]
      rw [← Real.rpow_add_one hlam_pos.ne']
      congr 1; dsimp only [Qp2, Qm2]; ring
    have hpow_K : (yamabeKernel Φ Ψ ε p ^ (1 / 4 : ℝ)) ^ (-(2 * ((k : ℝ) + 1) + (m : ℝ))) =
        yamabeKernel Φ Ψ ε p ^ (-Qp2 / 4) := by
      rw [← Real.rpow_mul hKp.le]
      congr 1; dsimp only [Qp2]; ring
    rw [show C * (-lam * (yamabeKernel Φ Ψ ε p ^ (1 / 4 : ℝ)) ^
        (-(2 * ((k : ℝ) + 1) + (m : ℝ)))) =
      -(C * lam * (yamabeKernel Φ Ψ ε p ^ (1 / 4 : ℝ)) ^
        (-(2 * ((k : ℝ) + 1) + (m : ℝ)))) by ring, hpow_lam, hpow_K]
  have hrhs : (C * (yamabeKernel Φ Ψ ε p ^ (1 / 4 : ℝ)) ^
      (-(2 * ((k : ℝ) - 1) + (m : ℝ)))) ^ (Qp2 / Qm2) =
      lam ^ (Qp2 / 4) * yamabeKernel Φ Ψ ε p ^ (-Qp2 / 4) := by
    have hK_eq : (yamabeKernel Φ Ψ ε p ^ (1 / 4 : ℝ)) ^ (-(2 * ((k : ℝ) - 1) + (m : ℝ))) =
        yamabeKernel Φ Ψ ε p ^ (-Qm2 / 4) := by
      rw [← Real.rpow_mul hKp.le]
      congr 1; dsimp only [Qm2]; ring
    rw [hK_eq, Real.mul_rpow hC_nn (Real.rpow_nonneg hKp.le _),
      ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul hKp.le]
    have he1 : Qm2 / 4 * (Qp2 / Qm2) = Qp2 / 4 := by field_simp [hQm2_pos.ne']
    have he2 : -Qm2 / 4 * (Qp2 / Qm2) = -Qp2 / 4 := by field_simp [hQm2_pos.ne']
    rw [he1, he2]
  rw [hlhs, hrhs]

/-- **Main Theorem: Positive Entire Solutions of the Sub-Finsler Yamabe Equation.**
For `m ≥ 1`, `k ≥ 1`, reversible $C^2$ strictly convex Minkowski norms `Φ, Ψ`, `ε > 0`, and
`σ₀ ∈ ℝ^k`, the function
`K_{ε, σ₀}(z, σ) = ((m (m + 2(k - 1)) ε²) / ((ε² + Φ⁰(z)²)² + 16 Ψ⁰(σ + σ₀)²))^{(m + 2(k - 1)) / 4}`
is a positive entire solution of `mathscr{L}_{Φ, Ψ}(u) = -u^{(m + 2(k + 1)) / (m + 2(k - 1))}`
on `ℝ^m × ℝ^k`. -/
theorem yamabeSolution_solves_yamabe (hm : 1 ≤ m) (hk : 1 ≤ k)
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {ε : ℝ} (hε : 0 < ε) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ (yamabeSolution Φ Ψ ε σ₀) p =
      -(yamabeSolution Φ Ψ ε σ₀ p ^
        (((m : ℝ) + 2 * ((k : ℝ) + 1)) / ((m : ℝ) + 2 * ((k : ℝ) - 1)))) := by
  rcases p with ⟨z, σ⟩
  have hshift : yamabeSolution Φ Ψ ε σ₀ = fun q ↦ yamabeSolution Φ Ψ ε 0 (q.1, q.2 + σ₀) := by
    funext ⟨w, τ⟩
    exact yamabeSolution_eq_zero_shift Φ Ψ ε σ₀ w τ
  rw [hshift, baouendiGrushinFinsler_comp_add_sigma]
  exact yamabeSolution_zero_solves_yamabe hm hk hΦ hΦ_rev hΨ hΨ_rev hε (z, σ + σ₀)

/-- Exact PDE satisfied by the unscaled profile `yamabeSolutionUnscaled`:
`mathscr{L}_{Φ, Ψ}(K_{ε, σ₀}^{\mathrm{unscaled}}) =
  -m (K_{ε, σ₀}^{\mathrm{unscaled}})^{(m + 2(k + 1)) / (m + 2(k - 1))}`. -/
theorem baouendiGrushinFinsler_yamabeSolutionUnscaled (hm : 1 ≤ m) (hk : 1 ≤ k)
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ)
    (hΦ_rev : FinslerGeometry.IsReversible Φ)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ)
    (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {ε : ℝ} (hε : 0 < ε) (σ₀ : EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :
    baouendiGrushinFinsler Φ Ψ (yamabeSolutionUnscaled Φ Ψ ε σ₀) p =
      -(m : ℝ) * (yamabeSolutionUnscaled Φ Ψ ε σ₀ p ^
        (((m : ℝ) + 2 * ((k : ℝ) + 1)) / ((m : ℝ) + 2 * ((k : ℝ) - 1)))) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  set Qm2 : ℝ := (m : ℝ) + 2 * ((k : ℝ) - 1)
  set Qp2 : ℝ := (m : ℝ) + 2 * ((k : ℝ) + 1)
  have hQm2_pos : 0 < Qm2 := by dsimp only [Qm2]; linarith
  have hm_pos : 0 < (m : ℝ) := by positivity
  set s : ℝ := (m : ℝ) ^ (Qm2 / 4)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hm_pos _
  have hrel : yamabeSolution Φ Ψ ε σ₀ = fun q ↦ s * yamabeSolutionUnscaled Φ Ψ ε σ₀ q := by
    funext q
    exact yamabeSolution_eq_rpow_mul_yamabeSolutionUnscaled hm hk Φ Ψ hε σ₀ q
  have hsol := yamabeSolution_solves_yamabe hm hk hΦ hΦ_rev hΨ hΨ_rev hε σ₀ p
  rw [hrel, baouendiGrushinFinsler_const_mul_nonneg hΦ hΨ hs_pos.le] at hsol
  have hun_nn : 0 ≤ yamabeSolutionUnscaled Φ Ψ ε σ₀ p := by
    have hpos := yamabeSolution_pos hm hk Φ Ψ hε σ₀ p
    rw [hrel] at hpos
    exact nonneg_of_mul_nonneg_right hpos.le hs_pos
  have hrpow : (s * yamabeSolutionUnscaled Φ Ψ ε σ₀ p) ^ (Qp2 / Qm2) =
      s ^ (Qp2 / Qm2) * yamabeSolutionUnscaled Φ Ψ ε σ₀ p ^ (Qp2 / Qm2) :=
    Real.mul_rpow hs_pos.le hun_nn
  have hs_pow : s ^ (Qp2 / Qm2) = s * (m : ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_add_one hm_pos.ne']
    congr 1
    have h1 : Qm2 / 4 * (Qp2 / Qm2) = Qp2 / 4 := by field_simp [hQm2_pos.ne']
    rw [h1]
    dsimp only [Qp2, Qm2]
    ring
  rw [hrpow, hs_pow] at hsol
  exact mul_left_cancel₀ hs_pos.ne' (by linarith [hsol])

/-! ### 3. Concrete Euclidean and Non-Riemannian Intended-Domain Instantiations -/

/-- Intended-domain instantiation on the classical Euclidean Baouendi--Grushin operator in
`ℝ² × ℝ¹`. -/
theorem yamabeSolution_solves_yamabe_euclidean
    {ε : ℝ} (hε : 0 < ε) (σ₀ : EuclideanSpace ℝ (Fin 1))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    baouendiGrushinFinsler (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
        (fun σ : EuclideanSpace ℝ (Fin 1) ↦ ‖σ‖)
        (yamabeSolution (fun z ↦ ‖z‖) (fun σ ↦ ‖σ‖) ε σ₀) p =
      -(yamabeSolution (fun z ↦ ‖z‖) (fun σ ↦ ‖σ‖) ε σ₀ p ^
        (((2 : ℝ) + 2 * ((1 : ℝ) + 1)) / ((2 : ℝ) + 2 * ((1 : ℝ) - 1)))) := by
  simpa using yamabeSolution_solves_yamabe (m := 2) (k := 1) (by omega) (by omega)
    FinslerGeometry.isC2MinkowskiNorm_norm FinslerGeometry.isReversible_norm
    FinslerGeometry.isC2MinkowskiNorm_norm FinslerGeometry.isReversible_norm hε σ₀ p

/-- Intended-domain instantiation on a genuine non-Riemannian sub-Finsler Baouendi--Grushin
operator in `ℝ² × ℝ¹` using the planar `ℓ⁴` Minkowski norm `FinslerGeometry.ell4Norm2`. -/
theorem yamabeSolution_solves_yamabe_ell4Norm2
    {ε : ℝ} (hε : 0 < ε) (σ₀ : EuclideanSpace ℝ (Fin 1))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    baouendiGrushinFinsler FinslerGeometry.ell4Norm2
        (fun σ : EuclideanSpace ℝ (Fin 1) ↦ ‖σ‖)
        (yamabeSolution FinslerGeometry.ell4Norm2 (fun σ ↦ ‖σ‖) ε σ₀) p =
      -(yamabeSolution FinslerGeometry.ell4Norm2 (fun σ ↦ ‖σ‖) ε σ₀ p ^
        (((2 : ℝ) + 2 * ((1 : ℝ) + 1)) / ((2 : ℝ) + 2 * ((1 : ℝ) - 1)))) := by
  simpa using yamabeSolution_solves_yamabe (m := 2) (k := 1) (by omega) (by omega)
    FinslerGeometry.isC2MinkowskiNorm_ell4Norm2 FinslerGeometry.isReversible_ell4Norm2
    FinslerGeometry.isC2MinkowskiNorm_norm FinslerGeometry.isReversible_norm hε σ₀ p

end MainTheorems

end Papers.arxiv_2401_09319
