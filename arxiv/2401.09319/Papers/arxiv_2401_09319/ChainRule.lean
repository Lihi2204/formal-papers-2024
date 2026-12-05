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

public import Papers.arxiv_2401_09319.Operators

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chain Rule and Intertwining Reduction for Sub-Finsler Baouendi--Grushin Operators

Proves the chain rules for `baouendiGrushinGradSq` and `baouendiGrushinFinslerAlpha`, the radial
power ODE `(t^{-(Q - 2)})'' + ((Q - 1) / t)(t^{-(Q - 2)})' = 0`, the power-relation
transformation laws relating `K = ρ^{2(α + 1)}` and `ρ`, and the general intertwining-equation
reduction.

## Main declarations

- **Chain rules**: `baouendiGrushinGradSq_comp`, `baouendiGrushinFinslerAlpha_comp`,
  `baouendiGrushinFinslerAlpha_comp_of_ne_zero`.
- **Intertwining ODE & power reduction**: `intertwiningProfile`, `intertwiningProfile_def`,
  `intertwiningProfile_apply`, `intertwiningProfile_ode`,
  `baouendiGrushinGradSq_rpow_kernel`, `baouendiGrushinFinslerAlpha_rpow_kernel`,
  `intertwining_of_magic_equation`.

## Source correspondence (`main.tex`, `arXiv:2401.09319v1`)

- `\label{L:cra}`, `\label{cra}`: `baouendiGrushinGradSq_comp`,
  `baouendiGrushinFinslerAlpha_comp`, `baouendiGrushinFinslerAlpha_comp_of_ne_zero`.
- `\label{F}`, `\label{crav}`: `intertwiningProfile`, `intertwiningProfile_ode`.
- `\label{rhoa}`, `\label{yam2a}`:
  `baouendiGrushinGradSq_rpow_kernel`, `baouendiGrushinFinslerAlpha_rpow_kernel`.
- `\label{gummyy}`, `\label{gummy}`:
  `intertwining_of_magic_equation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2401_09319

/-! ### 1. Chain Rule for Sub-Finsler Baouendi--Grushin Operators -/

section ChainRule

variable {m k : ℕ}

/-- Chain rule for the anisotropic horizontal-vertical gradient energy density:
`Φ(∇_z(F ∘ u))² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ(F ∘ u))² =
  F'(u)² (Φ(∇_z u)² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ u)²)`. -/
theorem baouendiGrushinGradSq_comp
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    (α : ℝ) {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hF : DifferentiableAt ℝ F (u p))
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u (z', p.2)) p.1)
    (hu_σ : DifferentiableAt ℝ (fun σ' ↦ u (p.1, σ')) p.2) :
    baouendiGrushinGradSq Φ Ψ α (F ∘ u) p =
      deriv F (u p) ^ 2 * baouendiGrushinGradSq Φ Ψ α u p := by
  have hz : gradient (fun z' ↦ (F ∘ u) (z', p.2)) p.1 =
      deriv F (u p) • gradient (fun z' ↦ u (z', p.2)) p.1 :=
    FinslerGeometry.gradient_comp_scalar (u := fun z' ↦ u (z', p.2)) hF hu_z
  have hσ : gradient (fun σ' ↦ (F ∘ u) (p.1, σ')) p.2 =
      deriv F (u p) • gradient (fun σ' ↦ u (p.1, σ')) p.2 :=
    FinslerGeometry.gradient_comp_scalar (u := fun σ' ↦ u (p.1, σ')) hF hu_σ
  rw [baouendiGrushinGradSq_def, baouendiGrushinGradSq_def, hz, hσ,
    hΦ.smul_abs hΦ_rev, hΨ.smul_abs hΨ_rev, mul_pow, mul_pow, sq_abs]
  ring

/-- Flux-differentiable chain rule for the `α`-generalized sub-Finsler Baouendi--Grushin operator:
`mathscr{L}_{Φ, Ψ, α}(F ∘ u) =
  F'(u) mathscr{L}_{Φ, Ψ, α}(u) + F''(u) (Φ(∇_z u)² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ u)²)`. -/
theorem baouendiGrushinFinslerAlpha_comp
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    (α : ℝ) {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hF : ContDiffAt ℝ 2 F (u p))
    (hu_z_ev : ∀ᶠ z' in 𝓝 p.1, DifferentiableAt ℝ (fun w ↦ u (w, p.2)) z')
    (hu_σ_ev : ∀ᶠ σ' in 𝓝 p.2, DifferentiableAt ℝ (fun τ ↦ u (p.1, τ)) σ')
    (hflux_z : DifferentiableAt ℝ
      (fun z' ↦ FinslerGeometry.legendreMap Φ (gradient (fun w ↦ u (w, p.2)) z')) p.1)
    (hflux_σ : DifferentiableAt ℝ
      (fun σ' ↦ FinslerGeometry.legendreMap Ψ (gradient (fun τ ↦ u (p.1, τ)) σ')) p.2) :
    baouendiGrushinFinslerAlpha Φ Ψ α (F ∘ u) p =
      deriv F (u p) * baouendiGrushinFinslerAlpha Φ Ψ α u p +
        deriv (deriv F) (u p) * baouendiGrushinGradSq Φ Ψ α u p := by
  have hz := hΦ.finslerLaplacian_comp hΦ_rev (u := fun z' ↦ u (z', p.2)) hF hu_z_ev hflux_z
  have hσ := hΨ.finslerLaplacian_comp hΨ_rev (u := fun σ' ↦ u (p.1, σ')) hF hu_σ_ev hflux_σ
  rw [baouendiGrushinFinslerAlpha_def, baouendiGrushinFinslerAlpha_def,
    baouendiGrushinGradSq_def, partialFinslerLaplacianZ_def, partialFinslerLaplacianZ_def,
    partialFinslerLaplacianSigma_def, partialFinslerLaplacianSigma_def]
  change FinslerGeometry.finslerLaplacian Φ (F ∘ fun z' ↦ u (z', p.2)) p.1 +
      (FinslerGeometry.dualNorm Φ p.1 ^ (2 * α) / 4) *
        FinslerGeometry.finslerLaplacian Ψ (F ∘ fun σ' ↦ u (p.1, σ')) p.2 = _
  rw [hz, hσ]
  ring

/-- `C^2` chain rule for `baouendiGrushinFinslerAlpha` away from critical points of `u` in each
layer. -/
theorem baouendiGrushinFinslerAlpha_comp_of_ne_zero
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    (α : ℝ) {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hF : ContDiffAt ℝ 2 F (u p))
    (hu_z : ContDiffAt ℝ 2 (fun z' ↦ u (z', p.2)) p.1)
    (hu_σ : ContDiffAt ℝ 2 (fun σ' ↦ u (p.1, σ')) p.2)
    (hgrad_z : gradient (fun z' ↦ u (z', p.2)) p.1 ≠ 0)
    (hgrad_σ : gradient (fun σ' ↦ u (p.1, σ')) p.2 ≠ 0) :
    baouendiGrushinFinslerAlpha Φ Ψ α (F ∘ u) p =
      deriv F (u p) * baouendiGrushinFinslerAlpha Φ Ψ α u p +
        deriv (deriv F) (u p) * baouendiGrushinGradSq Φ Ψ α u p :=
  baouendiGrushinFinslerAlpha_comp hΦ hΦ_rev hΨ hΨ_rev α hF
    ((hu_z.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
    ((hu_σ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
    (hΦ.differentiableAt_legendreMap_gradient hu_z hgrad_z)
    (hΨ.differentiableAt_legendreMap_gradient hu_σ hgrad_σ)

end ChainRule

/-! ### 2. Intertwining Profile ODE and Power-Relation Reduction -/

section Intertwining

variable {m k : ℕ}

/-- The radial intertwining profile `F(t) = t^{-(m + (α + 1)k - 2)}`. -/
noncomputable def intertwiningProfile (m k : ℕ) (α t : ℝ) : ℝ :=
  t ^ (-(homogeneousDim m k α - 2))

/-- Definitional formula for `intertwiningProfile`. -/
theorem intertwiningProfile_def (m k : ℕ) (α : ℝ) :
    intertwiningProfile m k α = fun t : ℝ ↦ t ^ (-(homogeneousDim m k α - 2)) := rfl

/-- Pointwise evaluation of `intertwiningProfile`. -/
@[simp, grind =]
theorem intertwiningProfile_apply (m k : ℕ) (α t : ℝ) :
    intertwiningProfile m k α t = t ^ (-(homogeneousDim m k α - 2)) := rfl

/-- First derivative of `intertwiningProfile` at `t ≠ 0`. -/
theorem hasDerivAt_intertwiningProfile (m k : ℕ) (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (intertwiningProfile m k α)
      (-(homogeneousDim m k α - 2) * t ^ (-(homogeneousDim m k α - 1))) t := by
  have hd := Real.hasDerivAt_rpow_const (p := -(homogeneousDim m k α - 2)) (Or.inl ht)
  have hexp : -(homogeneousDim m k α - 2) - 1 = -(homogeneousDim m k α - 1) := by ring
  rwa [hexp] at hd

/-- `deriv` evaluation of `intertwiningProfile` at `t ≠ 0`. -/
theorem deriv_intertwiningProfile (m k : ℕ) (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    deriv (intertwiningProfile m k α) t =
      -(homogeneousDim m k α - 2) * t ^ (-(homogeneousDim m k α - 1)) :=
  (hasDerivAt_intertwiningProfile m k α ht).deriv

/-- Second derivative of `intertwiningProfile` at `t ≠ 0`. -/
theorem hasDerivAt_deriv_intertwiningProfile (m k : ℕ) (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (deriv (intertwiningProfile m k α))
      ((homogeneousDim m k α - 2) * (homogeneousDim m k α - 1) *
        t ^ (-homogeneousDim m k α)) t := by
  have hev : deriv (intertwiningProfile m k α) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -(homogeneousDim m k α - 2) * s ^ (-(homogeneousDim m k α - 1)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds ht] with s hs
    exact deriv_intertwiningProfile m k α hs
  have hd := (Real.hasDerivAt_rpow_const (p := -(homogeneousDim m k α - 1)) (Or.inl ht)).const_mul
    (-(homogeneousDim m k α - 2))
  refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hexp : -(homogeneousDim m k α - 1) - 1 = -homogeneousDim m k α := by ring
  rw [hexp]
  ring

/-- `deriv (deriv (intertwiningProfile m k α))` evaluation at `t ≠ 0`. -/
theorem deriv_deriv_intertwiningProfile (m k : ℕ) (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (intertwiningProfile m k α)) t =
      (homogeneousDim m k α - 2) * (homogeneousDim m k α - 1) *
        t ^ (-homogeneousDim m k α) :=
  (hasDerivAt_deriv_intertwiningProfile m k α ht).deriv

/-- `intertwiningProfile m k α` is `C^2` at every `t ≠ 0`. -/
theorem contDiffAt_intertwiningProfile (m k : ℕ) (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (intertwiningProfile m k α) t :=
  Real.contDiffAt_rpow_const_of_ne ht

/-- The radial power ODE `F''(t) + ((m + (α + 1)k - 1) / t) F'(t) = 0` for `t > 0`. -/
theorem intertwiningProfile_ode (m k : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (intertwiningProfile m k α)) t +
      ((homogeneousDim m k α - 1) / t) * deriv (intertwiningProfile m k α) t = 0 := by
  rw [deriv_deriv_intertwiningProfile m k α ht.ne', deriv_intertwiningProfile m k α ht.ne']
  have hpow : t ^ (-(homogeneousDim m k α - 1)) / t = t ^ (-homogeneousDim m k α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; ring
  have hmul : ((homogeneousDim m k α - 1) / t) *
      (-(homogeneousDim m k α - 2) * t ^ (-(homogeneousDim m k α - 1))) =
      -((homogeneousDim m k α - 2) * (homogeneousDim m k α - 1) *
        (t ^ (-(homogeneousDim m k α - 1)) / t)) := by ring
  rw [hmul, hpow]
  ring

/-- Gradient-energy transformation law for `ρ = K^{1 / (2(α + 1))}`:
`Φ(∇_z ρ)² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ ρ)² =
  (1 / (4(α + 1)² ρ^{4α + 2})) (Φ(∇_z K)² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ K)²)`. -/
theorem baouendiGrushinGradSq_rpow_kernel
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {α : ℝ} (hα : 0 < α)
    {K : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hK_pos : 0 < K p)
    (hK_z : DifferentiableAt ℝ (fun z' ↦ K (z', p.2)) p.1)
    (hK_σ : DifferentiableAt ℝ (fun σ' ↦ K (p.1, σ')) p.2) :
    let ρ := fun q ↦ K q ^ (1 / (2 * (α + 1)))
    baouendiGrushinGradSq Φ Ψ α ρ p =
      (1 / (4 * (α + 1) ^ 2 * ρ p ^ (4 * α + 2))) * baouendiGrushinGradSq Φ Ψ α K p := by
  intro ρ
  have h2α : 2 * (α + 1) ≠ 0 := by linarith
  have hρ_pos : 0 < ρ p := Real.rpow_pos_of_pos hK_pos _
  let G : ℝ → ℝ := fun t ↦ t ^ (1 / (2 * (α + 1)))
  have hG_deriv : HasDerivAt G ((1 / (2 * (α + 1))) * K p ^ (1 / (2 * (α + 1)) - 1)) (K p) :=
    Real.hasDerivAt_rpow_const (Or.inl hK_pos.ne')
  have hK_eq_ρ : K p = ρ p ^ (2 * (α + 1)) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel h2α, Real.rpow_one]
  have hG'_val : deriv G (K p) = 1 / (2 * (α + 1) * ρ p ^ (2 * α + 1)) := by
    rw [hG_deriv.deriv, hK_eq_ρ, ← Real.rpow_mul hρ_pos.le,
      show 2 * (α + 1) * (1 / (2 * (α + 1)) - 1) = -(2 * α + 1) by field_simp [h2α]; ring,
      Real.rpow_neg hρ_pos.le]
    field_simp [h2α, (Real.rpow_pos_of_pos hρ_pos (2 * α + 1)).ne']
  have hG'_sq : deriv G (K p) ^ 2 = 1 / (4 * (α + 1) ^ 2 * ρ p ^ (4 * α + 2)) := by
    rw [hG'_val, div_pow, one_pow, mul_pow]
    have hpow2 : (ρ p ^ (2 * α + 1)) ^ 2 = ρ p ^ (4 * α + 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ_pos.le]
      congr 1; push_cast; ring
    rw [hpow2]
    ring
  change baouendiGrushinGradSq Φ Ψ α (G ∘ K) p = _
  rw [baouendiGrushinGradSq_comp hΦ hΦ_rev hΨ hΨ_rev α hG_deriv.differentiableAt hK_z hK_σ,
    hG'_sq]

/-- Operator transformation law for `ρ = K^{1 / (2(α + 1))}`:
`mathscr{L}_{Φ, Ψ, α}(ρ) = (1 / (2(α + 1) ρ^{2α + 1})) mathscr{L}_{Φ, Ψ, α}(K) -
  ((2α + 1) / (4(α + 1)² ρ^{4α + 3})) (Φ(∇_z K)² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ K)²)`. -/
theorem baouendiGrushinFinslerAlpha_rpow_kernel
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {α : ℝ} (hα : 0 < α)
    {K : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hK_pos : 0 < K p)
    (hK_z_ev : ∀ᶠ z' in 𝓝 p.1, DifferentiableAt ℝ (fun w ↦ K (w, p.2)) z')
    (hK_σ_ev : ∀ᶠ σ' in 𝓝 p.2, DifferentiableAt ℝ (fun τ ↦ K (p.1, τ)) σ')
    (hflux_z : DifferentiableAt ℝ
      (fun z' ↦ FinslerGeometry.legendreMap Φ (gradient (fun w ↦ K (w, p.2)) z')) p.1)
    (hflux_σ : DifferentiableAt ℝ
      (fun σ' ↦ FinslerGeometry.legendreMap Ψ (gradient (fun τ ↦ K (p.1, τ)) σ')) p.2) :
    let ρ := fun q ↦ K q ^ (1 / (2 * (α + 1)))
    baouendiGrushinFinslerAlpha Φ Ψ α ρ p =
      (1 / (2 * (α + 1) * ρ p ^ (2 * α + 1))) * baouendiGrushinFinslerAlpha Φ Ψ α K p -
        ((2 * α + 1) / (4 * (α + 1) ^ 2 * ρ p ^ (4 * α + 3))) *
          baouendiGrushinGradSq Φ Ψ α K p := by
  intro ρ
  have h2α : 2 * (α + 1) ≠ 0 := by linarith
  have hρ_pos : 0 < ρ p := Real.rpow_pos_of_pos hK_pos _
  let G : ℝ → ℝ := fun t ↦ t ^ (1 / (2 * (α + 1)))
  have hG_cd : ContDiffAt ℝ 2 G (K p) := Real.contDiffAt_rpow_const_of_ne hK_pos.ne'
  have hK_eq_ρ : K p = ρ p ^ (2 * (α + 1)) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel h2α, Real.rpow_one]
  have hG_deriv : ∀ t ≠ 0, HasDerivAt G ((1 / (2 * (α + 1))) * t ^ (1 / (2 * (α + 1)) - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl ht)
  have hG'_val : deriv G (K p) = 1 / (2 * (α + 1) * ρ p ^ (2 * α + 1)) := by
    rw [(hG_deriv (K p) hK_pos.ne').deriv, hK_eq_ρ, ← Real.rpow_mul hρ_pos.le,
      show 2 * (α + 1) * (1 / (2 * (α + 1)) - 1) = -(2 * α + 1) by field_simp [h2α]; ring,
      Real.rpow_neg hρ_pos.le]
    field_simp [h2α, (Real.rpow_pos_of_pos hρ_pos (2 * α + 1)).ne']
  have hG'_ev : deriv G =ᶠ[𝓝 (K p)]
      fun t : ℝ ↦ (1 / (2 * (α + 1))) * t ^ (1 / (2 * (α + 1)) - 1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hK_pos.ne'] with t ht
    exact (hG_deriv t ht).deriv
  have hG''_deriv : HasDerivAt (deriv G)
      ((1 / (2 * (α + 1))) * ((1 / (2 * (α + 1)) - 1) *
        K p ^ (1 / (2 * (α + 1)) - 1 - 1))) (K p) :=
    ((Real.hasDerivAt_rpow_const (Or.inl hK_pos.ne')).const_mul _).congr_of_eventuallyEq hG'_ev
  have hG''_val : deriv (deriv G) (K p) =
      -((2 * α + 1) / (4 * (α + 1) ^ 2 * ρ p ^ (4 * α + 3))) := by
    rw [hG''_deriv.deriv, hK_eq_ρ, ← Real.rpow_mul hρ_pos.le,
      show 2 * (α + 1) * (1 / (2 * (α + 1)) - 1 - 1) = -(4 * α + 3) by field_simp [h2α]; ring,
      Real.rpow_neg hρ_pos.le, ← mul_assoc]
    have hcoeff : (1 / (2 * (α + 1))) * (1 / (2 * (α + 1)) - 1) =
        -((2 * α + 1) / (4 * (α + 1) ^ 2)) := by
      field_simp [h2α]; ring
    rw [hcoeff]
    field_simp [h2α, (Real.rpow_pos_of_pos hρ_pos (4 * α + 3)).ne']
  change baouendiGrushinFinslerAlpha Φ Ψ α (G ∘ K) p = _
  rw [baouendiGrushinFinslerAlpha_comp hΦ hΦ_rev hΨ hΨ_rev α hG_cd hK_z_ev hK_σ_ev hflux_z hflux_σ,
    hG'_val, hG''_val]
  ring

private lemma intertwining_algebra_step {α Q A r gsq F' F'' : ℝ}
    (hα : 0 < α) (hr : 0 < r)
    (hode : F'' + ((Q - 1) / r) * F' = 0)
    (hF' : F' = -(Q - 2) * r ^ (-(Q - 1))) :
    F' * (1 / (2 * (α + 1) * r ^ (2 * α + 1)) *
            (((Q + 2 * α) * gsq + A * r ^ (4 * α)) / (2 * (α + 1) * r ^ (2 * (α + 1)))) -
          (2 * α + 1) / (4 * (α + 1) ^ 2 * r ^ (4 * α + 3)) * gsq) +
        F'' * (1 / (4 * (α + 1) ^ 2 * r ^ (4 * α + 2)) * gsq) =
      -(A * (Q - 2) / (4 * (α + 1) ^ 2)) * r ^ (-(Q + 2)) := by
  have h2α : 2 * (α + 1) ≠ 0 := by linarith
  have hpow1 : r ^ (2 * α + 1) * r ^ (2 * (α + 1)) = r ^ (4 * α + 3) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hpow2 : r ^ (4 * α + 3) = r * r ^ (4 * α + 2) := by
    rw [show (4 * α + 3 : ℝ) = (4 * α + 2) + 1 by ring, Real.rpow_add_one hr.ne', mul_comm]
  have hpow3 : r ^ (-(Q - 1)) * r ^ (4 * α) / r ^ (4 * α + 3) = r ^ (-(Q + 2)) := by
    rw [← Real.rpow_add hr, ← Real.rpow_sub hr]; congr 1; ring
  have hr42 : r ^ (4 * α + 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr21 : r ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr22 : r ^ (2 * (α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have h1' : r ^ (2 * α + 1) * r ^ (2 * (α + 1)) = r * r ^ (α * 4 + 2) := by
    rw [← Real.rpow_add hr, mul_comm r, ← Real.rpow_add_one hr.ne']
    congr 1; ring
  have hstep : F' * (1 / (2 * (α + 1) * r ^ (2 * α + 1)) *
          (((Q + 2 * α) * gsq + A * r ^ (4 * α)) / (2 * (α + 1) * r ^ (2 * (α + 1)))) -
        (2 * α + 1) / (4 * (α + 1) ^ 2 * r ^ (4 * α + 3)) * gsq) +
      F'' * (1 / (4 * (α + 1) ^ 2 * r ^ (4 * α + 2)) * gsq) =
      (F' * ((Q + 2 * α) - (2 * α + 1)) + F'' * r) *
          (gsq / (4 * (α + 1) ^ 2 * r ^ (4 * α + 3))) +
        A / (4 * (α + 1) ^ 2) * (F' * r ^ (4 * α) / r ^ (4 * α + 3)) := by
    rw [hpow2]
    field_simp [h2α, hr.ne', hr42, hr21, hr22]
    calc F' *
            (4 * ((Q + 2 * α) * gsq + A * r ^ (α * 4)) * r * r ^ (α * 4 + 2) -
              2 ^ 2 * (2 * α + 1) * r ^ (2 * α + 1) * gsq * r ^ (2 * (α + 1))) +
          2 ^ 2 * r ^ (2 * α + 1) * gsq * r ^ (2 * (α + 1)) * r * F''
        = F' * (4 * ((Q + 2 * α) * gsq + A * r ^ (α * 4)) * (r * r ^ (α * 4 + 2)) -
              2 ^ 2 * (2 * α + 1) * gsq * (r ^ (2 * α + 1) * r ^ (2 * (α + 1)))) +
          2 ^ 2 * gsq * r * F'' * (r ^ (2 * α + 1) * r ^ (2 * (α + 1))) := by ring
      _ = 2 ^ 2 * (r * r ^ (α * 4 + 2)) *
          (gsq * (F' * (Q + 2 * α - (2 * α + 1)) + r * F'') + F' * A * r ^ (α * 4)) := by
          rw [h1']; ring
      _ = 2 ^ 2 * r ^ (2 * α + 1) * r ^ (2 * (α + 1)) *
          (gsq * (F' * (Q + 2 * α - (2 * α + 1)) + r * F'') + F' * A * r ^ (α * 4)) := by
          rw [← h1']; ring
  have hzero : F' * ((Q + 2 * α) - (2 * α + 1)) + F'' * r = 0 := by
    have hF'' : F'' = -((Q - 1) / r) * F' := by linarith
    rw [hF'']; field_simp [hr.ne']; ring
  calc F' * (1 / (2 * (α + 1) * r ^ (2 * α + 1)) *
            (((Q + 2 * α) * gsq + A * r ^ (4 * α)) / (2 * (α + 1) * r ^ (2 * (α + 1)))) -
          (2 * α + 1) / (4 * (α + 1) ^ 2 * r ^ (4 * α + 3)) * gsq) +
        F'' * (1 / (4 * (α + 1) ^ 2 * r ^ (4 * α + 2)) * gsq)
      = (F' * ((Q + 2 * α) - (2 * α + 1)) + F'' * r) *
          (gsq / (4 * (α + 1) ^ 2 * r ^ (4 * α + 3))) +
        A / (4 * (α + 1) ^ 2) * (F' * r ^ (4 * α) / r ^ (4 * α + 3)) := hstep
    _ = 0 * (gsq / (4 * (α + 1) ^ 2 * r ^ (4 * α + 3))) +
        A / (4 * (α + 1) ^ 2) * (F' * r ^ (4 * α) / r ^ (4 * α + 3)) := by rw [hzero]
    _ = -(A * (Q - 2) / (4 * (α + 1) ^ 2)) * r ^ (-(Q + 2)) := by
        rw [hF', show -(Q - 2) * r ^ (-(Q - 1)) * r ^ (4 * α) / r ^ (4 * α + 3) =
          -(Q - 2) * (r ^ (-(Q - 1)) * r ^ (4 * α) / r ^ (4 * α + 3)) by ring, hpow3]
        ring

private lemma intertwining_of_rpow_relations
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {α A : ℝ} (hα : 0 < α)
    {K ρ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hρ_pos : 0 < ρ p)
    (hρ_z_ev : ∀ᶠ z' in 𝓝 p.1, DifferentiableAt ℝ (fun w ↦ ρ (w, p.2)) z')
    (hρ_σ_ev : ∀ᶠ σ' in 𝓝 p.2, DifferentiableAt ℝ (fun τ ↦ ρ (p.1, τ)) σ')
    (hρ_flux_z : DifferentiableAt ℝ
      (fun z' ↦ FinslerGeometry.legendreMap Φ (gradient (fun w ↦ ρ (w, p.2)) z')) p.1)
    (hρ_flux_σ : DifferentiableAt ℝ
      (fun σ' ↦ FinslerGeometry.legendreMap Ψ (gradient (fun τ ↦ ρ (p.1, τ)) σ')) p.2)
    (hL_ρ : baouendiGrushinFinslerAlpha Φ Ψ α ρ p =
      (1 / (2 * (α + 1) * ρ p ^ (2 * α + 1))) * baouendiGrushinFinslerAlpha Φ Ψ α K p -
        ((2 * α + 1) / (4 * (α + 1) ^ 2 * ρ p ^ (4 * α + 3))) *
          baouendiGrushinGradSq Φ Ψ α K p)
    (hE_ρ : baouendiGrushinGradSq Φ Ψ α ρ p =
      (1 / (4 * (α + 1) ^ 2 * ρ p ^ (4 * α + 2))) * baouendiGrushinGradSq Φ Ψ α K p)
    (hL_K : baouendiGrushinFinslerAlpha Φ Ψ α K p =
      ((homogeneousDim m k α + 2 * α) * baouendiGrushinGradSq Φ Ψ α K p +
        A * ρ p ^ (4 * α)) / (2 * (α + 1) * ρ p ^ (2 * (α + 1)))) :
    baouendiGrushinFinslerAlpha Φ Ψ α
        (fun q ↦ ρ q ^ (-(homogeneousDim m k α - 2))) p =
      -(A * (homogeneousDim m k α - 2) / (4 * (α + 1) ^ 2)) *
        ρ p ^ (-(homogeneousDim m k α + 2)) := by
  have h1 := baouendiGrushinFinslerAlpha_comp hΦ hΦ_rev hΨ hΨ_rev α
    (u := ρ) (p := p) (contDiffAt_intertwiningProfile m k α hρ_pos.ne')
    hρ_z_ev hρ_σ_ev hρ_flux_z hρ_flux_σ
  change baouendiGrushinFinslerAlpha Φ Ψ α (intertwiningProfile m k α ∘ ρ) p = _
  rw [h1, hL_ρ, hE_ρ, hL_K]
  exact intertwining_algebra_step hα hρ_pos (intertwiningProfile_ode m k α hρ_pos)
    (deriv_intertwiningProfile m k α hρ_pos.ne')

private lemma differentiableAt_flux_rpow {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : FinslerGeometry.IsC2MinkowskiNorm M) (hM_rev : FinslerGeometry.IsReversible M)
    {γ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_pos : ∀ y, 0 < u y)
    (hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hflux : DifferentiableAt ℝ
      (fun y ↦ FinslerGeometry.legendreMap M (gradient u y)) x) :
    DifferentiableAt ℝ
      (fun y ↦ FinslerGeometry.legendreMap M (gradient (fun w ↦ u w ^ γ) y)) x :=
  hM.differentiableAt_legendreMap_gradient_comp hM_rev
    (Real.contDiffAt_rpow_const_of_ne (hu_pos x).ne') hu_ev hflux

/-- **Intertwining-Equation Reduction.** Suppose `α > 0`, `A > 0`, and `K > 0` satisfies
`2(α + 1) K mathscr{L}_{Φ, Ψ, α}(K) =
  (m + (α + 1)k + 2α) (Φ(∇_z K)² + (Φ⁰(z)^{2α} / 4) Ψ(∇_σ K)²) + A K^{2α / (α + 1)}`.
Then `ρ = K^{1 / (2(α + 1))} > 0` solves the intertwining equation
`mathscr{L}_{Φ, Ψ, α}(ρ^{-(m + (α + 1)k - 2)}) =
  -(A (m + (α + 1)k - 2) / (4(α + 1)²)) ρ^{-(m + (α + 1)k + 2)}`. -/
theorem intertwining_of_magic_equation
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} {Ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hΦ : FinslerGeometry.IsC2MinkowskiNorm Φ) (hΦ_rev : FinslerGeometry.IsReversible Φ)
    (hΨ : FinslerGeometry.IsC2MinkowskiNorm Ψ) (hΨ_rev : FinslerGeometry.IsReversible Ψ)
    {α A : ℝ} (hα : 0 < α)
    {K : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hK_pos : ∀ q, 0 < K q)
    (hK_z_ev : ∀ᶠ z' in 𝓝 p.1, DifferentiableAt ℝ (fun w ↦ K (w, p.2)) z')
    (hK_σ_ev : ∀ᶠ σ' in 𝓝 p.2, DifferentiableAt ℝ (fun τ ↦ K (p.1, τ)) σ')
    (hflux_z : DifferentiableAt ℝ
      (fun z' ↦ FinslerGeometry.legendreMap Φ (gradient (fun w ↦ K (w, p.2)) z')) p.1)
    (hflux_σ : DifferentiableAt ℝ
      (fun σ' ↦ FinslerGeometry.legendreMap Ψ (gradient (fun τ ↦ K (p.1, τ)) σ')) p.2)
    (hmagic : 2 * (α + 1) * K p * baouendiGrushinFinslerAlpha Φ Ψ α K p =
      (homogeneousDim m k α + 2 * α) * baouendiGrushinGradSq Φ Ψ α K p +
        A * K p ^ (2 * α / (α + 1))) :
    let ρ := fun q ↦ K q ^ (1 / (2 * (α + 1)))
    baouendiGrushinFinslerAlpha Φ Ψ α
        (fun q ↦ ρ q ^ (-(homogeneousDim m k α - 2))) p =
      -(A * (homogeneousDim m k α - 2) / (4 * (α + 1) ^ 2)) *
        ρ p ^ (-(homogeneousDim m k α + 2)) := by
  intro ρ
  have h2α : 2 * (α + 1) ≠ 0 := by linarith
  have hα1 : α + 1 ≠ 0 := by linarith
  have hρ_pos : 0 < ρ p := Real.rpow_pos_of_pos (hK_pos p) _
  have hρ_z_ev : ∀ᶠ z' in 𝓝 p.1, DifferentiableAt ℝ (fun w ↦ ρ (w, p.2)) z' := by
    filter_upwards [hK_z_ev] with z' hz'
    exact (Real.hasDerivAt_rpow_const (Or.inl (hK_pos (z', p.2)).ne')).comp_hasFDerivAt
      z' hz'.hasFDerivAt |>.differentiableAt
  have hρ_σ_ev : ∀ᶠ σ' in 𝓝 p.2, DifferentiableAt ℝ (fun τ ↦ ρ (p.1, τ)) σ' := by
    filter_upwards [hK_σ_ev] with σ' hσ'
    exact (Real.hasDerivAt_rpow_const (Or.inl (hK_pos (p.1, σ')).ne')).comp_hasFDerivAt
      σ' hσ'.hasFDerivAt |>.differentiableAt
  have hL_ρ := baouendiGrushinFinslerAlpha_rpow_kernel hΦ hΦ_rev hΨ hΨ_rev hα (hK_pos p)
    hK_z_ev hK_σ_ev hflux_z hflux_σ
  have hE_ρ := baouendiGrushinGradSq_rpow_kernel hΦ hΦ_rev hΨ hΨ_rev hα (hK_pos p)
    hK_z_ev.self_of_nhds hK_σ_ev.self_of_nhds
  dsimp only at hL_ρ hE_ρ
  have hK_eq_ρ : K p = ρ p ^ (2 * (α + 1)) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul (hK_pos p).le, one_div_mul_cancel h2α, Real.rpow_one]
  have hK_pow : K p ^ (2 * α / (α + 1)) = ρ p ^ (4 * α) := by
    rw [hK_eq_ρ, ← Real.rpow_mul hρ_pos.le]
    congr 1; field_simp [hα1]; ring
  have hL_K : baouendiGrushinFinslerAlpha Φ Ψ α K p =
      ((homogeneousDim m k α + 2 * α) * baouendiGrushinGradSq Φ Ψ α K p +
        A * ρ p ^ (4 * α)) / (2 * (α + 1) * ρ p ^ (2 * (α + 1))) := by
    rw [← hK_pow, ← hK_eq_ρ]
    have hden : 2 * (α + 1) * K p ≠ 0 := mul_ne_zero h2α (hK_pos p).ne'
    exact eq_div_of_mul_eq hden (by linarith [hmagic])
  exact intertwining_of_rpow_relations (ρ := ρ) hΦ hΦ_rev hΨ hΨ_rev hα hρ_pos
    hρ_z_ev hρ_σ_ev
    (differentiableAt_flux_rpow hΦ hΦ_rev (fun w ↦ hK_pos (w, p.2)) hK_z_ev hflux_z)
    (differentiableAt_flux_rpow hΨ hΨ_rev (fun τ ↦ hK_pos (p.1, τ)) hK_σ_ev hflux_σ)
    hL_ρ hE_ρ hL_K

end Intertwining

end Papers.arxiv_2401_09319
