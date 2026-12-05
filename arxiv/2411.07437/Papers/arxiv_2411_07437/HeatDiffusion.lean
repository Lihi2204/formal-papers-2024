module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07437.SublinearPDE
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linear Heat Diffusion Problem `[IVP D]` and Gaussian Bounds

This module formalizes the linear diffusion evolution problem `[IVP D]` (`(D1)`--`(D3)`) and its
Gaussian solution $\mathcal{D}(x, t; u_0)$ from Section 2 (`Preliminary constructions`) of Needham
and Meyer (`arXiv:2411.07437v1`), in space-first coordinates `(x, t) : ℝ × ℝ`:

* Identification of $\mathcal{D}(x, t; u_0)$ (`heatDiffusionSol`) with
  `TauCeti.heatCauchyPotential u₀ t x` for $u_0 \in K^+(\mathbb{R})$,
* Global classical $C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$ regularity, existence, and
  uniqueness for `[IVP D]` (`IsHeatDiffusionIVPSol`),
* Strict positivity, strict mass upper bound, strict off-support Gaussian decay for $|x| \ge 1$,
  and uniform cocompact spatial decay on finite slabs $[0, T]$.

## Main declarations

* `Papers.«arxiv-2411.07437».isParabolicC21Global_heatCauchyPotential`: classical global $C^{2,1}$
  regularity for the Cauchy heat potential of any continuous bounded initial profile.
* `Papers.«arxiv-2411.07437».heatDiffusionSol`,
  `Papers.«arxiv-2411.07437».heatDiffusionSol_eq_heatCauchyPotential`,
  `Papers.«arxiv-2411.07437».IsHeatDiffusionIVPSol`,
  `Papers.«arxiv-2411.07437».isParabolicC21Global_heatDiffusionSol`,
  `Papers.«arxiv-2411.07437».isHeatDiffusionIVPSol_heatDiffusionSol`,
  `Papers.«arxiv-2411.07437».eq_heatDiffusionSol_of_isHeatDiffusionIVPSol`.
* `Papers.«arxiv-2411.07437».heatDiffusionSol_nonneg`,
  `Papers.«arxiv-2411.07437».heatDiffusionSol_le_supNorm`,
  `Papers.«arxiv-2411.07437».heatDiffusionSol_pos`,
  `Papers.«arxiv-2411.07437».heatDiffusionSol_lt_integral`,
  `Papers.«arxiv-2411.07437».heatDiffusionSol_lt_gaussian_of_one_le_abs`,
  `Papers.«arxiv-2411.07437».tendsto_heatDiffusionSol_cocompact_uniform`.

## Source correspondence

* `\label{sec:prelims}` (`\tag{D1}`--`\tag{D3}`), `\label{eqn2.1}`, `\label{eqn2.2}`,
  `\label{eqn2.3}`: `heatDiffusionSol`, `IsHeatDiffusionIVPSol`,
  `isParabolicC21Global_heatDiffusionSol`, `isHeatDiffusionIVPSol_heatDiffusionSol`,
  `eq_heatDiffusionSol_of_isHeatDiffusionIVPSol`, `heatDiffusionSol_pos`,
  `heatDiffusionSol_lt_integral`, `heatDiffusionSol_lt_gaussian_of_one_le_abs`,
  `tendsto_heatDiffusionSol_cocompact_uniform`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open InnerProductSpace Laplacian MeasureTheory Set Filter TauCeti.PDE
open scoped ContDiff Convolution NNReal Topology

private lemma rpow_neg_half_four_pi_mul {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) = 1 / (2 * √(Real.pi * t)) := by
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, show 4 * Real.pi * t = 4 * (Real.pi * t) by ring,
    Real.sqrt_mul zero_le_four, h4, one_div]

private lemma laplacian_eq_deriv_deriv_real (f : ℝ → ℝ) (x : ℝ) :
    Δ f x = deriv (deriv f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

/-- Classical global $C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$ regularity and heat-equation
identity for `(x, t) ↦ TauCeti.heatCauchyPotential g t x` with continuous bounded initial profile
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem isParabolicC21Global_heatCauchyPotential {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) :
    IsParabolicC21Global 0 (fun x t ↦ TauCeti.heatCauchyPotential g t x) ∧
      ∀ x, ∀ t > 0, deriv (fun s ↦ TauCeti.heatCauchyPotential g s x) t =
        deriv (deriv (fun y ↦ TauCeti.heatCauchyPotential g t y)) x := by
  have hnorm : ∀ y, ‖g y‖ ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  have hmeas : AEStronglyMeasurable g volume := hgc.aestronglyMeasurable
  have hpde_hasDeriv : ∀ x, ∀ t > 0,
      HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential g s x)
        (deriv (deriv (TauCeti.heatCauchyPotential g t)) x) t := fun x t ht ↦ by
    have hd := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
      (ae_of_all _ hnorm) ht x
    rwa [laplacian_eq_deriv_deriv_real] at hd
  have hpde : ∀ x, ∀ t > 0, deriv (fun s ↦ TauCeti.heatCauchyPotential g s x) t =
      deriv (deriv (TauCeti.heatCauchyPotential g t)) x :=
    fun x t ht ↦ (hpde_hasDeriv x t ht).deriv
  have hcont : ContinuousOn (Function.uncurry fun x t ↦ TauCeti.heatCauchyPotential g t x)
      (Set.univ ×ˢ Set.Ici 0) :=
    ((TauCeti.continuous_heatCauchyPotential hgc hnorm).comp continuous_swap).continuousOn
  have hx : ∀ t > 0, ContDiff ℝ 2 (TauCeti.heatCauchyPotential g t) := fun t ht ↦ by
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun g ht]
    exact (TauCeti.contDiff_heatKernel_convolution ht (ae_of_all _ hnorm)).of_le
      (by norm_cast)
  have huxx : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatCauchyPotential g p.2)) p.1)
      (Set.univ ×ˢ Set.Ioi 0) := by
    rintro ⟨x₀, t₀⟩ ⟨-, ht₀ : 0 < t₀⟩
    set t₁ : ℝ := t₀ / 2
    have ht₁ : 0 < t₁ := half_pos ht₀
    have ht₁_lt : t₁ < t₀ := half_lt_self ht₀
    set g₁ : ℝ → ℝ := TauCeti.heatCauchyPotential g t₁
    have hg₁_conv : g₁ = TauCeti.heatKernel t₁ ⋆ g :=
      TauCeti.heatCauchyPotential_eq_convolution_fun g ht₁
    have hg₁_cd : ContDiff ℝ 2 g₁ := hx t₁ ht₁
    set C₁ : ℝ := (∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t₁ : ℝ → ℝ) z‖) * M
    set C₂ : ℝ := (∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel t₁ : ℝ → ℝ) z‖) * M
    have hg₁_d1 : ∀ y, ‖fderiv ℝ g₁ y‖ ≤ C₁ := fun y ↦ by
      rw [← norm_iteratedFDeriv_one, hg₁_conv]
      exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht₁ (ae_of_all _ hnorm) 1 y
    have hg₁_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g₁) y‖ ≤ C₂ := fun y ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hg₁_conv]
      exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht₁ (ae_of_all _ hnorm) 2 y
    have hΔg₁_bdd : ∀ y, ‖Δ g₁ y‖ ≤ (Module.finrank ℝ ℝ : ℝ) * C₂ := fun y ↦
      (TauCeti.norm_laplacian_le g₁ y).trans
        (mul_le_mul_of_nonneg_left (hg₁_d2 y) (Nat.cast_nonneg _))
    have hc_pot : Continuous
        (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential (Δ g₁) (p.2 - t₁) p.1) :=
      (TauCeti.continuous_heatCauchyPotential hg₁_cd.continuous_laplacian hΔg₁_bdd).comp
        ((continuous_snd.sub continuous_const).prodMk continuous_fst)
    have hev : (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential (Δ g₁) (p.2 - t₁) p.1) =ᶠ[𝓝 (x₀, t₀)]
        (fun p : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatCauchyPotential g p.2)) p.1) := by
      filter_upwards [(isOpen_univ.prod (isOpen_Ioi (a := t₁))).mem_nhds ⟨trivial, ht₁_lt⟩]
        with ⟨x, t⟩ ⟨_, ht⟩
      dsimp only
      have hsemi : TauCeti.heatCauchyPotential g₁ (t - t₁) = TauCeti.heatCauchyPotential g t := by
        ext y
        have hs := heatCauchyPotential_semigroup hmeas (ae_of_all _ hnorm)
          (sub_pos.mpr ht).le ht₁.le y
        rwa [sub_add_cancel] at hs
      rw [← laplacian_eq_deriv_deriv_real, ← hsemi,
        TauCeti.laplacian_heatCauchyPotential hg₁_cd hg₁_d1 hg₁_d2 (t - t₁)]
    exact (hc_pot.continuousAt.congr hev).continuousWithinAt
  have hut : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun s ↦ TauCeti.heatCauchyPotential g s p.1) p.2)
      (Set.univ ×ˢ Set.Ioi 0) :=
    huxx.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ hpde x t ht
  exact ⟨IsParabolicC21Global.of_uxx_ut hcont hx
    (fun x t ht ↦ (hpde_hasDeriv x t ht).differentiableAt) huxx hut, hpde⟩

/-- Linear heat diffusion solution $\mathcal{D}(x, t; u_0)$ on $\overline{D}_\infty$ for initial
data supported in $[-1, 1]$, equal to $u_0(x)$ for $t \le 0$ and given for $t > 0$ by the Gaussian
convolution
$$\mathcal{D}(x, t; u_0) = \frac{1}{2\sqrt{\pi t}} \int_{-1}^1 u_0(s)
  \exp\left(-\frac{(s - x)^2}{4t}\right)\,ds.$$ -/
def heatDiffusionSol (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t ≤ 0 then u₀ x
  else (1 / (2 * √(Real.pi * t))) *
    ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - x) ^ 2 / (4 * t))

theorem heatDiffusionSol_def (u₀ : ℝ → ℝ) (x t : ℝ) :
    heatDiffusionSol u₀ x t =
      if t ≤ 0 then u₀ x
      else (1 / (2 * √(Real.pi * t))) *
        ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - x) ^ 2 / (4 * t)) := by rfl

@[simp]
theorem heatDiffusionSol_of_nonpos {u₀ : ℝ → ℝ} {x t : ℝ} (ht : t ≤ 0) :
    heatDiffusionSol u₀ x t = u₀ x := by
  simp [heatDiffusionSol, ht]

theorem heatDiffusionSol_zero (u₀ : ℝ → ℝ) (x : ℝ) :
    heatDiffusionSol u₀ x 0 = u₀ x :=
  heatDiffusionSol_of_nonpos le_rfl

/-- Explicit Gaussian integral representation of `heatDiffusionSol u₀ x t` for $t > 0$. -/
theorem heatDiffusionSol_of_pos {u₀ : ℝ → ℝ} {x t : ℝ} (ht : 0 < t) :
    heatDiffusionSol u₀ x t =
      (1 / (2 * √(Real.pi * t))) *
        ∫ s in (-1 : ℝ)..1, u₀ s * Real.exp (-(s - x) ^ 2 / (4 * t)) := by
  simp [heatDiffusionSol, ht.not_ge]

private lemma heatDiffusionSol_eq_heatCauchyPotential_all {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) (x t : ℝ) :
    heatDiffusionSol u₀ x t = TauCeti.heatCauchyPotential u₀ t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [heatDiffusionSol_of_nonpos ht, TauCeti.heatCauchyPotential_of_nonpos u₀ ht x]
  · rw [heatDiffusionSol_of_pos ht, TauCeti.heatCauchyPotential_eq_convolution u₀ ht x,
      TauCeti.heatKernel_convolution_eq_intervalIntegral
        ((subset_tsupport u₀).trans hu₀.tsupport_subset) x,
      rpow_neg_half_four_pi_mul ht, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show -(s - x) ^ 2 / (4 * t) = -(4 * t)⁻¹ * (x - s) ^ 2 by ring, mul_assoc]

/-- For $u_0 \in K^+(\mathbb{R})$ and $t \ge 0$, `heatDiffusionSol u₀ x t` agrees with
`TauCeti.heatCauchyPotential u₀ t x`. -/
theorem heatDiffusionSol_eq_heatCauchyPotential {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    heatDiffusionSol u₀ x t = TauCeti.heatCauchyPotential u₀ t x := by
  rcases ht.eq_or_lt with rfl | _
  · simp
  · exact heatDiffusionSol_eq_heatCauchyPotential_all hu₀ x t

/-- For $u_0 \in K^+(\mathbb{R})$ and $t > 0$, the spatial slice `x ↦ heatDiffusionSol u₀ x t`
equals `TauCeti.heatKernel t ⋆ u₀`. -/
theorem heatDiffusionSol_eq_convolution {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {t : ℝ} (ht : 0 < t) :
    (fun x ↦ heatDiffusionSol u₀ x t) = TauCeti.heatKernel t ⋆ u₀ := by
  ext x
  rw [heatDiffusionSol_eq_heatCauchyPotential hu₀ x ht.le,
    TauCeti.heatCauchyPotential_eq_convolution u₀ ht x]

/-- Classical global solution predicate for the linear diffusion initial-value problem `[IVP D]`
(`(D1)`--`(D3)`): $D \in C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$, $D$ is bounded on
$\overline{D}_T$ for every $T > 0$, $D(\cdot, 0) = u_0$, and $D_t = D_{xx}$ on $D_\infty$. -/
def IsHeatDiffusionIVPSol (u₀ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  IsParabolicC21Global 0 D ∧ (∀ T > 0, IsBoundedOnSlab 0 T D) ∧
    (∀ x, D x 0 = u₀ x) ∧ ∀ x, ∀ t > 0, deriv (D x) t = deriv (deriv (fun y ↦ D y t)) x

theorem isHeatDiffusionIVPSol_def (u₀ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) :
    IsHeatDiffusionIVPSol u₀ D =
      (IsParabolicC21Global 0 D ∧ (∀ T > 0, IsBoundedOnSlab 0 T D) ∧
        (∀ x, D x 0 = u₀ x) ∧ ∀ x, ∀ t > 0, deriv (D x) t = deriv (deriv (fun y ↦ D y t)) x) :=
  by rfl

@[simp, grind =]
theorem isHeatDiffusionIVPSol_iff {u₀ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} :
    IsHeatDiffusionIVPSol u₀ D ↔
      IsParabolicC21Global 0 D ∧ (∀ T > 0, IsBoundedOnSlab 0 T D) ∧
        (∀ x, D x 0 = u₀ x) ∧ ∀ x, ∀ t > 0, deriv (D x) t = deriv (deriv (fun y ↦ D y t)) x :=
  by rfl

/-- Classical parabolic regularity $\mathcal{D} \in C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$
for $u_0 \in K^+(\mathbb{R})$. -/
theorem isParabolicC21Global_heatDiffusionSol {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsParabolicC21Global 0 (heatDiffusionSol u₀) := by
  have heq : heatDiffusionSol u₀ = fun x t ↦ TauCeti.heatCauchyPotential u₀ t x :=
    funext fun x ↦ funext fun t ↦ heatDiffusionSol_eq_heatCauchyPotential_all hu₀ x t
  rw [heq]
  exact (isParabolicC21Global_heatCauchyPotential hu₀.continuous hu₀.abs_le_supNorm).1

/-- For $u_0 \in K^+(\mathbb{R})$ and $t > 0$, `heatDiffusionSol u₀` solves the one-dimensional
linear heat equation $\mathcal{D}_t = \mathcal{D}_{xx}$. -/
theorem deriv_time_heatDiffusionSol {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv (heatDiffusionSol u₀ x) t = deriv (deriv (fun y ↦ heatDiffusionSol u₀ y t)) x := by
  have heq : heatDiffusionSol u₀ = fun y s ↦ TauCeti.heatCauchyPotential u₀ s y :=
    funext fun y ↦ funext fun s ↦ heatDiffusionSol_eq_heatCauchyPotential_all hu₀ y s
  rw [heq]
  exact (isParabolicC21Global_heatCauchyPotential hu₀.continuous hu₀.abs_le_supNorm).2 x t ht

/-- Pointwise nonnegativity $\mathcal{D}(x, t; u_0) \ge 0$ for $u_0 \in K^+(\mathbb{R})$ and
$t \ge 0$. -/
theorem heatDiffusionSol_nonneg {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ heatDiffusionSol u₀ x t := by
  rw [heatDiffusionSol_eq_heatCauchyPotential hu₀ x ht]
  exact heatCauchyPotential_nonneg hu₀.nonneg t x

/-- Maximum-principle bound $\mathcal{D}(x, t; u_0) \le \|u_0\|_\infty$ for
$u_0 \in K^+(\mathbb{R})$ and $t \ge 0$. -/
theorem heatDiffusionSol_le_supNorm {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : heatDiffusionSol u₀ x t ≤ supNorm u₀ := by
  rw [heatDiffusionSol_eq_heatCauchyPotential hu₀ x ht]
  have hnorm : ∀ y, ‖u₀ y‖ ≤ supNorm u₀ := fun y ↦ by
    simpa [Real.norm_eq_abs] using hu₀.abs_le_supNorm y
  exact (le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hnorm t x)

/-- For every $u_0 \in K^+(\mathbb{R})$, `heatDiffusionSol u₀` solves `[IVP D]`. -/
theorem isHeatDiffusionIVPSol_heatDiffusionSol {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsHeatDiffusionIVPSol u₀ (heatDiffusionSol u₀) := by
  refine ⟨isParabolicC21Global_heatDiffusionSol hu₀, fun T _ ↦ ?_,
    heatDiffusionSol_zero u₀, fun x t ht ↦ deriv_time_heatDiffusionSol hu₀ x ht⟩
  rw [isBoundedOnSlab_def]
  refine ⟨supNorm u₀, fun x t ht ↦ ?_⟩
  rw [abs_of_nonneg (heatDiffusionSol_nonneg hu₀ x ht.1)]
  exact heatDiffusionSol_le_supNorm hu₀ x ht.1

private lemma le_of_isHeatDiffusionIVPSol {u₀ : ℝ → ℝ} {D₁ D₂ : ℝ → ℝ → ℝ}
    (hD₁ : IsHeatDiffusionIVPSol u₀ D₁) (hD₂ : IsHeatDiffusionIVPSol u₀ D₂)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : D₁ x t ≤ D₂ x t := by
  set T : ℝ := t + 1
  have hT : 0 < T := by linarith
  set w : ℝ → ℝ → ℝ := fun y s ↦ D₁ y s - D₂ y s
  have hw_reg : IsParabolicC21Global 0 w := hD₁.1.sub hD₂.1
  have hw_slab : IsParabolicC21Slab 0 T w := hw_reg.toSlab T
  have hw_bdd : IsBoundedOnSlab 0 T w := (hD₁.2.1 T hT).sub (hD₂.2.1 T hT)
  rw [isBoundedOnSlab_def] at hw_bdd
  obtain ⟨M, hM⟩ := hw_bdd
  have hle := le_zero_of_sub_heat_le_zero_slab hT hw_slab.continuousOn
    ⟨M, fun y s hs ↦ (le_abs_self _).trans (hM y s hs)⟩
    (fun s hs y ↦ (hw_reg.contDiff_space hs.1).contDiffAt)
    (fun s hs y ↦ hw_reg.differentiableAt_time y hs.1)
    (fun y s hs ↦ by
      have hd_t : deriv (w y) s = deriv (D₁ y) s - deriv (D₂ y) s :=
        deriv_sub (hD₁.1.differentiableAt_time y hs.1) (hD₂.1.differentiableAt_time y hs.1)
      have hd_x : deriv (fun z ↦ w z s) =
          fun z ↦ deriv (fun q ↦ D₁ q s) z - deriv (fun q ↦ D₂ q s) z :=
        funext fun z ↦ deriv_sub ((hD₁.1.contDiff_space hs.1).differentiable (by norm_num) z)
          ((hD₂.1.contDiff_space hs.1).differentiable (by norm_num) z)
      have hd_xx : deriv (deriv (fun z ↦ w z s)) y =
          deriv (deriv (fun z ↦ D₁ z s)) y - deriv (deriv (fun z ↦ D₂ z s)) y := by
        rw [hd_x]
        exact deriv_sub ((hD₁.1.contDiff_space hs.1).differentiable_deriv_two y)
          ((hD₂.1.contDiff_space hs.1).differentiable_deriv_two y)
      rw [hd_t, hd_xx, hD₁.2.2.2 y s hs.1, hD₂.2.2.2 y s hs.1]
      linarith)
    (fun y ↦ by simp [w, hD₁.2.2.1 y, hD₂.2.2.1 y])
    x t ⟨ht, by linarith⟩
  linarith [hle]

/-- Uniqueness for `[IVP D]`: any classical global solution $D$ to `[IVP D]` with initial data
$u_0 \in K^+(\mathbb{R})$ agrees with `heatDiffusionSol u₀` on $\overline{D}_\infty$. -/
theorem eq_heatDiffusionSol_of_isHeatDiffusionIVPSol {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {D : ℝ → ℝ → ℝ} (hD : IsHeatDiffusionIVPSol u₀ D) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    D x t = heatDiffusionSol u₀ x t :=
  le_antisymm (le_of_isHeatDiffusionIVPSol hD (isHeatDiffusionIVPSol_heatDiffusionSol hu₀) x ht)
    (le_of_isHeatDiffusionIVPSol (isHeatDiffusionIVPSol_heatDiffusionSol hu₀) hD x ht)

/-- Strict positivity $\mathcal{D}(x, t; u_0) > 0$ on $D_\infty$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem heatDiffusionSol_pos {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ)
    {t : ℝ} (ht : 0 < t) : 0 < heatDiffusionSol u₀ x t := by
  obtain ⟨x₀, -, hx₀⟩ := hu₀.exists_pos_mem_Ioo
  rw [heatDiffusionSol_eq_heatCauchyPotential hu₀ x ht.le]
  exact heatCauchyPotential_pos_of_continuous_of_exists_pos hu₀.continuous hu₀.abs_le_supNorm
    hu₀.nonneg ⟨x₀, hx₀⟩ ht x

/-- Strict mass upper bound
$\mathcal{D}(x, t; u_0) < \frac{1}{2\sqrt{\pi t}} \int_{-1}^1 u_0(s)\,ds$ for all
$(x, t) \in D_\infty$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem heatDiffusionSol_lt_integral {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    heatDiffusionSol u₀ x t < (1 / (2 * √(Real.pi * t))) * ∫ s in (-1 : ℝ)..1, u₀ s := by
  rw [heatDiffusionSol_of_pos ht]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  obtain ⟨x₀, hx₀, hpos₀⟩ := hu₀.exists_pos_mem_Ioo
  have hexists : ∃ s₁ ∈ Set.Icc (-1 : ℝ) 1, 0 < u₀ s₁ ∧ s₁ ≠ x := by
    by_cases hne : x₀ ≠ x
    · exact ⟨x₀, Ioo_subset_Icc_self hx₀, hpos₀, hne⟩
    · push Not at hne
      obtain ⟨δ, hδ, hnear⟩ :=
        Metric.continuousAt_iff.mp hu₀.continuous.continuousAt (u₀ x₀ / 2) (half_pos hpos₀)
      set η : ℝ := min (δ / 2) ((1 - x₀) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (by linarith [hx₀.2])
      refine ⟨x₀ + η, ⟨by linarith [hx₀.1], by linarith [min_le_right (δ / 2) ((1 - x₀) / 2)]⟩,
        ?_, by linarith⟩
      have hd : dist (x₀ + η) x₀ < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hlt := hnear hd
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [hlt.1]
  obtain ⟨s₁, hs₁_mem, hs₁_pos, hs₁_ne⟩ := hexists
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1 : ℝ) < 1) (hu₀.continuous.continuousOn.mul (by fun_prop))
    hu₀.continuous.continuousOn
    (fun s _ ↦ mul_le_of_le_one_right (hu₀.nonneg s) <| Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    ⟨s₁, hs₁_mem, ?_⟩
  have hsq : 0 < (s₁ - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs₁_ne)
  exact mul_lt_of_lt_one_right hs₁_pos <| Real.exp_lt_one_iff.mpr <|
    div_neg_of_neg_of_pos (neg_neg_of_pos hsq) (by positivity)

/-- Strict off-support Gaussian upper bound
$$\mathcal{D}(x, t; u_0) < \frac{1}{2\sqrt{\pi t}} \left(\int_{-1}^1 u_0(s)\,ds\right)
  \exp\left(-\frac{(|x| - 1)^2}{4t}\right)$$
for all $(x, t) \in D_\infty$ with $|x| \ge 1$ and $u_0 \in K^+(\mathbb{R})$. -/
theorem heatDiffusionSol_lt_gaussian_of_one_le_abs {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {x t : ℝ} (ht : 0 < t) (hx : 1 ≤ |x|) :
    heatDiffusionSol u₀ x t <
      (1 / (2 * √(Real.pi * t))) * (∫ s in (-1 : ℝ)..1, u₀ s) *
        Real.exp (-(|x| - 1) ^ 2 / (4 * t)) := by
  rw [heatDiffusionSol_of_pos ht, mul_assoc, ← intervalIntegral.integral_mul_const]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  obtain ⟨x₀, hx₀, hpos₀⟩ := hu₀.exists_pos_mem_Ioo
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1 : ℝ) < 1) (hu₀.continuous.continuousOn.mul (by fun_prop))
    (hu₀.continuous.continuousOn.mul continuousOn_const)
    (fun s hs ↦ ?_) ⟨x₀, Ioo_subset_Icc_self hx₀, ?_⟩
  · have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2⟩
    have hle_abs : |x| - 1 ≤ |s - x| := by
      have htri : |x| - |s| ≤ |x - s| := abs_sub_abs_le_abs_sub x s
      rw [abs_sub_comm] at htri; linarith
    have hsq : (|x| - 1) ^ 2 ≤ (s - x) ^ 2 := by
      rw [← sq_abs (s - x)]; exact pow_le_pow_left₀ (sub_nonneg.mpr hx) hle_abs 2
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
      (hu₀.nonneg s)
  · have hx₀_abs : |x₀| < 1 := abs_lt.mpr hx₀
    have hlt_abs : |x| - 1 < |x₀ - x| := by
      have htri : |x| - |x₀| ≤ |x - x₀| := abs_sub_abs_le_abs_sub x x₀
      rw [abs_sub_comm] at htri; linarith
    have hsq : (|x| - 1) ^ 2 < (x₀ - x) ^ 2 := by
      rw [← sq_abs (x₀ - x)]; exact pow_lt_pow_left₀ hlt_abs (sub_nonneg.mpr hx) (by norm_num)
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity))) hpos₀

/-- Uniform spatial decay of `heatDiffusionSol u₀` at spatial infinity on any closed finite slab
$\mathbb{R} \times [0, T]$ with $T > 0$: for every $\varepsilon > 0$, there exists $R > 0$ such
that $\mathcal{D}(x, t; u_0) < \varepsilon$ whenever $|x| \ge R$ and $t \in [0, T]$. -/
theorem tendsto_heatDiffusionSol_cocompact_uniform {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ x : ℝ, R ≤ |x| → ∀ t ∈ Set.Icc 0 T, heatDiffusionSol u₀ x t < ε := by
  set I₀ : ℝ := ∫ s in (-1 : ℝ)..1, u₀ s
  have hI₀ : 0 < I₀ := hu₀.intervalIntegral_pos
  set R : ℝ := 2 + 2 * √T * I₀ / (√Real.pi * ε)
  refine ⟨R, by positivity, fun x hx t ht ↦ ?_⟩
  have hx1 : 1 ≤ |x| := by linarith [show (0 : ℝ) ≤ 2 * √T * I₀ / (√Real.pi * ε) by positivity]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [heatDiffusionSol_zero, hu₀.eq_zero_of_abs_ge_one hx1]; exact hε
  · set r : ℝ := |x| - 1
    have hr1 : 1 ≤ r := by
      dsimp only [r]; linarith [show (0 : ℝ) ≤ 2 * √T * I₀ / (√Real.pi * ε) by positivity]
    have hr_gt : 2 * √T * I₀ / (√Real.pi * ε) < r := by dsimp only [r, R] at hx ⊢; linarith
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    set z : ℝ := r ^ 2 / (4 * t)
    have hz_pos : 0 < z := by positivity
    have hexp_le : Real.exp (-z) ≤ 4 * t / r ^ 2 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ hz_pos (by linarith [Real.add_one_le_exp z])).trans_eq (by simp [z, inv_div])
    have hst : 0 < √t := Real.sqrt_pos.mpr ht_pos
    have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hprod_eq : (1 / (2 * √(Real.pi * t))) * I₀ * (4 * t / r ^ 2) =
        2 * √t * I₀ / (√Real.pi * r ^ 2) := by
      rw [Real.sqrt_mul Real.pi_pos.le]
      have hsq : t = √t * √t := (Real.mul_self_sqrt ht_pos.le).symm
      calc
        (1 / (2 * (√Real.pi * √t))) * I₀ * (4 * t / r ^ 2) =
            (1 / (2 * (√Real.pi * √t))) * I₀ * (4 * (√t * √t) / r ^ 2) := by rw [← hsq]
        _ = 2 * √t * I₀ / (√Real.pi * r ^ 2) := by field_simp [hst.ne', hπ.ne', hr_pos.ne']; ring
    have hlt_gauss : heatDiffusionSol u₀ x t <
        (1 / (2 * √(Real.pi * t))) * I₀ * Real.exp (-z) := by
      simpa [I₀, z, r, neg_div] using heatDiffusionSol_lt_gaussian_of_one_le_abs hu₀ ht_pos hx1
    calc
      heatDiffusionSol u₀ x t < (1 / (2 * √(Real.pi * t))) * I₀ * Real.exp (-z) := hlt_gauss
      _ ≤ (1 / (2 * √(Real.pi * t))) * I₀ * (4 * t / r ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 * √t * I₀ / (√Real.pi * r ^ 2) := hprod_eq
      _ ≤ 2 * √T * I₀ / (√Real.pi * r) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity)
          (mul_le_mul_of_nonneg_left (by nlinarith : r ≤ r ^ 2) hπ.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) zero_le_two) hI₀.le
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ (by positivity : 0 < √Real.pi * ε)).mp hr_gt]

end Papers.arxiv_2411_07437

end
