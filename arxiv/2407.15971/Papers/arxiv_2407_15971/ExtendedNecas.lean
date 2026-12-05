/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Tominec, Josefin Ahlkrona, Malte
   Braack, "Well-posedness of the Stokes problem under modified pressure Dirichlet boundary
   conditions", arXiv:2407.15971, https://arxiv.org/abs/2407.15971, DOI:
   https://doi.org/10.1007/s10543-025-01068-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStokes
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2407_15971.AverageOperators
public import Papers.arxiv_2407_15971.BandConstant
public import Papers.arxiv_2407_15971.MixedSaddlePoint
public import Papers.arxiv_2407_15971.OperatorRange
public import Papers.arxiv_2407_15971.PressureSpaces

import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Distributional Gradient, Extended Nečas Inequality, and Inf–Sup Stability

Formalization of the distributional gradient $\nabla : L^2(\Omega) \to H^{-1}(\Omega)^d$, the
zero-mean Nečas inequality, the extended Nečas inequality on $L^2_\Delta(\Omega)$ (Theorem 3.5),
its Stokes inf–sup corollary, and sharpness/erratum counterexamples from Section 3.3 of
Tominec--Ahlkrona--Braack (`arXiv:2407.15971`). All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2407.15971».distributionalGradL` (with `_def`, `_apply`,
  `_eq_dirichletStokesPressureBilin_flip`, `_eq_stokesFormB_flip`, `norm_distributionalGradL_le`,
  `_const_eq_zero`, `_avgMapL_eq_zero`, `_subAvgOpL_eq`): distributional gradient in
  $H^{-1}(\Omega)^d$ and its vanishing on constants.
* `Papers.«arxiv-2407.15971».necas_zeroMean`,
  `Papers.«arxiv-2407.15971».extended_necas_of_lowerBound`,
  `Papers.«arxiv-2407.15971».extended_necas`,
  `Papers.«arxiv-2407.15971».extended_necas_cDeltaInf`,
  `Papers.«arxiv-2407.15971».stokesFormB_infsup_of_extendedNecas`,
  `Papers.«arxiv-2407.15971».exists_stokesFormB_infsup`: zero-mean and extended Nečas
  inequalities on $L^2_\Delta(\Omega)$ and Stokes inf–sup stability.
* `Papers.«arxiv-2407.15971».not_extended_necas_measure_zero`,
  `Papers.«arxiv-2407.15971».not_extended_necas_empty_band`,
  `Papers.«arxiv-2407.15971».isBoundedLipschitzDomain_two_disjoint_balls`,
  `Papers.«arxiv-2407.15971».not_extended_necas_disconnected`: sharpness of $|\Delta| > 0$ and
  connectedness of $\Omega$.

## Source correspondence

* Section 3.3 (`\label{section:Stokes_wellposedness_pressure_L_2_00}`, Theorem 3.5,
  `\label{theorem:finalresult_necas_extended}`): `distributionalGradL`, `necas_zeroMean`,
  `extended_necas_of_lowerBound`, `extended_necas`, `extended_necas_cDeltaInf`,
  `stokesFormB_infsup_of_extendedNecas`, `exists_stokesFormB_infsup`.

## Formalization notes

* In Theorem 3.5 (`\label{theorem:finalresult_necas_extended}`), the statement assumes only that
  $\Omega$ is a bounded Lipschitz domain and omits connectedness of $\Omega$ as well as
  measurability, $\Delta \subseteq \Omega$, and $|\Delta| > 0$. Without connectedness
  (`not_extended_necas_disconnected`), on the bounded Lipschitz union of two disjoint balls
  $\Omega = B_1 \cup B_2$ with $\Delta = B_1$ (itself bounded Lipschitz with $|\Delta| > 0$ and
  $|\Omega \setminus \Delta| > 0$), $\mathbf{1}_{B_2} \in L^2_\Delta(\Omega)$ is nonzero yet has
  $\nabla \mathbf{1}_{B_2} = 0$ in $H^{-1}(\Omega)^d$. When $|\Omega \cap \Delta| = 0$
  (`not_extended_necas_measure_zero`, `not_extended_necas_empty_band`), constant pressures lie in
  $L^2_\Delta(\Omega)$ with zero distributional gradient.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_15971

open TauCeti TauCeti.PDE MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Distributional Gradient $p \mapsto \nabla p \in H^{-1}(\Omega)^d$ -/

section DistributionalGradient

variable {d : ℕ}

private lemma norm_sobolevDivH10L_le (Ω : Opens (Euc d)) (v : SobolevH10Vec Ω) :
    ‖sobolevDivH10L v‖ ≤ Real.sqrt (d : ℝ) * ‖v‖ :=
  (norm_sobolevDivH10L_le_sqrt_dim_mul_grad v).trans
    (mul_le_mul_of_nonneg_left
      (by rw [formNorm_velocityGradForm_eq]; exact norm_sobolevH10VecGradL_le v)
      (Real.sqrt_nonneg _))

private def distributionalGradLM (Ω : Opens (Euc d)) :
    Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ :=
  (-(innerₗ _).flip).compl₁₂ LinearMap.id (sobolevDivH10L (Ω := Ω)).toLinearMap

private lemma distributionalGradLM_bound (Ω : Opens (Euc d))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))) (v : SobolevH10Vec Ω) :
    ‖distributionalGradLM Ω p v‖ ≤ Real.sqrt (d : ℝ) * ‖p‖ * ‖v‖ := by
  have hval : distributionalGradLM Ω p v = -⟪sobolevDivH10L v, p⟫_ℝ := rfl
  rw [hval, norm_neg, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_sobolevDivH10L_le Ω v) (norm_nonneg p)).trans_eq
      (by ring))

/-- Distributional gradient $\nabla : L^2(\Omega) \to H^{-1}(\Omega)^d$ defined by pairing
`⟨∇p, v⟩ = -⟪div v, p⟫_{L²(Ω)}` for `v ∈ H¹₀(Ω)^d`. -/
def distributionalGradL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      StrongDual ℝ (SobolevH10Vec Ω) :=
  LinearMap.mkContinuous₂ (distributionalGradLM Ω) (Real.sqrt (d : ℝ))
    (distributionalGradLM_bound Ω)

/-- Pointwise pairing formula for `distributionalGradL`. -/
@[simp, grind =]
theorem distributionalGradL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : SobolevH10Vec Ω) :
    distributionalGradL Ω p v = -⟪sobolevDivH10L v, p⟫_ℝ := by
  exact LinearMap.mkContinuous₂_apply (distributionalGradLM Ω)
    (distributionalGradLM_bound Ω) p v

/-- Definitional expansion of `distributionalGradL`. -/
theorem distributionalGradL_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (distributionalGradL Ω p : SobolevH10Vec Ω → ℝ) = fun v ↦ -⟪sobolevDivH10L v, p⟫_ℝ :=
  funext (distributionalGradL_apply Ω p)

/-- On `l2ZeroMeanSubmodule Ω`, `distributionalGradL` agrees with the flipped Dirichlet Stokes
pressure bilinear form `dirichletStokesPressureBilin`. -/
theorem distributionalGradL_eq_dirichletStokesPressureBilin_flip
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (q : l2ZeroMeanSubmodule Ω) :
    distributionalGradL Ω q.1 = (dirichletStokesPressureBilin hfin).flip q := by
  ext v; simp only [distributionalGradL_apply, ContinuousLinearMap.flip_apply,
    dirichletStokesPressureBilin_apply]

/-- On `l2VanishingOnSubmodule Ω Δ`, `distributionalGradL` agrees with the flipped Stokes
pressure-divergence form `stokesFormB`. -/
theorem distributionalGradL_eq_stokesFormB_flip {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (p : l2VanishingOnSubmodule Ω Δ) :
    distributionalGradL Ω p.1 = (stokesFormB Ω Δ).flip p := by
  ext v; simp only [distributionalGradL_apply, ContinuousLinearMap.flip_apply, stokesFormB_apply]

/-- Operator bound for the distributional gradient: `‖∇p‖_{H⁻¹} ≤ √d * ‖p‖_{L²}`. -/
theorem norm_distributionalGradL_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖distributionalGradL Ω p‖ ≤ Real.sqrt (d : ℝ) * ‖p‖ :=
  ((distributionalGradL Ω).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ (Real.sqrt_nonneg _) _)
      (norm_nonneg p))

/-- Constant functions on a finite-measure open set `Ω` have zero distributional gradient in
`H⁻¹(Ω)^d`. -/
theorem distributionalGradL_const_eq_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    let instFin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa using hfin⟩
    distributionalGradL Ω
      (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) c) = 0 := by
  intro instFin; ext v
  simp only [distributionalGradL_apply, zero_apply, neg_eq_zero, L2.inner_def]
  have hae : (fun x ↦ inner ℝ ((sobolevDivH10L v : Euc d → ℝ) x)
        ((Lp.const 2 (volume.restrict (Ω : Set (Euc d))) c : Euc d → ℝ) x)) =ᵐ[
        volume.restrict (Ω : Set (Euc d))] fun x ↦ c * (sobolevDivH10L v : Euc d → ℝ) x := by
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) c] with x hx
    rw [hx]; simp [RCLike.inner_apply]
  rw [integral_congr_ae hae, integral_const_mul, integral_sobolevDivH10L_eq_zero hfin v, mul_zero]

/-- The spatial average `avgMapL Ω hfin p` has zero distributional gradient in `H⁻¹(Ω)^d`. -/
theorem distributionalGradL_avgMapL_eq_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    distributionalGradL Ω (avgMapL Ω hfin p) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  have hconst : avgMapL Ω hfin p =
      Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (avgRealL Ω hfin p) := by
    rw [avgMapL_def]; rfl
  rw [hconst]; exact distributionalGradL_const_eq_zero Ω hfin (avgRealL Ω hfin p)

/-- Subtracting the spatial average preserves the distributional gradient:
`∇(Tf) = ∇f` in `H⁻¹(Ω)^d`. -/
theorem distributionalGradL_subAvgOpL_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (f : l2VanishingOnSubmodule Ω Δ) :
    distributionalGradL Ω (subAvgOpL Ω hfin Δ f).1 = distributionalGradL Ω f.1 := by
  ext v
  have h0 := congrArg (fun L : StrongDual ℝ (SobolevH10Vec Ω) ↦ L v)
    (distributionalGradL_avgMapL_eq_zero Ω hfin f.1)
  simp only [distributionalGradL_apply, zero_apply, neg_eq_zero] at h0
  simp only [distributionalGradL_apply, coe_subAvgOpL_apply, avgVanishingOnL_apply,
    inner_sub_right, h0, sub_zero]

end DistributionalGradient

/-! ### 2. Zero-Mean Nečas, Extended Nečas, and Inf–Sup Stability -/

section ExtendedNecas

variable {d : ℕ}

private lemma sqrt_div_pos_of_subset {Ω : Opens (Euc d)} (hfin : volume (Ω : Set (Euc d)) < ⊤)
    {Δ : Set (Euc d)} (hΔ_sub : Δ ⊆ (Ω : Set (Euc d))) (hΔ_pos : 0 < volume Δ) :
    0 < Real.sqrt (volume.real Δ / volume.real (Ω : Set (Euc d))) :=
  Real.sqrt_pos.mpr (div_pos
    (ENNReal.toReal_pos hΔ_pos.ne' ((measure_mono hΔ_sub).trans_lt hfin).ne)
    (ENNReal.toReal_pos (hΔ_pos.trans_le (measure_mono hΔ_sub)).ne' hfin.ne))

/-- Zero-mean Nečas negative-norm gradient inequality on connected bounded Lipschitz domains:
there exists `C₁ > 0` depending only on `Ω` such that `‖p‖_{L²} ≤ C₁ * ‖∇p‖_{H⁻¹}` for all
`p ∈ L²₀(Ω)`. -/
theorem necas_zeroMean (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ p : l2ZeroMeanSubmodule Ω, ‖p‖ ≤ C₁ * ‖distributionalGradL Ω p.1‖ := by
  obtain ⟨C, hC, hnecas⟩ := TauCeti.PDE.necas_negative_norm_gradient_inequality hd hΩ hconn
  refine ⟨C⁻¹, inv_pos.mpr hC, fun p ↦ ?_⟩
  have hfin : volume (Ω : Set (Euc d)) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hp : C * ‖p‖ ≤ ‖distributionalGradL Ω p.1‖ := (hnecas p).trans_eq
    (congrArg norm (distributionalGradL_eq_dirichletStokesPressureBilin_flip hfin p).symm)
  exact le_trans (le_of_eq (by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]))
    (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hC.le))

/-- Abstract extended Nečas transfer: combining the zero-mean Nečas inequality on `L²₀(Ω)` with a
positive lower bound `C_Δ * ‖f‖ ≤ ‖T f‖` yields `‖f‖ ≤ C_Δ⁻¹ * C₁ * ‖∇f‖_{H⁻¹}`. -/
theorem extended_necas_of_lowerBound (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (Δ : Set (EuclideanSpace ℝ (Fin d))) {C₁ C_Δ : ℝ} (hCΔ : 0 < C_Δ)
    (hnecas : ∀ p : l2ZeroMeanSubmodule Ω, ‖p‖ ≤ C₁ * ‖distributionalGradL Ω p.1‖)
    (hlow : ∀ f : l2VanishingOnSubmodule Ω Δ, C_Δ * ‖f‖ ≤ ‖subAvgOpL Ω hfin Δ f‖)
    (f : l2VanishingOnSubmodule Ω Δ) :
    ‖f‖ ≤ C_Δ⁻¹ * C₁ * ‖distributionalGradL Ω f.1‖ := by
  have h2 : ‖subAvgOpL Ω hfin Δ f‖ ≤ C₁ * ‖distributionalGradL Ω f.1‖ :=
    (hnecas (subAvgOpL Ω hfin Δ f)).trans_eq
      (congrArg (fun x ↦ C₁ * ‖x‖) (distributionalGradL_subAvgOpL_eq Ω hfin Δ f))
  have hmul := mul_le_mul_of_nonneg_left ((hlow f).trans h2) (inv_pos.mpr hCΔ).le
  exact (le_of_eq (by rw [← mul_assoc, inv_mul_cancel₀ hCΔ.ne', one_mul])).trans
    (hmul.trans_eq (by rw [← mul_assoc]))

/-- **Extended Nečas inequality** on connected bounded Lipschitz domains: there exists `C₁ > 0`
depending only on `Ω` such that for every measurable `Δ ⊆ Ω` with `0 < |Δ|`, setting
`C_Δ = √(|Δ| / |Ω|) > 0`, every `f ∈ L²_Δ(Ω)` satisfies `‖f‖ ≤ C_Δ⁻¹ * C₁ * ‖∇f‖_{H⁻¹}`. -/
theorem extended_necas (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {Δ : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet Δ → Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) → 0 < volume Δ →
        ∃ C_Δ : ℝ, 0 < C_Δ ∧
          C_Δ = Real.sqrt (volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
          ∀ f : l2VanishingOnSubmodule Ω Δ,
            ‖f‖ ≤ C_Δ⁻¹ * C₁ * ‖distributionalGradL Ω f.1‖ := by
  obtain ⟨C₁, hC₁, hnecas⟩ := necas_zeroMean hd hΩ hconn
  refine ⟨C₁, hC₁, fun {Δ} hΔ hΔ_sub hΔ_pos ↦ ?_⟩
  have hfin : volume (Ω : Set (Euc d)) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  let C_Δ : ℝ := Real.sqrt (volume.real Δ / volume.real (Ω : Set (Euc d)))
  have hCΔ_pos : 0 < C_Δ := sqrt_div_pos_of_subset hfin hΔ_sub hΔ_pos
  refine ⟨C_Δ, hCΔ_pos, rfl, fun f ↦ extended_necas_of_lowerBound Ω hfin Δ hCΔ_pos hnecas
    (sqrt_div_mul_norm_le_subAvgOpL Ω hfin hΔ hΔ_sub) f⟩

/-- Extended Nečas inequality stated directly in terms of `cDeltaInf Ω hfin Δ` when
`0 < |Ω \ Δ|`. -/
theorem extended_necas_cDeltaInf (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {Δ : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet Δ → Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) → 0 < volume Δ →
        0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ) →
        0 < cDeltaInf Ω hfin Δ ∧
          ∀ f : l2VanishingOnSubmodule Ω Δ,
            ‖f‖ ≤ (cDeltaInf Ω hfin Δ)⁻¹ * C₁ * ‖distributionalGradL Ω f.1‖ := by
  intro hfin; obtain ⟨C₁, hC₁, hnecas⟩ := necas_zeroMean hd hΩ hconn
  refine ⟨C₁, hC₁, fun {Δ} hΔ hΔ_sub hΔ_pos hdiff ↦ ?_⟩
  have hc_pos : 0 < cDeltaInf Ω hfin Δ := by
    rw [cDeltaInf_eq_sqrt_div Ω hfin hΔ hΔ_sub hdiff]
    exact sqrt_div_pos_of_subset hfin hΔ_sub hΔ_pos
  exact ⟨hc_pos, fun f ↦ extended_necas_of_lowerBound Ω hfin Δ hc_pos hnecas
    (cDeltaInf_mul_norm_le Ω hfin Δ) f⟩

/-- Derives the Babuška–Brezzi inf–sup condition for `stokesFormB Ω Δ` from an extended Nečas
inequality `‖p‖ ≤ C_Δ⁻¹ * C₁ * ‖∇p‖_{H⁻¹}`. -/
theorem stokesFormB_infsup_of_extendedNecas (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) {C₁ C_Δ : ℝ} (hC₁ : 0 < C₁) (hCΔ : 0 < C_Δ)
    (hnecas : ∀ p : l2VanishingOnSubmodule Ω Δ,
      ‖p‖ ≤ C_Δ⁻¹ * C₁ * ‖distributionalGradL Ω p.1‖)
    (p : l2VanishingOnSubmodule Ω Δ) :
    (C_Δ * C₁⁻¹) * ‖p‖ ≤ ⨆ v : SobolevH10Vec Ω, stokesFormB Ω Δ v p / ‖v‖ := by
  have hsup : ‖distributionalGradL Ω p.1‖ =
      ⨆ v : SobolevH10Vec Ω, stokesFormB Ω Δ v p / ‖v‖ := by
    rw [distributionalGradL_eq_stokesFormB_flip Δ p, strongDual_norm_eq_iSup_div]; rfl
  rw [← hsup]
  exact (mul_le_mul_of_nonneg_left (hnecas p) (mul_pos hCΔ (inv_pos.mpr hC₁)).le).trans_eq
    (by field_simp [hCΔ.ne', hC₁.ne'])

/-- Inf–sup stability of `stokesFormB Ω Δ` on `H¹₀(Ω)^d × L²_Δ(Ω)` with uniform `C₁ > 0`
depending only on `Ω` and `C_Δ = √(|Δ| / |Ω|) > 0`. -/
theorem exists_stokesFormB_infsup (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {Δ : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet Δ → Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) → 0 < volume Δ →
        ∃ C_Δ : ℝ, 0 < C_Δ ∧
          C_Δ = Real.sqrt (volume.real Δ / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
          ∀ p : l2VanishingOnSubmodule Ω Δ,
            (C_Δ * C₁⁻¹) * ‖p‖ ≤ ⨆ v : SobolevH10Vec Ω, stokesFormB Ω Δ v p / ‖v‖ := by
  obtain ⟨C₁, hC₁, hnecas⟩ := extended_necas hd hΩ hconn
  refine ⟨C₁, hC₁, fun {Δ} hΔ hΔ_sub hΔ_pos ↦ ?_⟩
  obtain ⟨C_Δ, hCΔ_pos, hCΔ_eq, hbound⟩ := hnecas hΔ hΔ_sub hΔ_pos
  exact ⟨C_Δ, hCΔ_pos, hCΔ_eq,
    fun p ↦ stokesFormB_infsup_of_extendedNecas Ω Δ hC₁ hCΔ_pos hbound p⟩

end ExtendedNecas

/-! ### 3. Sharpness and Erratum Counterexamples -/

section SharpnessAndErrata

variable {d : ℕ}

/-- When `volume (Ω ∩ Δ) = 0` on a positive finite-measure open domain `Ω`, the nonzero constant
function `1` belongs to `L²_Δ(Ω)` and has zero distributional gradient, so no extended Nečas
inequality holds on `L²_Δ(Ω)`. -/
theorem not_extended_necas_measure_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hpos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Δ : Set (EuclideanSpace ℝ (Fin d)))
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ) = 0) :
    ∃ q : l2VanishingOnSubmodule Ω Δ, q ≠ 0 ∧ distributionalGradL Ω q.1 = 0 ∧
      ¬ ∃ C : ℝ, ∀ f : l2VanishingOnSubmodule Ω Δ, ‖f‖ ≤ C * ‖distributionalGradL Ω f.1‖ := by
  have instFin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  let oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) := Lp.const 2 _ (1 : ℝ)
  have hmem : oneLp ∈ l2VanishingOnSubmodule Ω Δ := by
    rw [mem_l2VanishingOnSubmodule_iff, Measure.restrict_eq_zero.mpr hnull, ae_zero]
    exact Filter.eventually_bot
  let q : l2VanishingOnSubmodule Ω Δ := ⟨oneLp, hmem⟩
  have hvol_pos : 0 < volume.real (Ω : Set (Euc d)) := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hq_norm_sq : ‖q‖ ^ 2 = volume.real (Ω : Set (Euc d)) := by
    rw [← Submodule.norm_coe q, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((oneLp : Euc d → ℝ) x) ((oneLp : Euc d → ℝ) x)) =ᵐ[
        volume.restrict (Ω : Set (Euc d))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ)] with x hx
      rw [hx]; simp
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hq_norm_sq
    exact hvol_pos.ne' hq_norm_sq.symm
  have hgrad0 : distributionalGradL Ω q.1 = 0 := distributionalGradL_const_eq_zero Ω hfin 1
  refine ⟨q, hq_ne, hgrad0, ?_⟩; rintro ⟨C, hC⟩
  have hq_le := hC q; rw [hgrad0, norm_zero, mul_zero] at hq_le
  exact (norm_pos_iff.mpr hq_ne).not_ge hq_le

/-- Concrete unit-disk specialization (`Ω = B(0, 1) ⊆ ℝ²`, `Δ = ∅`): `Ω` is a connected bounded
Lipschitz domain, yet the extended Nečas inequality fails on `L²_∅(Ω)`. -/
theorem not_extended_necas_empty_band :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ q : l2VanishingOnSubmodule Ω ∅, q ≠ 0 ∧ distributionalGradL Ω q.1 = 0 ∧
        ¬ ∃ C : ℝ, ∀ f : l2VanishingOnSubmodule Ω ∅,
          ‖f‖ ≤ C * ‖distributionalGradL Ω f.1‖ := by
  intro Ω; refine ⟨isBoundedLipschitzDomain_ball_fin_two,
    (convex_ball (0 : Euc 2) 1).isConnected (Metric.nonempty_ball.mpr one_pos),
    not_extended_necas_measure_zero Ω measure_ball_lt_top
      (measure_ball_pos volume (0 : Euc 2) one_pos) ∅ (by simp)⟩

private lemma boundaryCylinder_mono_radius {r₁ r₂ M : ℝ} (hr : r₁ ≤ r₂) :
    boundaryCylinder d r₁ M ⊆ boundaryCylinder d r₂ M := fun y hy ↦ by
  rw [mem_boundaryCylinder] at hy ⊢
  refine ⟨hy.1.trans_le hr, hy.2.trans_le (mul_le_mul_of_nonneg_left hr ?_)⟩
  by_contra hlt; rw [not_le] at hlt
  have hlt2 : (2 * M + 2) * r₁ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlt.le ((norm_nonneg _).trans_lt hy.1).le
  linarith [hy.2, abs_nonneg (verticalCoord y)]

private lemma matchesCylinder_of_radius_le {C : BoundaryGraphChart d} {r₁ r₂ M : ℝ}
    {U : Set (Euc d)} (hr : r₁ ≤ r₂) (hC : C.MatchesCylinder r₂ M U) :
    C.MatchesCylinder r₁ M U := by
  have hsub := boundaryCylinder_mono_radius (d := d) (M := M) hr
  rw [BoundaryGraphChart.matchesCylinder_iff] at hC ⊢; refine ⟨?_, ?_⟩
  · conv_lhs => rw [← Set.inter_eq_self_of_subset_right hsub, ← Set.inter_assoc, hC.1]
    ext y; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩⟩
  · conv_lhs => rw [← Set.inter_eq_self_of_subset_right hsub, ← Set.inter_assoc, hC.2]
    ext y; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩⟩

private lemma matchesCylinder_union_of_far {C : BoundaryGraphChart d} {r₀ s M : ℝ}
    {U V : Set (Euc d)} (hs : s ≤ r₀) (hC : C.MatchesCylinder r₀ M U)
    (hfr : frontier (U ∪ V) = frontier U ∪ frontier V)
    (hfar : ∀ y ∈ boundaryCylinder d s M, C.fromCoord y ∉ V ∧ C.fromCoord y ∉ frontier V) :
    C.MatchesCylinder s M (U ∪ V) := by
  have hCs : C.MatchesCylinder s M U := matchesCylinder_of_radius_le hs hC
  rw [BoundaryGraphChart.matchesCylinder_iff] at hCs ⊢; refine ⟨?_, ?_⟩
  · rw [← hCs.1]; ext y
    simp only [Set.mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, Set.mem_union]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.elim id fun h ↦ absurd h (hfar y hy).1, hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨Or.inl hx, hy⟩⟩
  · rw [← hCs.2, hfr]; ext y
    simp only [Set.mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, Set.mem_union]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.elim id fun h ↦ absurd h (hfar y hy).2, hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨Or.inl hx, hy⟩⟩

private lemma norm_lt_one_of_mem_boundaryCylinder (hd : 0 < d) {M s : ℝ} (hM : 0 < M)
    (hs : s ≤ 1 / (2 * M + 3)) {y : Euc d} (hy : y ∈ boundaryCylinder d s M) : ‖y‖ < 1 := by
  rw [mem_boundaryCylinder] at hy
  have hsq_eq : ‖y‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (verticalCoord y) ^ 2 := by
    have hsplit := norm_sq_euclideanSplitJoin hd (tangentialCoord y) (verticalCoord y)
    rwa [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsplit
  have ht_sq : ‖tangentialCoord y‖ ^ 2 < s ^ 2 :=
    pow_lt_pow_left₀ hy.1 (norm_nonneg _) two_ne_zero
  have hv_sq : (verticalCoord y) ^ 2 < ((2 * M + 2) * s) ^ 2 := by
    rw [← sq_abs (verticalCoord y)]; exact pow_lt_pow_left₀ hy.2 (abs_nonneg _) two_ne_zero
  have hpos_s : 0 < s := (norm_nonneg _).trans_lt hy.1
  have hsum_sq : ‖y‖ ^ 2 < ((2 * M + 3) * s) ^ 2 := by
    rw [hsq_eq]; nlinarith [mul_pos hpos_s (by positivity : 0 < (2 * M + 2) * s)]
  have hpos3 : 0 < 2 * M + 3 := by linarith
  have hle1 : (2 * M + 3) * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs hpos3.le).trans_eq (mul_one_div_cancel hpos3.ne')
  exact (sq_lt_sq₀ (norm_nonneg y) zero_le_one).mp
    (hsum_sq.trans_le (pow_le_pow_left₀ (by positivity) hle1 2))

private lemma frontier_union_of_disjoint_closure {U₁ U₂ : Set (Euc d)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint (closure U₁) (closure U₂)) :
    frontier (U₁ ∪ U₂) = frontier U₁ ∪ frontier U₂ := by
  rw [frontier, closure_union, (hU₁.union hU₂).interior_eq, hU₁.frontier_eq, hU₂.frontier_eq]
  ext x; simp only [Set.mem_sdiff, Set.mem_union]
  refine ⟨fun ⟨hx, hnot⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨h, fun h1 ↦ hnot (Or.inl h1)⟩)
      (fun h ↦ Or.inr ⟨h, fun h2 ↦ hnot (Or.inr h2)⟩), ?_⟩
  rintro (⟨hx1, hnot1⟩ | ⟨hx2, hnot2⟩)
  · exact ⟨Or.inl hx1, fun h ↦ h.elim hnot1 fun h2 ↦ hdisj.le_bot ⟨hx1, subset_closure h2⟩⟩
  · exact ⟨Or.inr hx2, fun h ↦ h.elim (fun h1 ↦ hdisj.le_bot ⟨subset_closure h1, hx2⟩) hnot2⟩

private lemma disjoint_closure_two_balls (hd : 0 < d) :
    let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    Disjoint (closure (Metric.ball ((-2 : ℝ) • e0) 1))
      (closure (Metric.ball ((2 : ℝ) • e0) 1)) := by
  intro e0; rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, Set.disjoint_left]
  intro x hx1 hx2; rw [Metric.mem_closedBall] at hx1 hx2
  have hd4 : dist ((-2 : ℝ) • e0) ((2 : ℝ) • e0) = 4 := by
    rw [dist_eq_norm, ← sub_smul]; norm_num [norm_smul, e0]
  have htri := dist_triangle ((-2 : ℝ) • e0) x ((2 : ℝ) • e0)
  rw [dist_comm ((-2 : ℝ) • e0) x] at htri; linarith

private lemma far_other_ball {c₁ c₂ z x : Euc d} (hd4 : dist c₁ c₂ = 4)
    (hz : z ∈ frontier (Metric.ball c₁ 1)) (hxz : dist x z < 1) :
    x ∉ Metric.ball c₂ 1 ∧ x ∉ frontier (Metric.ball c₂ 1) := by
  rw [frontier_ball _ one_ne_zero, Metric.mem_sphere] at hz
  have hdx1 : dist x c₁ < 2 := by linarith [dist_triangle x z c₁]
  have htri := dist_triangle c₁ x c₂; rw [dist_comm c₁ x] at htri
  have hdx2 : 2 < dist x c₂ := by linarith
  exact ⟨fun hx ↦ by rw [Metric.mem_ball] at hx; linarith,
    fun hx ↦ by rw [frontier_ball _ one_ne_zero, Metric.mem_sphere] at hx; linarith⟩

/-- The disjoint union of two unit balls centered at `-2 e₀` and `2 e₀` in `ℝ^d` (`0 < d`) is a
bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_two_disjoint_balls (hd : 0 < d) :
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    IsBoundedLipschitzDomain
      (Metric.ball ((-2 : ℝ) • e0) 1 ∪ Metric.ball ((2 : ℝ) • e0) 1) := by
  intro e0
  let B₁ : Set (Euc d) := Metric.ball ((-2 : ℝ) • e0) 1
  let B₂ : Set (Euc d) := Metric.ball ((2 : ℝ) • e0) 1
  have hdisj_clos : Disjoint (closure B₁) (closure B₂) := disjoint_closure_two_balls hd
  rcases isBoundedLipschitzDomain_iff.mp
      (isBoundedLipschitzDomain_ball hd ((-2 : ℝ) • e0) one_pos) with ⟨_, r₀, M, hL₁⟩
  rcases hasLipschitzBoundary_iff.mp hL₁ with ⟨_, hr₀, hM, _, hcharts⟩
  let s : ℝ := min r₀ (1 / (2 * M + 3))
  have hs_pos : 0 < s := lt_min hr₀ (by positivity)
  have hs_le_r₀ : s ≤ r₀ := min_le_left _ _
  have hs_le_one : s ≤ 1 / (2 * M + 3) := min_le_right _ _
  have hd4 : dist ((-2 : ℝ) • e0) ((2 : ℝ) • e0) = 4 := by
    rw [dist_eq_norm, ← sub_smul]; norm_num [norm_smul, e0]
  have hfr_union : frontier (B₁ ∪ B₂) = frontier B₁ ∪ frontier B₂ :=
    frontier_union_of_disjoint_closure Metric.isOpen_ball Metric.isOpen_ball hdisj_clos
  refine isBoundedLipschitzDomain_iff.mpr
    ⟨Metric.isBounded_ball.union Metric.isBounded_ball, s, M,
      hasLipschitzBoundary_iff.mpr ⟨hd, hs_pos, hM, Metric.isOpen_ball.union Metric.isOpen_ball,
        fun z hz ↦ ?_⟩⟩
  rw [hfr_union] at hz
  rcases hz with hz₁ | hz₂
  · obtain ⟨C, hCz, hC0, hClip, hCmat⟩ := hcharts z hz₁
    refine ⟨C, hCz, hC0, hClip,
      matchesCylinder_union_of_far hs_le_r₀ hCmat hfr_union fun y hy ↦ ?_⟩
    exact far_other_ball hd4 hz₁ (by
      rw [dist_eq_norm, ← hCz, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
        C.rotation.symm.norm_map]
      exact norm_lt_one_of_mem_boundaryCylinder hd hM hs_le_one hy)
  · let shift : Euc d := (4 : ℝ) • e0
    have hz₁ : z - shift ∈ frontier B₁ := by
      rw [frontier_ball _ one_ne_zero, Metric.mem_sphere] at hz₂ ⊢
      have hsub : z - shift - (-2 : ℝ) • e0 = z - (2 : ℝ) • e0 := by dsimp only [shift]; module
      simpa only [dist_eq_norm, hsub] using hz₂
    obtain ⟨C₁, hC₁z, hC₁0, hC₁lip, hC₁mat⟩ := hcharts (z - shift) hz₁
    change C₁.MatchesCylinder r₀ M B₁ at hC₁mat
    let C₂ : BoundaryGraphChart d :=
      { center := z, rotation := C₁.rotation, profile := C₁.profile }
    have hshift_eq : ∀ y : Euc d,
        C₂.fromCoord y - (2 : ℝ) • e0 = C₁.fromCoord y - (-2 : ℝ) • e0 := fun y ↦ by
      rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply]
      dsimp only [C₂]; rw [hC₁z]; dsimp only [shift]; module
    have hC₂mat : C₂.MatchesCylinder r₀ M B₂ := by
      rw [BoundaryGraphChart.matchesCylinder_iff] at hC₁mat ⊢
      refine ⟨?_, ?_⟩
      · rw [← hC₁mat.1]; ext y
        simp only [Set.mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, B₁, B₂,
          Metric.mem_ball, dist_eq_norm, hshift_eq]
      · rw [← hC₁mat.2]; ext y
        simp only [Set.mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, B₁, B₂,
          frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_eq_norm, hshift_eq]
    refine ⟨C₂, rfl, hC₁0, hC₁lip, ?_⟩
    rw [Set.union_comm]
    refine matchesCylinder_union_of_far hs_le_r₀ hC₂mat
      (frontier_union_of_disjoint_closure Metric.isOpen_ball Metric.isOpen_ball
        hdisj_clos.symm) fun y hy ↦ ?_
    exact far_other_ball (dist_comm ((-2 : ℝ) • e0) ((2 : ℝ) • e0) ▸ hd4) hz₂ (by
      rw [dist_eq_norm, BoundaryGraphChart.fromCoord_apply]; dsimp only [C₂]
      rw [add_sub_cancel_left, C₁.rotation.symm.norm_map]
      exact norm_lt_one_of_mem_boundaryCylinder hd hM hs_le_one hy)

private lemma lp_coeFn_finset_sum {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : E → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma integral_eq_zero_of_lp_eq_ae {E : Type*} [MeasurableSpace E] {μ₁ μ₂ : Measure E}
    {f₁ g₁ : Lp ℝ 2 μ₁} {f₂ g₂ : Lp ℝ 2 μ₂} (h₁ : f₁ = g₁) (h₂ : f₂ = g₂)
    (hae : (g₁ : E → ℝ) =ᵐ[μ₁] (g₂ : E → ℝ)) (h0 : ∫ x, (f₁ : E → ℝ) x ∂μ₁ = 0) :
    ∫ x, (f₂ : E → ℝ) x ∂μ₁ = 0 := by rw [h₂, ← integral_congr_ae hae, ← h₁]; exact h0

private lemma sobolevDivL_restrict_ae {U Ω : Opens (Euc d)} (hU : U ≤ Ω) (u : SobolevH1Vec Ω)
    (uU : SobolevH1Vec U) (hres : ∀ i : Fin d, uU i = W1p.restrictL hU (u i)) :
    (sobolevDivL uU : Euc d → ℝ) =ᵐ[volume.restrict (U : Set _)]
      (sobolevDivL u : Euc d → ℝ) := by
  have hsub := Measure.restrict_mono (μ := volume) (SetLike.coe_subset_coe.mpr hU) le_rfl
  have hcoord : ∀ i : Fin d,
      (w1pPartialDerivL i (uU i) : Euc d → ℝ) =ᵐ[volume.restrict (U : Set _)]
        (w1pPartialDerivL i (u i) : Euc d → ℝ) := fun i ↦ by
    filter_upwards [w1pPartialDerivL_apply_ae i (uU i), W1p.gradient_restrictL_ae hU (u i),
      ae_mono hsub (w1pPartialDerivL_apply_ae i (u i))] with x h1 hg h2
    rw [h1, h2, hres i]; exact congrArg (fun z ↦ ⟪z, EuclideanSpace.single i 1⟫_ℝ) hg
  rw [sobolevDivL_apply, sobolevDivL_apply]
  filter_upwards [lp_coeFn_finset_sum Finset.univ (fun i : Fin d ↦ w1pPartialDerivL i (uU i)),
    ae_mono hsub (lp_coeFn_finset_sum Finset.univ (fun i : Fin d ↦ w1pPartialDerivL i (u i))),
    ae_all_iff.mpr hcoord] with x h1 h2 hc
  rw [h1, h2]; exact Finset.sum_congr rfl fun i _ ↦ hc i

private lemma restrict_w1p0_mem_right {U₁ U₂ : Opens (Euc d)}
    (hbdd₂ : Bornology.IsBounded (U₂ : Set (Euc d)))
    (hdisj : Disjoint (closure (U₁ : Set (Euc d))) (closure (U₂ : Set (Euc d))))
    (w : W1p0 volume (U₁ ⊔ U₂) 2) :
    W1p.restrictL (le_sup_right : U₂ ≤ U₁ ⊔ U₂) (w : W1p volume (U₁ ⊔ U₂) 2) ∈
      w1p0Submodule volume U₂ 2 :=
  w1p0Submodule_subset_of_isClosed ((w1p0Submodule volume U₂ 2).isClosed.preimage
      (W1p.restrictL (le_sup_right : U₂ ≤ U₁ ⊔ U₂)).continuous)
    (fun φ ↦ W1p.mem_w1p0Submodule_of_continuousOn_closure (p := 2) (by norm_num) hbdd₂
      φ.contDiff.continuous.continuousOn (fun x hxfr ↦ image_eq_zero_of_notMem_tsupport
        fun hts ↦ (φ.tsupport_subset hts).elim
          (fun hx1 ↦ hdisj.le_bot ⟨subset_closure hx1, frontier_subset_closure hxfr⟩)
          (fun hx2 ↦ hxfr.2 (U₂.isOpen.interior_eq.symm ▸ hx2)))
      (W1p.value_restrictL_ofTestFunctionₗ_ae (le_sup_right : U₂ ≤ U₁ ⊔ U₂) φ)) w.property

private lemma integral_sobolevDivH10L_right_eq_zero {U₁ U₂ : Opens (Euc d)}
    (hbdd₂ : Bornology.IsBounded (U₂ : Set (Euc d)))
    (hdisj : Disjoint (closure (U₁ : Set (Euc d))) (closure (U₂ : Set (Euc d))))
    (u : SobolevH10Vec (U₁ ⊔ U₂)) :
    ∫ x in (U₂ : Set (Euc d)), (sobolevDivH10L u : Euc d → ℝ) x = 0 := by
  let u₂ : SobolevH10Vec U₂ := WithLp.toLp 2 fun i ↦
    ⟨W1p.restrictL (le_sup_right : U₂ ≤ U₁ ⊔ U₂) (u i).1,
      restrict_w1p0_mem_right hbdd₂ hdisj (u i)⟩
  have hres : ∀ i : Fin d, (sobolevH10VecInclL u₂) i =
      W1p.restrictL (le_sup_right : U₂ ≤ U₁ ⊔ U₂) ((sobolevH10VecInclL u) i) := fun i ↦ by
    rw [sobolevH10VecInclL_apply, sobolevH10VecInclL_apply]
  exact integral_eq_zero_of_lp_eq_ae (sobolevDivH10L_apply u₂) (sobolevDivH10L_apply u)
    (sobolevDivL_restrict_ae (le_sup_right : U₂ ≤ U₁ ⊔ U₂)
      (sobolevH10VecInclL u) (sobolevH10VecInclL u₂) hres)
    (integral_sobolevDivH10L_eq_zero hbdd₂.measure_lt_top u₂)

/-- Erratum counterexample for disconnected domains: on the bounded Lipschitz union of two
disjoint unit balls `Ω = B₁ ∪ B₂` with `Δ = B₁` (which is itself a bounded Lipschitz subdomain
with `0 < |Δ|` and `0 < |Ω \ Δ|`), `Ω` is not connected, and `1_{B₂} ∈ L²_Δ(Ω)` is nonzero yet
has zero distributional gradient in `H⁻¹(Ω)^d`, refuting any Nečas inequality on `L²_Δ(Ω)`. -/
theorem not_extended_necas_disconnected (hd : 0 < d) :
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((-2 : ℝ) • e0) 1
    let B₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ((2 : ℝ) • e0) 1
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨B₁ ∪ B₂, Metric.isOpen_ball.union Metric.isOpen_ball⟩
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ¬ IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsBoundedLipschitzDomain B₁ ∧ B₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      0 < volume B₁ ∧ 0 < volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ B₁) ∧
      ∃ f : l2VanishingOnSubmodule Ω B₁, f ≠ 0 ∧ distributionalGradL Ω f.1 = 0 ∧
        ¬ ∃ C : ℝ, ∀ g : l2VanishingOnSubmodule Ω B₁,
          ‖g‖ ≤ C * ‖distributionalGradL Ω g.1‖ := by
  intro e0 B₁ B₂ Ω
  have hdisj_clos : Disjoint (closure B₁) (closure B₂) := disjoint_closure_two_balls hd
  have hdisj : Disjoint B₁ B₂ := hdisj_clos.mono subset_closure subset_closure
  have hΩ_lip : IsBoundedLipschitzDomain (Ω : Set (Euc d)) :=
    isBoundedLipschitzDomain_two_disjoint_balls hd
  have hB₁_lip : IsBoundedLipschitzDomain B₁ :=
    isBoundedLipschitzDomain_ball hd ((-2 : ℝ) • e0) one_pos
  have hnot_conn : ¬ IsConnected (Ω : Set (Euc d)) := by
    intro hconn
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected B₁ B₂
      Metric.isOpen_ball Metric.isOpen_ball Set.Subset.rfl
      (by change (B₁ ∪ B₂) ∩ (B₁ ∩ B₂) = ∅; rw [hdisj.inter_eq, Set.inter_empty]) with h1 | h2
    · exact hdisj.notMem_of_mem_right (Metric.mem_ball_self one_pos)
        (h1 (Or.inr (Metric.mem_ball_self one_pos)))
    · exact hdisj.notMem_of_mem_left (Metric.mem_ball_self one_pos)
        (h2 (Or.inl (Metric.mem_ball_self one_pos)))
  have hB₁_pos : 0 < volume B₁ := measure_ball_pos volume _ one_pos
  have hB₂_pos : 0 < volume B₂ := measure_ball_pos volume _ one_pos
  have hsdiff_pos : 0 < volume ((Ω : Set (Euc d)) \ B₁) := by
    have : (Ω : Set (Euc d)) \ B₁ = B₂ := by
      change (B₁ ∪ B₂) \ B₁ = B₂; rw [Set.union_sdiff_left, hdisj.symm.sdiff_eq_left]
    exact this ▸ hB₂_pos
  have hB₂_lt : (volume.restrict (Ω : Set (Euc d))) B₂ < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top
  let fLp : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))) :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hB₂_lt.ne (1 : ℝ)
  have hf_mem : fLp ∈ l2VanishingOnSubmodule Ω B₁ := by
    rw [mem_l2VanishingOnSubmodule_iff_of_subset Set.subset_union_left]
    filter_upwards [ae_mono (Measure.restrict_mono Set.subset_union_left le_rfl)
        (indicatorConstLp_coeFn : (fLp : Euc d → ℝ) =ᵐ[_] _),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB₁
    rw [hx, Set.indicator_of_notMem (hdisj.notMem_of_mem_left hxB₁), Pi.zero_apply]
  let f : l2VanishingOnSubmodule Ω B₁ := ⟨fLp, hf_mem⟩
  have hf_B₂ : (fLp : Euc d → ℝ) =ᵐ[volume.restrict B₂] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_mono (Measure.restrict_mono Set.subset_union_right le_rfl)
        (indicatorConstLp_coeFn : (fLp : Euc d → ℝ) =ᵐ[_] _),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB₂
    rw [hx, Set.indicator_of_mem hxB₂]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hf0 : (fLp : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))] 0 := by
      rw [show fLp = 0 from congrArg Subtype.val h0]; exact Lp.coeFn_zero ℝ 2 _
    have hint : ∫ x in B₂, (1 : ℝ) = 0 := by
      rw [← integral_congr_ae hf_B₂,
        integral_congr_ae (ae_mono (Measure.restrict_mono Set.subset_union_right le_rfl) hf0)]
      simp only [Pi.zero_apply, integral_zero]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hint
    exact (ENNReal.toReal_pos hB₂_pos.ne' measure_ball_lt_top.ne).ne' hint
  have hgrad0 : distributionalGradL Ω f.1 = 0 := by
    let U₁ : Opens (Euc d) := ⟨B₁, Metric.isOpen_ball⟩
    let U₂ : Opens (Euc d) := ⟨B₂, Metric.isOpen_ball⟩
    have hUeq : U₁ ⊔ U₂ = Ω := rfl
    ext v; simp only [distributionalGradL_apply, zero_apply, neg_eq_zero, L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((sobolevDivH10L v : Euc d → ℝ) x) ((fLp : Euc d → ℝ) x)) =ᵐ[
        volume.restrict (Ω : Set (Euc d))]
        B₂.indicator (fun x ↦ (sobolevDivH10L v : Euc d → ℝ) x) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Ω : Set (Euc d)))
        (s := B₂) (hs := Metric.isOpen_ball.measurableSet) (hμs := hB₂_lt.ne) (c := (1 : ℝ))]
        with x hx
      rw [hx]; by_cases hx2 : x ∈ B₂ <;> simp [hx2, RCLike.inner_apply]
    rw [integral_congr_ae hae, setIntegral_indicator Metric.isOpen_ball.measurableSet,
      Set.inter_eq_right.mpr (show B₂ ⊆ (Ω : Set (Euc d)) from Set.subset_union_right)]
    exact integral_sobolevDivH10L_right_eq_zero (U₁ := U₁) (U₂ := U₂) Metric.isBounded_ball
      hdisj_clos (hUeq ▸ v)
  refine ⟨hΩ_lip, hnot_conn, hB₁_lip, Set.subset_union_left, hB₁_pos, hsdiff_pos, f, hf_ne,
    hgrad0, ?_⟩
  rintro ⟨C, hC⟩
  have hf_le := hC f; rw [hgrad0, norm_zero, mul_zero] at hf_le
  exact (norm_pos_iff.mpr hf_ne).not_ge hf_le

end SharpnessAndErrata

end Papers.arxiv_2407_15971

end
