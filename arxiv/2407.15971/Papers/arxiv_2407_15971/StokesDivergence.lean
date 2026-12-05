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
public import Papers.arxiv_2407_15971.MixedSaddlePoint
public import Papers.arxiv_2407_15971.PressureSpaces

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp Divergence–Gradient Bound, Velocity Divergence Estimates, and Section 3.3 Erratum

Formalization of Section 3.3 of Tominec--Ahlkrona--Braack (`arXiv:2407.15971`): sharp bound
$\|\nabla \cdot \bm u\|_{L^2} \le \|\nabla \bm u\|_{L^2}$, zero average divergence, $L^2$/$L^1$
localization to $\Delta$, annulus bounded-Lipschitz witness, and disproof/repair of Lemma 3.7
(`\label{lemma:divfree:divu_L2_DeltaOnly}`, `main.tex:597-633`, `\label{eq:divfree:tmp2}`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.15971».inner_w1pPartialDerivL_comm`,
  `Papers.«arxiv-2407.15971».norm_sobolevDivH10L_sq_le_grad`,
  `Papers.«arxiv-2407.15971».norm_sobolevDivH10L_le_grad`,
  `Papers.«arxiv-2407.15971».stokesFormB_norm_le_one`,
  `Papers.«arxiv-2407.15971».stokesFormB_continuous_bound_one`: symmetry of weak partial
  derivatives and sharp dimension-independent divergence bound $\|\nabla \cdot \bm u\|_{L^2} \le
  \|\nabla \bm u\|_{L^2}$.
* `Papers.«arxiv-2407.15971».abs_integral_sobolevDivH10L_eq_zero`: vanishing average divergence
  $|\int_\Omega \nabla \cdot \bm u| = 0$ for $\bm u \in H^1_0(\Omega)^d$.
* `Papers.«arxiv-2407.15971».sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution`,
  `Papers.«arxiv-2407.15971».norm_sobolevDivH10L_diff_eq_zero_of_isStokesSolution`,
  `Papers.«arxiv-2407.15971».eLpNorm_sobolevDivH10L_diff_eq_zero_of_isStokesSolution`,
  `Papers.«arxiv-2407.15971».norm_sobolevDivH10L_sq_eq_set_inter`,
  `Papers.«arxiv-2407.15971».norm_sobolevDivH10L_sq_eq_set_of_subset`,
  `Papers.«arxiv-2407.15971».eLpNorm_sobolevDivH10L_eq_set_inter`,
  `Papers.«arxiv-2407.15971».eLpNorm_sobolevDivH10L_eq_set_of_subset`: vanishing of
  $\nabla \cdot \bm u$ on $\Omega \setminus \Delta$ and localization to $\Delta$.
* `Papers.«arxiv-2407.15971».integral_abs_sobolevDivH10L_le_sqrt_mul_norm_grad` (+ `_of_subset`),
  `Papers.«arxiv-2407.15971».div_l1_le_sqrt_cp_inv_of_isStokesSolution`,
  `Papers.«arxiv-2407.15971».div_l1_le_cp_inv_of_isStokesSolution`: repaired $L^1$ divergence
  estimates with $|\Delta|^{1/2} \|\nabla \bm u\|_{L^2}$, $C_p^{-1/2}$, and $C_p^{-1}$.
* `Papers.«arxiv-2407.15971».isBoundedLipschitzDomain_annulus`,
  `Papers.«arxiv-2407.15971».not_div_l1_le_cp_mul_sqrt_volume_mul_dual`,
  `Papers.«arxiv-2407.15971».not_div_l1_le_cp_mul_sqrt_volume_mul_dual_of_coercive`: Euclidean
  annulus Lipschitz witness and disproof of the literal $C_p$ factor in `\label{eq:divfree:tmp2}`.

## Source correspondence

* Section 3.3 (`main.tex:588-591`): `abs_integral_sobolevDivH10L_eq_zero`,
  `norm_sobolevDivH10L_le_grad`, `stokesFormB_norm_le_one`.
* Section 3.3 (`Lemma 3.7`, `\label{lemma:divfree:divu_L2_DeltaOnly}`,
  `\label{eq:divfree:tmp1}`, `\label{eq:divfree:tmp2}`):
  `sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution`, `norm_sobolevDivH10L_sq_eq_set_of_subset`,
  `div_l1_le_sqrt_cp_inv_of_isStokesSolution`, `div_l1_le_cp_inv_of_isStokesSolution`.

## Formalization notes

* Section 3.3 (`Lemma 3.7`, `main.tex:608`, `\label{eq:divfree:tmp2}`) writes $C_p$ instead of
  $C_p^{-1/2}$ (or $C_p^{-1}$) in the $L^1$ divergence bound. On $\Omega_R = B(0, R)$ and
  $\Delta_R = B(0, R) \setminus \overline{B}(0, R/2)$, $C_p = O(R^{-1})$ forces
  $C_p |\Delta_R|^{1/2} \|\bm f_R\| \le O(1)$ while $\|\nabla \cdot \bm u_R\|_{L^1} \asymp R$
  (`not_div_l1_le_cp_mul_sqrt_volume_mul_dual`); replacing $C_p$ by $C_p^{-1/2}$ or $C_p^{-1}$
  gives `div_l1_le_sqrt_cp_inv_of_isStokesSolution` and `div_l1_le_cp_inv_of_isStokesSolution`.
-/

public section
noncomputable section
namespace Papers.arxiv_2407_15971

open TauCeti.PDE MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Sharp Divergence–Gradient Bound and Zero Average Divergence -/

section SharpDivBound
open scoped Distributions

private lemma inner_w1pPartialDerivL_ofTestFunctionₗ_comm {d : ℕ} (Ω : Opens (Euc d))
    (i j : Fin d) (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪w1pPartialDerivL i (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ),
        w1pPartialDerivL j (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
      ⟪w1pPartialDerivL j (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ),
        w1pPartialDerivL i (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ := by
  let u : Euc d → ℝ × ℝ := fun x ↦ (φ x, ψ x)
  let B := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hu : ContDiff ℝ 2 u := (φ.contDiff.prodMk ψ.contDiff).of_le (by simp)
  have hsupp : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact) fun x hx ↦ by
      simp only [u, Function.mem_support, ne_eq, Prod.mk_eq_zero, not_and] at hx
      exact (em (φ x = 0)).elim (fun h ↦ .inr (subset_tsupport _ (hx h)))
        (fun h ↦ .inl (subset_tsupport _ h))
  have hB (x v w : Euc d) : B (fderiv ℝ u x v) (fderiv ℝ u x w) =
      fderiv ℝ (φ : Euc d → ℝ) x v * fderiv ℝ (ψ : Euc d → ℝ) x w := by
    rw [((φ.contDiff.differentiable (by simp) x).hasFDerivAt.prodMk
      (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]; simp [B]
  have hin (a b : Fin d) : ⟪w1pPartialDerivL a (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ),
        w1pPartialDerivL b (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
      ∫ x : Euc d, fderiv ℝ (φ : Euc d → ℝ) x (EuclideanSpace.single a 1) *
        fderiv ℝ (ψ : Euc d → ℝ) x (EuclideanSpace.single b 1) := by
    rw [L2.inner_def, integral_congr_ae (by
      filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae a φ,
        w1pPartialDerivL_ofTestFunctionₗ_ae b ψ] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm])]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ (fun hm ↦ hx (φ.tsupport_subset hm)), zero_apply, zero_mul]
  rw [hin i j, hin j i]; simpa only [hB] using TauCeti.integral_bilinear_fderiv_apply_comm
    (μ := volume) B hu hsupp (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Symmetry `⟪∂_i w₁, ∂_j w₂⟫ = ⟪∂_j w₁, ∂_i w₂⟫` of weak partial derivatives on `H¹₀(Ω)`. -/
theorem inner_w1pPartialDerivL_comm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (i j : Fin d) (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    ⟪w1pPartialDerivL i (w₁ : TauCeti.W1p volume Ω 2),
        w1pPartialDerivL j (w₂ : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ⟪w1pPartialDerivL j (w₁ : TauCeti.W1p volume Ω 2),
        w1pPartialDerivL i (w₂ : TauCeti.W1p volume Ω 2)⟫_ℝ :=
  TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq (continuous_const.inner
    (w1pPartialDerivL j).continuous) (continuous_const.inner (w1pPartialDerivL i).continuous))
    (fun ψ ↦ TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq
      ((w1pPartialDerivL i).continuous.inner continuous_const)
      ((w1pPartialDerivL j).continuous.inner continuous_const))
      (fun φ ↦ inner_w1pPartialDerivL_ofTestFunctionₗ_comm Ω i j φ ψ) w₁.property) w₂.property

/-- Sharp dimension-independent squared divergence bound: `‖div u‖_{L²(Ω)}² ≤ ‖∇u‖_{L²(Ω)}²`. -/
theorem norm_sobolevDivH10L_sq_le_grad {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH10Vec Ω) : ‖sobolevDivH10L u‖ ^ 2 ≤ ‖sobolevH10VecGradL u‖ ^ 2 := by
  let G := sobolevH10VecGradL u
  let GT : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))))) :=
    WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ G j i))
  have hGT : ‖GT‖ = ‖G‖ := (sq_eq_sq₀ (norm_nonneg GT) (norm_nonneg G)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_comm
  have hdiv : ‖sobolevDivH10L u‖ ^ 2 = ⟪G, GT⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sobolevDivH10L_apply, sobolevDivL_apply]
    simp_rw [sobolevH10VecInclL_apply, sum_inner, inner_sum]
    have hcomm : (∑ i : Fin d, ∑ j : Fin d, ⟪w1pPartialDerivL i (u i : TauCeti.W1p volume Ω 2),
          w1pPartialDerivL j (u j : TauCeti.W1p volume Ω 2)⟫_ℝ) = ∑ i : Fin d, ∑ j : Fin d,
          ⟪w1pPartialDerivL j (u i : TauCeti.W1p volume Ω 2),
            w1pPartialDerivL i (u j : TauCeti.W1p volume Ω 2)⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        inner_w1pPartialDerivL_comm Ω i j (u i) (u j)
    rw [hcomm, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [G, GT]
  rw [hdiv]; exact (real_inner_le_norm G GT).trans_eq (by rw [hGT, sq])

/-- Sharp dimension-independent divergence bound: `‖div u‖_{L²(Ω)} ≤ ‖∇u‖_{L²(Ω)}`. -/
theorem norm_sobolevDivH10L_le_grad {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH10Vec Ω) : ‖sobolevDivH10L u‖ ≤ ‖sobolevH10VecGradL u‖ :=
  le_of_sq_le_sq (norm_sobolevDivH10L_sq_le_grad Ω u) (norm_nonneg _)

/-- Dimension-independent operator-norm bound `‖stokesFormB Ω Δ‖ ≤ 1`. -/
theorem stokesFormB_norm_le_one {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) : ‖stokesFormB Ω Δ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun u q ↦ ?_
  rw [stokesFormB_apply, norm_neg, Real.norm_eq_abs, one_mul, ← Submodule.norm_coe q]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_sobolevDivH10L_le_grad Ω u).trans (norm_sobolevH10VecGradL_le u)) (norm_nonneg q.1))

/-- Dimension-independent continuity bound `stokesFormB Ω Δ u q ≤ 1 * ‖u‖ * ‖q‖`. -/
theorem stokesFormB_continuous_bound_one {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Δ : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH10Vec Ω)
    (q : l2VanishingOnSubmodule Ω Δ) : stokesFormB Ω Δ u q ≤ 1 * ‖u‖ * ‖q‖ :=
  (le_abs_self _).trans <| by
    rw [← Real.norm_eq_abs]; exact ((stokesFormB Ω Δ).le_opNorm₂ u q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (stokesFormB_norm_le_one Ω Δ) (norm_nonneg u)) (norm_nonneg q))

/-- On any finite-measure open domain `Ω`, `|∫_Ω div u| = 0` for `u ∈ H¹₀(Ω; ℝ^d)`. -/
theorem abs_integral_sobolevDivH10L_eq_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (u : SobolevH10Vec Ω) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x| = 0 := by
  rw [TauCeti.PDE.integral_sobolevDivH10L_eq_zero (Ω := Ω) hfin u, abs_zero]

end SharpDivBound

/-! ### 2. Divergence L² Restriction and Repaired L¹ Estimate -/

section DivergenceEstimates

private lemma setIntegral_inter_of_ae_diff_eq_zero {d : ℕ} (Ω : Opens (Euc d)) (Δ : Set (Euc d))
    (g : Euc d → ℝ) (hae : g =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] fun _ ↦ (0 : ℝ)) :
    ∫ x in (Ω : Set (Euc d)), g x = ∫ x in (Ω : Set (Euc d)) ∩ Δ, g x := by
  conv_lhs => rw [← Set.inter_union_sdiff (Ω : Set (Euc d)) Δ]
  exact integral_union_eq_left_of_ae hae

private lemma ae_restrict_of_sdiff_inter {d : ℕ} (Ω : Opens (Euc d)) (Δ : Set (Euc d))
    {g₁ g₂ : Euc d → ℝ} (h1 : g₁ =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] g₂)
    (h2 : g₁ =ᵐ[volume.restrict ((Ω : Set (Euc d)) ∩ Δ)] g₂) :
    g₁ =ᵐ[volume.restrict (Ω : Set (Euc d))] g₂ := by
  rw [congrArg volume.restrict (Set.sdiff_union_inter (Ω : Set (Euc d)) Δ).symm]
  dsimp only [Filter.EventuallyEq]; rw [ae_restrict_union_iff]; exact ⟨h1, h2⟩

private lemma eLpNorm_eq_inter_of_ae_diff_eq_zero {d : ℕ} (Ω : Opens (Euc d)) {Δ : Set (Euc d)}
    (hΔ : MeasurableSet Δ) (g : Euc d → ℝ)
    (hae0 : g =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] 0) :
    eLpNorm g 2 (volume.restrict (Ω : Set (Euc d))) =
      eLpNorm g 2 (volume.restrict ((Ω : Set (Euc d)) ∩ Δ)) := by
  have hae : g =ᵐ[volume.restrict (Ω : Set (Euc d))] Δ.indicator g := ae_restrict_of_sdiff_inter Ω
    Δ (by filter_upwards [hae0, ae_restrict_mem (Ω.isOpen.measurableSet.diff hΔ)] with x hx hm
          rw [hx, Pi.zero_apply, Set.indicator_of_notMem hm.2])
      (by filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter hΔ)] with x hm
          rw [Set.indicator_of_mem hm.2])
  rw [eLpNorm_congr_ae hae, eLpNorm_indicator_eq_eLpNorm_restrict hΔ.nullMeasurableSet,
    Measure.restrict_restrict hΔ, Set.inter_comm]

private lemma setIntegral_abs_le_sqrt_mul_norm {d : ℕ} (Ω : Opens (Euc d))
    (hfin : volume (Ω : Set (Euc d)) < ⊤) {Δ : Set (Euc d)} (hΔ : MeasurableSet Δ)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (Euc d))))
    (hae0 : (g : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] 0) :
    ∫ x in (Ω : Set (Euc d)), |(g : Euc d → ℝ) x| ≤
      Real.sqrt (volume.real ((Ω : Set (Euc d)) ∩ Δ)) * ‖g‖ := by
  have hsplit := setIntegral_inter_of_ae_diff_eq_zero Ω Δ (fun x ↦ |(g : Euc d → ℝ) x|)
    (by filter_upwards [hae0] with x hx; rw [hx, Pi.zero_apply, abs_zero])
  let μ : Measure (Euc d) := volume.restrict ((Ω : Set (Euc d)) ∩ Δ)
  have : IsFiniteMeasure μ :=
    ⟨by simpa [μ] using (measure_mono Set.inter_subset_left).trans_lt hfin⟩
  have hcs := ((Lp.memLp g).mono_measure (Measure.restrict_mono (Set.inter_subset_left
    (s := (Ω : Set (Euc d))) (t := Δ)) le_rfl)).integral_norm_le_mul_eLpNorm
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsqrt : (μ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (volume.real ((Ω : Set (Euc d)) ∩ Δ)) := by
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, Measure.real_def,
      ENNReal.toReal_rpow]; norm_num
  have hel : (eLpNorm (g : Euc d → ℝ) 2 μ).toReal = ‖g‖ := by
    rw [← eLpNorm_eq_inter_of_ae_diff_eq_zero Ω hΔ (g : Euc d → ℝ) hae0, ← Lp.norm_def g]
  rw [hsplit]; exact hcs.trans_eq (by rw [hsqrt, hel])

private lemma stokesFormA_self_eq_of_isStokesSolution {d : ℕ} {Ω : Opens (Euc d)}
    {Δ : Set (Euc d)} {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω}
    {p : l2VanishingOnSubmodule Ω Δ} (hsol : IsStokesSolution Ω Δ f u p) :
    stokesFormA Ω u u = f u := by
  have h := isStokesSolution_iff_forms.mp hsol; linarith [h.1 u, h.2 p]

private lemma norm_le_cp_inv_of_isStokesSolution {d : ℕ} {Ω : Opens (Euc d)} {Δ : Set (Euc d)}
    {C_p : ℝ} (hCp : 0 < C_p) (hcoer : ∀ v : SobolevH10Vec Ω, C_p * ‖v‖ ^ 2 ≤ stokesFormA Ω v v)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) : ‖u‖ ≤ C_p⁻¹ * ‖f‖ := by
  have hle : C_p * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ :=
    (hcoer u).trans <| (stokesFormA_self_eq_of_isStokesSolution hsol).symm ▸
      (le_abs_self (f u)).trans (by rw [← Real.norm_eq_abs]; exact f.le_opNorm u)
  by_cases hu : u = 0
  · subst hu; simp only [norm_zero]; positivity
  · exact (le_inv_mul_iff₀ hCp).mpr (by nlinarith [norm_pos_iff.mpr hu])

private lemma sq_le_inv_sqrt_mul_sq {a b c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (h1 : a ^ 2 ≤ d * b) (h2 : b ≤ c⁻¹ * d) : a ≤ (Real.sqrt c)⁻¹ * d :=
  le_of_sq_le_sq ((h1.trans (mul_le_mul_of_nonneg_left h2 hd)).trans_eq
    (by rw [mul_pow, inv_pow, Real.sq_sqrt hc.le]; ring)) (by positivity)

section
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Δ : Set (EuclideanSpace ℝ (Fin d))}

/-- If `(u, p)` solves the Stokes problem on `(Ω, Δ)`, then `div u = 0` a.e. on `Ω \ Δ`. -/
theorem sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution (hΔ : MeasurableSet Δ)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) :
    (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)] 0 := by
  let q : l2VanishingOnSubmodule Ω Δ := projVanishingOnL Ω Δ hΔ (sobolevDivH10L u)
  have hmem : sobolevDivH10L u - q.1 ∈ (l2VanishingOnSubmodule Ω Δ)ᗮ := by
    simpa only [q, projVanishingOnL_coe_eq_starProjection] using
      (l2VanishingOnSubmodule Ω Δ).sub_starProjection_mem_orthogonal (sobolevDivH10L u)
  have hperp := hmem q.1 q.property; have htest := (isStokesSolution_iff.mp hsol).2 q
  have hqq : ⟪q.1, q.1⟫_ℝ = 0 := by
    rw [inner_sub_right] at hperp; rw [real_inner_comm] at htest; linarith
  have hq0 : q.1 = 0 := inner_self_eq_zero.mp hqq
  filter_upwards [projVanishingOnL_coe_ae_diff Ω hΔ (sobolevDivH10L u),
    ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Euc d))))] with x h1 h2
  rw [← h1, hq0, h2]

/-- The squared `L²` integral of `div u` on `Ω \ Δ` vanishes for any Stokes solution. -/
theorem norm_sobolevDivH10L_diff_eq_zero_of_isStokesSolution (hΔ : MeasurableSet Δ)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ,
      ‖(sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 = 0 := by
  rw [integral_congr_ae ((sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution hΔ hsol).mono
    fun _ hx ↦ by rw [hx, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]), integral_zero]

/-- The `L²` seminorm of `div u` on `Ω \ Δ` vanishes for any Stokes solution. -/
theorem eLpNorm_sobolevDivH10L_diff_eq_zero_of_isStokesSolution (hΔ : MeasurableSet Δ)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) :
    eLpNorm (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) 2
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ Δ)) = 0 := by
  rw [eLpNorm_congr_ae (sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution hΔ hsol), eLpNorm_zero]

/-- For a Stokes solution on `(Ω, Δ)`, `‖div u‖_{L²(Ω)}²` concentrates on `Ω ∩ Δ`. -/
theorem norm_sobolevDivH10L_sq_eq_set_inter (hΔ : MeasurableSet Δ)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) :
    ‖sobolevDivH10L u‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ,
      ‖(sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (sobolevDivH10L u)]
  exact setIntegral_inter_of_ae_diff_eq_zero Ω Δ _ (by
    filter_upwards [sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution hΔ hsol] with x hx
    rw [hx, Pi.zero_apply, norm_zero, zero_pow two_ne_zero])

/-- When `Δ ⊆ Ω`, the `L²(Ω)` squared norm of `div u` equals its squared `L²(Δ)` integral. -/
theorem norm_sobolevDivH10L_sq_eq_set_of_subset (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f : StrongDual ℝ (SobolevH10Vec Ω)}
    {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ} (hsol : IsStokesSolution Ω Δ f u p) :
    ‖sobolevDivH10L u‖ ^ 2 =
      ∫ x in Δ, ‖(sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
  simpa only [Set.inter_eq_right.mpr hΔ_sub] using norm_sobolevDivH10L_sq_eq_set_inter hΔ hsol

/-- For a Stokes solution on `(Ω, Δ)`, the `L²(Ω)` and `L²(Ω ∩ Δ)` seminorms of `div u` match. -/
theorem eLpNorm_sobolevDivH10L_eq_set_inter (hΔ : MeasurableSet Δ)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) :
    eLpNorm (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      eLpNorm (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)) :=
  eLpNorm_eq_inter_of_ae_diff_eq_zero Ω hΔ _
    (sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution hΔ hsol)

/-- When `Δ ⊆ Ω`, the `L²(Ω)` seminorm of `div u` equals its `L²(Δ)` seminorm. -/
theorem eLpNorm_sobolevDivH10L_eq_set_of_subset (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f : StrongDual ℝ (SobolevH10Vec Ω)}
    {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ} (hsol : IsStokesSolution Ω Δ f u p) :
    eLpNorm (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      eLpNorm (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Δ) := by
  simpa only [Set.inter_eq_right.mpr hΔ_sub] using eLpNorm_sobolevDivH10L_eq_set_inter hΔ hsol

end

/-- For a Stokes solution on finite-measure `Ω`, `∫_Ω |div u| ≤ √|Ω ∩ Δ| * ‖∇u‖_{L²(Ω)}`. -/
theorem integral_abs_sobolevDivH10L_le_sqrt_mul_norm_grad {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω}
    {p : l2VanishingOnSubmodule Ω Δ} (hsol : IsStokesSolution Ω Δ f u p) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |(sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
        Real.sqrt (volume.real ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Δ)) *
          ‖sobolevH10VecGradL u‖ :=
  (setIntegral_abs_le_sqrt_mul_norm Ω hfin hΔ (sobolevDivH10L u)
    (sobolevDivH10L_ae_diff_eq_zero_of_isStokesSolution hΔ hsol)).trans
    (mul_le_mul_of_nonneg_left (norm_sobolevDivH10L_le_grad Ω u) (Real.sqrt_nonneg _))

/-- When `Δ ⊆ Ω`, `∫_Ω |div u| ≤ √|Δ| * ‖∇u‖_{L²(Ω)}`. -/
theorem integral_abs_sobolevDivH10L_le_sqrt_mul_norm_grad_of_subset {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ : MeasurableSet Δ)
    (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f : StrongDual ℝ (SobolevH10Vec Ω)}
    {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ} (hsol : IsStokesSolution Ω Δ f u p) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |(sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
        Real.sqrt (volume.real Δ) * ‖sobolevH10VecGradL u‖ := by
  simpa only [Set.inter_eq_right.mpr hΔ_sub] using
    integral_abs_sobolevDivH10L_le_sqrt_mul_norm_grad hfin hΔ hsol

/-- Repaired `L¹` divergence estimate with exponent `-1/2` on `C_p`. -/
theorem div_l1_le_sqrt_cp_inv_of_isStokesSolution {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {Δ : Set (EuclideanSpace ℝ (Fin d))}
    (hΔ : MeasurableSet Δ) (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {C_p : ℝ}
    (hCp : 0 < C_p) (hcoer : ∀ v : SobolevH10Vec Ω, C_p * ‖v‖ ^ 2 ≤ stokesFormA Ω v v)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |(sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
        (Real.sqrt C_p)⁻¹ * Real.sqrt (volume.real Δ) * ‖f‖ := by
  have hgsq : ‖sobolevH10VecGradL u‖ ^ 2 ≤ ‖f‖ * ‖u‖ := by
    rw [← real_inner_self_eq_norm_sq, ← stokesFormA_apply,
      stokesFormA_self_eq_of_isStokesSolution hsol]
    exact (le_abs_self (f u)).trans (by rw [← Real.norm_eq_abs]; exact f.le_opNorm u)
  exact (integral_abs_sobolevDivH10L_le_sqrt_mul_norm_grad_of_subset hfin hΔ hΔ_sub hsol).trans
    ((mul_le_mul_of_nonneg_left (sq_le_inv_sqrt_mul_sq hCp (norm_nonneg f) hgsq
      (norm_le_cp_inv_of_isStokesSolution hCp hcoer hsol)) (Real.sqrt_nonneg _)).trans_eq
      (by ring))

/-- Repaired `L¹` divergence estimate with `C_p⁻¹` on nonempty open `Ω ⊆ ℝ^d` (`d > 0`). -/
theorem div_l1_le_cp_inv_of_isStokesSolution {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {Δ : Set (EuclideanSpace ℝ (Fin d))}
    (hΔ : MeasurableSet Δ) (hΔ_sub : Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {C_p : ℝ}
    (hCp : 0 < C_p) (hcoer : ∀ v : SobolevH10Vec Ω, C_p * ‖v‖ ^ 2 ≤ stokesFormA Ω v v)
    {f : StrongDual ℝ (SobolevH10Vec Ω)} {u : SobolevH10Vec Ω} {p : l2VanishingOnSubmodule Ω Δ}
    (hsol : IsStokesSolution Ω Δ f u p) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |(sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
        C_p⁻¹ * Real.sqrt (volume.real Δ) * ‖f‖ := by
  have : Nontrivial (SobolevH10Vec Ω) := nontrivial_sobolevH10Vec hd hne
  obtain ⟨v, hv⟩ := exists_ne (0 : SobolevH10Vec Ω)
  have hCp_le_one : C_p ≤ 1 := by
    have h2 : stokesFormA Ω v v ≤ ‖v‖ ^ 2 := by
      rw [stokesFormA_apply, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevH10VecGradL_le v) 2
    nlinarith [hcoer v, sq_pos_of_pos (norm_pos_iff.mpr hv)]
  have hsqrt_le : (Real.sqrt C_p)⁻¹ ≤ C_p⁻¹ := inv_anti₀ hCp
    (le_of_sq_le_sq (by rw [Real.sq_sqrt hCp.le]; nlinarith) (Real.sqrt_nonneg C_p))
  exact (div_l1_le_sqrt_cp_inv_of_isStokesSolution hfin hΔ hΔ_sub hCp hcoer hsol).trans
    (by gcongr)

end DivergenceEstimates

/-! ### 3. Annulus Lipschitz Witness and Refutation of the Literal `C_p` Bound -/

section AnnulusAndDisproof

private lemma dist_fromCoord_lt {d : ℕ} (hd : 0 < d) {r₀ M : ℝ} (hM : 0 ≤ M)
    (C : BoundaryGraphChart d) {y : Euc d} (hy : y ∈ boundaryCylinder d r₀ M) :
    dist (C.fromCoord y) C.center < (2 * M + 3) * r₀ := by
  rw [dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
    C.rotation.symm.norm_map]
  rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩; have hr₀ := (norm_nonneg _).trans_lt hty
  have hsp := norm_sq_euclideanSplitJoin hd (tangentialCoord y) (verticalCoord y)
  rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsp
  have hts := (sq_lt_sq₀ (norm_nonneg _) hr₀.le).mpr hty
  have hvs := sq_abs (verticalCoord y) ▸ (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr hvy
  exact (sq_lt_sq₀ (norm_nonneg y) (by positivity)).mp
    (by nlinarith [show 0 ≤ 2 * r₀ * ((2 * M + 2) * r₀) by positivity])

private lemma radial_point_norm_dist {d : ℕ} {x : Euc d} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 ≤ ρ') (hx : ‖x‖ = ρ) :
    ‖(ρ' / ρ) • x‖ = ρ' ∧ dist x ((ρ' / ρ) • x) = |ρ - ρ'| := by
  have hsub : x - (ρ' / ρ) • x = ((ρ - ρ') / ρ) • x := by
    rw [show (ρ - ρ') / ρ = 1 - ρ' / ρ by field_simp, sub_smul, one_smul]
  refine ⟨by rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ' hρ.le), hx,
    div_mul_cancel₀ _ hρ.ne'], by rw [dist_eq_norm, hsub, norm_smul, norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg hρ.le, hx, div_mul_cancel₀ _ hρ.ne']⟩

private lemma frontier_annulus {d : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    frontier (Metric.ball (0 : Euc d) R \ Metric.closedBall 0 r) =
      Metric.sphere (0 : Euc d) R ∪ Metric.sphere 0 r := by
  let Δ : Set (Euc d) := Metric.ball (0 : Euc d) R \ Metric.closedBall 0 r
  have hopen : IsOpen Δ := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rw [Set.sdiff_eq]
    refine (frontier_inter_subset _ _).trans ?_
    rw [frontier_compl, frontier_ball _ (hr.trans hrR).ne', frontier_closedBall _ hr.ne']
    exact Set.union_subset (Set.inter_subset_left.trans Set.subset_union_left)
      (Set.inter_subset_right.trans Set.subset_union_right)
  · refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hx_int ↦ ?_⟩
    · let δ := min ((R - r) / 2) (ε / 2); have hδ : 0 < δ := lt_min (by linarith) (half_pos hε)
      have hδ_le : δ ≤ (R - r) / 2 := min_le_left _ _
      have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      rcases hx with hR | hr'
      · obtain ⟨hn, hd⟩ := radial_point_norm_dist (ρ' := R - δ) (hr.trans hrR) (by linarith)
          (by simpa [dist_zero_right] using hR)
        refine ⟨((R - δ) / R) • x, ⟨by simp [dist_zero_right, hn]; linarith,
          by simp [dist_zero_right, hn]; linarith⟩, ?_⟩
        rw [hd, abs_of_pos (by linarith)]; linarith
      · obtain ⟨hn, hd⟩ := radial_point_norm_dist (ρ' := r + δ) hr (by linarith)
          (by simpa [dist_zero_right] using hr')
        refine ⟨((r + δ) / r) • x, ⟨by simp [dist_zero_right, hn]; linarith,
          by simp [dist_zero_right, hn]; linarith⟩, ?_⟩
        rw [hd, abs_of_neg (by linarith)]; linarith
    · rw [hopen.interior_eq] at hx_int
      rcases hx with h | h <;> simp only [Metric.mem_sphere, dist_zero_right] at h
      · exact ne_of_lt (by simpa [dist_zero_right] using hx_int.1) h
      · exact hx_int.2 (by simp [dist_zero_right, h])

private lemma boundaryCylinder_shrink {d : ℕ} {r₀ M r₁ M₁ : ℝ} (hr₁ : 0 < r₁) (hM₁ : 0 ≤ M₁)
    (hleM : M₁ ≤ M) (hr₀ : r₀ ≤ r₁ * ((2 * M₁ + 2) / (2 * M + 2))) :
    boundaryCylinder d r₀ M ⊆ boundaryCylinder d r₁ M₁ := fun _ hy ↦ by
  have hM : 0 ≤ M := hM₁.trans hleM; have hne : (2 * M + 2 : ℝ) ≠ 0 := by positivity
  rcases mem_boundaryCylinder.mp hy with ⟨h1, h2⟩
  exact mem_boundaryCylinder.mpr ⟨h1.trans_le (hr₀.trans (mul_le_of_le_one_right hr₁.le
    (div_le_one_of_le₀ (by linarith) (by positivity)))),
    h2.trans_le ((mul_le_mul_of_nonneg_left hr₀ (by positivity)).trans_eq (by field_simp))⟩

private lemma matchesCylinder_of_subset_local_iff {d : ℕ} {C : BoundaryGraphChart d}
    {r₀ M r₁ M₁ : ℝ} {S₁ S₂ : Set (Euc d)} (h1 : C.MatchesCylinder r₁ M₁ S₁)
    (hsub : boundaryCylinder d r₀ M ⊆ boundaryCylinder d r₁ M₁)
    (hS : ∀ y ∈ boundaryCylinder d r₀ M, C.fromCoord y ∈ S₂ ↔ C.fromCoord y ∈ S₁)
    (hF : ∀ y ∈ boundaryCylinder d r₀ M,
      C.fromCoord y ∈ frontier S₂ ↔ C.fromCoord y ∈ frontier S₁) :
    C.MatchesCylinder r₀ M S₂ := by
  have aux (T₁ T₂ : Set (Euc d)) {P : Euc d → Prop}
      (hT : ∀ y ∈ boundaryCylinder d r₀ M, C.fromCoord y ∈ T₂ ↔ C.fromCoord y ∈ T₁)
      (hm : C.toCoord '' T₁ ∩ boundaryCylinder d r₁ M₁ =
        {y | y ∈ boundaryCylinder d r₁ M₁ ∧ P y}) :
      C.toCoord '' T₂ ∩ boundaryCylinder d r₀ M = {y | y ∈ boundaryCylinder d r₀ M ∧ P y} := by
    ext y; have h := Set.ext_iff.mp hm y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at h ⊢
    exact ⟨fun ⟨h2, hy⟩ ↦ ⟨hy, (h.mp ⟨(hT y hy).mp h2, hsub hy⟩).2⟩,
      fun ⟨hy, hp⟩ ↦ ⟨(hT y hy).mpr (h.mpr ⟨hsub hy, hp⟩).1, hy⟩⟩
  rcases BoundaryGraphChart.matchesCylinder_iff.mp h1 with ⟨hm1, hm2⟩
  exact BoundaryGraphChart.matchesCylinder_iff.mpr ⟨aux S₁ S₂ hS hm1, aux _ _ hF hm2⟩

private lemma matchesCylinder_annulus_inner {d : ℕ} (hd : 0 < d) {r₀ M r₁ M₁ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {C_in C : BoundaryGraphChart d}
    (hmatch : C_in.MatchesCylinder r₁ M₁ (Metric.ball (0 : Euc d) r))
    (hsub : boundaryCylinder d r₀ M ⊆ boundaryCylinder d r₁ M₁)
    (hC : ∀ y, C.fromCoord y = C_in.fromCoord (-y))
    (hprof : ∀ y', C.profile y' = -C_in.profile (-y'))
    (hlt_R : ∀ y ∈ boundaryCylinder d r₀ M, ‖C.fromCoord y‖ < R) :
    C.MatchesCylinder r₀ M (Metric.ball (0 : Euc d) R \ Metric.closedBall 0 r) := by
  have htn (y : Euc d) : tangentialCoord (-y) = -tangentialCoord y := by ext i; simp
  have hvn (y : Euc d) : verticalCoord (-y) = -verticalCoord y := by
    simp [verticalCoord_apply_of_pos hd]
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm1, hm2⟩
  rw [frontier_ball _ hr.ne'] at hm2
  have hneg_mem {S : Set (Euc d)} {P : Euc d → Prop}
      (hm : C_in.toCoord '' S ∩ boundaryCylinder d r₁ M₁ =
        {y | y ∈ boundaryCylinder d r₁ M₁ ∧ P y})
      {y : Euc d} (hy : y ∈ boundaryCylinder d r₀ M) : C.fromCoord y ∈ S ↔ P (-y) := by
    have hy' : -y ∈ boundaryCylinder d r₁ M₁ := hsub <| by
      rw [mem_boundaryCylinder, htn, hvn, norm_neg, abs_neg]; exact mem_boundaryCylinder.mp hy
    have h := Set.ext_iff.mp hm (-y)
    simp only [mem_inter_iff, C_in.mem_image_toCoord, ← hC y, hy', and_true, true_and,
      mem_ofPred_eq] at h; exact h
  have hball {y : Euc d} (hy : y ∈ boundaryCylinder d r₀ M) :
      C.fromCoord y ∈ Metric.ball (0 : Euc d) r ↔
        verticalCoord y < C.profile (tangentialCoord y) := by
    rw [hneg_mem hm1 hy, htn, hvn, hprof]; constructor <;> intro <;> linarith
  have hsph {y : Euc d} (hy : y ∈ boundaryCylinder d r₀ M) :
      C.fromCoord y ∈ Metric.sphere (0 : Euc d) r ↔
        verticalCoord y = C.profile (tangentialCoord y) := by
    rw [hneg_mem hm2 hy, htn, hvn, hprof]; constructor <;> intro <;> linarith
  rw [BoundaryGraphChart.matchesCylinder_iff, frontier_annulus hr hrR]
  constructor <;> ext y <;> simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
  · refine ⟨fun ⟨hyΔ, hyc⟩ ↦ ⟨hyc, lt_of_le_of_ne ?_ ?_⟩, fun ⟨hyc, hyprof⟩ ↦ ⟨⟨?_, ?_⟩, hyc⟩⟩
    · exact not_lt.mp ((hball hyc).not.mp fun hb ↦ hyΔ.2 (ball_subset_closedBall hb))
    · exact Ne.symm ((hsph hyc).not.mp fun hs ↦ hyΔ.2 (sphere_subset_closedBall hs))
    · simpa [dist_zero_right] using hlt_R y hyc
    · intro hcb; rcases lt_or_eq_of_le (by simpa [dist_zero_right] using hcb) with hlt | heq
      · linarith [(hball hyc).mp (by simpa [dist_zero_right] using hlt)]
      · linarith [(hsph hyc).mp (by simpa [dist_zero_right] using heq)]
  · refine ⟨fun ⟨hyf, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hp⟩ ↦ ⟨Or.inr ((hsph hyc).mpr hp), hyc⟩⟩
    exact hyf.elim (fun hyR ↦ absurd (by simpa [dist_zero_right] using hyR) (hlt_R y hyc).ne)
      (hsph hyc).mp

/-- Every open Euclidean annulus `ball 0 R \ closedBall 0 r` (`2 ≤ d`, `0 < r < R`) is a bounded
Lipschitz domain. -/
theorem isBoundedLipschitzDomain_annulus {d : ℕ} (hd : 2 ≤ d) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) :
    IsBoundedLipschitzDomain
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.closedBall 0 r) := by
  have hd0 : 0 < d := by omega
  have hR : 0 < R := hr.trans hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  obtain ⟨hbdd_out, r_out, M_out, hlip_out⟩ :=
    isBoundedLipschitzDomain_iff.mp (isBoundedLipschitzDomain_ball hd0 (0 : Euc d) hR)
  obtain ⟨_, hr_out, hM_out, _, hcharts_out⟩ := hasLipschitzBoundary_iff.mp hlip_out
  obtain ⟨_, r_in, M_in, hlip_in⟩ :=
    isBoundedLipschitzDomain_iff.mp (isBoundedLipschitzDomain_ball hd0 (0 : Euc d) hr)
  obtain ⟨_, hr_in, hM_in, _, hcharts_in⟩ := hasLipschitzBoundary_iff.mp hlip_in
  let M : ℝ := max M_out M_in; have hM : 0 < M := hM_out.trans_le (le_max_left _ _)
  let r₀ : ℝ := min ((R - r) / (4 * (2 * M + 3)))
    (min (r_out * ((2 * M_out + 2) / (2 * M + 2))) (r_in * ((2 * M_in + 2) / (2 * M + 2))))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcyl_out : boundaryCylinder d r₀ M ⊆ boundaryCylinder d r_out M_out :=
    boundaryCylinder_shrink hr_out hM_out.le (le_max_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
  have hcyl_in : boundaryCylinder d r₀ M ⊆ boundaryCylinder d r_in M_in :=
    boundaryCylinder_shrink hr_in hM_in.le (le_max_right _ _)
      ((min_le_right _ _).trans (min_le_right _ _))
  have hr₀_gap : (2 * M + 3) * r₀ ≤ (R - r) / 4 := (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
  refine isBoundedLipschitzDomain_iff.mpr ⟨hbdd_out.subset Set.sdiff_subset, r₀, M,
    hasLipschitzBoundary_iff.mpr ⟨hd0, hr₀, hM,
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall, fun z hz ↦ ?_⟩⟩
  rw [frontier_annulus hr hrR] at hz; rcases hz with hzR | hzr
  · obtain ⟨C, hcent, h0, hlip, hmatch⟩ :=
      hcharts_out z (by rwa [frontier_ball (0 : Euc d) hR.ne'])
    have hnot_in_r : ∀ y ∈ boundaryCylinder d r₀ M, r < ‖C.fromCoord y‖ := fun y hy ↦ by
      have hd' := hcent ▸ (dist_fromCoord_lt hd0 hM.le C hy).trans_le hr₀_gap
      have htri : ‖z‖ ≤ ‖C.fromCoord y‖ + dist (C.fromCoord y) z := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z (C.fromCoord y)
      linarith [show ‖z‖ = R by simpa [dist_zero_right] using hzR]
    refine ⟨C, hcent, h0, fun a b ↦ (hlip a b).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _)), matchesCylinder_of_subset_local_iff hmatch hcyl_out
      (fun y hy ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [dist_zero_right] using hnot_in_r y hy⟩⟩)
      fun y hy ↦ by
        rw [frontier_annulus hr hrR, frontier_ball _ hR.ne']
        exact ⟨fun h ↦ h.elim id fun hr' ↦ absurd (by simpa [dist_zero_right] using hr')
          (hnot_in_r y hy).ne', Or.inl⟩⟩
  · obtain ⟨C_in, hcent, h0, hlip, hmatch⟩ :=
      hcharts_in z (by rwa [frontier_ball (0 : Euc d) hr.ne'])
    let C : BoundaryGraphChart d :=
      { center := z, rotation := (LinearIsometryEquiv.neg ℝ).trans C_in.rotation,
        profile := fun y' ↦ -C_in.profile (-y') }
    have hC_from (y : Euc d) : C.fromCoord y = C_in.fromCoord (-y) := by
      simp [C, BoundaryGraphChart.fromCoord_apply, hcent]
    have hlt_R : ∀ y ∈ boundaryCylinder d r₀ M, ‖C.fromCoord y‖ < R := fun y hy ↦ by
      have hd' := (dist_fromCoord_lt hd0 hM.le C hy).trans_le hr₀_gap
      have htri : ‖C.fromCoord y‖ ≤ ‖z‖ + dist (C.fromCoord y) z := by
        simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' (C.fromCoord y) z
      linarith [show ‖z‖ = r by simpa [dist_zero_right] using hzr]
    refine ⟨C, rfl, by simp [C, h0], fun a b ↦ ?_, matchesCylinder_annulus_inner hd0 hr hrR
      hmatch hcyl_in hC_from (fun _ ↦ rfl) hlt_R⟩
    rw [show C.profile a - C.profile b = C_in.profile (-b) - C_in.profile (-a) by dsimp [C]; ring]
    exact (hlip (-b) (-a)).trans (by
      rw [show -b - -a = a - b by abel]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private def bumpCenter : Euc 2 := EuclideanSpace.single (0 : Fin 2) (3 / 4 : ℝ)
private def unitBump : ContDiffBump bumpCenter := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
private def unitDir0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma closedBall_bumpCenter_subset_annulus : Metric.closedBall bumpCenter (1 / 8) ⊆
    Metric.ball (0 : Euc 2) 1 \ Metric.closedBall 0 (1 / 2) := fun y hy ↦ by
  have hc : ‖bumpCenter‖ = 3 / 4 := by simp [bumpCenter, PiLp.norm_single]
  have hd : dist y bumpCenter ≤ 1 / 8 := Metric.mem_closedBall.mp hy
  have h1 := dist_triangle y bumpCenter 0; have h2 := dist_triangle 0 y bumpCenter
  simp only [dist_zero_left, dist_zero_right] at h1 h2
  exact ⟨by simp [dist_zero_right]; linarith, by simp [dist_zero_right]; linarith⟩

private lemma eq_zero_on_ball_of_setIntegral_eq_zero {f : Euc 2 → ℝ} (hfc : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) (heq0 : ∫ y in Metric.ball (0 : Euc 2) 1, f y = 0)
    {y₀ : Euc 2} (hy₀ : y₀ ∈ Metric.ball (0 : Euc 2) 1) : f y₀ = 0 := by
  have hfi : IntegrableOn f (Metric.ball 0 1) := (hfc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hf0) hfi).mp heq0
  by_contra hne
  have hUo : IsOpen (Metric.ball (0 : Euc 2) 1 ∩ {z | f z ≠ 0}) :=
    Metric.isOpen_ball.inter (isOpen_ne.preimage hfc)
  refine (hUo.measure_pos volume ⟨y₀, hy₀, hne⟩).ne' ?_
  rw [← Set.inter_eq_left.mpr Set.inter_subset_left, ← Measure.restrict_apply hUo.measurableSet]
  exact measure_mono_null (fun _ hz ↦ hz.2) hae0

private lemma integral_unitBump_sq_pos :
    0 < ∫ y in Metric.ball (0 : Euc 2) 1, (unitBump y) ^ 2 := by
  refine lt_of_le_of_ne
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have hmem : bumpCenter ∈ Metric.ball (0 : Euc 2) 1 := by
    simp [bumpCenter, dist_zero_right, PiLp.norm_single]; norm_num
  have hval := eq_zero_on_ball_of_setIntegral_eq_zero (unitBump.continuous.pow 2)
    (fun _ ↦ sq_nonneg _) h0.symm hmem
  dsimp only [Pi.pow_apply] at hval
  rw [unitBump.one_of_mem_closedBall (Metric.mem_closedBall_self unitBump.rIn_pos.le)] at hval
  norm_num at hval

private lemma integral_abs_fderiv_unitBump_pos :
    0 < ∫ y in Metric.ball (0 : Euc 2) 1, |fderiv ℝ (unitBump : Euc 2 → ℝ) y unitDir0| := by
  let f : Euc 2 → ℝ := fun y ↦ |fderiv ℝ (unitBump : Euc 2 → ℝ) y unitDir0|
  have hfc : Continuous f := (((unitBump.contDiff (n := (2 : ℕ∞))).continuous_fderiv
    (by simp)).clm_apply continuous_const).abs
  refine lt_of_le_of_ne
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _) fun heq0 ↦ ?_
  have hz_all (y : Euc 2) : fderiv ℝ (unitBump : Euc 2 → ℝ) y unitDir0 = 0 := by
    by_cases hy : y ∈ Metric.ball (0 : Euc 2) 1
    · exact abs_eq_zero.mp (eq_zero_on_ball_of_setIntegral_eq_zero hfc
        (fun _ ↦ abs_nonneg _) heq0.symm hy)
    · have hnot : y ∉ tsupport (unitBump : Euc 2 → ℝ) := fun hm ↦ hy
        (closedBall_bumpCenter_subset_annulus.trans Set.sdiff_subset <| unitBump.tsupport_eq ▸ hm)
      rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
  let g : ℝ → ℝ := fun t ↦ unitBump (bumpCenter + t • unitDir0)
  have hgd (t : ℝ) : HasDerivAt g
      (fderiv ℝ (unitBump : Euc 2 → ℝ) (bumpCenter + t • unitDir0) unitDir0) t :=
    ((unitBump.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t (by simpa using ((hasDerivAt_id t).smul_const unitDir0).const_add bumpCenter)
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hgd s).differentiableAt) (fun s ↦ by rw [(hgd s).deriv, hz_all]) (3 / 16 : ℝ) 0
  have hg0 : g 0 = 1 :=
    unitBump.one_of_mem_closedBall (by
      simp only [zero_smul, add_zero, mem_closedBall, dist_self]; exact unitBump.rIn_pos.le)
  have hg1 : g (3 / 16) = 0 := unitBump.zero_of_le_dist <| by
    change unitBump.rOut ≤ dist (bumpCenter + (3 / 16 : ℝ) • unitDir0) bumpCenter
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num),
      show ‖unitDir0‖ = 1 by simp [unitDir0, PiLp.norm_single], mul_one]; norm_num [unitBump]
  linarith

private lemma scaling_integral_ball_smul {f : Euc 2 → ℝ} {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : Euc 2) R, f (R⁻¹ • x) =
      R ^ 2 * ∫ y in Metric.ball (0 : Euc 2) 1, f y := by
  have hsmul : R⁻¹ • Metric.ball (0 : Euc 2) R = Metric.ball (0 : Euc 2) 1 := by
    rw [smul_ball (inv_ne_zero hR.ne'), smul_zero, Real.norm_of_nonneg (inv_pos.mpr hR).le,
      inv_mul_cancel₀ hR.ne']
  have hcomp := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (volume : Measure (Euc 2)) f
    (Metric.ball (0 : Euc 2) R) (inv_pos.mpr hR)
  rwa [hsmul, finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv] at hcomp

private lemma volume_real_annulus_scaling (R : ℝ) (hR : 0 < R) :
    volume.real (Metric.ball (0 : Euc 2) R \ Metric.closedBall 0 (R / 2)) =
      R ^ 2 * volume.real (Metric.ball (0 : Euc 2) 1 \ Metric.closedBall 0 (1 / 2)) := by
  let Δ₁ : Set (Euc 2) := Metric.ball (0 : Euc 2) 1 \ Metric.closedBall 0 (1 / 2)
  have hsmul : R • Δ₁ = Metric.ball (0 : Euc 2) R \ Metric.closedBall 0 (R / 2) := by
    ext x; simp only [Δ₁, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', Set.mem_sdiff,
      Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_lt_iff₀ hR, inv_mul_le_iff₀ hR, mul_one,
      mul_one_div]
  rw [← hsmul, Measure.real_def, Measure.addHaar_smul_of_nonneg volume hR.le Δ₁,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le 2),
    Measure.real_def]

private lemma exists_scaling_w1p0 {R : ℝ} (hR : 1 < R) :
    let Ω : Opens (Euc 2) := ⟨Metric.ball (0 : Euc 2) R, Metric.isOpen_ball⟩
    ∃ w : TauCeti.W1p0 volume Ω 2,
      (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) : Euc 2 → ℝ) =ᵐ[
          volume.restrict (Ω : Set (Euc 2))] (fun x ↦ unitBump (R⁻¹ • x)) ∧
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) : Euc 2 → Euc 2) =ᵐ[
          volume.restrict (Ω : Set (Euc 2))] gradient (fun x ↦ unitBump (R⁻¹ • x)) := by
  intro Ω; have hR_pos : 0 < R := zero_lt_one.trans hR
  let φ : Euc 2 → ℝ := fun x ↦ unitBump (R⁻¹ • x)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (unitBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)
  obtain ⟨w_w1p, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) isOpen_univ (hφ_cd.of_le (by simp)).contDiffOn
      (isCompact_closedBall (0 : Euc 2) R) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hφ_frontier : ∀ x ∈ frontier (Ω : Set (Euc 2)), φ x = 0 := fun x hx ↦ by
    rw [Opens.coe_mk, frontier_ball (0 : Euc 2) hR_pos.ne', Metric.mem_sphere,
      dist_zero_right] at hx
    have hnot : R⁻¹ • x ∉ tsupport (unitBump : Euc 2 → ℝ) := fun hm ↦ by
      have hlt : ‖R⁻¹ • x‖ < 1 := by simpa [dist_zero_right] using
        (closedBall_bumpCenter_subset_annulus (unitBump.tsupport_eq ▸ hm)).1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le, hx,
        inv_mul_cancel₀ hR_pos.ne'] at hlt
      exact lt_irrefl 1 hlt
    exact image_eq_zero_of_notMem_tsupport (f := (unitBump : Euc 2 → ℝ)) hnot
  exact ⟨⟨w_w1p, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 <|
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      Metric.isBounded_ball hφ_cd.continuous.continuousOn hφ_frontier hw_val⟩, hw_val, hw_grad⟩

private lemma sobolevDivH10L_fin2_fst {Ω : Opens (Euc 2)} (w : TauCeti.W1p0 volume Ω 2) :
    sobolevDivH10L (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w else 0) =
      w1pPartialDerivL 0 (w : TauCeti.W1p volume Ω 2) := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_two]
  simp_rw [sobolevH10VecInclL_apply]; simp

private lemma norm_value_le_fin2_fst {Ω : Opens (Euc 2)} (w : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
      ‖(WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w else 0 : SobolevH10Vec Ω)‖ := by
  let u : SobolevH10Vec Ω := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w else 0
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  have h1 : ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      ‖sobolevH10VecValueL u‖ ^ 2 := by
    rw [norm_sobolevH10VecValueL_sq_eq, Fin.sum_univ_two]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact h1.trans (by rw [norm_sobolevH10Vec_sq_eq]; linarith [sq_nonneg ‖sobolevH10VecGradL u‖])

private lemma norm_grad_fin2_fst_sq {Ω : Opens (Euc 2)} (w : TauCeti.W1p0 volume Ω 2) :
    ‖sobolevH10VecGradL (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w else 0)‖ ^ 2 =
      ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  let u : SobolevH10Vec Ω := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w else 0
  have hu0 : (u 0 : TauCeti.W1p volume Ω 2) = (w : TauCeti.W1p volume Ω 2) := rfl
  have hu1 : (u 1 : TauCeti.W1p volume Ω 2) = 0 := rfl
  change ‖sobolevH10VecGradL u‖ ^ 2 = ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2
  rw [norm_sobolevH10VecGradL_sq_eq, Fin.sum_univ_two, hu0, hu1,
    show TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 by
      rw [← TauCeti.W1p.gradientL_apply, map_zero], norm_zero, zero_pow two_ne_zero, add_zero]

private lemma opNorm_stokesFormA_le_norm_grad {d : ℕ} (Ω : Opens (Euc d)) (u : SobolevH10Vec Ω) :
    ‖(stokesFormA Ω u : StrongDual ℝ (SobolevH10Vec Ω))‖ ≤ ‖sobolevH10VecGradL u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  change |stokesFormA Ω u v| ≤ ‖sobolevH10VecGradL u‖ * ‖v‖; rw [stokesFormA_apply]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sobolevH10VecGradL_le v) (norm_nonneg _))

private lemma isStokesSolution_stokesFormA_of_ae_diff {d : ℕ} (Ω : Opens (Euc d))
    (Δ : Set (Euc d)) (u : SobolevH10Vec Ω)
    (hdiff : (sobolevDivH10L u : Euc d → ℝ) =ᵐ[volume.restrict ((Ω : Set (Euc d)) \ Δ)] 0) :
    IsStokesSolution Ω Δ (stokesFormA Ω u) u 0 := by
  rw [isStokesSolution_iff_forms]; refine ⟨fun _ ↦ by simp, fun q ↦ ?_⟩
  rw [stokesFormB_apply, neg_eq_zero, L2.inner_def]
  have hprod : (fun x ↦ inner ℝ ((sobolevDivH10L u : Euc d → ℝ) x)
        ((q.1 : Euc d → ℝ) x)) =ᵐ[volume.restrict (Ω : Set (Euc d))] fun _ ↦ (0 : ℝ) :=
    ae_restrict_of_sdiff_inter Ω Δ
      (by filter_upwards [hdiff] with x hx; rw [hx, Pi.zero_apply, inner_zero_left])
      (by filter_upwards [mem_l2VanishingOnSubmodule_iff.mp q.property] with x hx
          rw [hx, Pi.zero_apply, inner_zero_right])
  rw [integral_congr_ae hprod, integral_zero]

private lemma scaling_witness_on_radius {R : ℝ} (hR : 1 < R) :
    let Ω : Opens (Euc 2) := ⟨Metric.ball (0 : Euc 2) R, Metric.isOpen_ball⟩
    let Δ : Set (Euc 2) := Metric.ball (0 : Euc 2) R \ Metric.closedBall 0 (R / 2)
    ∃ (f : StrongDual ℝ (SobolevH10Vec Ω)) (u : SobolevH10Vec Ω),
      IsStokesSolution Ω Δ f u 0 ∧
      R * Real.sqrt (∫ y in Metric.ball (0 : Euc 2) 1, (unitBump y) ^ 2) ≤ ‖u‖ ∧
      ‖f‖ ≤ Real.sqrt (∫ y in Metric.ball (0 : Euc 2) 1, ‖gradient unitBump y‖ ^ 2) ∧
      ∫ x in (Ω : Set (Euc 2)), |(sobolevDivH10L u : Euc 2 → ℝ) x| =
        R * ∫ y in Metric.ball (0 : Euc 2) 1, |fderiv ℝ (unitBump : Euc 2 → ℝ) y unitDir0| := by
  intro Ω Δ; have hR_pos : 0 < R := zero_lt_one.trans hR
  let φ : Euc 2 → ℝ := fun x ↦ unitBump (R⁻¹ • x)
  have hw0 := exists_scaling_w1p0 hR; obtain ⟨w, hw_val, hw_grad⟩ := hw0
  let u : SobolevH10Vec Ω := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then w else 0)
  have hfd (x : Euc 2) : fderiv ℝ φ x = R⁻¹ • fderiv ℝ (unitBump : Euc 2 → ℝ) (R⁻¹ • x) := by
    have hdiff := (unitBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (R⁻¹ • x)
    rw [show φ = (unitBump : Euc 2 → ℝ) ∘ fun y : Euc 2 ↦ R⁻¹ • y from rfl,
      (hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)).fderiv]; ext v; simp
  have hgrad_φ (x : Euc 2) : gradient φ x = R⁻¹ • gradient unitBump (R⁻¹ • x) := by
    simp only [gradient, hfd, map_smul]
  have hdiv_ae : (sobolevDivH10L u : Euc 2 → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc 2))]
      fun x ↦ R⁻¹ * fderiv ℝ (unitBump : Euc 2 → ℝ) (R⁻¹ • x) unitDir0 := by
    rw [sobolevDivH10L_fin2_fst w]
    filter_upwards [w1pPartialDerivL_apply_ae 0 (w : TauCeti.W1p volume Ω 2), hw_grad] with
      x hx1 hx2; rw [hx1, hx2, inner_gradient_left, hfd]; rfl
  refine ⟨stokesFormA Ω u, u, isStokesSolution_stokesFormA_of_ae_diff Ω Δ u ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl) hdiv_ae,
      ae_restrict_mem (Ω.isOpen.measurableSet.diff
        (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet)] with x hx hmem
    have hle_half : ‖x‖ ≤ R / 2 :=
      by_contra fun hgt ↦ hmem.2 ⟨hmem.1, by simpa [dist_zero_right] using not_le.mp hgt⟩
    have hnot : R⁻¹ • x ∉ tsupport (unitBump : Euc 2 → ℝ) := fun hm ↦
      (closedBall_bumpCenter_subset_annulus (unitBump.tsupport_eq ▸ hm)).2 <| by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hR_pos).le]
        exact (inv_mul_le_iff₀ hR_pos).mpr (by linarith)
    rw [hx, fderiv_of_notMem_tsupport ℝ hnot, zero_apply, mul_zero, Pi.zero_apply]
  · have hval_sq : ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 =
        R ^ 2 * ∫ y in Metric.ball (0 : Euc 2) 1, (unitBump y) ^ 2 := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (w : TauCeti.W1p volume Ω 2),
        integral_congr_ae (by filter_upwards [hw_val] with x hx; rw [hx])]
      exact scaling_integral_ball_smul (f := fun y ↦ (unitBump y) ^ 2) hR_pos
    have hsqrt_eq : R * Real.sqrt (∫ y in Metric.ball (0 : Euc 2) 1, (unitBump y) ^ 2) =
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ := by
      refine ((Real.sqrt_sq (norm_nonneg _)).symm.trans ?_).symm
      rw [hval_sq, Real.sqrt_mul (pow_nonneg hR_pos.le 2), Real.sqrt_sq hR_pos.le]
    exact hsqrt_eq ▸ norm_value_le_fin2_fst w
  · have hgrad_sq : ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 =
        ∫ y in Metric.ball (0 : Euc 2) 1, ‖gradient unitBump y‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
        (w : TauCeti.W1p volume Ω 2), integral_congr_ae (by
          filter_upwards [hw_grad] with x hx
          rw [hx, hgrad_φ, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le, mul_pow]),
        integral_const_mul]
      rw [Opens.coe_mk, scaling_integral_ball_smul
        (f := fun y ↦ ‖gradient (unitBump : Euc 2 → ℝ) y‖ ^ 2) hR_pos]
      have hne : R ≠ 0 := hR_pos.ne'; field_simp
    refine (opNorm_stokesFormA_le_norm_grad Ω u).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [norm_grad_fin2_fst_sq w, hgrad_sq, Real.sq_sqrt (setIntegral_nonneg
      Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)]
  · rw [integral_congr_ae (by
        filter_upwards [hdiv_ae] with x hx
        rw [hx, abs_mul, abs_of_pos (inv_pos.mpr hR_pos)]), integral_const_mul]
    dsimp only [Ω]; rw [Opens.coe_mk, scaling_integral_ball_smul
      (f := fun y ↦ |fderiv ℝ (unitBump : Euc 2 → ℝ) y unitDir0|) hR_pos]
    have hne : R ≠ 0 := hR_pos.ne'; field_simp

/-- Disproof of the literal `C_p` factor in the `L¹` velocity divergence estimate: there exist a
connected bounded Lipschitz domain `Ω ⊆ ℝ²` and a bounded Lipschitz boundary strip `Δ ⊆ Ω` with
`∂Ω ⊆ closure Δ` and `0 < volume Δ` such that for every `C_p > 0` compatible with
`‖u‖ ≤ C_p⁻¹ ‖f‖`, some Stokes solution violates `∫_Ω |div u| ≤ C_p √|Δ| ‖f‖`. -/
theorem not_div_l1_le_cp_mul_sqrt_volume_mul_dual :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Δ : Set (EuclideanSpace ℝ (Fin 2))),
      IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsBoundedLipschitzDomain Δ ∧
      Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closure Δ ∧ 0 < volume Δ ∧
      ∀ C_p : ℝ, 0 < C_p →
        (∀ (f : StrongDual ℝ (SobolevH10Vec Ω)) (u : SobolevH10Vec Ω)
          (p : l2VanishingOnSubmodule Ω Δ), IsStokesSolution Ω Δ f u p → ‖u‖ ≤ C_p⁻¹ * ‖f‖) →
        ∃ (f : StrongDual ℝ (SobolevH10Vec Ω)) (u : SobolevH10Vec Ω)
          (p : l2VanishingOnSubmodule Ω Δ), IsStokesSolution Ω Δ f u p ∧
            C_p * Real.sqrt (volume.real Δ) * ‖f‖ <
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
                |(sobolevDivH10L u : EuclideanSpace ℝ (Fin 2) → ℝ) x| := by
  let c₀ := Real.sqrt (∫ y in Metric.ball (0 : Euc 2) 1, (unitBump y) ^ 2)
  let c₁ := Real.sqrt (∫ y in Metric.ball (0 : Euc 2) 1, ‖gradient unitBump y‖ ^ 2)
  let c₂ := ∫ y in Metric.ball (0 : Euc 2) 1, |fderiv ℝ (unitBump : Euc 2 → ℝ) y unitDir0|
  let Δ₁ : Set (Euc 2) := Metric.ball (0 : Euc 2) 1 \ Metric.closedBall 0 (1 / 2)
  let c_Δ := Real.sqrt (volume.real Δ₁)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr integral_unitBump_sq_pos
  have hc₂_pos : 0 < c₂ := integral_abs_fderiv_unitBump_pos
  have hΔ₁_pos : 0 < volume.real Δ₁ := ENNReal.toReal_pos
    ((measure_ball_pos volume bumpCenter (by norm_num)).trans_le (measure_mono
      (Metric.ball_subset_closedBall.trans closedBall_bumpCenter_subset_annulus))).ne'
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  let R : ℝ := max 2 ((c₁ ^ 2 * c_Δ + 1) / (c₀ * c₂))
  have hR1 : 1 < R := by linarith [le_max_left 2 ((c₁ ^ 2 * c_Δ + 1) / (c₀ * c₂))]
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hR_big : (c₁ ^ 2 * c_Δ) / (c₀ * c₂) < R :=
    (div_lt_div_of_pos_right (by linarith) (mul_pos hc₀_pos hc₂_pos)).trans_le (le_max_right _ _)
  let Ω : Opens (Euc 2) := ⟨Metric.ball (0 : Euc 2) R, Metric.isOpen_ball⟩
  let Δ : Set (Euc 2) := Metric.ball (0 : Euc 2) R \ Metric.closedBall 0 (R / 2)
  have hvol_Δ : volume.real Δ = R ^ 2 * volume.real Δ₁ := volume_real_annulus_scaling R hR_pos
  have hsqrt_Δ : Real.sqrt (volume.real Δ) = R * c_Δ := by
    rw [hvol_Δ, Real.sqrt_mul (pow_nonneg hR_pos.le 2), Real.sqrt_sq hR_pos.le]
  have hΔ_pos : 0 < volume Δ := pos_iff_ne_zero.mpr fun h0 ↦ by
    simpa [Measure.real_def, h0] using (by rw [hvol_Δ]; positivity : 0 < volume.real Δ)
  refine ⟨Ω, Δ, isBoundedLipschitzDomain_ball (by omega : 0 < 2) (0 : Euc 2) hR_pos,
    (convex_ball (0 : Euc 2) R).isConnected (Metric.nonempty_ball.mpr hR_pos),
    isBoundedLipschitzDomain_annulus (le_refl 2) (half_pos hR_pos) (half_lt_self hR_pos),
    Set.sdiff_subset, ?_, hΔ_pos, fun C_p hCp hbound ↦ ?_⟩
  · rw [Opens.coe_mk, frontier_ball (0 : Euc 2) hR_pos.ne']
    exact (Set.subset_union_left.trans_eq
      (frontier_annulus (half_pos hR_pos) (half_lt_self hR_pos)).symm).trans
      frontier_subset_closure
  · have hwit := scaling_witness_on_radius hR1; obtain ⟨f, u, hsol, hu_ge, hf_le, hdiv_eq⟩ := hwit
    refine ⟨f, u, 0, hsol, ?_⟩
    have hCp_le : C_p ≤ c₁ / (R * c₀) := (le_div_iff₀ (mul_pos hR_pos hc₀_pos)).mpr <| by
      have hu_cp : R * c₀ ≤ C_p⁻¹ * c₁ := hu_ge.trans ((hbound f u 0 hsol).trans
        (mul_le_mul_of_nonneg_left hf_le (inv_nonneg.mpr hCp.le)))
      simpa [← mul_assoc, mul_inv_cancel₀ hCp.ne'] using mul_le_mul_of_nonneg_left hu_cp hCp.le
    have hle_cp : C_p * Real.sqrt (volume.real Δ) * ‖f‖ ≤ (c₁ / (R * c₀)) * (R * c_Δ) * c₁ := by
      rw [hsqrt_Δ]; exact mul_le_mul (mul_le_mul_of_nonneg_right hCp_le (by positivity))
        hf_le (norm_nonneg f) (by positivity)
    have hstrict : (c₁ / (R * c₀)) * (R * c_Δ) * c₁ < R * c₂ := by
      have hne := hc₀_pos.ne'; have hne2 := hc₂_pos.ne'; have hneR := hR_pos.ne'
      calc (c₁ / (R * c₀)) * (R * c_Δ) * c₁ = ((c₁ ^ 2 * c_Δ) / (c₀ * c₂)) * c₂ := by field_simp
        _ < R * c₂ := mul_lt_mul_of_pos_right hR_big hc₂_pos
    exact (hle_cp.trans_lt hstrict).trans_eq hdiv_eq.symm


/-- Coercivity-form version of the disproof of the literal `C_p` factor in the `L¹` velocity
divergence estimate. -/
theorem not_div_l1_le_cp_mul_sqrt_volume_mul_dual_of_coercive :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Δ : Set (EuclideanSpace ℝ (Fin 2))),
      IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsBoundedLipschitzDomain Δ ∧
      Δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closure Δ ∧ 0 < volume Δ ∧
      ∀ C_p : ℝ, 0 < C_p → (∀ v : SobolevH10Vec Ω, C_p * ‖v‖ ^ 2 ≤ stokesFormA Ω v v) →
        ∃ (f : StrongDual ℝ (SobolevH10Vec Ω)) (u : SobolevH10Vec Ω)
          (p : l2VanishingOnSubmodule Ω Δ), IsStokesSolution Ω Δ f u p ∧
            C_p * Real.sqrt (volume.real Δ) * ‖f‖ <
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
                |(sobolevDivH10L u : EuclideanSpace ℝ (Fin 2) → ℝ) x| := by
  have hmain0 := not_div_l1_le_cp_mul_sqrt_volume_mul_dual
  obtain ⟨Ω, Δ, hΩ, hconn, hΔ, hΔ_sub, hfront, hΔ_pos, hmain⟩ := hmain0
  exact ⟨Ω, Δ, hΩ, hconn, hΔ, hΔ_sub, hfront, hΔ_pos, fun C_p hCp hcoer ↦
    hmain C_p hCp fun f u p hsol ↦ norm_le_cp_inv_of_isStokesSolution hCp hcoer hsol⟩

end AnnulusAndDisproof

end Papers.arxiv_2407_15971

end
