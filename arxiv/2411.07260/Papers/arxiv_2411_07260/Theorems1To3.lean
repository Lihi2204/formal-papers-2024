module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Some generalized
   inequalities in Riemannian Geometry", arXiv:2411.07260, https://arxiv.org/abs/2411.07260v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07260.Defs

import PaperLib.Analysis.PotentialTheory.CoulombEnergy3D.ShellTheorem
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Refutation of Theorems 1–3 in arXiv:2411.07260

Formal disproofs, under standard Lean axioms, of the first three claimed generalized Hardy-type
inequalities (`Theorem1Stmt`, `Theorem2Stmt`, `Theorem3Stmt`) in Shouvik Datta Choudhury,
*Some generalized inequalities in Riemannian Geometry* (`arXiv:2411.07260`), together with a
non-vacuity witness showing that all standing hypotheses are jointly consistent on `ℝ³`.

## Main declarations

- `Papers.arxiv_2411_07260.theorems1To3_nonvacuity`: joint consistency of the standing
  hypotheses of Theorems 1–3 on `EuclideanSpace ℝ (Fin 3)` with `c = 2`, `C = 8`,
  `ρ(x) = 2 * ‖x‖`, and `a(x) = 1`.
- `Papers.arxiv_2411_07260.theorem1_disproof`: proof of `¬ Theorem1Stmt`.
- `Papers.arxiv_2411_07260.theorem2_disproof`: proof of `¬ Theorem2Stmt`.
- `Papers.arxiv_2411_07260.theorem3_disproof`: proof of `¬ Theorem3Stmt`.

## Source correspondence

- `main.tex` (`arXiv:2411.07260`), Section `Theorems and Proofs`:
  - First theorem (`main.tex:86-94`): refuted by `theorem1_disproof`
  - Second theorem (`main.tex:172-177`): refuted by `theorem2_disproof`
  - Third theorem (`main.tex:186-191`): refuted by `theorem3_disproof`
-/

public section

open Bundle Manifold MeasureTheory Metric Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2411_07260

private local instance instIsContinuousRiemannianBundleFin3 :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ω)

/-! ### Radial weight on `ℝ³` and its gradient -/

private def radialWeight (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c * ‖x‖

private theorem radialWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ radialWeight c x :=
  mul_nonneg hc (norm_nonneg x)

private theorem radialWeight_continuous (c : ℝ) : Continuous (radialWeight c) :=
  continuous_const.mul continuous_norm

private theorem hasGradientAt_radialWeight_of_ne (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) :
    HasGradientAt (radialWeight c) ((c * ‖x‖⁻¹) • x) x := by
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_norm_of_ne hx
  have hfc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * ‖y‖)
      ((c * ‖x‖⁻¹) • innerSL ℝ x) x := by
    simpa [smul_smul] using hf.const_mul c
  change HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * ‖y‖) ((c * ‖x‖⁻¹) • x) x
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hfc using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private theorem mgradient_radialWeight_of_ne (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x =
      (c * ‖x‖⁻¹) • x := by
  have hg := hasGradientAt_radialWeight_of_ne c hx
  rw [TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl (radialWeight c) x, hg.gradient]

private theorem norm_mgradient_radialWeight_of_ne {c : ℝ} (hc : 0 ≤ c)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x‖ = c := by
  have hg := hasGradientAt_radialWeight_of_ne c hx
  rw [TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl (radialWeight c) x, hg.gradient,
    norm_smul, Real.norm_of_nonneg (mul_nonneg hc (inv_nonneg.mpr (norm_nonneg x))), mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

private theorem ae_le_norm_mgradient_radialWeight {c : ℝ} (hc : 0 ≤ c) :
    ∀ᵐ x ∂TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      c ≤ ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x‖ := by
  have hvol : TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) = volume :=
    TauCeti.Manifold.riemannianVolume_euclideanSpace 3
  rw [hvol, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    (MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))
  by_contra hne
  exact hx (le_of_eq (norm_mgradient_radialWeight_of_ne hc hne).symm)

/-! ### Distributional Laplace lower bound for `c * ‖x‖` on `ℝ³` -/

private theorem integrable_inv_norm_mul {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x ↦ ‖x‖⁻¹ * f x) volume := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  have hbdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), ‖f x‖ ≤ M := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨M, hM⟩ := (hfc.isCompact.image hf.norm).bddAbove
      refine ⟨max M 0, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport f
      · exact le_trans (hM (mem_image_of_mem _ hx)) (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right _ _
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun x ↦ ?_⟩
      have hx : x ∉ tsupport f := by simp [hne]
      rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
  obtain ⟨M, hM⟩ := hbdd
  have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ M * ‖x‖⁻¹)
      (Metric.ball 0 R) volume :=
    (PaperLib.PotentialTheory.integrableOn_inv_norm_ball_fin3 R).const_mul M
  have hon : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹ * f x)
      (Metric.ball 0 R) volume := by
    refine hdom.mono' ?_ ?_
    · exact (continuous_norm.measurable.inv.mul hf.measurable).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x) (inv_nonneg.mpr (norm_nonneg x))
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  apply hR
  apply subset_tsupport f
  intro hfx
  apply hx
  simp [hfx]

private def regRadial (c ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

private theorem regRadial_contDiff (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (regRadial c ε) := by
  have hq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact contDiff_const.mul (hq.sqrt fun x ↦ by positivity)

private theorem laplaceBeltrami_regRadial (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (regRadial c ε) x =
      c * (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) /
        ((‖x‖ ^ 2 + ε ^ 2) * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) := by
  have h2 : ContDiff ℝ 2 (regRadial c ε) := (regRadial_contDiff c hε).of_le (by simp)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian h2 x]
  let F : ℝ → ℝ := fun t ↦ c * Real.sqrt t
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ 2 + ε ^ 2
  change Laplacian.laplacian (F ∘ q) x = _
  have hqx_pos : 0 < q x := by dsimp [q]; positivity
  have hF : ContDiffAt ℝ 2 F (q x) :=
    contDiffAt_const.mul (Real.contDiffAt_sqrt hqx_pos.ne')
  have hq_cd : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ (n := 2)).add contDiff_const
  rw [ContDiffAt.laplacian_comp hF hq_cd.contDiffAt]
  have hdF1 : ∀ t > 0, deriv F t = c * (2 * Real.sqrt t)⁻¹ := fun t ht ↦ by
    dsimp [F]
    rw [((Real.hasDerivAt_sqrt ht.ne').const_mul c).deriv, one_div]
  have hdF : deriv F (q x) = c * (2 * Real.sqrt (q x))⁻¹ := hdF1 (q x) hqx_pos
  have hdF2 : deriv (deriv F) (q x) = -(c / (4 * q x * Real.sqrt (q x))) := by
    have hev : deriv F =ᶠ[𝓝 (q x)] fun t ↦ c * (2 * Real.sqrt t)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hqx_pos] with t ht
      exact hdF1 t ht
    have hsqrt : HasDerivAt (fun t ↦ 2 * Real.sqrt t) (Real.sqrt (q x))⁻¹ (q x) := by
      have h := (Real.hasDerivAt_sqrt hqx_pos.ne').const_mul (2 : ℝ)
      convert h using 1
      field_simp
    have hinv := hsqrt.inv (by positivity)
    have hmul : HasDerivAt (fun t ↦ c * (2 * Real.sqrt t)⁻¹)
        (c * (-(Real.sqrt (q x))⁻¹ / (2 * Real.sqrt (q x)) ^ 2)) (q x) :=
      hinv.const_mul c
    rw [hev.deriv_eq, hmul.deriv]
    have hsq : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt hqx_pos.le
    field_simp
    rw [hsq]
    ring
  have hgrad_q : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hgq : HasGradientAt q ((2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h := (hasGradientAt_iff_hasFDerivAt.mp
        (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3)) x)).add_const (ε ^ 2)
      simpa [q] using h
    rw [hgq.gradient, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have hlap_q : Laplacian.laplacian q x = 6 := by
    have hfq : fderiv ℝ q = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) := by
      funext y
      exact fderiv_add_const (ε ^ 2)
    rw [TauCeti.laplacian_eq_traceL, hfq, ← TauCeti.laplacian_eq_traceL,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  rw [hdF, hdF2, hgrad_q, hlap_q]
  dsimp [q] at hqx_pos ⊢
  field_simp
  ring

private theorem hasDistributionalLaplaceLowerBound_radialWeight {c : ℝ} (hc : 0 < c) :
    HasDistributionalLaplaceLowerBound 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (radialWeight c) (2 * c ^ 2) := by
  rw [hasDistributionalLaplaceLowerBound_iff]
  intro ψ hψ hψc hψ0
  have hvol : TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) = volume :=
    TauCeti.Manifold.riemannianVolume_euclideanSpace 3
  rw [hvol]
  have hψ_cont : Continuous ψ := hψ.continuous
  have hψ2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 ψ :=
    hψ.of_le (by simp)
  have hlap_cont : Continuous (TauCeti.Manifold.laplaceBeltrami
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hψ2
  have hlap_supp : HasCompactSupport (TauCeti.Manifold.laplaceBeltrami
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ) :=
    _root_.HasCompactSupport.laplaceBeltrami (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) hψc
  have hint_lhs : Integrable (fun x ↦ radialWeight c x *
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ x) volume :=
    ((radialWeight_continuous c).mul hlap_cont).integrable_of_hasCompactSupport
      hlap_supp.mul_left
  have hrhs_eq : (fun x ↦ (2 * c ^ 2 / radialWeight c x) * ψ x) =
      fun x ↦ (2 * c) * (‖x‖⁻¹ * ψ x) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, radialWeight]
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      dsimp [radialWeight]
      field_simp [hc.ne', hnx]
  have hint_rhs : Integrable (fun x ↦ (2 * c ^ 2 / radialWeight c x) * ψ x) volume := by
    rw [hrhs_eq]
    exact (integrable_inv_norm_mul hψ_cont hψc).const_mul (2 * c)
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_le_one : ∀ n : ℕ, ε n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let u : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n ↦ regRadial c (ε n)
  have hu_smooth : ∀ n, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 (u n) := fun n ↦
    contMDiff_iff_contDiff.mpr ((regRadial_contDiff c (hε_pos n)).of_le (by simp))
  have hibp : ∀ n, ∫ x, u n x *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ x ∂volume =
      ∫ x, TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (u n) x * ψ x
        ∂volume := by
    intro n
    have h := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) hψ2 hψc (hu_smooth n)
    rw [hvol] at h
    simpa [mul_comm] using h.symm
  have hLHS_lim : Tendsto (fun n ↦ ∫ x, u n x *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ x ∂volume)
      atTop (𝓝 (∫ x, radialWeight c x *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ c * Real.sqrt (‖x‖ ^ 2 + 1) *
        |TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ x|)
      ?_ ?_ ?_ ?_
    · intro n
      exact ((hu_smooth n).continuous.mul hlap_cont).aestronglyMeasurable
    · refine ((continuous_const.mul ((continuous_norm.pow 2).add continuous_const).sqrt).mul
        hlap_cont.abs).integrable_of_hasCompactSupport ?_
      exact hlap_supp.abs.mul_left
    · intro n
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hle : ‖x‖ ^ 2 + ε n ^ 2 ≤ ‖x‖ ^ 2 + 1 := by
        have h1 : ε n ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le_one n]
        linarith
      have hu_nonneg : 0 ≤ u n x := mul_nonneg hc.le (Real.sqrt_nonneg _)
      have hu_le : u n x ≤ c * Real.sqrt (‖x‖ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hc.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nonneg]
      exact mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hsq : Tendsto (fun n ↦ ‖x‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have hrt : Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖x‖) := by
        simpa [Real.sqrt_sq (norm_nonneg x)] using hsq.sqrt
      exact (tendsto_const_nhds.mul hrt).mul tendsto_const_nhds
  have hRHS_lim : Tendsto (fun n ↦ ∫ x,
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (u n) x * ψ x ∂volume)
      atTop (𝓝 (∫ x, (2 * c ^ 2 / radialWeight c x) * ψ x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (3 * c) * (‖x‖⁻¹ * ψ x)) ?_ ?_ ?_ ?_
    · intro n
      exact ((TauCeti.Manifold.continuous_laplaceBeltrami (hu_smooth n)).mul
        hψ_cont).aestronglyMeasurable
    · exact (integrable_inv_norm_mul hψ_cont hψc).const_mul (3 * c)
    · intro n
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_)
        (MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))
      by_contra hne
      apply hx
      rw [laplaceBeltrami_regRadial c (hε_pos n) x]
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hne
      set r := ‖x‖ ^ 2 + ε n ^ 2
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have hle_rt : ‖x‖ ≤ Real.sqrt r := by
        rw [← Real.sqrt_sq (norm_nonneg x)]
        exact Real.sqrt_le_sqrt (by dsimp [r]; linarith [sq_nonneg (ε n)])
      have hnonneg_lap : 0 ≤ c * (2 * ‖x‖ ^ 2 + 3 * ε n ^ 2) / (r * Real.sqrt r) := by
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnonneg_lap (hψ0 x))]
      have hbd1 : c * (2 * ‖x‖ ^ 2 + 3 * ε n ^ 2) / (r * Real.sqrt r) ≤
          (3 * c) * ‖x‖⁻¹ := by
        have hnum : 2 * ‖x‖ ^ 2 + 3 * ε n ^ 2 ≤ 3 * r := by dsimp [r]; linarith [sq_nonneg ‖x‖]
        calc c * (2 * ‖x‖ ^ 2 + 3 * ε n ^ 2) / (r * Real.sqrt r)
            ≤ c * (3 * r) / (r * Real.sqrt r) := by gcongr
          _ = 3 * c / Real.sqrt r := by field_simp [hr_pos.ne']
          _ ≤ 3 * c / ‖x‖ := by gcongr
          _ = (3 * c) * ‖x‖⁻¹ := by ring
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hbd1 (hψ0 x)
    · rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_)
        (MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))
      by_contra hne
      apply hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hne
      have hnum : Tendsto (fun n ↦ c * (2 * ‖x‖ ^ 2 + 3 * ε n ^ 2)) atTop
          (𝓝 (c * (2 * ‖x‖ ^ 2))) := by
        have h : Tendsto (fun n ↦ 2 * ‖x‖ ^ 2 + 3 * ε n ^ 2) atTop
            (𝓝 (2 * ‖x‖ ^ 2 + 3 * 0 ^ 2)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul (hε_lim.pow 2))
        simpa using tendsto_const_nhds.mul h
      have hden : Tendsto (fun n ↦ (‖x‖ ^ 2 + ε n ^ 2) * Real.sqrt (‖x‖ ^ 2 + ε n ^ 2)) atTop
          (𝓝 (‖x‖ ^ 2 * ‖x‖)) := by
        have hr : Tendsto (fun n ↦ ‖x‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
          simpa using tendsto_const_nhds.add (hε_lim.pow 2)
        have hrt : Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖x‖) := by
          simpa [Real.sqrt_sq (norm_nonneg x)] using hr.sqrt
        exact hr.mul hrt
      have hdiv := hnum.div hden (by positivity)
      have hval : c * (2 * ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖x‖) = 2 * c ^ 2 / radialWeight c x := by
        dsimp [radialWeight]
        field_simp [hc.ne', hnx.ne']
      rw [hval] at hdiv
      have hfun : (fun n ↦ TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (u n) x * ψ x) = fun n ↦
          (c * (2 * ‖x‖ ^ 2 + 3 * ε n ^ 2) /
            ((‖x‖ ^ 2 + ε n ^ 2) * Real.sqrt (‖x‖ ^ 2 + ε n ^ 2))) * ψ x := by
        funext n
        rw [laplaceBeltrami_regRadial c (hε_pos n) x]
      rw [hfun]
      exact hdiv.mul tendsto_const_nhds
  have hRHS_lim' : Tendsto (fun n ↦ ∫ x, u n x *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ x ∂volume)
      atTop (𝓝 (∫ x, (2 * c ^ 2 / radialWeight c x) * ψ x ∂volume)) := by
    simpa only [hibp] using hRHS_lim
  exact le_of_eq (tendsto_nhds_unique hRHS_lim' hLHS_lim)

/-! ### Non-vacuity witness -/

/-- All standing hypotheses of `Theorem1Stmt`–`Theorem3Stmt` are jointly satisfied on
`EuclideanSpace ℝ (Fin 3)` by `c = 2`, `C = 8`, `ρ(x) = 2 * ‖x‖`, and `a(x) = 1`. -/
theorem theorems1To3_nonvacuity :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SigmaCompactSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M)
      (_ : CompleteSpace M) (_ : Nonempty M) (_ : ConnectedSpace M) (_ : NoncompactSpace M),
      2 ≤ Module.finrank ℝ E ∧
      ∃ (ρ a : M → ℝ) (c C : ℝ),
        0 < c ∧
        1 < C ∧
        (∀ x, 0 ≤ ρ x) ∧
        (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) ∧
        HasDistributionalLaplaceLowerBound I ρ C ∧
        ContMDiff I 𝓘(ℝ) 1 a ∧
        (∀ x, 0 ≤ a x) ∧
        (∀ x, 0 ≤ inner ℝ
          (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I a x)) := by
  refine ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance,
    EuclideanSpace ℝ (Fin 3), inferInstance, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), inferInstance,
    EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [finrank_euclideanSpace_fin]
    norm_num
  · refine ⟨radialWeight 2, fun _ ↦ 1, 2, 8, by norm_num, by norm_num,
      radialWeight_nonneg (by norm_num), ae_le_norm_mgradient_radialWeight (by norm_num), ?_,
      contMDiff_const, fun _ ↦ zero_le_one, fun x ↦ ?_⟩
    · simpa [show (2 : ℝ) * 2 ^ 2 = 8 by norm_num] using
        hasDistributionalLaplaceLowerBound_radialWeight (c := 2) (by norm_num)
    · simp [TauCeti.Manifold.mgradient_const]

/-! ### Counterexample bump function on `ℝ³` -/

private def centerVec : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)

private theorem norm_centerVec : ‖centerVec‖ = 2 := by
  simp [centerVec, norm_smul, PiLp.norm_single]

private def testBump : ContDiffBump centerVec where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem norm_ge_of_mem_tsupport_testBump {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ tsupport testBump) : 3 / 2 ≤ ‖x‖ := by
  rw [testBump.tsupport_eq, Metric.mem_closedBall, dist_comm, dist_eq_norm] at hx
  have htri : ‖centerVec‖ - ‖x‖ ≤ ‖centerVec - x‖ := norm_sub_norm_le centerVec x
  rw [norm_centerVec] at htri
  dsimp [testBump] at hx
  linarith

private theorem tsupport_testBump_subset_radialWeight_ne_zero {c : ℝ} (hc : 0 < c) :
    tsupport testBump ⊆ {x : EuclideanSpace ℝ (Fin 3) | radialWeight c x ≠ 0} := by
  intro x hx
  have hnorm := norm_ge_of_mem_tsupport_testBump hx
  dsimp [radialWeight]
  positivity

private theorem mgradient_testBump_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ tsupport testBump) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x = 0 := by
  have hev : (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hgrad : gradient (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
    simp [gradient, hev.fderiv_eq]
  rw [TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl
    (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) x, hgrad]
  rfl

private theorem integrable_testBump_sq :
    Integrable (fun x ↦ |testBump x| ^ 2) volume := by
  have hc : Continuous (fun x ↦ |testBump x| ^ 2) := testBump.continuous.abs.pow 2
  refine hc.integrable_of_hasCompactSupport ?_
  exact testBump.hasCompactSupport.comp_left (g := fun t : ℝ ↦ |t| ^ 2) (by simp)

private theorem integral_testBump_sq_pos :
    0 < ∫ x, |testBump x| ^ 2 ∂volume := by
  refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    (testBump.continuous.abs.pow 2) integrable_testBump_sq (fun x ↦ sq_nonneg _)
    (x := centerVec) ?_
  have h1 : testBump centerVec = 1 :=
    testBump.one_of_mem_closedBall (Metric.mem_closedBall_self testBump.rIn_pos.le)
  simp [h1]

private theorem integrable_norm_mul_testBump_sq :
    Integrable (fun x ↦ ‖x‖ * |testBump x| ^ 2) volume := by
  have hc : Continuous (fun x ↦ ‖x‖ * |testBump x| ^ 2) :=
    continuous_norm.mul (testBump.continuous.abs.pow 2)
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact testBump.hasCompactSupport.isCompact ?_
  intro x hx
  by_contra hnot
  apply hx
  dsimp only
  rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero, sq_eq_zero_iff.mpr rfl, mul_zero]

private theorem integral_norm_mul_testBump_sq_pos :
    0 < ∫ x, ‖x‖ * |testBump x| ^ 2 ∂volume := by
  refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    (continuous_norm.mul (testBump.continuous.abs.pow 2))
    integrable_norm_mul_testBump_sq (fun x ↦ mul_nonneg (norm_nonneg x) (sq_nonneg _))
    (x := centerVec) ?_
  have h1 : testBump centerVec = 1 :=
    testBump.one_of_mem_closedBall (Metric.mem_closedBall_self testBump.rIn_pos.le)
  rw [h1, abs_one, one_pow, mul_one, norm_centerVec]
  norm_num

private theorem inner_mgradient_radialWeight_testBump_eq (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x) =
      c * ‖x‖⁻¹ * inner ℝ x (gradient (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport testBump := by
      intro hmem
      have := norm_ge_of_mem_tsupport_testBump hmem
      norm_num at this
    rw [mgradient_testBump_eq_zero_of_notMem h0, inner_zero_right]
    simp
  · rw [mgradient_radialWeight_of_ne c hx,
      TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl
        (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) x]
    change inner ℝ ((c * ‖x‖⁻¹) • x)
        (gradient (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) x) = _
    rw [inner_smul_left, RCLike.conj_to_real]

private theorem continuous_inner_mgradient_radialWeight_testBump (c : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)) := by
  rw [show (fun x ↦ inner ℝ
      (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)) =
      fun x ↦ c * ‖x‖⁻¹ * inner ℝ x
        (gradient (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) x) from
      funext (inner_mgradient_radialWeight_testBump_eq c)]
  have hgrad_cont : Continuous (gradient (testBump : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    ((testBump.contDiff (n := (2 : ℕ∞))).gradient_right (m := 1) (by norm_num)).continuous
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        c * ‖y‖⁻¹ * inner ℝ y (gradient (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) y)) =ᶠ[𝓝 0]
        0 := by
      filter_upwards [hball] with y hy
      have hy_not : y ∉ tsupport testBump := by
        intro hmem
        have := norm_ge_of_mem_tsupport_testBump hmem
        rw [Metric.mem_ball, dist_zero_right] at hy
        linarith
      have hfy : (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 y] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hy_not
      simp [gradient, hfy.fderiv_eq]
    exact continuousAt_const.congr hev.symm
  · exact ((continuousAt_const.mul
      (ContinuousAt.inv₀ continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx))).mul
      (continuousAt_id.inner hgrad_cont.continuousAt))

private theorem hasCompactSupport_inner_mgradient_radialWeight_testBump (c : ℝ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)) := by
  refine HasCompactSupport.of_support_subset_isCompact testBump.hasCompactSupport.isCompact ?_
  intro x hx
  by_contra hnot
  apply hx
  dsimp only
  rw [mgradient_testBump_eq_zero_of_notMem hnot, inner_zero_right]

private theorem abs_inner_mgradient_radialWeight_testBump_le {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin 3)) :
    |inner ℝ
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ≤
      c * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport testBump := by
      intro hmem
      have := norm_ge_of_mem_tsupport_testBump hmem
      norm_num at this
    rw [mgradient_testBump_eq_zero_of_notMem h0, inner_zero_right, norm_zero, mul_zero, abs_zero]
  · calc |inner ℝ
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)|
        ≤ ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x‖ *
            ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ :=
          abs_real_inner_le_norm _ _
      _ = c * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ := by
          rw [norm_mgradient_radialWeight_of_ne hc hx]

private theorem integrable_norm_sq_mul_mgradient_testBump_sq (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖ ^ k * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ ^ 2)
      volume := by
  have htest1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 1
      (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    contMDiff_iff_contDiff.mpr ((testBump.contDiff (n := (⊤ : ℕ∞))).of_le (by simp))
  have hcont_mgrad : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖) :=
    TauCeti.Manifold.continuous_norm_mgradient htest1
  have hsupp_mgrad : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖ ^ k * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact testBump.hasCompactSupport.isCompact ?_
    intro x hx
    by_contra hnot
    apply hx
    dsimp only
    rw [mgradient_testBump_eq_zero_of_notMem hnot, norm_zero]
    norm_num
  exact ((continuous_norm.pow k).mul (hcont_mgrad.pow 2)).integrable_of_hasCompactSupport
    hsupp_mgrad

private theorem integral_pow_mul_inner_mgradient_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ∫ x, (c * ‖x‖) ^ k *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ 2 ∂volume ≤
      c ^ (k + 2) * ∫ x, ‖x‖ ^ k *
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ ^ 2 ∂volume := by
  have hsupp_lhs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (c * ‖x‖) ^ k *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact testBump.hasCompactSupport.isCompact ?_
    intro x hx
    by_contra hnot
    apply hx
    dsimp only
    rw [mgradient_testBump_eq_zero_of_notMem hnot, inner_zero_right, abs_zero]
    norm_num
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (c * ‖x‖) ^ k *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ 2)
      volume :=
    (((continuous_const.mul continuous_norm).pow k).mul
      ((continuous_inner_mgradient_radialWeight_testBump c).abs.pow
        2)).integrable_of_hasCompactSupport hsupp_lhs
  rw [← integral_const_mul]
  refine integral_mono hint_lhs ((integrable_norm_sq_mul_mgradient_testBump_sq k).const_mul _)
    fun x ↦ ?_
  have hab := abs_inner_mgradient_radialWeight_testBump_le hc x
  have hsq : |inner ℝ
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ 2 ≤
      (c * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hab 2
  calc (c * ‖x‖) ^ k *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ 2
      ≤ (c * ‖x‖) ^ k *
          (c * ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (pow_nonneg (mul_nonneg hc (norm_nonneg _)) k)
    _ = c ^ (k + 2) * (‖x‖ ^ k *
          ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ ^ 2) := by
        ring

/-! ### Refutations of Theorems 1, 2, and 3 -/

private def bumpNormSqIntegral (k : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ k *
    ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x‖ ^ 2 ∂volume

private theorem contMDiff_testBump_infty :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (testBump : EuclideanSpace ℝ (Fin 3) → ℝ) :=
  contMDiff_iff_contDiff.mpr (by simpa using testBump.contDiff (n := (⊤ : ℕ∞)))

private theorem riemannianVolume_fin3 :
    TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) =
      volume :=
  TauCeti.Manifold.riemannianVolume_euclideanSpace 3

private theorem integral_radialWeight_rpow_mul_inner_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ∫ x, (radialWeight c x) ^ (k : ℝ) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume ≤
      c ^ (k + 2) * bumpNormSqIntegral k := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (radialWeight c x) ^ (k : ℝ) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)) =
      fun x ↦ (c * ‖x‖) ^ k *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ 2 := by
    funext x
    rw [Real.rpow_natCast, Real.rpow_two]
    rfl
  rw [heq]
  exact integral_pow_mul_inner_mgradient_le hc k

private theorem integral_one_mul_radialWeight_two_le {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, (1 : ℝ) * (radialWeight c x) ^ ((0 : ℝ) + 2) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume ≤
      c ^ 4 * bumpNormSqIntegral 2 := by
  have heq : ∫ x, (1 : ℝ) * (radialWeight c x) ^ ((0 : ℝ) + 2) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume =
      ∫ x, (radialWeight c x) ^ ((2 : ℕ) : ℝ) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  rw [heq]
  simpa using integral_radialWeight_rpow_mul_inner_le hc 2

private theorem integral_radialWeight_two_le {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, (radialWeight c x) ^ ((0 : ℝ) + 2) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume ≤
      c ^ 4 * bumpNormSqIntegral 2 := by
  have heq : ∫ x, (radialWeight c x) ^ ((0 : ℝ) + 2) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume =
      ∫ x, (radialWeight c x) ^ ((2 : ℕ) : ℝ) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp
  rw [heq]
  simpa using integral_radialWeight_rpow_mul_inner_le hc 2

private theorem integral_radialWeight_three_le {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, (radialWeight c x) ^ ((0 : ℝ) + 1 + 2) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume ≤
      c ^ 5 * bumpNormSqIntegral 3 := by
  have heq : ∫ x, (radialWeight c x) ^ ((0 : ℝ) + 1 + 2) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume =
      ∫ x, (radialWeight c x) ^ ((3 : ℕ) : ℝ) *
        |inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) testBump x)| ^ (2 : ℝ)
        ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (0 : ℝ) + 1 + 2 = ((3 : ℕ) : ℝ) by norm_num]
  rw [heq]
  simpa using integral_radialWeight_rpow_mul_inner_le hc 3

private theorem false_of_scaling_ineq {I : ℝ} (hI : 0 < I) (J : ℝ) (m : ℕ)
    (hineq : ∀ c : ℝ, 2 ≤ c →
      ((2 * c ^ 2 + 0 + 1) / 2 * c) ^ (2 : ℝ) * (c ^ m * I) ≤ c ^ (m + 4) * J) :
    False := by
  obtain ⟨c, hc2, hc_gt⟩ : ∃ c : ℝ, 2 ≤ c ∧ J / I < c :=
    ⟨max 2 (J / I + 1), le_max_left _ _, lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩
  have hc_pos : 0 < c := by linarith
  have hle := hineq c hc2
  have hlhs : c ^ (m + 6) * I ≤ ((2 * c ^ 2 + 0 + 1) / 2 * c) ^ (2 : ℝ) * (c ^ m * I) := by
    have hbase : c ^ 3 ≤ (2 * c ^ 2 + 0 + 1) / 2 * c := by nlinarith
    have hpow : (c ^ 3) ^ 2 ≤ ((2 * c ^ 2 + 0 + 1) / 2 * c) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    rw [Real.rpow_two]
    calc c ^ (m + 6) * I = (c ^ 3) ^ 2 * (c ^ m * I) := by ring
      _ ≤ ((2 * c ^ 2 + 0 + 1) / 2 * c) ^ 2 * (c ^ m * I) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg (pow_nonneg hc_pos.le m) hI.le)
  have hJ_lt : J < c ^ 2 * I := (div_lt_iff₀ hI).mp (lt_of_lt_of_le hc_gt (by nlinarith))
  have hstrict : c ^ (m + 4) * J < c ^ (m + 6) * I := by
    calc c ^ (m + 4) * J < c ^ (m + 4) * (c ^ 2 * I) :=
          mul_lt_mul_of_pos_left hJ_lt (pow_pos hc_pos (m + 4))
      _ = c ^ (m + 6) * I := by ring
  linarith

/-- Refutation of `Theorem1Stmt`: taking `M = ℝ³`, `ρ(x) = c ‖x‖`, `C = 2 c²`, `a = 1`, `α = 0`,
`p = 2`, and a fixed compactly supported bump function supported away from the origin makes the
claimed left-hand side grow as `c⁶` while the right-hand side grows only as `c⁴`. -/
theorem theorem1_disproof : ¬ Theorem1Stmt := by
  intro h1
  rw [theorem1Stmt_iff] at h1
  refine false_of_scaling_ineq integral_testBump_sq_pos (bumpNormSqIntegral 2) 0 fun c hc2 ↦ ?_
  have hc_pos : 0 < c := by linarith
  have hC1 : 1 < 2 * c ^ 2 := by nlinarith
  have hineq := h1 (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (radialWeight c) (fun _ ↦ 1) c (2 * c ^ 2) hc_pos hC1 (radialWeight_nonneg hc_pos.le)
    (ae_le_norm_mgradient_radialWeight hc_pos.le)
    (hasDistributionalLaplaceLowerBound_radialWeight hc_pos)
    contMDiff_const (fun _ ↦ zero_le_one)
    (fun x ↦ by simp [TauCeti.Manifold.mgradient_const])
    0 2 (by norm_num) (by positivity)
    testBump contMDiff_testBump_infty testBump.hasCompactSupport
    (tsupport_testBump_subset_radialWeight_ne_zero hc_pos)
  rw [riemannianVolume_fin3] at hineq
  have hsecond : ∫ x, (radialWeight c x) ^ ((0 : ℝ) + 1) * |testBump x| ^ (2 : ℝ) *
      inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun _ ↦ (1 : ℝ)) x)
      ∂volume = 0 := by
    simp [TauCeti.Manifold.mgradient_const]
  have hfirst : ∫ x, (1 : ℝ) * (radialWeight c x) ^ (0 : ℝ) * |testBump x| ^ (2 : ℝ) ∂volume =
      ∫ x, |testBump x| ^ 2 ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_zero, Real.rpow_two, one_mul, one_mul]
  rw [hfirst, hsecond, mul_zero, add_zero] at hineq
  simpa using hineq.trans (integral_one_mul_radialWeight_two_le hc_pos.le)

/-- Refutation of `Theorem2Stmt`: specializing `Theorem2Stmt` on `ℝ³` with `ρ(x) = c ‖x‖`,
`C = 2 c²`, `a₀ = 1`, `α = 0`, `p = 2`, and `testBump` yields the same `c⁶` vs `c⁴`
contradiction. -/
theorem theorem2_disproof : ¬ Theorem2Stmt := by
  intro h2
  rw [theorem2Stmt_iff] at h2
  refine false_of_scaling_ineq integral_testBump_sq_pos (bumpNormSqIntegral 2) 0 fun c hc2 ↦ ?_
  have hc_pos : 0 < c := by linarith
  have hC1 : 1 < 2 * c ^ 2 := by nlinarith
  have hineq := h2 (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (radialWeight c) 1 c (2 * c ^ 2) hc_pos hC1 zero_le_one (radialWeight_nonneg hc_pos.le)
    (ae_le_norm_mgradient_radialWeight hc_pos.le)
    (hasDistributionalLaplaceLowerBound_radialWeight hc_pos)
    0 2 (by norm_num) (by positivity)
    testBump contMDiff_testBump_infty testBump.hasCompactSupport
    (tsupport_testBump_subset_radialWeight_ne_zero hc_pos)
  rw [riemannianVolume_fin3] at hineq
  have hfirst : ∫ x, (radialWeight c x) ^ (0 : ℝ) * |testBump x| ^ (2 : ℝ) ∂volume =
      ∫ x, |testBump x| ^ 2 ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_zero, Real.rpow_two, one_mul]
  rw [hfirst] at hineq
  simpa using hineq.trans (integral_radialWeight_two_le hc_pos.le)

/-- Refutation of `Theorem3Stmt`: specializing `Theorem3Stmt` on `ℝ³` with `ρ(x) = c ‖x‖`,
`C = 2 c²`, `β = 1`, `α = 0`, `p = 2`, and `testBump` makes the left-hand side grow at least as
`c⁷` while the right-hand side grows at most as `c⁵`. -/
theorem theorem3_disproof : ¬ Theorem3Stmt := by
  intro h3
  rw [theorem3Stmt_iff] at h3
  refine false_of_scaling_ineq integral_norm_mul_testBump_sq_pos (bumpNormSqIntegral 3) 1
    fun c hc2 ↦ ?_
  have hc_pos : 0 < c := by linarith
  have hC1 : 1 < 2 * c ^ 2 := by nlinarith
  have hineq := h3 (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (radialWeight c) c (2 * c ^ 2) 1 hc_pos hC1 zero_le_one (radialWeight_nonneg hc_pos.le)
    (ae_le_norm_mgradient_radialWeight hc_pos.le)
    (hasDistributionalLaplaceLowerBound_radialWeight hc_pos)
    (fun x ↦ by
      have hr : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (radialWeight c y) ^ (1 : ℝ)) =
          radialWeight c := by funext y; exact Real.rpow_one _
      rw [hr]
      exact real_inner_self_nonneg)
    0 2 (by norm_num) (by positivity)
    testBump contMDiff_testBump_infty testBump.hasCompactSupport
    (tsupport_testBump_subset_radialWeight_ne_zero hc_pos)
  rw [riemannianVolume_fin3] at hineq
  have hfirst : ∫ x, (radialWeight c x) ^ ((0 : ℝ) + 1) * |testBump x| ^ (2 : ℝ) ∂volume =
      c * ∫ x, ‖x‖ * |testBump x| ^ 2 ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [zero_add, Real.rpow_one, Real.rpow_two]
    dsimp [radialWeight]
    ring
  have hsecond_nonneg : 0 ≤ ((2 * c ^ 2 + 0 + 1) / 2 * c) ^ ((2 : ℝ) - 1) * 1 *
      ∫ x, (radialWeight c x) ^ ((0 : ℝ) + 1) * |testBump x| ^ (2 : ℝ) *
        ‖TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (radialWeight c) x‖ ^ 2
        ∂volume := by
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) zero_le_one) ?_
    refine integral_nonneg fun x ↦ ?_
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (radialWeight_nonneg hc_pos.le x) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (sq_nonneg _)
  have hrhs_le := integral_radialWeight_three_le hc_pos.le
  rw [hfirst] at hineq
  calc ((2 * c ^ 2 + 0 + 1) / 2 * c) ^ (2 : ℝ) *
        (c ^ 1 * ∫ x, ‖x‖ * |testBump x| ^ 2 ∂volume)
      = ((2 * c ^ 2 + 0 + 1) / 2 * c) ^ (2 : ℝ) *
          (c * ∫ x, ‖x‖ * |testBump x| ^ 2 ∂volume) := by ring
    _ ≤ c ^ 5 * bumpNormSqIntegral 3 := by
        exact le_trans (le_add_of_nonneg_right hsecond_nonneg) (hineq.trans hrhs_le)
    _ = c ^ (1 + 4) * bumpNormSqIntegral 3 := by ring

end Papers.arxiv_2411_07260
