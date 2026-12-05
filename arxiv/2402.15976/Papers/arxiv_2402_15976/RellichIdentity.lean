module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15976.GaussGreenBall

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Exterior Far-Field Energy Decay and Cartesian Rellich Multiplier Identities

This module establishes the far-field spherical energy decay implied by the outgoing Sommerfeld
radiation condition for exterior Helmholtz solutions with homogeneous Dirichlet boundary values on
$\partial B_R$, together with the Cartesian divergence and spherical flux identities for the
radial Rellich multiplier vector field in $\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2402_15976.tendsto_sphere_energy_zero_of_exterior_zero`: outgoing exterior
  Helmholtz solutions vanishing on $\partial B_R$ satisfy
  $\lim_{\rho \to +\infty} \int_{\partial B_\rho}
    (\|\partial_r v\|^2 + k^2 \|v\|^2)\,d\mathcal{H}^{n-1} = 0$.
* `Papers.arxiv_2402_15976.rellichField`: Cartesian Rellich multiplier vector field for real
  scalar Helmholtz solutions outside $B_R$.
* `Papers.arxiv_2402_15976.coordDivergence_rellichField` and
  `Papers.arxiv_2402_15976.flux_rellichField_eq`: exact divergence and radial normal flux
  identities for `rellichField`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* `\label{u2}` and exterior Dirichlet-to-Neumann infrastructure (`main.tex:131-146`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal Real Topology

/-! ### Sphere Surface Measure Positivity and Integrability Helpers -/

private lemma isFiniteMeasure_restrict_sphere {n : ℕ} {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.sphere 0 r)) := by
  let E := EuclideanSpace ℝ (Fin n)
  refine ⟨?_⟩
  have hdim : n - 1 = Module.finrank ℝ E - 1 := by rw [finrank_euclideanSpace_fin]
  rw [Measure.restrict_apply_univ, hdim, TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hr,
    finrank_euclideanSpace_fin]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-- Every continuous real-valued function on $\partial B_r \subset \mathbb{R}^n$ ($r > 0$) is
integrable with respect to $(n-1)$-dimensional Euclidean Hausdorff measure. -/
theorem integrableOn_sphere_of_continuousOn {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Metric.sphere 0 r)) :
    IntegrableOn g (Metric.sphere 0 r) μHE[n - 1] := by
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure ((μHE[n - 1] : Measure E).restrict (Metric.sphere 0 r)) :=
    isFiniteMeasure_restrict_sphere hr
  have hcomp : IsCompact (Metric.sphere (0 : E) r) :=
    (isCompact_closedBall (0 : E) r).of_isClosed_subset Metric.isClosed_sphere
      Metric.sphere_subset_closedBall
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hg.norm
  have hmeas : AEStronglyMeasurable g
      ((μHE[n - 1] : Measure E).restrict (Metric.sphere 0 r)) :=
    hg.aestronglyMeasurable Metric.isClosed_sphere.measurableSet
  exact Integrable.of_bound hmeas B
    ((ae_restrict_mem Metric.isClosed_sphere.measurableSet).mono fun x hx ↦ hB ⟨x, hx, rfl⟩)

private lemma isOpenPosMeasure_toSphere_volume (n : ℕ) [NeZero n] :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).IsOpenPosMeasure := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    have hn : 0 < n := NeZero.pos n
    exact ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have := congrArg (fun v : E ↦ v ⟨0, hn⟩) h
      simp at this⟩
  refine ⟨fun U hU hne ↦ ?_⟩
  rcases hne with ⟨x, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hpos_b : (0 : ℝ≥0∞) < Measure.toSphereBallBound (Module.finrank ℝ E) ε := by
    exact_mod_cast Measure.toSphereBallBound_pos (Module.finrank ℝ E) ε
  have hpos_v : (0 : ℝ≥0∞) < volume (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hpos : (0 : ℝ≥0∞) <
      Measure.toSphereBallBound (Module.finrank ℝ E) ε * volume (Metric.ball (0 : E) 1) :=
    ENNReal.mul_pos hpos_b.ne' hpos_v.ne'
  have hle : Measure.toSphereBallBound (Module.finrank ℝ E) ε * volume (Metric.ball (0 : E) 1) ≤
      (volume : Measure E).toSphere U :=
    (Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball volume hε x).trans
      (measure_mono hball)
  exact (hpos.trans_le hle).ne'

/-- Rescaling identity relating $(n-1)$-dimensional Hausdorff surface integrals on $\partial B_r$
($r > 0$) to `volume.toSphere` integrals on the unit sphere $\mathbb{S}^{n-1}$. -/
theorem setIntegral_sphere_eq_toSphere {n : ℕ} {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂μHE[n - 1] =
      r ^ (n - 1) *
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (r • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : n - 1 = Module.finrank ℝ E - 1 := by rw [finrank_euclideanSpace_fin]
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) (0 : E) hr g,
    smul_eq_mul]
  congr 1
  simp only [zero_add]
  change ∫ u, g (r • u) ∂((μHE[n - 1] : Measure E).restrict (Metric.sphere 0 1)) = _
  rw [hdim, TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).integral_map]

/-- Any continuous nonnegative function on $\partial B_r \subset \mathbb{R}^n$ ($n \ge 1$, $r > 0$)
whose $(n-1)$-dimensional Hausdorff surface integral vanishes is identically zero on
$\partial B_r$. -/
theorem eq_zero_on_sphere_of_nonneg_of_setIntegral_eq_zero {n : ℕ} [NeZero n]
    {r : ℝ} (hr : 0 < r) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g (Metric.sphere 0 r))
    (hg_nonneg : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ g x)
    (hg_int : ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, g x ∂μHE[n - 1] = 0) :
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, g x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := (volume : Measure E).toSphere
  have : σ.IsOpenPosMeasure := isOpenPosMeasure_toSphere_volume n
  rw [setIntegral_sphere_eq_toSphere hr g] at hg_int
  have hpow_ne : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  have hint0 : ∫ θ : Metric.sphere (0 : E) 1, g (r • (θ : E)) ∂σ = 0 :=
    (mul_eq_zero.mp hg_int).resolve_left hpow_ne
  let G : Metric.sphere (0 : E) 1 → ℝ := fun θ ↦ g (r • (θ : E))
  have hG_mem : ∀ θ : Metric.sphere (0 : E) 1, r • (θ : E) ∈ Metric.sphere (0 : E) r := by
    intro θ
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  have hG_cont : Continuous G :=
    hg_cont.comp_continuous ((continuous_const_smul r).comp continuous_subtype_val) hG_mem
  have hG_int : Integrable G σ := by
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hG_cont.norm.continuousOn
    exact Integrable.of_bound hG_cont.aestronglyMeasurable B
      (ae_of_all _ fun θ ↦ hB ⟨θ, trivial, rfl⟩)
  have hG_nonneg : 0 ≤ᵐ[σ] G := ae_of_all _ fun θ ↦ hg_nonneg (r • (θ : E)) (hG_mem θ)
  have hG_ae : G =ᵐ[σ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hG_nonneg hG_int).mp hint0
  have hG_zero : ∀ θ : Metric.sphere (0 : E) 1, G θ = 0 := by
    intro θ
    by_contra hne
    have hopen : IsOpen {θ' : Metric.sphere (0 : E) 1 | G θ' ≠ 0} :=
      isOpen_ne_fun hG_cont continuous_const
    have hpos : 0 < σ {θ' : Metric.sphere (0 : E) 1 | G θ' ≠ 0} :=
      hopen.measure_pos σ ⟨θ, hne⟩
    have hzero : σ {θ' : Metric.sphere (0 : E) 1 | G θ' ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hG_ae
    exact hpos.ne' hzero
  intro x hx
  have hx1 : r⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mem_sphere_zero_iff_norm.mp hx, inv_mul_cancel₀ hr.ne']
  have hθ := hG_zero ⟨r⁻¹ • x, hx1⟩
  simpa [G, smul_smul, mul_inv_cancel₀ hr.ne'] using hθ

/-! ### Local Laplacian Coordinate Expansion -/

/-- Pointwise coordinate second-derivative formula for the complex Laplacian at a $C^2$ point. -/
theorem laplacian_eq_sum_coord_second_at {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffAt ℝ 2 v x) :
    Δ v x = ∑ j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j 1 :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ j
  rw [hb, iteratedFDeriv_two_apply]
  let eval_j : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1))
      (eval_j.comp (fderiv ℝ (fderiv ℝ v) x)) x :=
    eval_j.hasFDerivAt.comp x hd.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- Pointwise coordinate second-derivative formula for the real Laplacian at a $C^2$ point. -/
theorem laplacian_real_eq_sum_coord_second_at {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = ∑ j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j 1 :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ j
  rw [hb, iteratedFDeriv_two_apply]
  let eval_j : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1))
      (eval_j.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    eval_j.hasFDerivAt.comp x hd.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-! ### Far-Field Boundary Energy Decay from Sommerfeld Radiation -/

private lemma sphere_wronskian_eq_zero_of_exterior_zero {n : ℕ} [NeZero n]
    {R k ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    {v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : IsExteriorHelmholtzSolution R k 0 v) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ,
      (starRingEnd ℂ (v x) * radialDeriv v x).im ∂μHE[n - 1] = 0 := by
  rcases isExteriorHelmholtzSolution_iff.mp hv with ⟨hv_c2, hv_pde, hv_bd, -⟩
  let E := EuclideanSpace ℝ (Fin n)
  let ej : Fin n → E := fun j ↦ EuclideanSpace.single j 1
  let P : E → E := fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦
    (starRingEnd ℂ (v x) * fderiv ℝ v x (ej j)).im
  have hP_c1 : ∀ x ∉ Metric.ball (0 : E) R, ContDiffAt ℝ 1 P x := by
    intro x hx
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mpr fun j ↦ ?_)
    let eval_j : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (ej j)
    have hconj : ContDiffAt ℝ 1 (fun y ↦ starRingEnd ℂ (v y)) x :=
      Complex.conjCLE.contDiff.contDiffAt.comp x ((hv_c2 x hx).of_le one_le_two)
    have hdv : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ v y (ej j)) x :=
      eval_j.contDiff.contDiffAt.comp x ((hv_c2 x hx).fderiv_right (by norm_num))
    exact Complex.imCLM.contDiff.contDiffAt.comp x (hconj.mul hdv)
  have hgg := (gaussGreen_annulus hR hRρ hP_c1).2
  have hdiv0 : ∀ x ∈ Metric.ball (0 : E) ρ \ Metric.closedBall (0 : E) R,
      coordDivergence P x = 0 := by
    intro x hx
    have hxcb : x ∉ Metric.closedBall (0 : E) R := hx.2
    have hxb : x ∉ Metric.ball (0 : E) R := fun h ↦ hxcb (Metric.ball_subset_closedBall h)
    have hvx := hv_c2 x hxb
    rw [coordDivergence_apply]
    have hterm : ∀ j : Fin n,
        fderiv ℝ (fun y ↦ P y j) x (ej j) =
          (starRingEnd ℂ (v x) *
            fderiv ℝ (fun y ↦ fderiv ℝ v y (ej j)) x (ej j)).im := by
      intro j
      let eval_j : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (ej j)
      have h1 : HasFDerivAt (fun y ↦ starRingEnd ℂ (v y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x (hvx.differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ fderiv ℝ v y (ej j))
          (fderiv ℝ (fun y ↦ fderiv ℝ v y (ej j)) x) x :=
        ((eval_j.contDiff.contDiffAt.comp x (hvx.fderiv_right (by norm_num))).differentiableAt
          one_ne_zero).hasFDerivAt
      have hmul := h1.fun_mul h2
      have him := (Complex.imCLM.hasFDerivAt.comp x hmul).fderiv
      have hpj : (fun y : E ↦ P y j) =
          (⇑Complex.imCLM ∘ fun y ↦ starRingEnd ℂ (v y) * fderiv ℝ v y (ej j)) := rfl
      rw [hpj, him]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
        Complex.imCLM_apply, Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe, Complex.add_im]
      have hself : (fderiv ℝ v x (ej j) * starRingEnd ℂ (fderiv ℝ v x (ej j))).im = 0 := by
        rw [Complex.mul_conj, Complex.ofReal_im]
      rw [hself, add_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    rw [← Complex.im_sum, ← Finset.mul_sum, ← laplacian_eq_sum_coord_second_at hvx]
    have hpde : Δ v x = -((k : ℂ) ^ 2) * v x := by linear_combination hv_pde x hxcb
    rw [hpde]
    have hreal : (starRingEnd ℂ (v x) * (-((k : ℂ) ^ 2) * v x)).im = 0 := by
      have heq : starRingEnd ℂ (v x) * (-((k : ℂ) ^ 2) * v x) =
          -((k ^ 2 * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
        calc
          starRingEnd ℂ (v x) * (-((k : ℂ) ^ 2) * v x) =
              -((k : ℂ) ^ 2 * (v x * starRingEnd ℂ (v x))) := by ring
          _ = -((k ^ 2 * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
              push_cast; ring
      rw [heq, Complex.neg_im, Complex.ofReal_im, neg_zero]
    exact hreal
  have hint_vol : ∫ x in Metric.ball (0 : E) ρ \ Metric.closedBall (0 : E) R,
      coordDivergence P x = 0 := by
    rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) hdiv0,
      integral_zero]
  have hflux : ∀ x : E,
      ⟪P x, ‖x‖⁻¹ • x⟫_ℝ = (starRingEnd ℂ (v x) * radialDeriv v x).im := by
    intro x
    have hexp_vec : ∀ w : E, w = ∑ j : Fin n, w j • ej j := fun w ↦ by
      have h := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w).symm
      simpa [ej, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
    have hrd : radialDeriv v x = ∑ j : Fin n, ((‖x‖⁻¹ • x) j : ℂ) * fderiv ℝ v x (ej j) := by
      conv_lhs => rw [radialDeriv_apply, hexp_vec (‖x‖⁻¹ • x), map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, Complex.real_smul]
    rw [PiLp.inner_apply, hrd, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hPj : P x j = (starRingEnd ℂ (v x) * fderiv ℝ v x (ej j)).im := rfl
    rw [RCLike.inner_apply, conj_trivial, hPj]
    have hmul : starRingEnd ℂ (v x) * (((‖x‖⁻¹ • x) j : ℂ) * fderiv ℝ v x (ej j)) =
        ((‖x‖⁻¹ • x) j : ℂ) * (starRingEnd ℂ (v x) * fderiv ℝ v x (ej j)) := by ring
    rw [hmul, Complex.im_ofReal_mul]
  have hbd_R : ∫ x in Metric.sphere (0 : E) R, ⟪P x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] = 0 := by
    have h0 : ∀ x ∈ Metric.sphere (0 : E) R, ⟪P x, ‖x‖⁻¹ • x⟫_ℝ = 0 := by
      intro x hx
      rw [hflux x, hv_bd x hx]
      simp
    rw [setIntegral_congr_fun Metric.isClosed_sphere.measurableSet h0, integral_zero]
  simp_rw [← hflux]
  linarith [hgg, hint_vol, hbd_R]

/-- For any outgoing exterior Helmholtz solution $v$ outside $B_R$ ($n \ge 1$, $R > 0$) with
homogeneous boundary trace $v = 0$ on $\partial B_R$, the spherical boundary energy
$\int_{\partial B_\rho} (\|\partial_r v\|^2 + k^2 \|v\|^2)\,d\mathcal{H}^{n-1}$ tends to $0$ as
$\rho \to +\infty$. -/
theorem tendsto_sphere_energy_zero_of_exterior_zero {n : ℕ} [NeZero n]
    {R k : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : IsExteriorHelmholtzSolution R k 0 v) :
    Tendsto (fun ρ : ℝ ↦ ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ,
      (‖radialDeriv v x‖ ^ 2 + k ^ 2 * ‖v x‖ ^ 2) ∂μHE[n - 1]) atTop (𝓝 0) := by
  rcases isExteriorHelmholtzSolution_iff.mp hv with ⟨hv_c2, -, -, hv_rad⟩
  let E := EuclideanSpace ℝ (Fin n)
  let c_area : ℝ := (n : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal
  have hc_area_nonneg : 0 ≤ c_area := mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := Real.sqrt (ε / (c_area + 1))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by linarith))
  have hrad_mem : {x : E |
      ‖x‖ ^ (((n : ℝ) - 1) / 2) * ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ < δ} ∈
      cocompact E := by
    have h := (Metric.tendsto_nhds.mp (satisfiesSommerfeldRadiation_iff.mp hv_rad)) δ hδ
    refine h.mono fun x hx ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (norm_nonneg _))] at hx
    exact hx
  rw [Filter.mem_cocompact] at hrad_mem
  rcases hrad_mem with ⟨K, hK_comp, hK_sub⟩
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
  refine ⟨max (R + 1) (max (R₀ + 1) 1), fun ρ hρ ↦ ?_⟩
  have hRρ : R < ρ := by linarith [le_max_left (R + 1) (max (R₀ + 1) 1)]
  have hR₀ρ : R₀ < ρ := by
    have h1 : max (R₀ + 1) 1 ≤ ρ := (le_max_right (R + 1) (max (R₀ + 1) 1)).trans hρ
    linarith [le_max_left (R₀ + 1) 1]
  have hρ_pos : 0 < ρ := by linarith
  have halg : ∀ x : E,
      ‖radialDeriv v x‖ ^ 2 + k ^ 2 * ‖v x‖ ^ 2 =
        ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 +
          2 * k * (starRingEnd ℂ (v x) * radialDeriv v x).im := by
    intro x
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hcont_rd : ContinuousOn (radialDeriv v) (Metric.sphere 0 ρ) := by
    rw [radialDeriv_def]
    intro x hx
    have hxb : x ∉ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
      exact not_lt_of_ge hRρ.le
    have hx_ne : x ≠ 0 := by
      intro h0
      have h0ρ : (0 : ℝ) = ρ := by simpa [h0] using mem_sphere_zero_iff_norm.mp hx
      exact hρ_pos.ne h0ρ
    have hc_fv : ContinuousAt (fderiv ℝ v) x :=
      ((hv_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hc_unit : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) x :=
      ((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul continuousAt_id
    exact (hc_fv.clm_apply hc_unit).continuousWithinAt
  have hcont_v : ContinuousOn v (Metric.sphere 0 ρ) := by
    intro x hx
    have hxb : x ∉ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
      exact not_lt_of_ge hRρ.le
    exact (hv_c2 x hxb).continuousAt.continuousWithinAt
  have hint1 : IntegrableOn (fun x : E ↦ ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2)
      (Metric.sphere 0 ρ) μHE[n - 1] :=
    integrableOn_sphere_of_continuousOn hρ_pos
      ((hcont_rd.sub (continuousOn_const.mul hcont_v)).norm.pow 2)
  have hint2 : IntegrableOn (fun x : E ↦ (starRingEnd ℂ (v x) * radialDeriv v x).im)
      (Metric.sphere 0 ρ) μHE[n - 1] :=
    integrableOn_sphere_of_continuousOn hρ_pos
      (Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hcont_v).mul hcont_rd))
  have hint_eq : (∫ x in Metric.sphere (0 : E) ρ,
        (‖radialDeriv v x‖ ^ 2 + k ^ 2 * ‖v x‖ ^ 2) ∂μHE[n - 1]) =
      ∫ x in Metric.sphere (0 : E) ρ,
        ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 ∂μHE[n - 1] := by
    simp_rw [halg]
    rw [integral_add hint1 (hint2.const_mul (2 * k)), integral_const_mul,
      sphere_wronskian_eq_zero_of_exterior_zero hR hRρ hv, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ x in Metric.sphere (0 : E) ρ,
      (‖radialDeriv v x‖ ^ 2 + k ^ 2 * ‖v x‖ ^ 2) ∂μHE[n - 1] :=
    setIntegral_nonneg Metric.isClosed_sphere.measurableSet fun x _ ↦ by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hint_eq]
  have hpt : ∀ x ∈ Metric.sphere (0 : E) ρ,
      ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 ≤ δ ^ 2 * (ρ ^ (n - 1))⁻¹ := by
    intro x hx
    have hnorm : ‖x‖ = ρ := mem_sphere_zero_iff_norm.mp hx
    have hxK : x ∉ K := fun hm ↦ by
      have hle : ‖x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hm)
      linarith
    have hlt : ‖x‖ ^ (((n : ℝ) - 1) / 2) *
        ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ < δ := hK_sub hxK
    rw [hnorm] at hlt
    have hpow_sq : (ρ ^ (((n : ℝ) - 1) / 2)) ^ 2 = ρ ^ (n - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
      have hn1 : ((n : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        have hn_pos : 1 ≤ n := NeZero.pos n
        rw [Nat.cast_sub hn_pos]
        push_cast
        ring
      rw [hn1, Real.rpow_natCast]
    have hmul_sq : ρ ^ (n - 1) * ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 ≤ δ ^ 2 := by
      have hprod_nn : 0 ≤ ρ ^ (((n : ℝ) - 1) / 2) *
          ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ :=
        mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (norm_nonneg _)
      calc
        ρ ^ (n - 1) * ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 =
            (ρ ^ (((n : ℝ) - 1) / 2) *
              ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖) ^ 2 := by
          rw [mul_pow, hpow_sq]
        _ ≤ δ ^ 2 := pow_le_pow_left₀ hprod_nn hlt.le 2
    have hρ_pow_pos : 0 < ρ ^ (n - 1) := pow_pos hρ_pos _
    calc
      ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 =
          (ρ ^ (n - 1) * ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2) *
            (ρ ^ (n - 1))⁻¹ := by
        field_simp [hρ_pow_pos.ne']
      _ ≤ δ ^ 2 * (ρ ^ (n - 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul_sq (inv_nonneg.mpr hρ_pow_pos.le)
  have hmeas_sph : ((μHE[n - 1] : Measure E).restrict (Metric.sphere 0 ρ)).real Set.univ =
      c_area * ρ ^ (n - 1) := by
    have hdim : n - 1 = Module.finrank ℝ E - 1 := by rw [finrank_euclideanSpace_fin]
    rw [Measure.real, Measure.restrict_apply_univ, hdim,
      TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hρ_pos, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← ENNReal.ofReal_pow hρ_pos.le, ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le _)]
  have hint_le : (∫ x in Metric.sphere (0 : E) ρ,
        ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 ∂μHE[n - 1]) ≤
      (δ ^ 2 * (ρ ^ (n - 1))⁻¹) * (c_area * ρ ^ (n - 1)) := by
    have hc_int : IntegrableOn (fun _ : E ↦ δ ^ 2 * (ρ ^ (n - 1))⁻¹)
        (Metric.sphere 0 ρ) μHE[n - 1] :=
      integrableOn_sphere_of_continuousOn hρ_pos continuousOn_const
    calc
      (∫ x in Metric.sphere (0 : E) ρ,
          ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 ∂μHE[n - 1]) ≤
          ∫ _ in Metric.sphere (0 : E) ρ, (δ ^ 2 * (ρ ^ (n - 1))⁻¹) ∂μHE[n - 1] :=
        setIntegral_mono_on hint1 hc_int Metric.isClosed_sphere.measurableSet hpt
      _ = ((μHE[n - 1] : Measure E).restrict (Metric.sphere 0 ρ)).real Set.univ *
            (δ ^ 2 * (ρ ^ (n - 1))⁻¹) := by
        rw [MeasureTheory.integral_const, smul_eq_mul]
      _ = (δ ^ 2 * (ρ ^ (n - 1))⁻¹) * (c_area * ρ ^ (n - 1)) := by
        rw [hmeas_sph, mul_comm]
  have hδ_sq : δ ^ 2 = ε / (c_area + 1) :=
    Real.sq_sqrt (div_nonneg hε.le (by linarith))
  have hcancel : (δ ^ 2 * (ρ ^ (n - 1))⁻¹) * (c_area * ρ ^ (n - 1)) = c_area * δ ^ 2 := by
    have hρ_pow_ne : ρ ^ (n - 1) ≠ 0 := pow_ne_zero _ hρ_pos.ne'
    calc
      (δ ^ 2 * (ρ ^ (n - 1))⁻¹) * (c_area * ρ ^ (n - 1)) =
          c_area * δ ^ 2 * ((ρ ^ (n - 1))⁻¹ * ρ ^ (n - 1)) := by ring
      _ = c_area * δ ^ 2 := by rw [inv_mul_cancel₀ hρ_pow_ne, mul_one]
  calc
    (∫ x in Metric.sphere (0 : E) ρ,
        ‖radialDeriv v x - Complex.I * (k : ℂ) * v x‖ ^ 2 ∂μHE[n - 1]) ≤
        c_area * δ ^ 2 := by linarith [hint_le, hcancel]
    _ = c_area * (ε / (c_area + 1)) := by rw [hδ_sq]
    _ < (c_area + 1) * (ε / (c_area + 1)) := by
        exact mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-! ### Tangential Gradient Vanishing and Cartesian Rellich Vector Field -/

private lemma fderiv_tangential_eq_zero_on_sphere {n : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, DifferentiableAt ℝ u x)
    (hu_bd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, u x = 0)
    {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R)
    (horth : ⟪x, w⟫_ℝ = 0) :
    fderiv ℝ u x w = 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hnorm_x : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let c : ℝ := R / ‖w‖
    have hc_pos : 0 < c := div_pos hR hw_pos
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.cos t • x + (c * Real.sin t) • w
    have hγ_mem : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
      intro t
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖γ t‖ ^ 2 = R ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          inner_smul_left, inner_smul_right, horth]
        simp only [hnorm_x, mul_zero, RCLike.conj_to_real]
        have hc_mul : c * ‖w‖ = R := div_mul_cancel₀ R hw_pos.ne'
        calc
          (|Real.cos t| * R) ^ 2 + 0 + (|c * Real.sin t| * ‖w‖) ^ 2 =
              Real.cos t ^ 2 * R ^ 2 + Real.sin t ^ 2 * (c * ‖w‖) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
          _ = (Real.cos t ^ 2 + Real.sin t ^ 2) * R ^ 2 := by rw [hc_mul]; ring
          _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      nlinarith [norm_nonneg (γ t), hR]
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ_deriv : HasDerivAt γ (c • w) 0 := by
      have h1 : HasDerivAt (fun t ↦ Real.cos t • x) ((-Real.sin 0) • x) 0 :=
        (Real.hasDerivAt_cos 0).smul_const x
      have h2 : HasDerivAt (fun t ↦ (c * Real.sin t) • w) ((c * Real.cos 0) • w) 0 :=
        ((Real.hasDerivAt_sin 0).const_mul c).smul_const w
      simpa [γ] using h1.fun_add h2
    have hcomp_zero : (fun t ↦ u (γ t)) = fun _ ↦ (0 : ℝ) := by
      ext t; exact hu_bd (γ t) (hγ_mem t)
    have hcomp_deriv : HasDerivAt (fun t ↦ u (γ t)) (fderiv ℝ u x (c • w)) 0 := by
      have hu_at : HasFDerivAt u (fderiv ℝ u x) (γ 0) := by
        rw [hγ0]; exact (hu_diff x hx).hasFDerivAt
      exact hu_at.comp_hasDerivAt 0 hγ_deriv
    rw [hcomp_zero] at hcomp_deriv
    have hzero : fderiv ℝ u x (c • w) = 0 := hcomp_deriv.unique (hasDerivAt_const 0 0)
    rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hc_pos.ne'

/-- For a differentiable function $u : \mathbb{R}^n \to \mathbb{R}$ vanishing on $\partial B_R$
($R > 0$), the squared gradient norm equals the squared normal derivative on $\partial B_R$. -/
theorem sum_coord_fderiv_sq_eq_radial_sq_on_sphere {n : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_diff : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, DifferentiableAt ℝ u x)
    (hu_bd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, u x = 0)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) :
    (∑ j : Fin n, (fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2) =
      (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let ej : Fin n → E := fun j ↦ EuclideanSpace.single j 1
  let grad : E := (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ fderiv ℝ u x (ej j)
  have hinner_grad : ∀ v : E, ⟪grad, v⟫_ℝ = fderiv ℝ u x v := by
    intro v
    have hexp : v = ∑ j : Fin n, v j • ej j := by
      have h := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
      simpa [ej, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
    conv_rhs => rw [hexp, map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : grad j = fderiv ℝ u x (ej j) := rfl
    rw [hgj, ContinuousLinearMap.map_smul, smul_eq_mul]
    simp
  let ν : E := ‖x‖⁻¹ • x
  have hnorm_x : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
  have hν_norm : ⟪ν, ν⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hnorm_x,
      abs_of_pos (inv_pos.mpr hR), inv_mul_cancel₀ hR.ne', one_pow]
  let w : E := grad - ⟪grad, ν⟫_ℝ • ν
  have horth : ⟪x, w⟫_ℝ = 0 := by
    have hxν : x = R • ν := by
      simp [ν, hnorm_x, smul_smul, mul_inv_cancel₀ hR.ne']
    rw [hxν, real_inner_smul_left, inner_sub_right, real_inner_smul_right, hν_norm, mul_one,
      real_inner_comm ν grad, sub_self, mul_zero]
  have hw0 : fderiv ℝ u x w = 0 :=
    fderiv_tangential_eq_zero_on_sphere hR hu_diff hu_bd hx horth
  have hgw : ⟪grad, w⟫_ℝ = 0 := by rwa [hinner_grad]
  have hgrad_sq : ⟪grad, grad⟫_ℝ = ⟪grad, ν⟫_ℝ ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right] at hgw
    linarith
  have hlhs : ⟪grad, grad⟫_ℝ = ∑ j : Fin n, (fderiv ℝ u x (ej j)) ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : grad j = fderiv ℝ u x (ej j) := rfl
    rw [hgj]; simp [sq]
  rw [← hlhs, hgrad_sq, hinner_grad]

/-- Cartesian radial Rellich multiplier vector field associated with wavenumber $k$ and real scalar
wave field $u : \mathbb{R}^n \to \mathbb{R}$:
$$F(x) = 2\|x\|^{-1} (x \cdot \nabla u)\,\nabla u - \|x\|^{-1}(|\nabla u|^2 - k^2 u^2)\,x
  + (n - 1)\|x\|^{-1} u\,\nabla u + \frac{n - 1}{2}\|x\|^{-3} u^2\,x.$$ -/
def rellichField {n : ℕ} (k : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let ej : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let r : ℝ := ‖x‖
  let S : ℝ := ∑ i : Fin n, x i * fderiv ℝ u x (ej i)
  let G : ℝ := ∑ i : Fin n, (fderiv ℝ u x (ej i)) ^ 2
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦
    2 * r⁻¹ * S * fderiv ℝ u x (ej j) -
      r⁻¹ * x j * (G - k ^ 2 * u x ^ 2) +
      ((n : ℝ) - 1) * r⁻¹ * u x * fderiv ℝ u x (ej j) +
      (((n : ℝ) - 1) / 2) * (r ^ 3)⁻¹ * u x ^ 2 * x j

theorem rellichField_def {n : ℕ} (k : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rellichField k u x =
      (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦
        2 * ‖x‖⁻¹ * (∑ i : Fin n, x i * fderiv ℝ u x (EuclideanSpace.single i 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1) -
          ‖x‖⁻¹ * x j * ((∑ i : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) -
            k ^ 2 * u x ^ 2) +
          ((n : ℝ) - 1) * ‖x‖⁻¹ * u x * fderiv ℝ u x (EuclideanSpace.single j 1) +
          (((n : ℝ) - 1) / 2) * (‖x‖ ^ 3)⁻¹ * u x ^ 2 * x j := by
  rfl

private lemma hasFDerivAt_norm_inv_pow {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 3)⁻¹ • innerSL ℝ x) x ∧
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 3)⁻¹)
      ((-3 * (‖x‖ ^ 5)⁻¹) • innerSL ℝ x) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) := by
      ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
    rw [heq]
    have hcomp := (Real.hasDerivAt_sqrt (sq_pos_of_pos hr).ne').comp_hasFDerivAt x hsq
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [Real.sqrt_sq hr.le, smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  have h1 := (hasDerivAt_inv hr.ne').comp_hasFDerivAt x hnorm
  have h1' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 3)⁻¹ • innerSL ℝ x) x := by
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  have h3 := (hasDerivAt_inv (pow_ne_zero 3 hr.ne')).comp_hasFDerivAt x (hnorm.pow 3)
  have h3' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 3)⁻¹)
      ((-3 * (‖x‖ ^ 5)⁻¹) • innerSL ℝ x) x := by
    refine h3.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    field_simp [hr.ne']
    ring
  exact ⟨h1', h3'⟩

/-- If $u$ is $C^2$ at a point $x \notin B_R$ ($R > 0$), then `rellichField k u` is $C^1$ at $x$. -/
theorem contDiffAt_rellichField {n : ℕ} {R k : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
    (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (rellichField k u) x := by
  let E := EuclideanSpace ℝ (Fin n)
  let ej : Fin n → E := fun i ↦ EuclideanSpace.single i 1
  have hx_ne : x ≠ 0 := by
    intro h0; subst h0; exact hx (Metric.mem_ball_self hR)
  have hnorm_c1 : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx_ne
  have hinv1 : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖⁻¹) x :=
    hnorm_c1.inv (norm_ne_zero_iff.mpr hx_ne)
  have hinv3 : ContDiffAt ℝ 1 (fun y : E ↦ (‖y‖ ^ 3)⁻¹) x :=
    (hnorm_c1.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx_ne))
  have hcoord : ∀ i : Fin n, ContDiffAt ℝ 1 (fun y : E ↦ y i) x := fun i ↦
    ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin n ↦ ℝ) i).contDiff (n := 1)).contDiffAt
  have hdu : ∀ i : Fin n, ContDiffAt ℝ 1 (fun y : E ↦ fderiv ℝ u y (ej i)) x := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (ej i)).contDiff.contDiffAt.comp x
      (hu.fderiv_right (by norm_num))
  have hu1 : ContDiffAt ℝ 1 u x := hu.of_le one_le_two
  have hS : ContDiffAt ℝ 1 (fun y : E ↦ ∑ i : Fin n, y i * fderiv ℝ u y (ej i)) x :=
    ContDiffAt.sum fun i _ ↦ (hcoord i).mul (hdu i)
  have hG : ContDiffAt ℝ 1 (fun y : E ↦ ∑ i : Fin n, (fderiv ℝ u y (ej i)) ^ 2) x :=
    ContDiffAt.sum fun i _ ↦ (hdu i).pow 2
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun j ↦ ?_)
  have t1 := (((contDiffAt_const (c := (2 : ℝ))).mul hinv1).mul hS).mul (hdu j)
  have t2 := (hinv1.mul (hcoord j)).mul (hG.sub ((contDiffAt_const (c := k ^ 2)).mul (hu1.pow 2)))
  have t3 := (((contDiffAt_const (c := (n : ℝ) - 1)).mul hinv1).mul hu1).mul (hdu j)
  have t4 := (((contDiffAt_const (c := ((n : ℝ) - 1) / 2)).mul hinv3).mul (hu1.pow 2)).mul
    (hcoord j)
  exact ((t1.sub t2).add t3).add t4

/-- Exact Cartesian divergence identity for `rellichField k u` at any exterior Helmholtz point
$x \notin \overline{B_R}$ ($R > 0$):
$$\mathrm{div}\, F(x) = 2\|x\|^{-1}\left(|\nabla u(x)|^2 - (\partial_r u(x))^2\right)
  + \frac{(n - 1)(n - 3)}{2}\|x\|^{-3} u(x)^2.$$ -/
theorem coordDivergence_rellichField {n : ℕ} {R k : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hxcb : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hu_c2 : ContDiffAt ℝ 2 u x)
    (hu_pde : Δ u x + k ^ 2 * u x = 0) :
    coordDivergence (rellichField k u) x =
      2 * ‖x‖⁻¹ *
        ((∑ i : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) -
          (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2) +
        (((n : ℝ) - 1) * ((n : ℝ) - 3) / 2) * (‖x‖ ^ 3)⁻¹ * u x ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let ej : Fin n → E := fun i ↦ EuclideanSpace.single i 1
  have hr_gt : R < ‖x‖ := not_le.mp fun hle ↦ hxcb (mem_closedBall_zero_iff.mpr hle)
  have hr : 0 < ‖x‖ := hR.trans hr_gt
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hr.ne'
  obtain ⟨hd_inv1, hd_inv3⟩ := hasFDerivAt_norm_inv_pow hx_ne
  let g : Fin n → E → ℝ := fun i y ↦ fderiv ℝ u y (ej i)
  let S : E → ℝ := fun y ↦ ∑ i : Fin n, y i * g i y
  let G : E → ℝ := fun y ↦ ∑ i : Fin n, (g i y) ^ 2
  have hdu : HasFDerivAt u (fderiv ℝ u x) x :=
    (hu_c2.differentiableAt (by norm_num)).hasFDerivAt
  have hdfu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu_c2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let H : Fin n → Fin n → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ u) x (ej j) (ej i)
  have hH_symm : ∀ i j : Fin n, H i j = H j i := fun i j ↦
    (hu_c2.isSymmSndFDerivAt (by norm_num)).eq (ej j) (ej i)
  have hdg : ∀ i : Fin n,
      HasFDerivAt (g i) ((ContinuousLinearMap.apply ℝ ℝ (ej i)).comp (fderiv ℝ (fderiv ℝ u) x))
        x := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (ej i)).hasFDerivAt.comp x hdfu
  have hdg_apply : ∀ i j : Fin n,
      ((ContinuousLinearMap.apply ℝ ℝ (ej i)).comp (fderiv ℝ (fderiv ℝ u) x)) (ej j) = H i j :=
    fun _ _ ↦ rfl
  have hH_trace : ∑ j : Fin n, H j j = -k ^ 2 * u x := by
    have hlap := laplacian_real_eq_sum_coord_second_at hu_c2
    have hsum_eq : (∑ j : Fin n, fderiv ℝ (g j) x (ej j)) = ∑ j : Fin n, H j j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hdg j).fderiv]; rfl
    linarith [hlap, hsum_eq, hu_pde]
  let proj_i : Fin n → (E →L[ℝ] ℝ) := fun i ↦ PiLp.proj (p := 2) (β := fun _ : Fin n ↦ ℝ) i
  have hcoord_deriv : ∀ i : Fin n, HasFDerivAt (fun y : E ↦ y i) (proj_i i) x :=
    fun i ↦ (proj_i i).hasFDerivAt
  have hdS : HasFDerivAt S
      (∑ i : Fin n, ((proj_i i).smulRight (g i x) +
        x i • ((ContinuousLinearMap.apply ℝ ℝ (ej i)).comp (fderiv ℝ (fderiv ℝ u) x)))) x := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hcoord_deriv i).fun_mul (hdg i)
    refine h.congr_fderiv ?_
    ext v
    simp only [sum_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdG : HasFDerivAt G
      (∑ i : Fin n, (2 * g i x) •
        ((ContinuousLinearMap.apply ℝ ℝ (ej i)).comp (fderiv ℝ (fderiv ℝ u) x))) x := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hdg i).pow 2
    refine h.congr_fderiv ?_
    ext v
    simp only [sum_apply, smul_apply, nsmul_eq_mul, Nat.reduceSub, pow_one, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hd_u2 : HasFDerivAt (fun y : E ↦ u y ^ 2) ((2 * u x) • fderiv ℝ u x) x := by
    simpa [pow_one, mul_comm] using hdu.pow 2
  have hcomp_deriv : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ rellichField k u y j) x (ej j) =
        2 * (-(‖x‖ ^ 3)⁻¹ * x j) * S x * g j x +
        2 * ‖x‖⁻¹ * (g j x + ∑ i : Fin n, x i * H i j) * g j x +
        2 * ‖x‖⁻¹ * S x * H j j -
        (-(‖x‖ ^ 3)⁻¹ * x j * x j + ‖x‖⁻¹) * (G x - k ^ 2 * u x ^ 2) -
        ‖x‖⁻¹ * x j * ((∑ i : Fin n, 2 * g i x * H i j) - k ^ 2 * (2 * u x * g j x)) +
        ((n : ℝ) - 1) * (-(‖x‖ ^ 3)⁻¹ * x j * u x * g j x +
          ‖x‖⁻¹ * g j x * g j x + ‖x‖⁻¹ * u x * H j j) +
        (((n : ℝ) - 1) / 2) *
          ((-3 * (‖x‖ ^ 5)⁻¹ * x j) * u x ^ 2 * x j +
            (‖x‖ ^ 3)⁻¹ * (2 * u x * g j x) * x j +
            (‖x‖ ^ 3)⁻¹ * u x ^ 2) := by
    intro j
    have hrf_j : (fun y : E ↦ rellichField k u y j) = fun y ↦
        2 * ‖y‖⁻¹ * S y * g j y -
          ‖y‖⁻¹ * y j * (G y - k ^ 2 * u y ^ 2) +
          ((n : ℝ) - 1) * ‖y‖⁻¹ * u y * g j y +
          (((n : ℝ) - 1) / 2) * (‖y‖ ^ 3)⁻¹ * u y ^ 2 * y j := rfl
    have ht1 := (((hasFDerivAt_const (2 : ℝ) x).fun_mul hd_inv1).fun_mul hdS).fun_mul (hdg j)
    have ht2 := (hd_inv1.fun_mul (hcoord_deriv j)).fun_mul
      (hdG.fun_sub ((hasFDerivAt_const (k ^ 2) x).fun_mul hd_u2))
    have ht3 := (((hasFDerivAt_const ((n : ℝ) - 1) x).fun_mul hd_inv1).fun_mul hdu).fun_mul
      (hdg j)
    have ht4 := (((hasFDerivAt_const (((n : ℝ) - 1) / 2) x).fun_mul hd_inv3).fun_mul
      hd_u2).fun_mul (hcoord_deriv j)
    have hall := ((ht1.fun_sub ht2).fun_add ht3).fun_add ht4
    rw [hrf_j, hall.fderiv]
    have hproj_self : proj_i j (ej j) = 1 := by
      change (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1
      simp
    have hinn_ej : (innerSL ℝ x) (ej j) = x j := by
      simp [ej, PiLp.inner_apply, PiLp.single_apply]
    have hdS_ej : (∑ i : Fin n, ((proj_i i).smulRight (g i x) +
        x i • ((ContinuousLinearMap.apply ℝ ℝ (ej i)).comp (fderiv ℝ (fderiv ℝ u) x)))) (ej j) =
        g j x + ∑ i : Fin n, x i * H i j := by
      rw [sum_apply]
      have hsplit : (∑ i : Fin n, (((proj_i i).smulRight (g i x)) (ej j) +
          (x i • ((ContinuousLinearMap.apply ℝ ℝ (ej i)).comp
            (fderiv ℝ (fderiv ℝ u) x))) (ej j))) =
          (∑ i : Fin n, if i = j then g i x else 0) + ∑ i : Fin n, x i * H i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hdg_apply]
        have hp : proj_i i (ej j) = if i = j then 1 else 0 := by
          change (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0
          simp [eq_comm]
        rw [hp]
        split_ifs <;> ring
      simp only [add_apply]
      rw [hsplit]
      simp
    simp only [add_apply, sub_apply, smul_apply, zero_apply,
      sum_apply, smul_eq_mul, hinn_ej, hproj_self, hdS_ej, hdg_apply]
    have hgj_def : fderiv ℝ u x (ej j) = g j x := rfl
    rw [hgj_def]
    ring
  rw [coordDivergence_apply, Finset.sum_congr rfl fun j _ ↦ hcomp_deriv j]
  have hsum_xj2 : ∑ j : Fin n, x j * x j = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hsum_one : ∑ _j : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  have hsum_H_symm : (∑ j : Fin n, (∑ i : Fin n, x i * H i j) * g j x) =
      ∑ j : Fin n, x j * ∑ i : Fin n, g i x * H i j := by
    calc
      (∑ j : Fin n, (∑ i : Fin n, x i * H i j) * g j x) =
          ∑ j : Fin n, ∑ i : Fin n, x i * g j x * H i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, ∑ j : Fin n, x i * g j x * H i j := Finset.sum_comm
      _ = ∑ j : Fin n, x j * ∑ i : Fin n, g i x * H i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hH_symm i j]
        ring
  have hrd_eq : fderiv ℝ u x (‖x‖⁻¹ • x) = ‖x‖⁻¹ * S x := by
    have hexp : x = ∑ i : Fin n, x i • ej i := by
      have h := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x).symm
      simpa [ej, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    congr 1
    have hlin : fderiv ℝ u x (∑ i : Fin n, x i • ej i) = S x := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [← hlin, ← hexp]
  have hrewrite : (∑ j : Fin n,
      (2 * (-(‖x‖ ^ 3)⁻¹ * x j) * S x * g j x +
        2 * ‖x‖⁻¹ * (g j x + ∑ i : Fin n, x i * H i j) * g j x +
        2 * ‖x‖⁻¹ * S x * H j j -
        (-(‖x‖ ^ 3)⁻¹ * x j * x j + ‖x‖⁻¹) * (G x - k ^ 2 * u x ^ 2) -
        ‖x‖⁻¹ * x j * ((∑ i : Fin n, 2 * g i x * H i j) - k ^ 2 * (2 * u x * g j x)) +
        ((n : ℝ) - 1) * (-(‖x‖ ^ 3)⁻¹ * x j * u x * g j x +
          ‖x‖⁻¹ * g j x * g j x + ‖x‖⁻¹ * u x * H j j) +
        (((n : ℝ) - 1) / 2) *
          ((-3 * (‖x‖ ^ 5)⁻¹ * x j) * u x ^ 2 * x j +
            (‖x‖ ^ 3)⁻¹ * (2 * u x * g j x) * x j +
            (‖x‖ ^ 3)⁻¹ * u x ^ 2))) =
      (-2 * (‖x‖ ^ 3)⁻¹ * S x) * (∑ j : Fin n, x j * g j x) +
      (2 * ‖x‖⁻¹) * (∑ j : Fin n, (g j x) ^ 2) +
      (2 * ‖x‖⁻¹) * (∑ j : Fin n, (∑ i : Fin n, x i * H i j) * g j x) +
      (2 * ‖x‖⁻¹ * S x) * (∑ j : Fin n, H j j) +
      ((‖x‖ ^ 3)⁻¹ * (G x - k ^ 2 * u x ^ 2)) * (∑ j : Fin n, x j * x j) -
      (‖x‖⁻¹ * (G x - k ^ 2 * u x ^ 2)) * (∑ _j : Fin n, (1 : ℝ)) -
      (2 * ‖x‖⁻¹) * (∑ j : Fin n, x j * ∑ i : Fin n, g i x * H i j) +
      (2 * k ^ 2 * ‖x‖⁻¹ * u x) * (∑ j : Fin n, x j * g j x) -
      (((n : ℝ) - 1) * (‖x‖ ^ 3)⁻¹ * u x) * (∑ j : Fin n, x j * g j x) +
      (((n : ℝ) - 1) * ‖x‖⁻¹) * (∑ j : Fin n, (g j x) ^ 2) +
      (((n : ℝ) - 1) * ‖x‖⁻¹ * u x) * (∑ j : Fin n, H j j) -
      (3 * (((n : ℝ) - 1) / 2) * (‖x‖ ^ 5)⁻¹ * u x ^ 2) * (∑ j : Fin n, x j * x j) +
      (2 * (((n : ℝ) - 1) / 2) * (‖x‖ ^ 3)⁻¹ * u x) * (∑ j : Fin n, x j * g j x) +
      ((((n : ℝ) - 1) / 2) * (‖x‖ ^ 3)⁻¹ * u x ^ 2) * (∑ _j : Fin n, (1 : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : ∑ i : Fin n, 2 * g i x * H i j = 2 * ∑ i : Fin n, g i x * H i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2' : ∑ i : Fin n, (2 * ‖x‖⁻¹) * (x j * (g i x * H i j)) =
        (2 * ‖x‖⁻¹) * x j * ∑ i : Fin n, g i x * H i j := by
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    rw [h2, h2']
    ring
  rw [hrewrite, hsum_H_symm, hH_trace, hsum_xj2, hsum_one, hrd_eq]
  change (-2 * (‖x‖ ^ 3)⁻¹ * S x) * S x + (2 * ‖x‖⁻¹) * G x +
      (2 * ‖x‖⁻¹) * (∑ j : Fin n, x j * ∑ i : Fin n, g i x * H i j) +
      (2 * ‖x‖⁻¹ * S x) * (-k ^ 2 * u x) +
      ((‖x‖ ^ 3)⁻¹ * (G x - k ^ 2 * u x ^ 2)) * ‖x‖ ^ 2 -
      (‖x‖⁻¹ * (G x - k ^ 2 * u x ^ 2)) * (n : ℝ) -
      (2 * ‖x‖⁻¹) * (∑ j : Fin n, x j * ∑ i : Fin n, g i x * H i j) +
      (2 * k ^ 2 * ‖x‖⁻¹ * u x) * S x -
      (((n : ℝ) - 1) * (‖x‖ ^ 3)⁻¹ * u x) * S x +
      (((n : ℝ) - 1) * ‖x‖⁻¹) * G x +
      (((n : ℝ) - 1) * ‖x‖⁻¹ * u x) * (-k ^ 2 * u x) -
      (3 * (((n : ℝ) - 1) / 2) * (‖x‖ ^ 5)⁻¹ * u x ^ 2) * ‖x‖ ^ 2 +
      (2 * (((n : ℝ) - 1) / 2) * (‖x‖ ^ 3)⁻¹ * u x) * S x +
      ((((n : ℝ) - 1) / 2) * (‖x‖ ^ 3)⁻¹ * u x ^ 2) * (n : ℝ) =
    2 * ‖x‖⁻¹ * (G x - (‖x‖⁻¹ * S x) ^ 2) +
      (((n : ℝ) - 1) * ((n : ℝ) - 3) / 2) * (‖x‖ ^ 3)⁻¹ * u x ^ 2
  field_simp [hr.ne']
  ring

/-- Radial outward normal flux identity for `rellichField k u` at any nonzero point $x \ne 0$. -/
theorem flux_rellichField_eq {n : ℕ} {k : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ⟪rellichField k u x, ‖x‖⁻¹ • x⟫_ℝ =
      2 * (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 -
        (∑ i : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) +
        k ^ 2 * u x ^ 2 +
        ((n : ℝ) - 1) * ‖x‖⁻¹ * u x * fderiv ℝ u x (‖x‖⁻¹ • x) +
        (((n : ℝ) - 1) / 2) * (‖x‖ ^ 2)⁻¹ * u x ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let ej : Fin n → E := fun i ↦ EuclideanSpace.single i 1
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let S : ℝ := ∑ i : Fin n, x i * fderiv ℝ u x (ej i)
  let G : ℝ := ∑ i : Fin n, (fderiv ℝ u x (ej i)) ^ 2
  have hrd : fderiv ℝ u x (‖x‖⁻¹ • x) = ‖x‖⁻¹ * S := by
    have hexp : x = ∑ i : Fin n, x i • ej i := by
      have h := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x).symm
      simpa [ej, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    congr 1
    have hlin : fderiv ℝ u x (∑ i : Fin n, x i • ej i) = S := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [← hlin, ← hexp]
  have hsum_xj2 : ∑ j : Fin n, x j * x j = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [PiLp.inner_apply, hrd]
  have hinner_eq : (∑ i : Fin n, ⟪rellichField k u x i, (‖x‖⁻¹ • x) i⟫_ℝ) =
      ∑ j : Fin n, (‖x‖⁻¹ • x) j * rellichField k u x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hinner_eq]
  have hsum_lhs : (∑ j : Fin n, (‖x‖⁻¹ • x) j * rellichField k u x j) =
      (2 * (‖x‖ ^ 2)⁻¹ * S) * (∑ j : Fin n, x j * fderiv ℝ u x (ej j)) -
        ((‖x‖ ^ 2)⁻¹ * (G - k ^ 2 * u x ^ 2)) * (∑ j : Fin n, x j * x j) +
        (((n : ℝ) - 1) * (‖x‖ ^ 2)⁻¹ * u x) * (∑ j : Fin n, x j * fderiv ℝ u x (ej j)) +
        ((((n : ℝ) - 1) / 2) * (‖x‖ ^ 4)⁻¹ * u x ^ 2) * (∑ j : Fin n, x j * x j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrf_j : rellichField k u x j =
        2 * ‖x‖⁻¹ * S * fderiv ℝ u x (ej j) -
          ‖x‖⁻¹ * x j * (G - k ^ 2 * u x ^ 2) +
          ((n : ℝ) - 1) * ‖x‖⁻¹ * u x * fderiv ℝ u x (ej j) +
          (((n : ℝ) - 1) / 2) * (‖x‖ ^ 3)⁻¹ * u x ^ 2 * x j := rfl
    rw [hrf_j]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  rw [hsum_lhs, hsum_xj2]
  change (2 * (‖x‖ ^ 2)⁻¹ * S) * S -
      ((‖x‖ ^ 2)⁻¹ * (G - k ^ 2 * u x ^ 2)) * ‖x‖ ^ 2 +
      (((n : ℝ) - 1) * (‖x‖ ^ 2)⁻¹ * u x) * S +
      ((((n : ℝ) - 1) / 2) * (‖x‖ ^ 4)⁻¹ * u x ^ 2) * ‖x‖ ^ 2 =
    2 * (‖x‖⁻¹ * S) ^ 2 - G + k ^ 2 * u x ^ 2 +
      ((n : ℝ) - 1) * ‖x‖⁻¹ * u x * (‖x‖⁻¹ * S) +
      (((n : ℝ) - 1) / 2) * (‖x‖ ^ 2)⁻¹ * u x ^ 2
  field_simp [hr.ne']
  ring

/-- Pointwise Cauchy–Schwarz inequality comparing the squared radial derivative of $u$ with its
squared Euclidean gradient norm. -/
theorem radial_sq_le_sum_coord_fderiv_sq {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 ≤
      ∑ i : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero, inv_zero, zero_smul, map_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · let E := EuclideanSpace ℝ (Fin n)
    let ej : Fin n → E := fun i ↦ EuclideanSpace.single i 1
    let grad : E := (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ fderiv ℝ u x (ej i)
    let ν : E := ‖x‖⁻¹ • x
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hinner : ⟪grad, ν⟫_ℝ = fderiv ℝ u x ν := by
      have hexp : ν = ∑ i : Fin n, ν i • ej i := by
        have h := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ν).symm
        simpa [ej, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
      conv_rhs => rw [hexp, map_sum]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgi : grad i = fderiv ℝ u x (ej i) := rfl
      rw [hgi, ContinuousLinearMap.map_smul, smul_eq_mul]
      simp
    have hcs : |⟪grad, ν⟫_ℝ| ≤ ‖grad‖ * ‖ν‖ := abs_real_inner_le_norm grad ν
    rw [hν_norm, mul_one, hinner] at hcs
    have hgrad_sq : ‖grad‖ ^ 2 = ∑ i : Fin n, (fderiv ℝ u x (ej i)) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgi : grad i = fderiv ℝ u x (ej i) := rfl
      rw [hgi, Real.norm_eq_abs, sq_abs]
    rw [← hgrad_sq, ← sq_abs (fderiv ℝ u x ν)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

end Papers.arxiv_2402_15976
