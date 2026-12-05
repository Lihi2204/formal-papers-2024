module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07072.Defs
public import Papers.arxiv_2408_07072.MatrixExpIdentities
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.StiefelGeodesic
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2408_07072.Equivalence
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Lower Bounds on Stiefel $\beta$-Geodesic Distances from Frobenius Distance

Formalizes Section 5.1 (up to Theorem 5.5) of `Bounds on the geodesic distances on the Stiefel
manifold for a family of Riemannian metrics` (`arXiv:2408.07072v3`), including:

* **Sphere arc-length formula (`prop_vecdist_edist`, `prop_vecdist`)**: chord-length to
  geodesic-distance formula on round spheres $\mathbb{S}_r^k$.
* **Length preservation under vectorization (`lem_equivalentlength_integral`,
  `lem_equivalentlength`)**: Euclidean Stiefel curve length equals spherical arc length in
  $\mathbb{S}_{\sqrt{p}}^{np - 1}$.
* **Analytic lower bounds (`thm_Euclideanlowerbound_edist`, `thm_Euclideanlowerbound`,
  `cor_betalowerbound_edist`, `cor_betalowerbound`, `mHatBeta_le_mBeta`)**: lower bounds on
  $d_{\mathrm{E}}$ and $d_\beta$ via $\widehat{m}_\beta(\delta)$.
* **Attainment for even $p$ and $\beta \in (0, 1]$ (`thm_lowerboundreached_of_orth`,
  `thm_lowerboundreached_pair`, `thm_lowerboundreached`)**: attainment of
  $\widehat{m}_\beta(\delta) = m_\beta(\delta)$ via $U Q G_p(\theta) Q^\top$.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v3`):
  Section 5.1 (`\label{prop:vecdist}`, `\label{lem:equivalentlength}`,
  `\label{thm:Euclideanlowerbound}`, `\label{cor:betalowerbound}`,
  `\label{thm:lowerboundreached}`).
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Manifold Topology

noncomputable section

/-! ### 1. Geodesic distance on spheres of radius $r$ -/

section SphereDistance

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Trigonometric identity $\arccos(1 - x^2 / 2) = 2 \arcsin(x / 2)$ for $x \in [0, 2]$. -/
theorem arccos_one_sub_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.arccos (1 - x ^ 2 / 2) = 2 * Real.arcsin (x / 2) := by
  set θ := Real.arcsin (x / 2)
  have hx_nonneg : 0 ≤ x / 2 := by linarith
  have hx_le_one : x / 2 ≤ 1 := by linarith
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hx_nonneg
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hcos : Real.cos (2 * θ) = 1 - x ^ 2 / 2 := by
    have hsin : Real.sin θ = x / 2 := Real.sin_arcsin (by linarith) hx_le_one
    have h2 := Real.cos_two_mul θ
    have hsq := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]

private lemma norm_curveVelocity_toWithMetric_sphere {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = k + 1)] {r : ℝ} (hr : 0 < r)
    {σ : ℝ → Metric.sphere (0 : E) 1} (hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 σ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := k) r hr
    ‖TauCeti.Manifold.curveVelocity (𝓡 k)
        (fun s ↦ TauCeti.WithMetric.toWithMetric g (σ s)) t‖ =
      r * ‖TauCeti.Manifold.curveVelocity (𝓡 k) σ t‖ := by
  intro g
  let σr : ℝ → TauCeti.WithMetric g := fun s ↦ TauCeti.WithMetric.toWithMetric g (σ s)
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have hσt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 k) σ t :=
    (hσ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  have hσrt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 k) σr t :=
    (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (σ t)).mdifferentiableAt.comp t hσt
  have hof :
      mfderiv (𝓡 k) (𝓡 k) TauCeti.WithMetric.ofWithMetric (σr t)
          (TauCeti.Manifold.curveVelocity (𝓡 k) σr t) =
        TauCeti.Manifold.curveVelocity (𝓡 k) σ t := by
    have h1 := DFunLike.congr_fun
      (mfderiv_comp t (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (σr t)).mdifferentiableAt hσrt)
      (1 : TangentSpace 𝓘(ℝ, ℝ) t)
    rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
    exact h1.symm
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
    TauCeti.WithMetric.ofWithMetric_toWithMetric, hof,
    TauCeti.sphereRoundMetricOfRadius_inner, real_inner_self_eq_norm_sq, mul_pow]

private lemma pathELength_toWithMetric_sphereRoundMetricOfRadius
    {k : ℕ} {r : ℝ} (hr : 0 < r)
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 γ (Icc 0 1)) :
    Manifold.pathELength (𝓡 k)
        (fun t ↦ TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1)))
            (n := k) r hr) (γ t))
        0 1 =
      ENNReal.ofReal r * Manifold.pathELength (𝓡 k) γ 0 1 := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := k) r hr
  let γr : ℝ → TauCeti.WithMetric g := fun t ↦ TauCeti.WithMetric.toWithMetric g (γ t)
  have hγr : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 γr (Icc 0 1) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hγ
  rw [hγr.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl,
    hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl,
    ← ENNReal.ofReal_mul hr.le]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds,
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds]
  exact norm_curveVelocity_toWithMetric_sphere hr hγ ht

private lemma riemannianEDist_withMetric_sphereRoundMetricOfRadius
    {k : ℕ} {r : ℝ} (hr : 0 < r)
    (v₁ v₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Manifold.riemannianEDist (𝓡 k)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1)))
            (n := k) r hr) v₁)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1)))
            (n := k) r hr) v₂) =
      ENNReal.ofReal r * Manifold.riemannianEDist (𝓡 k) v₁ v₂ := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := k) r hr
  refine le_antisymm ?_ ?_
  · by_cases hfin : Manifold.riemannianEDist (𝓡 k) v₁ v₂ < ⊤
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt : Manifold.riemannianEDist (𝓡 k) v₁ v₂ <
          Manifold.riemannianEDist (𝓡 k) v₁ v₂ + (ε : ℝ≥0∞) / ENNReal.ofReal r :=
        ENNReal.lt_add_right hfin.ne
          ((ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top).ne')
      obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
      let γr : ℝ → TauCeti.WithMetric g := fun t ↦ TauCeti.WithMetric.toWithMetric g (γ t)
      have hγr : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 γr (Icc 0 1) :=
        TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hγ
      have hle := Manifold.riemannianEDist_le_pathELength hγr
        (congrArg (TauCeti.WithMetric.toWithMetric g) h0)
        (congrArg (TauCeti.WithMetric.toWithMetric g) h1) zero_le_one
      refine hle.trans ?_
      rw [show Manifold.pathELength (𝓡 k) γr 0 1 =
          ENNReal.ofReal r * Manifold.pathELength (𝓡 k) γ 0 1 from
        pathELength_toWithMetric_sphereRoundMetricOfRadius hr hγ]
      have hmul := mul_le_mul_right hlen.le (ENNReal.ofReal r)
      rwa [mul_add, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
        at hmul
    · rw [not_lt, top_le_iff] at hfin
      rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
      exact le_top
  · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γr h0 h1 hγr ↦ ?_
    let γ : ℝ → Metric.sphere (0 : E) 1 := fun t ↦ (γr t).ofWithMetric
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 γ (Icc 0 1) :=
      TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγr
    have h0' : γ 0 = v₁ := by simpa [γ] using congrArg TauCeti.WithMetric.ofWithMetric h0
    have h1' : γ 1 = v₂ := by simpa [γ] using congrArg TauCeti.WithMetric.ofWithMetric h1
    have hle := Manifold.riemannianEDist_le_pathELength hγ h0' h1' zero_le_one
    have hpath := pathELength_toWithMetric_sphereRoundMetricOfRadius hr hγ
    have hγreq : (fun t ↦ TauCeti.WithMetric.toWithMetric g (γ t)) = γr := funext fun t ↦ rfl
    rw [hγreq] at hpath
    rw [hpath]
    exact mul_le_mul_right hle (ENNReal.ofReal r)

/-- **Spherical geodesic distance formula (`\label{prop:vecdist}`), extended distance.**
For $1 \le k$ and $r > 0$, the geodesic distance on $\mathbb{S}_r^k$ between $r v_1$ and $r v_2$
is $2 r \arcsin(\|r v_1 - r v_2\|_2 / (2 r))$. -/
theorem prop_vecdist_edist {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (v₁ v₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Manifold.riemannianEDist (𝓡 k)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1)))
            (n := k) r hr) v₁)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1)))
            (n := k) r hr) v₂) =
      ENNReal.ofReal (2 * r * Real.arcsin (‖r • v₁.1 - r • v₂.1‖ / (2 * r))) := by
  rw [riemannianEDist_withMetric_sphereRoundMetricOfRadius hr v₁ v₂,
    TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hk v₁ v₂, ← ENNReal.ofReal_mul hr.le]
  have hv₁ : ‖v₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₁.2
  have hv₂ : ‖v₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₂.2
  have hinner : ⟪v₁.1, v₂.1⟫_ℝ = 1 - ‖v₁.1 - v₂.1‖ ^ 2 / 2 := by
    have hsub := norm_sub_sq_real v₁.1 v₂.1
    rw [hv₁, hv₂] at hsub
    linarith
  have hnorm0 : 0 ≤ ‖v₁.1 - v₂.1‖ := norm_nonneg _
  have hnorm2 : ‖v₁.1 - v₂.1‖ ≤ 2 := by
    calc ‖v₁.1 - v₂.1‖ ≤ ‖v₁.1‖ + ‖v₂.1‖ := norm_sub_le _ _
      _ = 2 := by rw [hv₁, hv₂]; norm_num
  have hscaled : ‖r • v₁.1 - r • v₂.1‖ / (2 * r) = ‖v₁.1 - v₂.1‖ / 2 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    field_simp
  rw [hinner, arccos_one_sub_sq_div_two hnorm0 hnorm2, hscaled]
  congr 1
  ring

/-- **Spherical geodesic distance formula (`\label{prop:vecdist}`).**
For $1 \le k$ and $r > 0$, the geodesic distance on $\mathbb{S}_r^k$ between $r v_1$ and $r v_2$
is $2 r \arcsin(\|r v_1 - r v_2\|_2 / (2 r))$. -/
theorem prop_vecdist {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (v₁ v₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (Manifold.riemannianEDist (𝓡 k)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1)))
            (n := k) r hr) v₁)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1)))
            (n := k) r hr) v₂)).toReal =
      2 * r * Real.arcsin (‖r • v₁.1 - r • v₂.1‖ / (2 * r)) := by
  rw [prop_vecdist_edist hk hr v₁ v₂, ENNReal.toReal_ofReal]
  have h0 : 0 ≤ Real.arcsin (‖r • v₁.1 - r • v₂.1‖ / (2 * r)) :=
    Real.arcsin_nonneg.mpr (by positivity)
  positivity

end SphereDistance

/-! ### 2. Curve-length equivalence under vectorization -/

section EquivalentLength

/-- Dimension witness `finrank ℝ (EuclideanSpace ℝ (Fin m)) = (m - 1) + 1` when `1 ≤ m`. -/
theorem fact_finrank_euclideanSpace_pred {m : ℕ} (hm : 1 ≤ m) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = (m - 1) + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]; omega⟩

/-- Normalized vectorization map $\mathrm{St}(n, p) \to \mathbb{S}^{np - 1}$ sending $U$ to
$\mathrm{vec}(U) / \sqrt{p}$ for $1 \le p$. -/
def vecToSphereMap {n p : ℕ} (hp : 1 ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n * p))) 1 :=
  ⟨(Real.sqrt (p : ℝ))⁻¹ • vecMat (Stiefel.toMatrix U), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_vecMat, norm_toMatrix_eq_sqrt,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne']⟩

theorem vecToSphereMap_def {n p : ℕ} (hp : 1 ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    (vecToSphereMap hp U : EuclideanSpace ℝ (Fin (n * p))) =
      (Real.sqrt (p : ℝ))⁻¹ • vecMat (Stiefel.toMatrix U) := by
  rfl

@[simp]
theorem coe_vecToSphereMap {n p : ℕ} (hp : 1 ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    (vecToSphereMap hp U : EuclideanSpace ℝ (Fin (n * p))) =
      (Real.sqrt (p : ℝ))⁻¹ • vecMat (Stiefel.toMatrix U) := by
  rfl

/-- **Euclidean Stiefel curve length via vectorized derivative (`\label{lem:equivalentlength}`).**
For any $C^1$ curve $\gamma : [0, 1] \to \mathrm{St}(n, p)$, its Euclidean length equals
$\int_0^1 \|\frac{d}{dt}\mathrm{vec}(\gamma(t))\|_2\, dt$. -/
theorem lem_equivalentlength_integral {n p : ℕ}
    {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1)) :
    Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 =
      ENNReal.ofReal
        (∫ t in (0 : ℝ)..1, ‖deriv (fun s ↦ vecMat (Stiefel.toMatrix (γ s))) t‖) := by
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
  rw [Stiefel.betaPathELength_eq_ofReal_betaCurveLength zero_lt_one hγ,
    Stiefel.betaCurveLength_def]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [Stiefel.betaAmbientBilin_one, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin p) ℝ) 1 (Stiefel.toMatrix ∘ γ) t :=
    (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).contMDiffAt.comp t
      (hγ.contMDiffAt hnhds)
  have hd : DifferentiableAt ℝ (Stiefel.toMatrix ∘ γ) t :=
    (hm.mdifferentiableAt one_ne_zero).differentiableAt
  have hvec :
      HasDerivAt (fun s ↦ vecMat (Stiefel.toMatrix (γ s)))
        (vecMatLI n p (deriv (Stiefel.toMatrix ∘ γ) t)) t := by
    have hcomp := (vecMatLI n p).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe,
      LinearIsometry.coe_toContinuousLinearMap, vecMat_def] using hcomp
  rw [hvec.deriv, ← vecMat_def, norm_vecMat]

private lemma betaPathELength_one_eq_pathELength_sphere_lift
    {n p k : ℕ} (hp : 1 ≤ p)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = k + 1)]
    (L : Matrix (Fin n) (Fin p) ℝ →ₗᵢ[ℝ] E)
    {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1)) :
    let r := Real.sqrt (p : ℝ)
    let hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
    let σ : ℝ → Metric.sphere (0 : E) 1 := fun t ↦
      ⟨r⁻¹ • L (Stiefel.toMatrix (γ t)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hr.le), L.norm_map, norm_toMatrix_eq_sqrt,
          inv_mul_cancel₀ hr.ne']⟩
    Manifold.pathELength (𝓡 k)
        (fun t ↦ TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := E) (n := k) r hr) (σ t)) 0 1 =
      Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 := by
  intro r hr σ
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
  let fLift : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p → E :=
    fun U ↦ r⁻¹ • L (Stiefel.toMatrix U)
  have hfLift_sphere : ∀ U, fLift U ∈ Metric.sphere (0 : E) 1 := fun U ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le), L.norm_map, norm_toMatrix_eq_sqrt,
      inv_mul_cancel₀ hr.ne']
  let lift : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p → Metric.sphere (0 : E) 1 :=
    fun U ↦ ⟨fLift U, hfLift_sphere U⟩
  have hlift : ContMDiff (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) (𝓡 k) 1 lift :=
    (((r⁻¹ • L.toContinuousLinearMap).contDiff.contMDiff).comp
      (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1))).codRestrict_sphere
      hfLift_sphere
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 σ (Icc 0 1) := hlift.comp_contMDiffOn hγ
  let g := TauCeti.sphereRoundMetricOfRadius (E := E) (n := k) r hr
  let σr : ℝ → TauCeti.WithMetric g := fun t ↦ TauCeti.WithMetric.toWithMetric g (σ t)
  have hσr : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 σr (Icc 0 1) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hσ
  rw [hσr.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl,
    Stiefel.betaPathELength_eq_ofReal_betaCurveLength zero_lt_one hγ, Stiefel.betaCurveLength_def]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds, Stiefel.betaAmbientBilin_one,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hσt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 k) σ t :=
    (hσ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  have hnorm_scaled :
      ‖TauCeti.Manifold.curveVelocity (𝓡 k) σr t‖ =
        r * ‖TauCeti.Manifold.curveVelocity (𝓡 k) σ t‖ :=
    norm_curveVelocity_toWithMetric_sphere hr hσ ht
  have hcomp := TauCeti.Manifold.hasDerivAt_comp_curve
    ((contMDiff_coe_sphere (E := E) (n := k) (σ t)).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hσt)
  have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin p) ℝ) 1 (Stiefel.toMatrix ∘ γ) t :=
    (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).contMDiffAt.comp t
      (hγ.contMDiffAt hnhds)
  have hd : DifferentiableAt ℝ (Stiefel.toMatrix ∘ γ) t :=
    (hm.mdifferentiableAt one_ne_zero).differentiableAt
  have hderiv :
      HasDerivAt (fun s ↦ (σ s : E)) (r⁻¹ • L (deriv (Stiefel.toMatrix ∘ γ) t)) t := by
    have hcomp2 :=
      (r⁻¹ • L.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.coe_coe,
      LinearIsometry.coe_toContinuousLinearMap] using hcomp2
  have heqv := hcomp.unique hderiv
  rw [hnorm_scaled, TauCeti.norm_tangentSpace_sphere, heqv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hr.le), L.norm_map, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- **Curve-length equivalence under vectorization (`\label{lem:equivalentlength}`).**
For $1 \le n$, $1 \le p$, and any $C^1$ curve $\gamma : [0, 1] \to \mathrm{St}(n, p)$, its
Euclidean Stiefel length equals the spherical arc length of $\mathrm{vec}(\gamma) / \sqrt{p}$ in
$\mathbb{S}_{\sqrt{p}}^{np - 1}$. -/
theorem lem_equivalentlength {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1)) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n * p))) = (n * p - 1) + 1) :=
      fact_finrank_euclideanSpace_pred (Nat.mul_pos hn hp)
    Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 =
      Manifold.pathELength (𝓡 (n * p - 1))
        (fun t ↦ TauCeti.WithMetric.toWithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n * p)))
            (n := n * p - 1) (Real.sqrt (p : ℝ)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)))
          (vecToSphereMap hp (γ t))) 0 1 := by
  intro _
  have h :=
    (betaPathELength_one_eq_pathELength_sphere_lift (k := n * p - 1) hp (vecMatLI n p) hγ).symm
  refine h.trans (congrArg (fun f ↦ Manifold.pathELength (𝓡 (n * p - 1)) f 0 1) (funext fun t ↦ ?_))
  congr 1
  exact Subtype.ext (by simp [vecMat_def])

end EquivalentLength

/-! ### 3. Analytic lower bounds on $d_{\mathrm{E}}$ and $d_\beta$ -/

section LowerBounds

private lemma not_joined_of_ne_fin_one {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1}
    (hne : U ≠ Ũ) : ¬ Joined U Ũ := by
  intro ⟨γ⟩
  let f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1 → ℝ := fun W ↦ Stiefel.toMatrix W 0 0
  have hf_cont : Continuous f :=
    (continuous_apply (0 : Fin 1)).comp
      ((continuous_apply (0 : Fin 1)).comp (Stiefel.contMDiff_toMatrix (r := 1)).continuous)
  have hf_sq : ∀ W, f W ^ 2 = 1 := fun W ↦ by
    have h00 := congr_fun (congr_fun (Stiefel.transpose_toMatrix_mul_self W) 0) 0
    simpa [f, Matrix.mul_apply, sq] using h00
  have hf_ne : f U ≠ f Ũ := by
    intro heq
    apply hne
    apply Stiefel.toMatrix_injective
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact heq
  have h0_mem : (0 : ℝ) ∈ Icc (min (f U) (f Ũ)) (max (f U) (f Ũ)) := by
    rcases sq_eq_one_iff.mp (hf_sq U) with hU | hU <;>
      rcases sq_eq_one_iff.mp (hf_sq Ũ) with hŨ | hŨ <;>
      simp_all
  let g : ℝ → ℝ := fun t ↦ f (γ (projIcc 0 1 zero_le_one t))
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hf_cont.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  have hg0 : g 0 = f U := by simp [g, projIcc_left]
  have hg1 : g 1 = f Ũ := by simp [g, projIcc_right]
  have hzero : ∃ t ∈ Icc (0 : ℝ) 1, g t = 0 := by
    rcases le_total (f U) (f Ũ) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, ← hg0, ← hg1] at h0_mem
      exact intermediate_value_Icc zero_le_one hg_cont h0_mem
    · rw [min_eq_right hle, max_eq_left hle, ← hg0, ← hg1] at h0_mem
      exact intermediate_value_Icc' zero_le_one hg_cont h0_mem
  obtain ⟨t, _, ht⟩ := hzero
  have hsq := hf_sq (γ (projIcc 0 1 zero_le_one t))
  change (g t) ^ 2 = 1 at hsq
  rw [ht, zero_pow two_ne_zero] at hsq
  norm_num at hsq

/-- **Lower bound on Euclidean Stiefel distance (`\label{thm:Euclideanlowerbound}`), extended.**
For all $n, p \in \mathbb{N}$ and $U, \tilde{U} \in \mathrm{St}(n, p)$,
$2 \sqrt{p} \arcsin(\|U - \tilde{U}\|_{\mathrm{F}} / (2\sqrt{p})) \le
d_{\mathrm{E}}^{\mathrm{ext}}(U, \tilde{U})$. -/
theorem thm_Euclideanlowerbound_edist (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ENNReal.ofReal (2 * Real.sqrt (p : ℝ) *
        Real.arcsin (‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ / (2 * Real.sqrt (p : ℝ)))) ≤
      euclideanEDist n p U Ũ := by
  by_cases hp0 : p = 0
  · subst hp0
    simp
  · have hp : 1 ≤ p := Nat.pos_of_ne_zero hp0
    obtain ⟨hpn, _⟩ := Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)
    have hpn' : p ≤ n := by simpa using hpn
    have hn : 1 ≤ n := hp.trans hpn'
    by_cases hnp : n * p ≤ 1
    · have hn1 : n = 1 := by nlinarith
      have hp1 : p = 1 := by nlinarith
      subst hn1; subst hp1
      by_cases heq : U = Ũ
      · subst heq
        simp
      · have htop : euclideanEDist 1 1 U Ũ = ⊤ := by
          by_contra hne
          rw [euclideanEDist_def] at hne
          exact not_joined_of_ne_fin_one heq
            (Stiefel.joined_of_betaEDist_lt_top (lt_top_iff_ne_top.mpr hne))
        rw [htop]
        exact le_top
    · have hk : 1 ≤ n * p - 1 := by omega
      have hnp_eq : n * p = (n * p - 1) + 1 := by omega
      let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) =
          (n * p - 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
      let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
      let iso : EuclideanSpace ℝ (Fin (n * p)) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin ((n * p - 1) + 1)) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hnp_eq)
      let L : Matrix (Fin n) (Fin p) ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n * p - 1) + 1)) :=
        iso.toLinearIsometry.comp (vecMatLI n p)
      let r : ℝ := Real.sqrt (p : ℝ)
      have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
      let g := TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) (n := n * p - 1) r hr
      let liftFun : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p →
          EuclideanSpace ℝ (Fin ((n * p - 1) + 1)) :=
        fun W ↦ r⁻¹ • L (Stiefel.toMatrix W)
      have hlift_sphere : ∀ W, liftFun W ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) 1 := fun W ↦ by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hr.le), L.norm_map, norm_toMatrix_eq_sqrt,
          inv_mul_cancel₀ hr.ne']
      let v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) 1 :=
        fun W ↦ ⟨liftFun W, hlift_sphere W⟩
      have hv_cd : ContMDiff (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          (𝓡 (n * p - 1)) 1 v :=
        (((r⁻¹ • L.toContinuousLinearMap).contDiff.contMDiff).comp
          (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1))).codRestrict_sphere
          hlift_sphere
      have hsph := prop_vecdist_edist hk hr (v U) (v Ũ)
      have hchord : ‖r • (v U).1 - r • (v Ũ).1‖ = ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ := by
        simp only [v, liftFun, smul_inv_smul₀ hr.ne', ← L.map_sub, L.norm_map]
      rw [hchord] at hsph
      rw [← hsph, euclideanEDist_def, Stiefel.betaEDist_def]
      refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γr h0 h1 hγr ↦ ?_
      let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦ (γr t).ofWithMetric
      have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
          γ (Icc 0 1) :=
        TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγr
      have hγ_eq : Manifold.pathELength (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          γr 0 1 = Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 := by
        rw [Stiefel.betaPathELength_def,
          show (fun t ↦ Stiefel.toWithBeta zero_lt_one (γ t)) = γr from funext fun t ↦ by
            dsimp [γ]; rw [← Stiefel.ofWithBeta_def, Stiefel.toWithBeta_ofWithBeta]]
      rw [hγ_eq, ← betaPathELength_one_eq_pathELength_sphere_lift (k := n * p - 1) hp L hγ]
      let σr : ℝ → TauCeti.WithMetric g :=
        fun t ↦ TauCeti.WithMetric.toWithMetric g (v (γ t))
      have hσr : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n * p - 1)) 1 σr (Icc 0 1) :=
        (TauCeti.WithMetric.contMDiff_toWithMetric.comp hv_cd).comp_contMDiffOn hγ
      have h0' : σr 0 = TauCeti.WithMetric.toWithMetric g (v U) := by simp [σr, γ, h0]
      have h1' : σr 1 = TauCeti.WithMetric.toWithMetric g (v Ũ) := by simp [σr, γ, h1]
      exact Manifold.riemannianEDist_le_pathELength hσr h0' h1' zero_le_one

/-- **Theorem 5.3 (`\label{thm:Euclideanlowerbound}`), joined pairs.**
For any joined pair $U, \tilde{U} \in \mathrm{St}(n, p)$,
$2\sqrt{p}\arcsin(\|U - \tilde{U}\|_{\mathrm{F}} / (2\sqrt{p})) \le
d_{\mathrm{E}}(U, \tilde{U})$. -/
theorem thm_Euclideanlowerbound_of_joined {n p : ℕ}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p} (hJ : Joined U Ũ) :
    2 * Real.sqrt (p : ℝ) *
        Real.arcsin (‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ / (2 * Real.sqrt (p : ℝ))) ≤
      euclideanDist n p U Ũ := by
  have hfin : euclideanEDist n p U Ũ ≠ ⊤ := by
    rw [euclideanEDist_def]
    exact (Stiefel.betaEDist_lt_top_of_joined zero_lt_one hJ).ne
  have h0 : 0 ≤ 2 * Real.sqrt (p : ℝ) *
      Real.arcsin (‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ / (2 * Real.sqrt (p : ℝ))) :=
    mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity))
  simpa only [euclideanDist_def, Stiefel.betaDist_def, euclideanEDist_def,
    ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono hfin (thm_Euclideanlowerbound_edist n p U Ũ)

/-- **Theorem 5.3 (`\label{thm:Euclideanlowerbound}`).**
When $p < n$, for all $U, \tilde{U} \in \mathrm{St}(n, p)$,
$2\sqrt{p}\arcsin(\|U - \tilde{U}\|_{\mathrm{F}} / (2\sqrt{p})) \le
d_{\mathrm{E}}(U, \tilde{U})$. -/
theorem thm_Euclideanlowerbound {n p : ℕ} (hpn : p < n)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    2 * Real.sqrt (p : ℝ) *
        Real.arcsin (‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ / (2 * Real.sqrt (p : ℝ))) ≤
      euclideanDist n p U Ũ := by
  let _ := Stiefel.pathConnectedSpace_stiefel_euclidean hpn
  exact thm_Euclideanlowerbound_of_joined (PathConnectedSpace.joined U Ũ)

/-- **Corollary 5.4 (`\label{cor:betalowerbound}`), extended distance.**
For all $n, p \in \mathbb{N}$, $\beta > 0$, and $U, \tilde{U} \in \mathrm{St}(n, p)$,
$\widehat{m}_\beta(\|U - \tilde{U}\|_{\mathrm{F}}) \le
d_\beta^{\mathrm{ext}}(U, \tilde{U})$. -/
theorem cor_betalowerbound_edist (n p : ℕ) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ENNReal.ofReal (mHatBeta p β ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖) ≤
      Stiefel.betaEDist (Fin n) p β hβ U Ũ := by
  have hc := (cor_allbounds_edist hβ zero_lt_one U Ũ).1
  rw [div_one, ← euclideanEDist_def] at hc
  have hmin0 : 0 ≤ min 1 (Real.sqrt β) := le_min zero_le_one (Real.sqrt_nonneg β)
  rw [mHatBeta_def, ENNReal.ofReal_mul hmin0]
  exact (mul_le_mul_right (thm_Euclideanlowerbound_edist n p U Ũ) _).trans hc

/-- **Corollary 5.4 (`\label{cor:betalowerbound}`), joined pairs.**
For any $\beta > 0$ and joined pair $U, \tilde{U} \in \mathrm{St}(n, p)$,
$\widehat{m}_\beta(\|U - \tilde{U}\|_{\mathrm{F}}) \le d_\beta(U, \tilde{U})$. -/
theorem cor_betalowerbound_of_joined {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p} (hJ : Joined U Ũ) :
    mHatBeta p β ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ ≤
      Stiefel.betaDist (Fin n) p β hβ U Ũ := by
  have hfin : Stiefel.betaEDist (Fin n) p β hβ U Ũ ≠ ⊤ :=
    (Stiefel.betaEDist_lt_top_of_joined hβ hJ).ne
  have hm0 : 0 ≤ mHatBeta p β ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ := by
    rw [mHatBeta_def]
    exact mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg β))
      (mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity)))
  simpa only [Stiefel.betaDist_def, ENNReal.toReal_ofReal hm0] using
    ENNReal.toReal_mono hfin (cor_betalowerbound_edist n p hβ U Ũ)

/-- **Corollary 5.4 (`\label{cor:betalowerbound}`).**
When $p < n$ and $\beta > 0$, for all $U, \tilde{U} \in \mathrm{St}(n, p)$,
$\widehat{m}_\beta(\|U - \tilde{U}\|_{\mathrm{F}}) \le d_\beta(U, \tilde{U})$. -/
theorem cor_betalowerbound {n p : ℕ} (hpn : p < n) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    mHatBeta p β ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ ≤
      Stiefel.betaDist (Fin n) p β hβ U Ũ := by
  let _ := Stiefel.pathConnectedSpace_stiefel_euclidean hpn
  exact cor_betalowerbound_of_joined hβ (PathConnectedSpace.joined U Ũ)

/-- When $p < n$, $\beta > 0$, and $\delta \in [0, 2\sqrt{p}]$, the analytic bound satisfies
$\widehat{m}_\beta(\delta) \le m_\beta(\delta)$. -/
theorem mHatBeta_le_mBeta {n p : ℕ} (hpn : p < n) {β : ℝ} (hβ : 0 < β) {δ : ℝ}
    (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    mHatBeta p β δ ≤ mBeta n p β hβ δ := by
  obtain ⟨U₀, Ũ₀, hδ₀⟩ := lem_frobenius_diameter hpn hδ
  rw [mBeta_def]
  refine le_csInf ⟨Stiefel.betaDist (Fin n) p β hβ U₀ Ũ₀, U₀, Ũ₀, ?_, rfl⟩ ?_
  · simpa only [norm_sub_rev] using hδ₀
  · rintro d ⟨U, Ũ, hUŨ, rfl⟩
    have hlb := cor_betalowerbound hpn hβ U Ũ
    rwa [norm_sub_rev, hUŨ] at hlb

end LowerBounds

/-! ### 4. Attainment of the lower bound for even $p$ and $\beta \in (0, 1]$ -/

section LowerBoundReached

private lemma frobenius_norm_sq_eq_trace {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_mul_left_of_stiefel {m k l : Type*}
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]
    {W : Matrix m k ℝ} (hW : Wᵀ * W = 1) (X : Matrix k l ℝ) : ‖W * X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Wᵀ W, hW, Matrix.mul_one]

private lemma frobenius_norm_sq_mul_right_of_orth {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {Q : Matrix k k ℝ} (hQ : Q * Qᵀ = 1) : ‖X * Q‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace,
    Matrix.trace_mul_comm (X * Q)ᵀ (X * Q), Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc X Q Qᵀ, hQ, Matrix.mul_one, Matrix.trace_mul_comm]

/-- Orthogonality of $U Q G_p(\theta) Q^\top$ for $U \in \mathrm{St}(n, p)$ and
$Q \in \mathrm{O}(p)$. -/
theorem transpose_mul_conj_blockRotG_mul_self {n p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) (θ : ℝ) :
    (Stiefel.toMatrix U * (Q : Matrix (Fin p) (Fin p) ℝ) * blockRotG p θ *
        (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ)ᵀ *
      (Stiefel.toMatrix U * (Q : Matrix (Fin p) (Fin p) ℝ) * blockRotG p θ *
        (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ) = 1 := by
  let Qm : Matrix (Fin p) (Fin p) ℝ := Q
  have hQl : Qmᵀ * Qm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp Q.2
  have hQr : Qm * Qmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp Q.2
  calc (Stiefel.toMatrix U * Qm * blockRotG p θ * Qmᵀ)ᵀ *
        (Stiefel.toMatrix U * Qm * blockRotG p θ * Qmᵀ)
      = Qm * (blockRotG p θ)ᵀ * (Qmᵀ * ((Stiefel.toMatrix U)ᵀ * Stiefel.toMatrix U) * Qm) *
          blockRotG p θ * Qmᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Qm * ((blockRotG p θ)ᵀ * blockRotG p θ) * Qmᵀ := by
        rw [Stiefel.transpose_toMatrix_mul_self, Matrix.mul_one, hQl, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [transpose_blockRotG_mul_self, Matrix.mul_one, hQr]

private lemma joined_and_betaDist_le_conj_blockRotG {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) (θ : ℝ) :
    let hM := transpose_mul_conj_blockRotG_mul_self U Q θ
    let Ũ := Stiefel.ofMatrix (Stiefel.toMatrix U * (Q : Matrix (Fin p) (Fin p) ℝ) *
      blockRotG p θ * (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ) hM
    Joined U Ũ ∧ Stiefel.betaDist (Fin n) p β hβ U Ũ ≤ Real.sqrt β * ‖blockSkewA p θ‖ := by
  intro hM Ũ
  let Qm : Matrix (Fin p) (Fin p) ℝ := Q
  have hQl : Qmᵀ * Qm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp Q.2
  have hQr : Qm * Qmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp Q.2
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
  let γ_mat : ℝ → Matrix (Fin n) (Fin p) ℝ :=
    fun t ↦ Stiefel.toMatrix U * Qm * blockRotG p (t * θ) * Qmᵀ
  have hγ_orth : ∀ t, (γ_mat t)ᵀ * γ_mat t = 1 := fun t ↦
    transpose_mul_conj_blockRotG_mul_self U Q (t * θ)
  let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
    fun t ↦ Stiefel.ofMatrix (γ_mat t) (hγ_orth t)
  have hγ_exp : ∀ t, γ_mat t =
      (Stiefel.toMatrix U * Qm) * NormedSpace.exp (t • blockSkewA p θ) * Qmᵀ := fun t ↦ by
    simp only [γ_mat, smul_blockSkewA, exp_blockSkewA]
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ Stiefel.toMatrix U * Qm * X * Qmᵀ
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
      (‖Stiefel.toMatrix U * Qm‖ * ‖Qmᵀ‖) fun X ↦ by
        calc ‖Stiefel.toMatrix U * Qm * X * Qmᵀ‖
            ≤ ‖Stiefel.toMatrix U * Qm * X‖ * ‖Qmᵀ‖ := Matrix.frobenius_norm_mul _ _
          _ ≤ (‖Stiefel.toMatrix U * Qm‖ * ‖X‖) * ‖Qmᵀ‖ :=
              mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
          _ = ‖Stiefel.toMatrix U * Qm‖ * ‖Qmᵀ‖ * ‖X‖ := by ring
  have hL : ∀ X, L X = Stiefel.toMatrix U * Qm * X * Qmᵀ := fun _ ↦ rfl
  have hγ_cd : ContDiff ℝ 1 γ_mat := by
    have hexp_cd : ContDiff ℝ 1 (fun t : ℝ ↦ NormedSpace.exp (t • blockSkewA p θ)) :=
      (TauCeti.contDiff_exp_smul (blockSkewA p θ)).of_le le_top
    rw [show γ_mat = fun t ↦ L (NormedSpace.exp (t • blockSkewA p θ)) from
      funext fun t ↦ by rw [hγ_exp t, hL]]
    exact L.contDiff.comp hexp_cd
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
      γ (Icc 0 1) :=
    (Stiefel.codRestrict_stiefel_of_matrix hγ_cd.contMDiff hγ_orth).contMDiffOn
  have hγ0 : γ 0 = U := Stiefel.toMatrix_injective <| by
    dsimp [γ, γ_mat]
    rw [Stiefel.toMatrix_ofMatrix, zero_mul, blockRotG_zero, Matrix.mul_one, Matrix.mul_assoc,
      hQr, Matrix.mul_one]
  have hγ1 : γ 1 = Ũ := Stiefel.toMatrix_injective <| by
    simp [γ, γ_mat, Ũ, Qm]
  have hJ : Joined U Ũ :=
    ⟨{ toFun := fun t ↦ γ t.1
       continuous_toFun := hγ_smooth.continuousOn.comp_continuous continuous_subtype_val
         fun t ↦ t.2
       source' := hγ0
       target' := hγ1 }⟩
  refine ⟨hJ, ?_⟩
  refine (Stiefel.betaDist_le_betaCurveLength hβ hγ_smooth hγ0 hγ1).trans ?_
  rw [Stiefel.betaCurveLength_def]
  have hderiv : ∀ t : ℝ,
      deriv (Stiefel.toMatrix ∘ γ) t = γ_mat t * (Qm * blockSkewA p θ * Qmᵀ) := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ Stiefel.toMatrix (γ s))
        (Stiefel.toMatrix U * Qm * (NormedSpace.exp (t • blockSkewA p θ) * blockSkewA p θ) *
          Qmᵀ) t :=
      ((L.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const (blockSkewA p θ) t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          change Stiefel.toMatrix (γ s) = L (NormedSpace.exp (s • blockSkewA p θ))
          rw [Stiefel.toMatrix_ofMatrix, hγ_exp s, hL])).congr_deriv rfl
    rw [show (Stiefel.toMatrix ∘ γ) = fun s ↦ Stiefel.toMatrix (γ s) from rfl, hd.deriv,
      smul_blockSkewA, exp_blockSkewA]
    simp only [γ_mat, Matrix.mul_assoc, ← Matrix.mul_assoc Qmᵀ Qm, hQl, Matrix.one_mul]
  have hintegrand : ∀ t : ℝ,
      Real.sqrt (Stiefel.betaAmbientBilin (Fin n) p β ((Stiefel.toMatrix ∘ γ) t)
        (deriv (Stiefel.toMatrix ∘ γ) t) (deriv (Stiefel.toMatrix ∘ γ) t)) =
        Real.sqrt β * ‖blockSkewA p θ‖ := fun t ↦ by
    have hUγ : (γ_mat t)ᵀ * γ_mat t = 1 := hγ_orth t
    let A' := Qm * blockSkewA p θ * Qmᵀ
    have hγt : (Stiefel.toMatrix ∘ γ) t = γ_mat t := Stiefel.toMatrix_ofMatrix _ _
    rw [hγt, hderiv t, Stiefel.betaAmbientBilin_self_eq β hUγ]
    have hv : (γ_mat t)ᵀ * (γ_mat t * A') = A' := by rw [← Matrix.mul_assoc, hUγ, Matrix.one_mul]
    have hh : (1 - γ_mat t * (γ_mat t)ᵀ) * (γ_mat t * A') = 0 := by
      calc (1 - γ_mat t * (γ_mat t)ᵀ) * (γ_mat t * A')
          = γ_mat t * A' - γ_mat t * ((γ_mat t)ᵀ * γ_mat t) * A' := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hUγ, Matrix.mul_one, sub_self]
    rw [hv, hh, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_mul hβ.le, Real.sqrt_sq (norm_nonneg _)]
    have hA' : ‖A'‖ = ‖blockSkewA p θ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      dsimp only [A']
      rw [frobenius_norm_sq_mul_right_of_orth _ hQl,
        frobenius_norm_sq_mul_left_of_stiefel hQl]
    rw [hA']
  simp_rw [hintegrand]
  simp

/-- **Theorem 5.5 (`\label{thm:lowerboundreached}`), pointwise orthogonal-rotation identity.**
When $p$ is even, $\beta \in (0, 1]$, and $\theta \in [0, \pi]$, the Stiefel frame
$\tilde{U} = U Q G_p(\theta) Q^\top$ satisfies
$\|U - \tilde{U}\|_{\mathrm{F}} = 2\sqrt{p}\sin(\theta / 2)$ and
$d_\beta(U, \tilde{U}) = \sqrt{\beta p}\,\theta$. -/
theorem thm_lowerboundreached_of_orth {n p : ℕ} (hp : Even p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
    let hM := transpose_mul_conj_blockRotG_mul_self U Q θ
    let Ũ := Stiefel.ofMatrix (Stiefel.toMatrix U * (Q : Matrix (Fin p) (Fin p) ℝ) *
      blockRotG p θ * (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ) hM
    ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = 2 * Real.sqrt (p : ℝ) * Real.sin (θ / 2) ∧
      Stiefel.betaDist (Fin n) p β hβ0 U Ũ = Real.sqrt (β * (p : ℝ)) * θ := by
  intro hM Ũ
  have hsin0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hnorm_sq : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ ^ 2 =
      (2 * Real.sqrt (p : ℝ) * Real.sin (θ / 2)) ^ 2 := by
    rw [Stiefel.toMatrix_ofMatrix, norm_sub_rev,
      norm_sq_mul_conj_blockRotG_sub_self_of_even hp (Stiefel.transpose_toMatrix_mul_self U) Q θ,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hnorm : ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ =
      2 * Real.sqrt (p : ℝ) * Real.sin (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  refine ⟨hnorm, ?_⟩
  obtain ⟨hJ, hle⟩ := joined_and_betaDist_le_conj_blockRotG hβ0 U Q θ
  have hA_norm : ‖blockSkewA p θ‖ = Real.sqrt (p : ℝ) * θ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hθ.1)).mp ?_
    rw [norm_sq_blockSkewA_of_even hp θ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hle' : Stiefel.betaDist (Fin n) p β hβ0 U Ũ ≤ Real.sqrt (β * (p : ℝ)) * θ := by
    rw [hA_norm, ← mul_assoc, ← Real.sqrt_mul hβ0.le] at hle
    exact hle
  have hlb := cor_betalowerbound_of_joined hβ0 hJ
  have hmin : min 1 (Real.sqrt β) = Real.sqrt β := min_eq_right (Real.sqrt_le_one.mpr hβ1)
  have hge : Real.sqrt (β * (p : ℝ)) * θ ≤ Stiefel.betaDist (Fin n) p β hβ0 U Ũ := by
    rw [mHatBeta_def, hmin, hnorm] at hlb
    by_cases hp0 : p = 0
    · subst hp0
      simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul]
      exact Stiefel.betaDist_nonneg hβ0 U Ũ
    · have hp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0))
      have hdiv : (2 * Real.sqrt (p : ℝ) * Real.sin (θ / 2)) / (2 * Real.sqrt (p : ℝ)) =
          Real.sin (θ / 2) := by
        field_simp
      rw [hdiv, Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])] at hlb
      rw [Real.sqrt_mul hβ0.le]
      nlinarith
  exact le_antisymm hle' hge

/-- If $\delta \in [0, 2\sqrt{0}]$, then $\delta = 0$. -/
theorem eq_zero_of_mem_Icc_two_mul_sqrt_zero {δ : ℝ}
    (hδ : δ ∈ Icc 0 (2 * Real.sqrt ((0 : ℕ) : ℝ))) : δ = 0 := by
  have h2 := hδ.2
  simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero] at h2
  linarith [hδ.1]

/-- For $p \in \mathbb{N}$ and $\delta \in [0, 2\sqrt{p}]$, the normalized chord ratio
$\delta / (2\sqrt{p})$ lies in $[0, 1]$. -/
theorem div_two_mul_sqrt_mem_Icc {p : ℕ} {δ : ℝ}
    (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    δ / (2 * Real.sqrt (p : ℝ)) ∈ Icc 0 1 := by
  refine ⟨div_nonneg hδ.1 (by positivity), ?_⟩
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hpos : 0 < 2 * Real.sqrt (p : ℝ) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)))
    exact (div_le_one hpos).mpr hδ.2

/-- For $p \in \mathbb{N}$ and $\delta \in [0, 2\sqrt{p}]$, the geodesic angle
$2\arcsin(\delta / (2\sqrt{p}))$ lies in $[0, \pi]$. -/
theorem two_mul_arcsin_div_two_mul_sqrt_mem_Icc {p : ℕ} {δ : ℝ}
    (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    2 * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) ∈ Icc 0 Real.pi :=
  have harg := div_two_mul_sqrt_mem_Icc hδ
  ⟨mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr harg.1),
    by linarith [Real.arcsin_le_pi_div_two (δ / (2 * Real.sqrt (p : ℝ)))]⟩

/-- For $p \in \mathbb{N}$ and $\delta \in [0, 2\sqrt{p}]$,
$2\sqrt{p}\sin(\arcsin(\delta / (2\sqrt{p}))) = \delta$. -/
theorem two_mul_sqrt_mul_sin_arcsin {p : ℕ} {δ : ℝ}
    (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    2 * Real.sqrt (p : ℝ) * Real.sin (Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))) = δ := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [eq_zero_of_mem_Icc_two_mul_sqrt_zero hδ]
    simp
  · have harg := div_two_mul_sqrt_mem_Icc hδ
    have hpos : 0 < 2 * Real.sqrt (p : ℝ) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)))
    rw [Real.sin_arcsin (by linarith [harg.1]) harg.2]
    field_simp [hpos.ne']

/-- **Theorem 5.5 (`\label{thm:lowerboundreached}`), uniform parameter existence.**
When $p$ is even, $\beta \in (0, 1]$, and $\delta \in [0, 2\sqrt{p}]$, there exists
$\theta \in [0, \pi]$ such that for all $U \in \mathrm{St}(n, p)$ and $Q \in \mathrm{O}(p)$,
$\tilde{U} = U Q G_p(\theta) Q^\top$ satisfies $\|U - \tilde{U}\|_{\mathrm{F}} = \delta$ and
$d_\beta(U, \tilde{U}) = 2\sqrt{\beta p}\arcsin(\delta / (2\sqrt{p}))$. -/
theorem thm_lowerboundreached_pair {n p : ℕ} (hp : Even p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    ∃ θ ∈ Icc (0 : ℝ) Real.pi,
      ∀ (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
        (Q : Matrix.orthogonalGroup (Fin p) ℝ),
        let hM := transpose_mul_conj_blockRotG_mul_self U Q θ
        let Ũ := Stiefel.ofMatrix (Stiefel.toMatrix U * (Q : Matrix (Fin p) (Fin p) ℝ) *
          blockRotG p θ * (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ) hM
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
          Stiefel.betaDist (Fin n) p β hβ0 U Ũ =
            2 * Real.sqrt (β * (p : ℝ)) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
  let θ : ℝ := 2 * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))
  have hθ : θ ∈ Icc (0 : ℝ) Real.pi := two_mul_arcsin_div_two_mul_sqrt_mem_Icc hδ
  refine ⟨θ, hθ, fun U Q ↦ ?_⟩
  obtain ⟨hnorm, hdist⟩ := thm_lowerboundreached_of_orth hp hβ0 hβ1 hθ U Q
  refine ⟨?_, ?_⟩
  · rw [hnorm, show θ / 2 = Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) by dsimp [θ]; ring]
    exact two_mul_sqrt_mul_sin_arcsin hδ
  · rw [hdist]
    dsimp only [θ]
    ring

/-- **Theorem 5.5 (`\label{thm:lowerboundreached}`).**
When $p$ is even, $p < n$, $\beta \in (0, 1]$, and $\delta \in [0, 2\sqrt{p}]$, the lower bound
is attained by $U Q G_p(\theta) Q^\top$ and $\widehat{m}_\beta(\delta) = m_\beta(\delta)$. -/
theorem thm_lowerboundreached {n p : ℕ} (hp : Even p) (hpn : p < n) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {δ : ℝ} (hδ : δ ∈ Icc 0 (2 * Real.sqrt (p : ℝ))) :
    (∃ θ ∈ Icc (0 : ℝ) Real.pi,
      ∀ (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
        (Q : Matrix.orthogonalGroup (Fin p) ℝ),
        let hM := transpose_mul_conj_blockRotG_mul_self U Q θ
        let Ũ := Stiefel.ofMatrix (Stiefel.toMatrix U * (Q : Matrix (Fin p) (Fin p) ℝ) *
          blockRotG p θ * (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ) hM
        ‖Stiefel.toMatrix U - Stiefel.toMatrix Ũ‖ = δ ∧
          Stiefel.betaDist (Fin n) p β hβ0 U Ũ =
            2 * Real.sqrt (β * (p : ℝ)) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))) ∧
      mHatBeta p β δ = mBeta n p β hβ0 δ := by
  obtain ⟨θ, hθ, hpair⟩ := thm_lowerboundreached_pair hp hβ0 hβ1 hδ
  refine ⟨⟨θ, hθ, hpair⟩, ?_⟩
  refine le_antisymm (mHatBeta_le_mBeta hpn hβ0 hδ) ?_
  obtain ⟨hnorm, hdist⟩ := hpair (rectIdStiefel hpn.le) 1
  have hm_le := mBeta_le_of_dist_eq (δ := δ) hβ0 (by rw [norm_sub_rev]; exact hnorm)
  have hmin : min 1 (Real.sqrt β) = Real.sqrt β := min_eq_right (Real.sqrt_le_one.mpr hβ1)
  have hhat : mHatBeta p β δ =
      2 * Real.sqrt (β * (p : ℝ)) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) := by
    rw [mHatBeta_def, hmin, Real.sqrt_mul hβ0.le]
    ring
  linarith

end LowerBoundReached

end

end Papers.arxiv_2408_07072

