module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
"Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality",
arXiv:2407.05212 (v1, 2024-07-06 preprint), https://arxiv.org/abs/2407.05212v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_05212.Defs

import PaperLib.Analysis.Sobolev.HalfLineRellich.LogHardy
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Polar Gradient, Spherical Fourier Mode Calculus, and Gradient Parseval Identities

This module derives the Euclidean polar gradient identity, smooth radial calculus for spherical
Fourier modes `sphericalFourierMode`, and the radial, spherical-gradient, and full-gradient Parseval
decompositions on $B_n(0; R)$.

## Main declarations

* `Papers.arxiv_2407_05212.gradNormSq_smul_eq`: polar decomposition of $|\nabla f(r\theta)|^2$.
* `Papers.arxiv_2407_05212.posModeCutoff`, `Papers.arxiv_2407_05212.posModeCutoff_def`,
  `Papers.arxiv_2407_05212.posModeCutoff_of_pos`,
  `Papers.arxiv_2407_05212.posModeCutoff_of_nonpos`: positive-ray
  cutoff $F_+(r) = \mathbf{1}_{(0,\infty)}(r) F(r)$.
* `Papers.arxiv_2407_05212.exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero`: radial
  isolation for
  functions compactly supported in $B_n(0; R) \setminus \{0\}$.
* `Papers.arxiv_2407_05212.contDiff_sphericalFourierMode`,
  `Papers.arxiv_2407_05212.hasDerivAt_sphericalFourierMode`,
  `Papers.arxiv_2407_05212.deriv_sphericalFourierMode`,
  `Papers.arxiv_2407_05212.iteratedDeriv_two_sphericalFourierMode`: smoothness and radial
  differentiation
  under the sphere integral for `sphericalFourierMode`.
* `Papers.arxiv_2407_05212.contDiff_posModeCutoff_sphericalFourierMode`,
  `Papers.arxiv_2407_05212.hasCompactSupport_and_tsupport_posModeCutoff_sphericalFourierMode`,
  `Papers.arxiv_2407_05212.deriv_posModeCutoff_sphericalFourierMode_eq`,
  `Papers.arxiv_2407_05212.iteratedDeriv_two_posModeCutoff_sphericalFourierMode_eq`: support and
  derivative
  preservation for cut-off modes on $(0, R)$.
* `Papers.arxiv_2407_05212.sphereIdxEquiv`,
  `Papers.arxiv_2407_05212.sphericalHarmonicModeBasis_eq_sphereHarmonicBasis`,
  `Papers.arxiv_2407_05212.sphericalFourierMode_eq_sphereFourierCoeff`,
  `Papers.arxiv_2407_05212.deriv_sphericalFourierMode_eq_sphereFourierCoeff`,
  `Papers.arxiv_2407_05212.re_deriv_sphericalFourierMode`,
  `Papers.arxiv_2407_05212.im_deriv_sphericalFourierMode`:
  canonical index equivalence and Fourier coefficient bridges.
* `Papers.arxiv_2407_05212.hasSum_integral_Ioo_of_nonneg`,
  `Papers.arxiv_2407_05212.integrableOn_ball_weight_mul_of_tsupport`,
  `Papers.arxiv_2407_05212.continuous_sphereIntegral_param`: monotone-convergence interchange on
  $(0, R)$,
  ball weighted integrability, and parameter-dependent sphere integral continuity.
* `Papers.arxiv_2407_05212.hasSum_integral_radialDeriv_mode_sq`,
  `Papers.arxiv_2407_05212.hasSum_integral_sphereGrad_mode_sq`,
  `Papers.arxiv_2407_05212.hasSum_integral_ball_gradNormSq`: weighted radial, angular, and
  full-gradient
  Parseval decompositions on $B_n(0; R)$.

## Source correspondence

* `main.tex` (`arXiv:2407.05212v2`, Section 2):
  * `(2.5a)`: `Papers.arxiv_2407_05212.gradNormSq_smul_eq`.
  * `\label{l2.2}` / `(2.4a)`, `(2.11b)`, `(2.12b)`, `(2.13b)`:
    `Papers.arxiv_2407_05212.hasSum_integral_ball_gradNormSq`,
    `Papers.arxiv_2407_05212.hasSum_integral_radialDeriv_mode_sq`,
    `Papers.arxiv_2407_05212.hasSum_integral_sphereGrad_mode_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set Topology
open scoped ContDiff ComplexConjugate Gradient InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_05212

open MeasureTheory PaperLib.MeasureTheory

/-! ### Section 1: Euclidean polar gradient decomposition -/

section PolarGradient

private lemma norm_gradient_smul_eq_real {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hu : DifferentiableAt ℝ u (r • (θ : EuclideanSpace ℝ (Fin n)))) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    ‖gradient u (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
      deriv (fun t : ℝ ↦ u (t • (θ : EuclideanSpace ℝ (Fin n)))) r ^ 2 +
        r⁻¹ ^ 2 * ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            u (r • (q : EuclideanSpace ℝ (Fin n)))) θ‖ ^ 2 := by
  intro _
  let E := EuclideanSpace ℝ (Fin n)
  let a : E := gradient u (r • (θ : E))
  have ha : ∀ z : E, ⟪a, z⟫_ℝ = fderiv ℝ u (r • (θ : E)) z := fun z ↦ by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hrad : deriv (fun t : ℝ ↦ u (t • (θ : E))) r = ⟪a, (θ : E)⟫_ℝ := by
    have hs : HasDerivAt (fun t : ℝ ↦ t • (θ : E)) (θ : E) r := by
      simpa using (hasDerivAt_id r).smul_const (θ : E)
    change deriv (u ∘ fun t : ℝ ↦ t • (θ : E)) r = ⟪a, (θ : E)⟫_ℝ
    rw [(hu.hasFDerivAt.comp_hasDerivAt r hs).deriv, ha]
  have hsph_eq : TauCeti.Manifold.mgradient (𝓡 (n - 1))
      (fun q : Metric.sphere (0 : E) 1 ↦ u (r • (q : E))) θ =
      r • TauCeti.Manifold.mgradient (𝓡 (n - 1))
        (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E)) θ := by
    symm
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro ξ
    have hsmul_d : DifferentiableAt ℝ (fun x : E ↦ r • x) (θ : E) :=
      differentiableAt_id.const_smul r
    have hι_md :=
      (contMDiff_coe_sphere (E := E) (n := n - 1) (m := 1) θ).mdifferentiableAt one_ne_zero
    have hfder : fderiv ℝ (fun x : E ↦ r • x) (θ : E) = r • ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id (θ : E)).const_smul r).fderiv
    rw [real_inner_smul_left, TauCeti.Manifold.inner_mgradient, TauCeti.mvfderiv_inner_coe_sphere,
      show (fun q : Metric.sphere (0 : E) 1 ↦ u (r • (q : E))) =
        (u ∘ fun x : E ↦ r • x) ∘ ((↑) : Metric.sphere (0 : E) 1 → E) from funext fun _ ↦ rfl,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt (hu.comp (θ : E) hsmul_d) hι_md ξ,
      fderiv_comp (θ : E) hu hsmul_d, ContinuousLinearMap.comp_apply, hfder,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, ha]
  have hsph_norm : r⁻¹ ^ 2 * ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
      (fun q : Metric.sphere (0 : E) 1 ↦ u (r • (q : E))) θ‖ ^ 2 =
      ‖a‖ ^ 2 - inner ℝ a (θ : E) ^ 2 := by
    rw [hsph_eq, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hr.ne', one_pow, one_mul, TauCeti.norm_mgradient_inner_coe_sphere_sq]
  rw [hrad, hsph_norm]
  ring

/-- Polar decomposition of the squared Euclidean gradient norm at `r • θ` (`r > 0`, `θ ∈ S^{n-1}`):
$|\nabla f(r\theta)|^2 = |\partial_r (f(r\theta))|^2 +
r^{-2} |\nabla_{\mathbb{S}^{n-1}} f(r,\cdot)(\theta)|^2$. -/
theorem gradNormSq_smul_eq {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : DifferentiableAt ℝ f (r • (θ : EuclideanSpace ℝ (Fin n)))) :
    gradNormSq f (r • (θ : EuclideanSpace ℝ (Fin n))) =
      ‖deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r‖ ^ 2 +
        r⁻¹ ^ 2 * sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : Fact (Module.finrank ℝ E = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hre_d : DifferentiableAt ℝ (fun y ↦ RCLike.re (f y)) (r • (θ : E)) :=
    show DifferentiableAt ℝ ((RCLike.reCLM (K := 𝕜)) ∘ f) (r • (θ : E)) from
      ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp (r • (θ : E)) hf.hasFDerivAt).differentiableAt
  have him_d : DifferentiableAt ℝ (fun y ↦ RCLike.im (f y)) (r • (θ : E)) :=
    show DifferentiableAt ℝ ((RCLike.imCLM (K := 𝕜)) ∘ f) (r • (θ : E)) from
      ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp (r • (θ : E)) hf.hasFDerivAt).differentiableAt
  have hs : HasDerivAt (fun t : ℝ ↦ t • (θ : E)) (θ : E) r := by
    simpa using (hasDerivAt_id r).smul_const (θ : E)
  have hcurve : HasDerivAt (fun t : ℝ ↦ f (t • (θ : E))) (fderiv ℝ f (r • (θ : E)) (θ : E)) r :=
    hf.hasFDerivAt.comp_hasDerivAt r hs
  have hd_re : deriv (fun t : ℝ ↦ RCLike.re (f (t • (θ : E)))) r =
      RCLike.re (deriv (fun t : ℝ ↦ f (t • (θ : E))) r) := by
    rw [hcurve.deriv]
    exact ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r hcurve).deriv
  have hd_im : deriv (fun t : ℝ ↦ RCLike.im (f (t • (θ : E)))) r =
      RCLike.im (deriv (fun t : ℝ ↦ f (t • (θ : E))) r) := by
    rw [hcurve.deriv]
    exact ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r hcurve).deriv
  rw [gradNormSq_eq_re_add_im hf, norm_gradient_smul_eq_real hn hr θ hre_d,
    norm_gradient_smul_eq_real hn hr θ him_d, hd_re, hd_im, RCLike.norm_sq_eq_def,
    sphereGradNormSq_smul hn f hr θ]
  ring

end PolarGradient

/-! ### Section 2: Support and radial regularity of spherical Fourier modes -/

section ModeCalculus

/-- Positive-ray cutoff `posModeCutoff F r = if 0 < r then F r else 0` restricting a radial mode
coefficient to `(0, ∞)`. -/
def posModeCutoff {𝕜 : Type*} [Zero 𝕜] (F : ℝ → 𝕜) (r : ℝ) : 𝕜 :=
  if 0 < r then F r else 0

/-- Definitional unfolding of `posModeCutoff`. -/
theorem posModeCutoff_def {𝕜 : Type*} [Zero 𝕜] (F : ℝ → 𝕜) (r : ℝ) :
    posModeCutoff F r = if 0 < r then F r else 0 := rfl

@[simp]
theorem posModeCutoff_of_pos {𝕜 : Type*} [Zero 𝕜] (F : ℝ → 𝕜) {r : ℝ} (hr : 0 < r) :
    posModeCutoff F r = F r :=
  ite_eq_left_iff.mpr fun h ↦ (h hr).elim

@[simp]
theorem posModeCutoff_of_nonpos {𝕜 : Type*} [Zero 𝕜] (F : ℝ → 𝕜) {r : ℝ} (hr : r ≤ 0) :
    posModeCutoff F r = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr h hr).elim

/-- Any function `f : EuclideanSpace ℝ (Fin n) → 𝕜` with compact support contained in
`ball 0 R ∩ {0}ᶜ` has `‖x‖ ∈ Ioo a b` on `tsupport f` for suitable `0 < a < b < R`; in
particular, `r • θ ∉ tsupport f` whenever `|r| ≤ a` or `b ≤ |r|`. -/
theorem exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero {n : ℕ} {𝕜 : Type*} [Zero 𝕜]
    {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R ∧
      (∀ x ∈ tsupport f, ‖x‖ ∈ Ioo a b) ∧
      (∀ r : ℝ, |r| ≤ a ∨ b ≤ |r| →
        ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          r • (θ : EuclideanSpace ℝ (Fin n)) ∉ tsupport f) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · refine ⟨R / 3, 2 * R / 3, by linarith, by linarith, by linarith,
      fun _ hx ↦ (hemp ▸ hx).elim, fun _ _ _ hx ↦ by simp [hemp] at hx⟩
  · obtain ⟨x_min, hmin_mem, hmin⟩ := hsupp.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨x_max, hmax_mem, hmax⟩ := hsupp.exists_isMaxOn hne continuous_norm.continuousOn
    have hm_pos : 0 < ‖x_min‖ := norm_pos_iff.mpr (ht hmin_mem).2
    have hM_lt : ‖x_max‖ < R := mem_ball_zero_iff.mp (ht hmax_mem).1
    have hmM : ‖x_min‖ ≤ ‖x_max‖ := hmin hmax_mem
    refine ⟨‖x_min‖ / 2, (‖x_max‖ + R) / 2, half_pos hm_pos, by linarith, by linarith,
      fun x hx ↦ ?_, fun r hr θ hmem ↦ ?_⟩
    · have hlo : ‖x_min‖ ≤ ‖x‖ := hmin hx
      have hhi : ‖x‖ ≤ ‖x_max‖ := hmax hx
      exact ⟨by linarith, by linarith⟩
    have hnorm : ‖r • (θ : E)‖ = |r| := by
      rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere θ, mul_one]
    have hlow : ‖x_min‖ ≤ |r| := hnorm ▸ hmin hmem
    have hhigh : |r| ≤ ‖x_max‖ := hnorm ▸ hmax hmem
    rcases hr with hlt | hge <;> linarith

private lemma iteratedDeriv_comp_smul_eq {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] {f : E → 𝕜} {m : ℕ∞} (hf : ContDiff ℝ m f)
    {k : ℕ} (hk : (k : ℕ∞) ≤ m) (v : E) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ f (s • v)) t =
      iteratedFDeriv ℝ k f (t • v) (fun _ ↦ v) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hkm : (k : ℕ∞) ≤ m := le_trans (Nat.cast_le.mpr (Nat.le_succ k)) hk
    have heq : iteratedDeriv k (fun s : ℝ ↦ f (s • v)) =
        fun s ↦ iteratedFDeriv ℝ k f (s • v) (fun _ ↦ v) := funext (ih hkm)
    rw [iteratedDeriv_succ, heq]
    have hk_lt : ((k : ℕ) : WithTop ℕ∞) < (m : WithTop ℕ∞) :=
      WithTop.coe_lt_coe.mpr (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk)
    have hdiff_k : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
      hf.differentiable_iteratedFDeriv hk_lt
    have hs : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) 𝕜 (fun _ ↦ v)
    have hdiff_L : DifferentiableAt ℝ (fun y : E ↦ L (iteratedFDeriv ℝ k f y)) (t • v) :=
      L.differentiableAt.comp (t • v) (hdiff_k (t • v))
    have hcomp : HasDerivAt ((fun y : E ↦ L (iteratedFDeriv ℝ k f y)) ∘ (fun s : ℝ ↦ s • v))
        (fderiv ℝ (fun y : E ↦ L (iteratedFDeriv ℝ k f y)) (t • v) v) t :=
      hdiff_L.hasFDerivAt.comp_hasDerivAt t hs
    change deriv ((fun y : E ↦ L (iteratedFDeriv ℝ k f y)) ∘ (fun s : ℝ ↦ s • v)) t = _
    rw [hcomp.deriv]
    exact ((hdiff_k (t • v)).iteratedFDeriv_succ_apply_left' (m := fun _ ↦ v)).symm

private lemma continuous_iteratedDeriv_comp_smul {E 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] {f : E → 𝕜} {m : ℕ∞}
    (hf : ContDiff ℝ m f) {k : ℕ} (hk : (k : ℕ∞) ≤ m) :
    Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
      iteratedDeriv k (fun s : ℝ ↦ f (s • (p.2 : E))) p.1) := by
  have heq : (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
      iteratedDeriv k (fun s : ℝ ↦ f (s • (p.2 : E))) p.1) =
      fun p ↦ iteratedFDeriv ℝ k f (p.1 • (p.2 : E)) (fun _ ↦ (p.2 : E)) := by
    ext p
    exact iteratedDeriv_comp_smul_eq hf hk (p.2 : E) p.1
  rw [heq]
  have hc_it : Continuous (iteratedFDeriv ℝ k f) :=
    hf.continuous_iteratedFDeriv (mod_cast hk)
  exact (hc_it.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).eval
    (continuous_pi fun _ ↦ continuous_subtype_val.comp continuous_snd)

private lemma hasDerivAt_integral_iteratedDeriv_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {m : ℕ∞} (hf : ContDiff ℝ m f) {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℕ∞) ≤ m) (Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (hY : Continuous Y) (r : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (Y θ) * iteratedDeriv k (fun s : ℝ ↦ f (s • (θ : _))) t
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (Y θ) *
          iteratedDeriv (k + 1) (fun s : ℝ ↦ f (s • (θ : _))) r
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) r := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  let F : ℝ → S → 𝕜 := fun t θ ↦ RCLike.ofReal (Y θ) * iteratedDeriv k (fun s ↦ f (s • (θ : E))) t
  let F' : ℝ → S → 𝕜 :=
    fun t θ ↦ RCLike.ofReal (Y θ) * iteratedDeriv (k + 1) (fun s ↦ f (s • (θ : E))) t
  have hk_le : (k : ℕ∞) ≤ m := le_trans (by simp) hk
  have hc_F : Continuous (fun p : ℝ × S ↦ F p.1 p.2) :=
    (RCLike.continuous_ofReal.comp (hY.comp continuous_snd)).mul
      (continuous_iteratedDeriv_comp_smul hf hk_le)
  have hc_F' : Continuous (fun p : ℝ × S ↦ F' p.1 p.2) :=
    (RCLike.continuous_ofReal.comp (hY.comp continuous_snd)).mul
      (continuous_iteratedDeriv_comp_smul hf hk)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod isCompact_univ).exists_bound_of_continuousOn
    hc_F'.continuousOn
  have hF_meas : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t ↦
      (hc_F.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F r) μ :=
    (hc_F.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' r) μ :=
    (hc_F'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball r 1, ‖F' t θ‖ ≤ C :=
    Filter.Eventually.of_forall fun θ t ht ↦ hC (t, θ) ⟨ball_subset_closedBall ht, mem_univ θ⟩
  have h_diff : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball r 1, HasDerivAt (F · θ) (F' t θ) t := by
    refine Filter.Eventually.of_forall fun θ t _ ↦ ?_
    have hcurve : ContDiff ℝ (k + 1 : ℕ) (fun s : ℝ ↦ f (s • (θ : E))) :=
      (hf.of_le (mod_cast hk)).comp (contDiff_id.smul contDiff_const)
    have hd_it : Differentiable ℝ (iteratedDeriv k (fun s : ℝ ↦ f (s • (θ : E)))) :=
      (contDiff_nat_iff_iteratedDeriv.mp hcurve).2 k (Nat.lt_succ_self k)
    have hda : HasDerivAt (iteratedDeriv k (fun s : ℝ ↦ f (s • (θ : E))))
        (iteratedDeriv (k + 1) (fun s : ℝ ↦ f (s • (θ : E))) t) t := by
      rw [iteratedDeriv_succ]
      exact (hd_it t).hasDerivAt
    exact hda.const_mul (RCLike.ofReal (Y θ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds r zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff).2

private lemma contDiff_integral_smul_mode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {m : ℕ} (hf : ContDiff ℝ (m : ℕ∞) f)
    (Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (hY : Continuous Y) :
    ∀ k : ℕ, k ≤ m →
      ContDiff ℝ (m - k : ℕ) (fun r : ℝ ↦
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          RCLike.ofReal (Y θ) *
            iteratedDeriv k (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  suffices hmain : ∀ d k : ℕ, k + d = m →
      ContDiff ℝ (d : ℕ) (fun r : ℝ ↦
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          RCLike.ofReal (Y θ) *
            iteratedDeriv k (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) by
    intro k hk
    exact hmain (m - k) k (Nat.add_sub_cancel' hk)
  intro d
  induction d with
  | zero =>
    intro k hkd
    obtain rfl : k = m := by omega
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro r
    let E := EuclideanSpace ℝ (Fin n)
    let S := Metric.sphere (0 : E) 1
    let F : ℝ → S → 𝕜 :=
      fun t θ ↦ RCLike.ofReal (Y θ) * iteratedDeriv k (fun s ↦ f (s • (θ : E))) t
    have hc_F : Continuous (fun p : ℝ × S ↦ F p.1 p.2) :=
      (RCLike.continuous_ofReal.comp (hY.comp continuous_snd)).mul
        (continuous_iteratedDeriv_comp_smul hf le_rfl)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod isCompact_univ).exists_bound_of_continuousOn
      hc_F.continuousOn
    exact continuousAt_of_dominated (bound := fun _ ↦ C)
      (Filter.Eventually.of_forall fun t ↦
        (hc_F.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.mono (ball_mem_nhds r zero_lt_one) fun t ht ↦
        Filter.Eventually.of_forall fun θ ↦ hC (t, θ) ⟨ball_subset_closedBall ht, mem_univ θ⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun θ ↦
        (hc_F.comp (continuous_id.prodMk continuous_const)).continuousAt)
  | succ d ih =>
    intro k hkd
    have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
      exact_mod_cast (show k + 1 ≤ m by omega)
    have hderiv : ∀ r : ℝ, HasDerivAt
        (fun t : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          RCLike.ofReal (Y θ) *
            iteratedDeriv k (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) t
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          RCLike.ofReal (Y θ) *
            iteratedDeriv (k + 1) (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) r :=
      hasDerivAt_integral_iteratedDeriv_smul hf hk1 Y hY
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hderiv r).differentiableAt, ⟨fun h ↦ by simp at h, ?_⟩⟩
    rw [show deriv (fun t : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (Y θ) *
          iteratedDeriv k (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) t
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        fun r ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          RCLike.ofReal (Y θ) *
            iteratedDeriv (k + 1) (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere from
      funext fun r ↦ (hderiv r).deriv]
    exact ih (k + 1) (by omega)

/-- Global `ContDiff ℝ m` regularity of `sphericalFourierMode n f j ℓ` on `ℝ` whenever
`ContDiff ℝ m f`. -/
theorem contDiff_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {m : ℕ∞} (hf : ContDiff ℝ m f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    ContDiff ℝ m (sphericalFourierMode n f j ℓ) := by
  have heq : sphericalFourierMode n f j ℓ = fun r : ℝ ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          iteratedDeriv 0 (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    ext r
    simp [sphericalFourierMode_def]
  rw [heq]
  by_cases hm : m = ⊤
  · subst hm
    rw [contDiff_infty]
    intro N
    simpa using contDiff_integral_smul_mode (hf.of_le (WithTop.coe_le_coe.mpr le_top))
      (sphericalHarmonicModeBasis n j ℓ) (sphericalHarmonicModeBasis n j ℓ).continuous
      0 (Nat.zero_le N)
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hm
    rw [← hk] at hf ⊢
    convert contDiff_integral_smul_mode (by exact_mod_cast hf)
      (sphericalHarmonicModeBasis n j ℓ) (sphericalHarmonicModeBasis n j ℓ).continuous
      0 (Nat.zero_le k) using 2

/-- First derivative of `sphericalFourierMode n f j ℓ` under the sphere integral whenever
`ContDiff ℝ 1 f`. -/
theorem hasDerivAt_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    HasDerivAt (sphericalFourierMode n f j ℓ)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          deriv (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) r := by
  have hfun : sphericalFourierMode n f j ℓ = fun t : ℝ ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          iteratedDeriv 0 (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) t
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    ext t
    simp [sphericalFourierMode_def]
  rw [hfun]
  simpa [iteratedDeriv_one] using
    hasDerivAt_integral_iteratedDeriv_smul hf (k := 0) (by simp)
      (sphericalHarmonicModeBasis n j ℓ) (sphericalHarmonicModeBasis n j ℓ).continuous r

/-- Pointwise formula for `deriv (sphericalFourierMode n f j ℓ) r`. -/
theorem deriv_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    deriv (sphericalFourierMode n f j ℓ) r =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          deriv (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  (hasDerivAt_sphericalFourierMode hf j ℓ r).deriv

/-- Pointwise formula for `iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r` whenever
`ContDiff ℝ 2 f`. -/
theorem iteratedDeriv_two_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          iteratedDeriv 2 (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hd : ∀ t : ℝ, HasDerivAt (deriv (sphericalFourierMode n f j ℓ))
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          iteratedDeriv 2 (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) t
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) t := fun t ↦ by
    have hmain := hasDerivAt_integral_iteratedDeriv_smul hf (k := 1) (by norm_num)
      (sphericalHarmonicModeBasis n j ℓ) (sphericalHarmonicModeBasis n j ℓ).continuous t
    have heq : (fun s : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          iteratedDeriv 1 (fun u : ℝ ↦ f (u • (θ : EuclideanSpace ℝ (Fin n)))) s
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        deriv (sphericalFourierMode n f j ℓ) := by
      ext s
      simp only [iteratedDeriv_one]
      exact (deriv_sphericalFourierMode (hf.of_le one_le_two) j ℓ s).symm
    rwa [heq] at hmain
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd r).deriv

/-- When `tsupport f ⊆ ball 0 R ∩ {0}ᶜ`, the positive-ray cutoff
`posModeCutoff (sphericalFourierMode n f j ℓ)` preserves global `ContDiff ℝ m` regularity. -/
theorem contDiff_posModeCutoff_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {R : ℝ}
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} {m : ℕ∞} (hf : ContDiff ℝ m f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ))
    (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    ContDiff ℝ m (posModeCutoff (sphericalFourierMode n f j ℓ)) := by
  obtain ⟨a, _, ha, _, _, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hF := contDiff_sphericalFourierMode hf j ℓ
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases le_or_gt r 0 with hr | hr
  · have hev : posModeCutoff (sphericalFourierMode n f j ℓ) =ᶠ[𝓝 r] 0 := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hr ha)] with t (ht_lt : t < a)
      rcases le_or_gt t 0 with ht0 | ht0
      · exact posModeCutoff_of_nonpos _ ht0
      · rw [posModeCutoff_of_pos _ ht0, sphericalFourierMode_def]
        have habs : |t| ≤ a := by rw [abs_of_pos ht0]; exact ht_lt.le
        have hzero : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f (t • (θ : EuclideanSpace ℝ (Fin n))) = 0 := fun θ ↦
          image_eq_zero_of_notMem_tsupport (hnot t (Or.inl habs) θ)
        simp_rw [hzero]
        simp
    exact (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq hev
  · have hev : posModeCutoff (sphericalFourierMode n f j ℓ) =ᶠ[𝓝 r]
        sphericalFourierMode n f j ℓ := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht0 : 0 < t)
      exact posModeCutoff_of_pos _ ht0
    exact hF.contDiffAt.congr_of_eventuallyEq hev

/-- When `tsupport f ⊆ ball 0 R ∩ {0}ᶜ`, `posModeCutoff (sphericalFourierMode n f j ℓ)` has
compact support contained in `(0, R)`. -/
theorem hasCompactSupport_and_tsupport_posModeCutoff_sphericalFourierMode {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ))
    (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    HasCompactSupport (posModeCutoff (sphericalFourierMode n f j ℓ)) ∧
      tsupport (posModeCutoff (sphericalFourierMode n f j ℓ)) ⊆ Ioo (0 : ℝ) R := by
  obtain ⟨a, b, ha, _, hbR, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hsub : Function.support (posModeCutoff (sphericalFourierMode n f j ℓ)) ⊆ Icc a b := by
    intro r hr
    by_contra hnot_mem
    apply hr
    rcases le_or_gt r 0 with hr0 | hr0
    · exact posModeCutoff_of_nonpos _ hr0
    · rw [posModeCutoff_of_pos _ hr0, sphericalFourierMode_def]
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot_mem
      have hor : |r| ≤ a ∨ b ≤ |r| := by
        rw [abs_of_pos hr0]
        exact hnot_mem.elim (fun h1 ↦ Or.inl h1.le) (fun h2 ↦ Or.inr h2.le)
      have hzero : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 := fun θ ↦
        image_eq_zero_of_notMem_tsupport (hnot r hor θ)
      simp_rw [hzero]
      simp
  have hts : tsupport (posModeCutoff (sphericalFourierMode n f j ℓ)) ⊆ Icc a b :=
    isClosed_Icc.closure_subset_iff.mpr hsub
  refine ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub, ?_⟩
  exact hts.trans fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩

/-- On `(0, ∞)`, `deriv (posModeCutoff (sphericalFourierMode n f j ℓ)) r` equals
`deriv (sphericalFourierMode n f j ℓ) r`. -/
theorem deriv_posModeCutoff_sphericalFourierMode_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    {r : ℝ} (hr : 0 < r) :
    deriv (posModeCutoff (sphericalFourierMode n f j ℓ)) r =
      deriv (sphericalFourierMode n f j ℓ) r := by
  have hev : posModeCutoff (sphericalFourierMode n f j ℓ) =ᶠ[𝓝 r]
      sphericalFourierMode n f j ℓ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    exact posModeCutoff_of_pos _ ht
  exact hev.deriv_eq

/-- On `(0, ∞)`, `iteratedDeriv 2 (posModeCutoff (sphericalFourierMode n f j ℓ)) r` equals
`iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r`. -/
theorem iteratedDeriv_two_posModeCutoff_sphericalFourierMode_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 2 (posModeCutoff (sphericalFourierMode n f j ℓ)) r =
      iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r := by
  have hev : posModeCutoff (sphericalFourierMode n f j ℓ) =ᶠ[𝓝 r]
      sphericalFourierMode n f j ℓ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    exact posModeCutoff_of_pos _ ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  exact hev.deriv.deriv_eq

end ModeCalculus

/-! ### Section 3: Spherical Parseval decompositions for gradients on `B_n(0; R)` -/

section GradientParseval

/-- Canonical index equivalence between `(Σ j, Fin (sphericalHarmonicMultiplicity (m + 1) j))`
and `TauCeti.Mostow.SphereHarmonicIdx m`. -/
def sphereIdxEquiv (m : ℕ) :
    (Σ j : ℕ, Fin (sphericalHarmonicMultiplicity (m + 1) j)) ≃
      TauCeti.Mostow.SphereHarmonicIdx m where
  toFun idx := ⟨idx.1, Fin.cast (sphericalHarmonicMultiplicity_def (m + 1) idx.1) idx.2⟩
  invFun idx := ⟨idx.1, Fin.cast (sphericalHarmonicMultiplicity_def (m + 1) idx.1).symm idx.2⟩
  left_inv idx := by rcases idx with ⟨j, ℓ⟩; simp
  right_inv idx := by rcases idx with ⟨j, ℓ⟩; simp

/-- Compatibility of `sphericalHarmonicModeBasis (m + 1) j ℓ` with
`TauCeti.Mostow.sphereHarmonicBasis m` along `sphereIdxEquiv m`. -/
theorem sphericalHarmonicModeBasis_eq_sphereHarmonicBasis (m j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity (m + 1) j)) :
    sphericalHarmonicModeBasis (m + 1) j ℓ =
      TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m ⟨j, ℓ⟩) := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  rw [toLp_sphericalHarmonicModeBasis (by omega : 1 ≤ m + 1) j ℓ,
    TauCeti.Mostow.toLp_sphereHarmonicBasis m (sphereIdxEquiv m ⟨j, ℓ⟩)]
  have hidx : sphereIdxEquiv m ⟨j, ℓ⟩ = ⟨j, ℓ⟩ := by
    have hfin : ∀ {a b : ℕ} (hab : a = b) (x : Fin a), HEq (Fin.cast hab x) x := by
      rintro a _ rfl x; rfl
    exact Sigma.ext rfl (hfin (sphericalHarmonicMultiplicity_def (m + 1) j) ℓ)
  exact congrArg (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))) hidx.symm

/-- Bridge between real `sphericalFourierMode (m + 1) u j ℓ r` and
`TauCeti.Mostow.sphereFourierCoeff m`. -/
theorem sphericalFourierMode_eq_sphereFourierCoeff {m : ℕ}
    (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity (m + 1) j)) (r : ℝ) :
    sphericalFourierMode (m + 1) u j ℓ r =
      TauCeti.Mostow.sphereFourierCoeff m
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ u (r • (θ : _)))
        (sphereIdxEquiv m ⟨j, ℓ⟩) := by
  rw [sphericalFourierMode_def, TauCeti.Mostow.sphereFourierCoeff_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp only [RCLike.ofReal_real_eq_id, id_eq,
    sphericalHarmonicModeBasis_eq_sphereHarmonicBasis, mul_comm]

/-- Bridge between `deriv (sphericalFourierMode (m + 1) u j ℓ) r` and
`TauCeti.Mostow.sphereFourierCoeff m`. -/
theorem deriv_sphericalFourierMode_eq_sphereFourierCoeff {m : ℕ}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiff ℝ 1 u) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity (m + 1) j)) (r : ℝ) :
    deriv (sphericalFourierMode (m + 1) u j ℓ) r =
      TauCeti.Mostow.sphereFourierCoeff m
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          deriv (fun t : ℝ ↦ u (t • (θ : _))) r) (sphereIdxEquiv m ⟨j, ℓ⟩) := by
  rw [deriv_sphericalFourierMode hu j ℓ r, TauCeti.Mostow.sphereFourierCoeff_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp only [RCLike.ofReal_real_eq_id, id_eq,
    sphericalHarmonicModeBasis_eq_sphereHarmonicBasis, mul_comm]

/-- Real part of `deriv (sphericalFourierMode n f j ℓ) r` for `ContDiff ℝ 1 f`. -/
theorem re_deriv_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    RCLike.re (deriv (sphericalFourierMode n f j ℓ) r) =
      deriv (sphericalFourierMode n (fun x ↦ RCLike.re (f x)) j ℓ) r := by
  have hre_mode : (fun t ↦ RCLike.re (sphericalFourierMode n f j ℓ t)) =
      sphericalFourierMode n (fun x ↦ RCLike.re (f x)) j ℓ := funext fun t ↦ by
    have hc : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (t • (θ : EuclideanSpace ℝ (Fin n)))) :=
      hf.continuous.comp ((continuous_const :
        Continuous (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ t)).smul
        continuous_subtype_val)
    have hint : Integrable
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f (t • (θ : _)))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact re_sphericalFourierMode n j ℓ hint
  rw [← hre_mode, (hasDerivAt_sphericalFourierMode hf j ℓ r).deriv]
  exact ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_sphericalFourierMode hf j ℓ r)).deriv.symm

/-- Imaginary part of `deriv (sphericalFourierMode n f j ℓ) r` for `ContDiff ℝ 1 f`. -/
theorem im_deriv_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    RCLike.im (deriv (sphericalFourierMode n f j ℓ) r) =
      deriv (sphericalFourierMode n (fun x ↦ RCLike.im (f x)) j ℓ) r := by
  have him_mode : (fun t ↦ RCLike.im (sphericalFourierMode n f j ℓ t)) =
      sphericalFourierMode n (fun x ↦ RCLike.im (f x)) j ℓ := funext fun t ↦ by
    have hc : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (t • (θ : EuclideanSpace ℝ (Fin n)))) :=
      hf.continuous.comp ((continuous_const :
        Continuous (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ t)).smul
        continuous_subtype_val)
    have hint : Integrable
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f (t • (θ : _)))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact im_sphericalFourierMode n j ℓ hint
  rw [← him_mode, (hasDerivAt_sphericalFourierMode hf j ℓ r).deriv]
  exact ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_sphericalFourierMode hf j ℓ r)).deriv.symm

/-- Tonelli / monotone-convergence interchange for `HasSum` and `∫ r in Ioo 0 R, ...` of
nonnegative functions on `(0, R)`. -/
theorem hasSum_integral_Ioo_of_nonneg {ι : Type*} [Countable ι] {R : ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) ((volume : Measure ℝ).restrict (Ioo 0 R)))
    (hf_nonneg : ∀ i, ∀ r ∈ Ioo (0 : ℝ) R, 0 ≤ f i r)
    (hsum : ∀ r ∈ Ioo (0 : ℝ) R, HasSum (fun i ↦ f i r) (g r))
    (hg_int : IntegrableOn g (Ioo 0 R) volume) :
    HasSum (fun i ↦ ∫ r in Ioo (0 : ℝ) R, f i r) (∫ r in Ioo (0 : ℝ) R, g r) := by
  have hsub : Ioo (0 : ℝ) R ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hr.1
  let f' : ι → ℝ → ℝ := fun i ↦ (Ioo (0 : ℝ) R).indicator (f i)
  let g' : ℝ → ℝ := (Ioo (0 : ℝ) R).indicator g
  have hf'_meas : ∀ i, AEStronglyMeasurable (f' i) ((volume : Measure ℝ).restrict (Ioi 0)) :=
    fun i ↦ ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hf_meas i)).restrict
  have hf'_nonneg : ∀ i, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f' i r := fun i r _ ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) R
    · simp [f', hr, hf_nonneg i r hr]
    · simp [f', hr]
  have hsum' : ∀ r ∈ Ioi (0 : ℝ), HasSum (fun i ↦ f' i r) (g' r) := fun r _ ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) R
    · simp [f', g', hr, hsum r hr]
    · simp [f', g', hr, hasSum_zero]
  have hg'_int : IntegrableOn g' (Ioi 0) volume :=
    (hg_int.integrable_indicator measurableSet_Ioo).integrableOn
  have hmain := TauCeti.Mostow.hasSum_integral_Ioi_of_nonneg hf'_meas hf'_nonneg hsum' hg'_int
  have hIoo (h : ℝ → ℝ) :
      ∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) R).indicator h r = ∫ r in Ioo (0 : ℝ) R, h r := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  simp_rw [f', g', hIoo] at hmain
  exact hmain

/-- Continuity of parameter-dependent sphere integrals `r ↦ ∫ θ, Φ r θ` when `Φ` is jointly
continuous on `ℝ × S^{n-1}`. -/
theorem continuous_sphereIntegral_param {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : ℝ → Metric.sphere (0 : E) 1 → ℝ}
    (hΦ : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ Φ p.1 p.2)) :
    Continuous (fun r : ℝ ↦
      ∫ θ : Metric.sphere (0 : E) 1, Φ r θ ∂(volume : Measure E).toSphere) := by
  rw [continuous_iff_continuousAt]
  intro r
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod isCompact_univ).exists_bound_of_continuousOn
    hΦ.continuousOn
  exact continuousAt_of_dominated (bound := fun _ ↦ C)
    (Filter.Eventually.of_forall fun t ↦
      (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono (ball_mem_nhds r zero_lt_one) fun t ht ↦
      Filter.Eventually.of_forall fun θ ↦ hC (t, θ) ⟨ball_subset_closedBall ht, mem_univ θ⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun θ ↦
      (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Integrability on `ball 0 R` of `g ‖x‖ * φ x` when `g` is continuous on `(0, R)` and `φ` is
continuous with compact support inside `ball 0 R ∩ {0}ᶜ`. -/
theorem integrableOn_ball_weight_mul_of_tsupport {n : ℕ} {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ) (hsupp_φ : HasCompactSupport φ)
    (ht_φ : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ)) :
    IntegrableOn (fun x ↦ g ‖x‖ * φ x) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨a, b, ha, _, hbR, hmem_Ioo, _⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp_φ ht_φ
  have hc_cont : Continuous (fun x : E ↦ g ‖x‖ * φ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hnorm : ‖x‖ ∈ Ioo 0 R :=
        ⟨lt_trans ha (hmem_Ioo x hx).1, lt_trans (hmem_Ioo x hx).2 hbR⟩
      have hcg : ContinuousAt (fun y : E ↦ g ‖y‖) x :=
        (hg.continuousAt (isOpen_Ioo.mem_nhds hnorm)).comp continuous_norm.continuousAt
      exact hcg.mul hφ.continuousAt
    · have hev : (fun y : E ↦ g ‖y‖ * φ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      exact continuousAt_const.congr hev.symm
  exact (hc_cont.integrable_of_hasCompactSupport hsupp_φ.mul_left).integrableOn

private lemma continuousOn_rpow_Ioo (γ : ℝ) {R : ℝ} :
    ContinuousOn (fun r : ℝ ↦ r ^ γ) (Ioo 0 R) :=
  ContinuousOn.rpow_const continuousOn_id fun _ hr ↦ Or.inl hr.1.ne'

private lemma continuous_gradNormSq {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [RCLike 𝕜] {f : E → 𝕜} (hf : ContDiff ℝ 1 f) :
    Continuous (gradNormSq f) := by
  have hfn : gradNormSq f = fun x ↦
      ∑ i, ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2 := funext (gradNormSq_def f)
  rw [hfn]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).pow 2

private lemma integrableOn_Ioo_continuousOn_of_outside_Ioo {ψ : ℝ → ℝ} {a b R : ℝ}
    (hcont : ContinuousOn ψ (Icc a b))
    (hψ0 : ∀ r ∈ Ioo (0 : ℝ) R, r ∉ Ioo a b → ψ r = 0) :
    IntegrableOn ψ (Ioo (0 : ℝ) R) volume :=
  ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r (hr : r ∈ Ioo 0 R \ Ioc a b) ↦
      hψ0 r hr.1 fun hmem ↦ hr.2 ⟨hmem.1, hmem.2.le⟩

private lemma deriv_smul_eq_zero_of_outside_Ioo {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hnot : ∀ r : ℝ, |r| ≤ a ∨ b ≤ |r| →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r • (θ : EuclideanSpace ℝ (Fin n)) ∉ tsupport f)
    {r : ℝ} (hr0 : 0 < r) (hr : r ∉ Ioo a b)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 ∧
      deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
  have hor : |r| ≤ a ∨ b ≤ |r| := by
    rw [abs_of_pos hr0]
    exact hr.elim Or.inl Or.inr
  have hev_f : f =ᶠ[𝓝 (r • (θ : EuclideanSpace ℝ (Fin n)))] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (hnot r hor θ)
  have hcont : ContinuousAt (fun t : ℝ ↦ t • (θ : EuclideanSpace ℝ (Fin n))) r :=
    (continuous_id.smul continuous_const).continuousAt
  have hev : (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) =ᶠ[𝓝 r] 0 :=
    hcont.tendsto.eventually hev_f
  exact ⟨hev_f.eq_of_nhds, by simpa using hev.deriv_eq⟩

private lemma sphereGradNormSq_smul_eq_zero_of_outside_Ioo {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*}
    [RCLike 𝕜] {a b : ℝ} {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf1 : ContDiff ℝ 1 f)
    (hnot : ∀ r : ℝ, |r| ≤ a ∨ b ≤ |r| →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r • (θ : EuclideanSpace ℝ (Fin n)) ∉ tsupport f)
    {r : ℝ} (hr0 : 0 < r) (hr : r ∉ Ioo a b)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
  have hor : |r| ≤ a ∨ b ≤ |r| := by
    rw [abs_of_pos hr0]
    exact hr.elim Or.inl Or.inr
  have hev_f : f =ᶠ[𝓝 (r • (θ : EuclideanSpace ℝ (Fin n)))] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (hnot r hor θ)
  have hfd : fderiv ℝ f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 := by
    simpa using hev_f.fderiv_eq
  have hzero_f : gradNormSq f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 := by
    simp [gradNormSq_def, hfd]
  have hcont : ContinuousAt (fun t : ℝ ↦ t • (θ : EuclideanSpace ℝ (Fin n))) r :=
    (continuous_id.smul continuous_const).continuousAt
  have hev : (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) =ᶠ[𝓝 r] 0 :=
    hcont.tendsto.eventually hev_f
  have hzero_d : deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r = 0 := by
    simpa using hev.deriv_eq
  have hgs := gradNormSq_smul_eq hn hr0 θ (hf1.differentiable one_ne_zero _)
  rw [hzero_f, hzero_d, norm_zero, zero_pow two_ne_zero, zero_add] at hgs
  have hinv2 : (r⁻¹ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (inv_ne_zero hr0.ne')
  exact (mul_eq_zero.mp hgs.symm).resolve_left hinv2

private lemma continuous_deriv_comp_smul {E 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] {f : E → 𝕜} (hf1 : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
      ‖deriv (fun t : ℝ ↦ f (t • (p.2 : E))) p.1‖ ^ 2) := by
  have heq : (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
      ‖deriv (fun t : ℝ ↦ f (t • (p.2 : E))) p.1‖ ^ 2) =
      fun p ↦ ‖fderiv ℝ f (p.1 • (p.2 : E)) (p.2 : E)‖ ^ 2 := by
    ext p
    have hs : HasDerivAt (fun t : ℝ ↦ t • (p.2 : E)) (p.2 : E) p.1 := by
      simpa using (hasDerivAt_id p.1).smul_const (p.2 : E)
    rw [show (fun t : ℝ ↦ f (t • (p.2 : E))) = f ∘ fun t : ℝ ↦ t • (p.2 : E) from rfl,
      ((hf1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt p.1 hs).deriv]
  rw [heq]
  exact (((hf1.continuous_fderiv one_ne_zero).comp
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2

private lemma continuous_radialDeriv_sphere_integral {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf1 : ContDiff ℝ 1 f) :
    Continuous (fun r : ℝ ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :=
  continuous_sphereIntegral_param (continuous_deriv_comp_smul hf1)

private lemma continuousOn_sphereGrad_sphere_integral {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf1 : ContDiff ℝ 1 f) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun r : ℝ ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (Icc a b) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  have hc_grad : Continuous (fun p : ℝ × S ↦ gradNormSq f (p.1 • (p.2 : E))) :=
    (continuous_gradNormSq hf1).comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hc_sph_diff : Continuous (fun r : ℝ ↦
      ∫ θ : S, (gradNormSq f (r • (θ : E)) - ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2) ∂μ) :=
    continuous_sphereIntegral_param (hc_grad.sub (continuous_deriv_comp_smul hf1))
  refine hc_sph_diff.continuousOn.congr fun r hr ↦ ?_
  have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hgs := gradNormSq_smul_eq hn hr0 θ (hf1.differentiable one_ne_zero _)
  have hr2 : r ^ (-2 : ℝ) = r⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast,
      inv_pow]
  rw [hr2]
  linarith

private lemma integrableOn_radialDeriv_sphere_target {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {R a b : ℝ}
    (ha : 0 < a) (hbR : b < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf1 : ContDiff ℝ 1 f)
    (hnot : ∀ r : ℝ, |r| ≤ a ∨ b ≤ |r| →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r • (θ : EuclideanSpace ℝ (Fin n)) ∉ tsupport f)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ioo 0 R)) :
    IntegrableOn (fun r : ℝ ↦ h r *
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) * r ^ ((n : ℝ) - 1))
      (Ioo (0 : ℝ) R) volume := by
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  refine integrableOn_Ioo_continuousOn_of_outside_Ioo
    (((hh.mono hIcc).mul (continuous_radialDeriv_sphere_integral hf1).continuousOn).mul
      ((continuousOn_rpow_Ioo ((n : ℝ) - 1)).mono hIcc))
    fun r hr0 hr ↦ ?_
  have hpt : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r = 0 := fun θ ↦
    (deriv_smul_eq_zero_of_outside_Ioo hnot hr0.1 hr θ).2
  simp [hpt, integral_zero]

private lemma integrableOn_sphereGrad_sphere_target {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R a b : ℝ} (ha : 0 < a) (hbR : b < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hf1 : ContDiff ℝ 1 f)
    (hnot : ∀ r : ℝ, |r| ≤ a ∨ b ≤ |r| →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r • (θ : EuclideanSpace ℝ (Fin n)) ∉ tsupport f)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ioo 0 R)) :
    IntegrableOn (fun r : ℝ ↦ h r *
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) * r ^ ((n : ℝ) - 1))
      (Ioo (0 : ℝ) R) volume := by
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  refine integrableOn_Ioo_continuousOn_of_outside_Ioo
    (((hh.mono hIcc).mul (continuousOn_sphereGrad_sphere_integral hn hf1 ha)).mul
      ((continuousOn_rpow_Ioo ((n : ℝ) - 1)).mono hIcc))
    fun r hr0 hr ↦ ?_
  have hpt : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 := fun θ ↦
    sphereGradNormSq_smul_eq_zero_of_outside_Ioo hn hf1 hnot hr0.1 hr θ
  simp [hpt, integral_zero]

private lemma hasSum_radialDeriv_sq_at_r {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    HasSum (fun idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        ‖deriv (sphericalFourierMode n f idx.1 idx.2) r‖ ^ 2)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  let u : E → ℝ := fun x ↦ RCLike.re (f x)
  let v : E → ℝ := fun x ↦ RCLike.im (f x)
  have hu : ContDiff ℝ 1 u := (RCLike.reCLM (K := 𝕜)).contDiff.comp hf
  have hv : ContDiff ℝ 1 v := (RCLike.imCLM (K := 𝕜)).contDiff.comp hf
  have hcurve (θ : S) : HasDerivAt (fun t : ℝ ↦ f (t • (θ : E)))
      (fderiv ℝ f (r • (θ : E)) (θ : E)) r :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const (θ : E))
  have hr_smul : Continuous (fun θ : S ↦ r • (θ : E)) :=
    (continuous_const : Continuous (fun _ : S ↦ r)).smul continuous_subtype_val
  have hc_u : Continuous (fun θ : S ↦ deriv (fun t : ℝ ↦ u (t • (θ : E))) r) := by
    have heq : (fun θ : S ↦ deriv (fun t : ℝ ↦ u (t • (θ : E))) r) =
        fun θ : S ↦ fderiv ℝ u (r • (θ : E)) (θ : E) := funext fun θ ↦
      ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        (by simpa using (hasDerivAt_id r).smul_const (θ : E))).deriv
    rw [heq]
    exact (((hu.continuous_fderiv one_ne_zero).comp hr_smul).clm_apply continuous_subtype_val)
  have hc_v : Continuous (fun θ : S ↦ deriv (fun t : ℝ ↦ v (t • (θ : E))) r) := by
    have heq : (fun θ : S ↦ deriv (fun t : ℝ ↦ v (t • (θ : E))) r) =
        fun θ : S ↦ fderiv ℝ v (r • (θ : E)) (θ : E) := funext fun θ ↦
      ((hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        (by simpa using (hasDerivAt_id r).smul_const (θ : E))).deriv
    rw [heq]
    exact (((hv.continuous_fderiv one_ne_zero).comp hr_smul).clm_apply continuous_subtype_val)
  have hs_u := (Equiv.hasSum_iff (sphereIdxEquiv m)).mpr
    (TauCeti.Mostow.hasSum_sphereFourierCoeff_sq hc_u)
  have hs_v := (Equiv.hasSum_iff (sphereIdxEquiv m)).mpr
    (TauCeti.Mostow.hasSum_sphereFourierCoeff_sq hc_v)
  have hi_u : Integrable (fun θ : S ↦ deriv (fun t ↦ u (t • (θ : E))) r ^ 2) μ :=
    (hc_u.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_v : Integrable (fun θ : S ↦ deriv (fun t ↦ v (t • (θ : E))) r ^ 2) μ :=
    (hc_v.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum := hs_u.add hs_v
  rw [← integral_add hi_u hi_v] at hsum
  have hpt_int : ∀ θ : S,
      deriv (fun t ↦ u (t • (θ : E))) r ^ 2 + deriv (fun t ↦ v (t • (θ : E))) r ^ 2 =
        ‖deriv (fun t ↦ f (t • (θ : E))) r‖ ^ 2 := fun θ ↦ by
    have hdre : deriv (fun t ↦ u (t • (θ : E))) r =
        RCLike.re (deriv (fun t ↦ f (t • (θ : E))) r) := by
      rw [(hcurve θ).deriv]
      exact ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r (hcurve θ)).deriv
    have hdim : deriv (fun t ↦ v (t • (θ : E))) r =
        RCLike.im (deriv (fun t ↦ f (t • (θ : E))) r) := by
      rw [(hcurve θ).deriv]
      exact ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r (hcurve θ)).deriv
    rw [hdre, hdim, RCLike.norm_sq_eq_def]
    ring
  simp_rw [hpt_int] at hsum
  refine hsum.congr_fun fun idx ↦ ?_
  dsimp only [Function.comp_def]
  rw [← deriv_sphericalFourierMode_eq_sphereFourierCoeff hu idx.1 idx.2 r,
    ← deriv_sphericalFourierMode_eq_sphereFourierCoeff hv idx.1 idx.2 r,
    ← re_deriv_sphericalFourierMode hf idx.1 idx.2 r,
    ← im_deriv_sphericalFourierMode hf idx.1 idx.2 r, RCLike.norm_sq_eq_def]
  ring

private lemma hasSum_sphereGrad_sq_at_r {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        sphericalHarmonicEigenvalue n idx.1 * ‖sphericalFourierMode n f idx.1 idx.2 r‖ ^ 2)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  let _ : Fact (Module.finrank ℝ E = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let u : E → ℝ := fun x ↦ RCLike.re (f x)
  let v : E → ℝ := fun x ↦ RCLike.im (f x)
  have hu : ContDiff ℝ 2 u := (RCLike.reCLM (K := 𝕜)).contDiff.comp hf
  have hv : ContDiff ℝ 2 v := (RCLike.imCLM (K := 𝕜)).contDiff.comp hf
  have hscale : ContDiff ℝ 2 (fun x : E ↦ r • x) := contDiff_id.const_smul r
  have hcoe : ContMDiff (𝓡 m) 𝓘(ℝ, E) 2 ((↑) : S → E) := contMDiff_coe_sphere
  have hsu_cd : ContMDiff (𝓡 m) 𝓘(ℝ) 2 (fun q : S ↦ u (r • (q : E))) :=
    hu.contMDiff.comp (hscale.contMDiff.comp hcoe)
  have hsv_cd : ContMDiff (𝓡 m) 𝓘(ℝ) 2 (fun q : S ↦ v (r • (q : E))) :=
    hv.contMDiff.comp (hscale.contMDiff.comp hcoe)
  have hs_u := (Equiv.hasSum_iff (sphereIdxEquiv m)).mpr
    (TauCeti.Mostow.hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_sq hsu_cd)
  have hs_v := (Equiv.hasSum_iff (sphereIdxEquiv m)).mpr
    (TauCeti.Mostow.hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_sq hsv_cd)
  have hi_u : Integrable (fun θ : S ↦
      ‖TauCeti.Manifold.mgradient (𝓡 m) (fun q : S ↦ u (r • (q : E))) θ‖ ^ 2) μ :=
    (TauCeti.Manifold.continuous_norm_sq_mgradient
      (hsu_cd.of_le one_le_two)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_v : Integrable (fun θ : S ↦
      ‖TauCeti.Manifold.mgradient (𝓡 m) (fun q : S ↦ v (r • (q : E))) θ‖ ^ 2) μ :=
    (TauCeti.Manifold.continuous_norm_sq_mgradient
      (hsv_cd.of_le one_le_two)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum := hs_u.add hs_v
  rw [← integral_add hi_u hi_v] at hsum
  have hpt : ∀ θ : S,
      ‖TauCeti.Manifold.mgradient (𝓡 m) (fun q : S ↦ u (r • (q : E))) θ‖ ^ 2 +
        ‖TauCeti.Manifold.mgradient (𝓡 m) (fun q : S ↦ v (r • (q : E))) θ‖ ^ 2 =
        sphereGradNormSq (m + 1) f (r • (θ : E)) := fun θ ↦
    (sphereGradNormSq_smul hn f hr θ).symm
  simp_rw [hpt] at hsum
  refine hsum.congr_fun fun idx ↦ ?_
  have hc_slice : Continuous (fun θ : S ↦ f (r • (θ : E))) :=
    hf.continuous.comp ((continuous_const : Continuous (fun _ : S ↦ r)).smul
      continuous_subtype_val)
  have hint_slice : Integrable (fun θ : S ↦ f (r • (θ : E))) μ :=
    hc_slice.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only [Function.comp_def]
  have h1 : (sphereIdxEquiv m idx).1 = idx.1 := rfl
  have heig := sphericalHarmonicEigenvalue_eq_sphereEigenvalue hn idx.1
  rw [Nat.add_sub_cancel] at heig
  rw [h1, ← sphericalFourierMode_eq_sphereFourierCoeff u idx.1 idx.2 r,
    ← sphericalFourierMode_eq_sphereFourierCoeff v idx.1 idx.2 r,
    ← re_sphericalFourierMode (m + 1) idx.1 idx.2 hint_slice,
    ← im_sphericalFourierMode (m + 1) idx.1 idx.2 hint_slice,
    ← heig, RCLike.norm_sq_eq_def]
  ring

private lemma integrableOn_radialDeriv_mode_sq_Ioo {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {R a b : ℝ}
    (ha : 0 < a) (hbR : b < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f)
    (hnot : ∀ r : ℝ, |r| ≤ a ∨ b ≤ |r| →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r • (θ : EuclideanSpace ℝ (Fin n)) ∉ tsupport f)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    IntegrableOn (fun r : ℝ ↦
        g r * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1))
      (Ioo (0 : ℝ) R) volume := by
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  have hd_cont : Continuous (deriv (sphericalFourierMode n f j ℓ)) :=
    (contDiff_sphericalFourierMode hf j ℓ).continuous_deriv le_rfl
  have hc : ContinuousOn (fun r : ℝ ↦
      g r * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1)) (Icc a b) :=
    ((hg.mono hIcc).mul (hd_cont.norm.pow 2).continuousOn).mul
      ((continuousOn_rpow_Ioo ((n : ℝ) - 1)).mono hIcc)
  refine integrableOn_Ioo_continuousOn_of_outside_Ioo hc fun r hr0 hr ↦ ?_
  have hzero_d : deriv (sphericalFourierMode n f j ℓ) r = 0 := by
    rw [deriv_sphericalFourierMode hf j ℓ r]
    have hpt : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r = 0 := fun θ ↦
      (deriv_smul_eq_zero_of_outside_Ioo hnot hr0.1 hr θ).2
    simp [hpt, integral_zero]
  simp [hzero_d]

private lemma integrableOn_sphereGrad_mode_sq_Ioo {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {R a b : ℝ}
    (ha : 0 < a) (hbR : b < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f)
    (hnot : ∀ r : ℝ, |r| ≤ a ∨ b ≤ |r| →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        r • (θ : EuclideanSpace ℝ (Fin n)) ∉ tsupport f)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) (lam : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    IntegrableOn (fun r : ℝ ↦
        lam * (g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1)))
      (Ioo (0 : ℝ) R) volume := by
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  have hF_cont : Continuous (sphericalFourierMode n f j ℓ) :=
    (contDiff_sphericalFourierMode hf j ℓ).continuous
  have hc : ContinuousOn (fun r : ℝ ↦
      lam * (g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1)))
      (Icc a b) :=
    continuousOn_const.mul ((((hg.mono hIcc).mul ((continuousOn_rpow_Ioo (-2)).mono hIcc)).mul
      (hF_cont.norm.pow 2).continuousOn).mul ((continuousOn_rpow_Ioo ((n : ℝ) - 1)).mono hIcc))
  refine integrableOn_Ioo_continuousOn_of_outside_Ioo hc fun r hr0 hr ↦ ?_
  have hzero_F : sphericalFourierMode n f j ℓ r = 0 := by
    rw [sphericalFourierMode_def]
    have hpt : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 := fun θ ↦
      (deriv_smul_eq_zero_of_outside_Ioo hnot hr0.1 hr θ).1
    simp [hpt, integral_zero]
  simp [hzero_F]

private lemma hasSum_integral_radialDeriv_mode_sq_nonneg {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*}
    [RCLike 𝕜] {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) (hg_nn : ∀ r ∈ Ioo 0 R, 0 ≤ g r) :
    HasSum (fun j : ℕ ↦ ∑ ℓ : Fin (sphericalHarmonicMultiplicity n j),
        ∫ r in Ioo (0 : ℝ) R,
          g r * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1))
      (∫ r in Ioo (0 : ℝ) R, g r *
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) * r ^ ((n : ℝ) - 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  obtain ⟨a, b, ha, _, hbR, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hf1 := hf.of_le one_le_two
  have hi_target := integrableOn_radialDeriv_sphere_target ha hbR hf1 hnot hg
  have hton := hasSum_integral_Ioo_of_nonneg (R := R)
    (f := fun idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦ fun r : ℝ ↦
      g r * ‖deriv (sphericalFourierMode n f idx.1 idx.2) r‖ ^ 2 * r ^ ((n : ℝ) - 1))
    (g := fun r : ℝ ↦ g r * (∫ θ : S, ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2 ∂μ) *
      r ^ ((n : ℝ) - 1))
    (fun idx ↦ (integrableOn_radialDeriv_mode_sq_Ioo ha hbR hf1 hnot hg idx.1 idx.2
      ).aestronglyMeasurable)
    (fun idx r hr ↦ mul_nonneg (mul_nonneg (hg_nn r hr) (sq_nonneg _))
      (Real.rpow_nonneg hr.1.le _))
    (fun r _ ↦ ((hasSum_radialDeriv_sq_at_r hn hf1 r).mul_left (g r)).mul_right
      (r ^ ((n : ℝ) - 1)) |>.congr_fun fun _ ↦ by ring)
    hi_target
  exact hton.sigma fun j ↦ hasSum_fintype _

/-- Radial-derivative Parseval identity `(2.12b)` on $(0, R)$: for $n \ge 2$, $R > 0$,
$f \in C_0^2(B_n(0;R) \setminus \{0\})$, and $g$ continuous on $(0, R)$,
$\int_0^R g(r) \int_{\mathbb{S}^{n-1}} |\partial_r f(r\theta)|^2\,d^{n-1}\omega(\theta)\,
r^{n-1}\,dr =
\sum_{j=0}^\infty \sum_{\ell=1}^{m(\lambda_j)} \int_0^R g(r) |F'_{f,j,\ell}(r)|^2\,r^{n-1}\,dr$. -/
theorem hasSum_integral_radialDeriv_mode_sq {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) :
    HasSum (fun j : ℕ ↦ ∑ ℓ : Fin (sphericalHarmonicMultiplicity n j),
        ∫ r in Ioo (0 : ℝ) R,
          g r * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1))
      (∫ r in Ioo (0 : ℝ) R, g r *
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖deriv (fun t : ℝ ↦ f (t • (θ : EuclideanSpace ℝ (Fin n)))) r‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) * r ^ ((n : ℝ) - 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  let gp : ℝ → ℝ := fun r ↦ max (g r) 0
  let gm : ℝ → ℝ := fun r ↦ max (-g r) 0
  have hgp : ContinuousOn gp (Ioo 0 R) :=
    (continuous_fst.max continuous_snd).comp_continuousOn (hg.prodMk continuousOn_const)
  have hgm : ContinuousOn gm (Ioo 0 R) :=
    (continuous_fst.max continuous_snd).comp_continuousOn (hg.neg.prodMk continuousOn_const)
  have hdiff := (hasSum_integral_radialDeriv_mode_sq_nonneg hn hR hf hsupp ht hgp
    (fun r _ ↦ le_max_right _ _)).sub
    (hasSum_integral_radialDeriv_mode_sq_nonneg hn hR hf hsupp ht hgm
      (fun r _ ↦ le_max_right _ _))
  have hf1 := hf.of_le one_le_two
  obtain ⟨a, b, ha, _, hbR, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hgsub (r : ℝ) : g r = gp r - gm r := by
    dsimp [gp, gm]
    rcases le_total (g r) 0 with h | h <;> simp [h]
  have heq_target : (∫ r in Ioo (0 : ℝ) R, gp r *
      (∫ θ : S, ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2 ∂μ) * r ^ ((n : ℝ) - 1)) -
      (∫ r in Ioo (0 : ℝ) R, gm r *
      (∫ θ : S, ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2 ∂μ) * r ^ ((n : ℝ) - 1)) =
      ∫ r in Ioo (0 : ℝ) R, g r *
      (∫ θ : S, ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2 ∂μ) * r ^ ((n : ℝ) - 1) := by
    rw [← integral_sub
      (integrableOn_radialDeriv_sphere_target ha hbR hf1 hnot hgp)
      (integrableOn_radialDeriv_sphere_target ha hbR hf1 hnot hgm)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [hgsub r]
    ring
  rw [heq_target] at hdiff
  refine hdiff.congr_fun fun j ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← integral_sub
    (integrableOn_radialDeriv_mode_sq_Ioo ha hbR hf1 hnot hgp j ℓ)
    (integrableOn_radialDeriv_mode_sq_Ioo ha hbR hf1 hnot hgm j ℓ)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [hgsub r]
  ring

private lemma hasSum_integral_sphereGrad_mode_sq_nonneg {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*}
    [RCLike 𝕜] {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) (hg_nn : ∀ r ∈ Ioo 0 R, 0 ≤ g r) :
    HasSum (fun j : ℕ ↦ ∑ ℓ : Fin (sphericalHarmonicMultiplicity n j),
        sphericalHarmonicEigenvalue n j * ∫ r in Ioo (0 : ℝ) R,
          g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1))
      (∫ r in Ioo (0 : ℝ) R, g r *
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) * r ^ ((n : ℝ) - 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  obtain ⟨a, b, ha, _, hbR, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hf1 := hf.of_le one_le_two
  have hi_target := integrableOn_sphereGrad_sphere_target hn ha hbR hf1 hnot hg
  have hton := hasSum_integral_Ioo_of_nonneg (R := R)
    (f := fun idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦ fun r : ℝ ↦
      sphericalHarmonicEigenvalue n idx.1 *
        (g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f idx.1 idx.2 r‖ ^ 2 * r ^ ((n : ℝ) - 1)))
    (g := fun r : ℝ ↦ g r *
      (∫ θ : S, r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)) ∂μ) * r ^ ((n : ℝ) - 1))
    (fun idx ↦ (integrableOn_sphereGrad_mode_sq_Ioo ha hbR hf1 hnot hg _ idx.1 idx.2
      ).aestronglyMeasurable)
    (fun idx r hr ↦ mul_nonneg (sphericalHarmonicEigenvalue_nonneg hn idx.1)
      (mul_nonneg (mul_nonneg (mul_nonneg (hg_nn r hr) (Real.rpow_nonneg hr.1.le _))
        (sq_nonneg _)) (Real.rpow_nonneg hr.1.le _)))
    (fun r hr ↦ by
      have hsr := hasSum_sphereGrad_sq_at_r hn hf hr.1
      have hmul := ((hsr.mul_left (r ^ (-2 : ℝ))).mul_left (g r)).mul_right (r ^ ((n : ℝ) - 1))
      rw [← integral_const_mul] at hmul
      exact hmul.congr_fun fun _ ↦ by ring)
    hi_target
  have hsig := hton.sigma fun j ↦ hasSum_fintype _
  refine hsig.congr_fun fun j ↦ ?_
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_const_mul]

/-- Spherical-gradient Parseval identity `(2.13b)` on $(0, R)$: for $n \ge 2$, $R > 0$,
$f \in C_0^2(B_n(0;R) \setminus \{0\})$, and $g$ continuous on $(0, R)$,
$\int_0^R g(r) \int_{\mathbb{S}^{n-1}} r^{-2} |\nabla_{\mathbb{S}^{n-1}} f(r,\cdot)(\theta)|^2\,
d^{n-1}\omega(\theta)\,r^{n-1}\,dr =
\sum_{j=0}^\infty \sum_{\ell=1}^{m(\lambda_j)} \lambda_j \int_0^R g(r) r^{-2}
|F_{f,j,\ell}(r)|^2\,r^{n-1}\,dr$. -/
theorem hasSum_integral_sphereGrad_mode_sq {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) :
    HasSum (fun j : ℕ ↦ ∑ ℓ : Fin (sphericalHarmonicMultiplicity n j),
        sphericalHarmonicEigenvalue n j * ∫ r in Ioo (0 : ℝ) R,
          g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1))
      (∫ r in Ioo (0 : ℝ) R, g r *
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) * r ^ ((n : ℝ) - 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  let gp : ℝ → ℝ := fun r ↦ max (g r) 0
  let gm : ℝ → ℝ := fun r ↦ max (-g r) 0
  have hgp : ContinuousOn gp (Ioo 0 R) :=
    (continuous_fst.max continuous_snd).comp_continuousOn (hg.prodMk continuousOn_const)
  have hgm : ContinuousOn gm (Ioo 0 R) :=
    (continuous_fst.max continuous_snd).comp_continuousOn (hg.neg.prodMk continuousOn_const)
  have hdiff := (hasSum_integral_sphereGrad_mode_sq_nonneg hn hR hf hsupp ht hgp
    (fun r _ ↦ le_max_right _ _)).sub
    (hasSum_integral_sphereGrad_mode_sq_nonneg hn hR hf hsupp ht hgm
      (fun r _ ↦ le_max_right _ _))
  have hf1 := hf.of_le one_le_two
  obtain ⟨a, b, ha, _, hbR, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hgsub (r : ℝ) : g r = gp r - gm r := by
    dsimp [gp, gm]
    rcases le_total (g r) 0 with h | h <;> simp [h]
  have heq_target : (∫ r in Ioo (0 : ℝ) R, gp r *
      (∫ θ : S, r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)) ∂μ) * r ^ ((n : ℝ) - 1)) -
      (∫ r in Ioo (0 : ℝ) R, gm r *
      (∫ θ : S, r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)) ∂μ) * r ^ ((n : ℝ) - 1)) =
      ∫ r in Ioo (0 : ℝ) R, g r *
      (∫ θ : S, r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)) ∂μ) * r ^ ((n : ℝ) - 1) := by
    rw [← integral_sub
      (integrableOn_sphereGrad_sphere_target hn ha hbR hf1 hnot hgp)
      (integrableOn_sphereGrad_sphere_target hn ha hbR hf1 hnot hgm)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [hgsub r]
    ring
  rw [heq_target] at hdiff
  refine hdiff.congr_fun fun j ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← mul_sub]
  congr 1
  rw [← integral_sub
    (by simpa only [one_mul] using
      (integrableOn_sphereGrad_mode_sq_Ioo ha hbR hf1 hnot hgp 1 j ℓ).integrable)
    (by simpa only [one_mul] using
      (integrableOn_sphereGrad_mode_sq_Ioo ha hbR hf1 hnot hgm 1 j ℓ).integrable)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [hgsub r]
  ring

/-- Polar gradient Parseval identity `(2.4a)` on $B_n(0; R)$: for $n \ge 2$, $R > 0$,
$f \in C_0^2(B_n(0;R) \setminus \{0\})$, and $g$ continuous on $(0, R)$,
$\int_{B_n(0;R)} g(|x|) |\nabla f(x)|^2\,d^n x =
\sum_{j=0}^\infty \sum_{\ell=1}^{m(\lambda_j)} \int_0^R g(r)
\bigl(|F'_{f,j,\ell}(r)|^2 r^{n-1} + \lambda_j |F_{f,j,\ell}(r)|^2 r^{n-3}\bigr)\,dr$. -/
theorem hasSum_integral_ball_gradNormSq {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) :
    HasSum (fun j : ℕ ↦ ∑ ℓ : Fin (sphericalHarmonicMultiplicity n j),
        ∫ r in Ioo (0 : ℝ) R, g r *
          (‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
            sphericalHarmonicEigenvalue n j *
              ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 3)))
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, g ‖x‖ * gradNormSq f x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial E := inferInstance
  have hf1 := hf.of_le one_le_two
  have hgrad_supp : HasCompactSupport (gradNormSq f) := by
    refine (hsupp.fderiv ℝ).mono' fun x hx ↦ ?_
    by_contra hnot
    apply hx
    have hfd : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [gradNormSq_def, hfd]
  have hgrad_ts : tsupport (gradNormSq f) ⊆ Metric.ball (0 : E) R ∩ ({0}ᶜ) := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)).trans ht
    by_contra hnot
    apply hx
    have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ f x = 0 := by simpa using hev.fderiv_eq
    simp [gradNormSq_def, hfd]
  have hi_ball : IntegrableOn (fun x : E ↦ g ‖x‖ * gradNormSq f x) (Metric.ball 0 R) volume :=
    integrableOn_ball_weight_mul_of_tsupport hR hg (continuous_gradNormSq hf1) hgrad_supp hgrad_ts
  have hpol : ∫ x in Metric.ball (0 : E) R, g ‖x‖ * gradNormSq f x =
      ∫ r in Ioo (0 : ℝ) R, r ^ (n - 1) *
        ∫ θ : S, g r * gradNormSq f (r • (θ : E)) ∂μ := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hi_ball]
    simp only [E, finrank_euclideanSpace_fin]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [smul_eq_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hnorm : ‖r • (θ : E)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere θ, mul_one]
    rw [hnorm]
  have hsum := (hasSum_integral_radialDeriv_mode_sq hn hR hf hsupp ht hg).add
    (hasSum_integral_sphereGrad_mode_sq hn hR hf hsupp ht hg)
  obtain ⟨a, b, ha, _, hbR, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hc_rad_p := continuous_deriv_comp_smul hf1
  have hc_grad_p : Continuous (fun p : ℝ × S ↦ gradNormSq f (p.1 • (p.2 : E))) :=
    (continuous_gradNormSq hf1).comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hcombine_target :
      (∫ r in Ioo (0 : ℝ) R, g r *
        (∫ θ : S, ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2 ∂μ) * r ^ ((n : ℝ) - 1)) +
      (∫ r in Ioo (0 : ℝ) R, g r *
        (∫ θ : S, r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)) ∂μ) * r ^ ((n : ℝ) - 1)) =
      ∫ x in Metric.ball (0 : E) R, g ‖x‖ * gradNormSq f x := by
    rw [← integral_add
      (integrableOn_radialDeriv_sphere_target ha hbR hf1 hnot hg)
      (integrableOn_sphereGrad_sphere_target hn ha hbR hf1 hnot hg), hpol]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hi_s1 : Integrable (fun θ : S ↦ ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2) μ :=
      ((hc_rad_p.comp (continuous_const.prodMk continuous_id)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hi_s2 : Integrable (fun θ : S ↦ r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E))) μ := by
      have heq_θ : (fun θ : S ↦ r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E))) =
          fun θ : S ↦ gradNormSq f (r • (θ : E)) - ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2 := by
        ext θ
        have hgs := gradNormSq_smul_eq hn hr0 θ (hf1.differentiable one_ne_zero _)
        have hr2' : r ^ (-2 : ℝ) = r⁻¹ ^ 2 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast,
            inv_pow]
        rw [hr2']
        linarith
      rw [heq_θ]
      exact ((hc_grad_p.comp (continuous_const.prodMk continuous_id)).sub
        (hc_rad_p.comp (continuous_const.prodMk continuous_id))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpow_nat : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsum_θ : (∫ θ : S, ‖deriv (fun t : ℝ ↦ f (t • (θ : E))) r‖ ^ 2 ∂μ) +
        (∫ θ : S, r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)) ∂μ) =
        ∫ θ : S, gradNormSq f (r • (θ : E)) ∂μ := by
      rw [← integral_add hi_s1 hi_s2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      have hgs := gradNormSq_smul_eq hn hr0 θ (hf1.differentiable one_ne_zero _)
      have hr2' : r ^ (-2 : ℝ) = r⁻¹ ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast,
          inv_pow]
      dsimp only
      rw [hr2', hgs]
    have hrhs_pull : ∫ θ : S, g r * gradNormSq f (r • (θ : E)) ∂μ =
        g r * ∫ θ : S, gradNormSq f (r • (θ : E)) ∂μ := by
      rw [integral_const_mul]
    rw [hrhs_pull, hpow_nat, ← hsum_θ]
    ring
  rw [hcombine_target] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← integral_const_mul,
    ← integral_add
      (integrableOn_radialDeriv_mode_sq_Ioo ha hbR hf1 hnot hg j ℓ)
      (integrableOn_sphereGrad_mode_sq_Ioo ha hbR hf1 hnot hg
        (sphericalHarmonicEigenvalue n j) j ℓ)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 < r := hr.1
  have hpow3 : r ^ (-2 : ℝ) * r ^ ((n : ℝ) - 1) = r ^ ((n : ℝ) - 3) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  calc g r * (‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 *
            r ^ ((n : ℝ) - 3))
      = g r * (‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 *
            (r ^ (-2 : ℝ) * r ^ ((n : ℝ) - 1))) := by rw [hpow3]
    _ = g r * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j *
            (g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1)) := by
        ring

end GradientParseval

end Papers.arxiv_2407_05212
