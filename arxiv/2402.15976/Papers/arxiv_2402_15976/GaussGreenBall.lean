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

public import Papers.arxiv_2402_15976.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import TauCeti.Topology.Instances.Real.TSupport

/-!
# $n$-Dimensional Euclidean Ball Gauss--Green Theorem and Boundary Fourier Identity

This module proves the $C^1$ Gauss--Green divergence theorem on $n$-dimensional open Euclidean
balls $B_R \subset \mathbb{R}^n$ and exterior spherical shells $B_\rho \setminus \overline{B_R}$
for all $n \ge 1$, deduces Green's second identity for complex-valued $C^2$ fields on $B_R$, and
derives the boundary surface-integral representation of the angular Fourier transform
$\widehat{f}(\xi)$ on the sphere $\|\xi\| = k$.

## Main declarations

* `Papers.arxiv_2402_15976.coordDivergence`: classical coordinate divergence
  $\mathrm{div}\,F(x) = \sum_{j=0}^{n-1} \partial_j F_j(x)$ on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2402_15976.gaussGreen_ball_zero`,
  `Papers.arxiv_2402_15976.gaussGreen_ball_zero_of_contDiffAt`: $n$-dimensional Gauss--Green
  divergence theorem on $B_R \subset \mathbb{R}^n$.
* `Papers.arxiv_2402_15976.gaussGreen_annulus`: $n$-dimensional Gauss--Green divergence theorem
  on the spherical shell $B_\rho \setminus \overline{B_R}$ ($0 < R < \rho$).
* `Papers.arxiv_2402_15976.green_second_identity_ball`: complex Green's second identity on
  $B_R \subset \mathbb{R}^n$.
* `Papers.arxiv_2402_15976.angularFourier_eq_sphere_integral_of_helmholtz`: boundary integral
  representation $\widehat{f}(\xi) = \int_{\partial B_R} e^{-i \langle \xi, x\rangle}
  (\partial_\nu u(x) + i \langle \xi, \nu(x)\rangle u(x))\,ds(x)$ for $\|\xi\| = k > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* Unnumbered boundary Fourier identities (`main.tex:201-210`) —
  `green_second_identity_ball`, `angularFourier_eq_sphere_integral_of_helmholtz`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Real Topology

/-- Classical coordinate divergence $\mathrm{div}\,F(x) = \sum_{j=0}^{n-1} \partial_j F_j(x)$ of a
vector field $F : \mathbb{R}^n \to \mathbb{R}^n$. -/
def coordDivergence {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1)

theorem coordDivergence_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    coordDivergence F =
      fun x ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
  rfl

@[simp]
theorem coordDivergence_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDivergence F x =
      ∑ j : Fin n, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
  rfl

private lemma continuous_coordDivergence {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    Continuous (coordDivergence F) := by
  rw [coordDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integral_coordDivergence_eq_zero_of_hasCompactSupport {n : ℕ} [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (coordDivergence F) ∧ ∫ x, coordDivergence F x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (m + 1)) ℝ
  let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦ e (F (e.symm u))
  have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
    exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
  obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
  have hdiv_eq : ∀ u : Fin (m + 1) → ℝ,
      (∑ j : Fin (m + 1), fderiv ℝ f u (Pi.single j 1) j) = coordDivergence F (e.symm u) := by
    intro u
    rw [coordDivergence_apply]
    have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
      pj.hasFDerivAt.comp u hfd.hasFDerivAt
    let qj : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hF_j : DifferentiableAt ℝ (qj ∘ F) (e.symm u) :=
      (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
    have hchain : HasFDerivAt (pj ∘ f)
        ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
      hF_j.hasFDerivAt.comp u e.symm.hasFDerivAt
    have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
    have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
    simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
  let me : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
  have hme_eq : ∀ u : Fin (m + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
    exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
  · rw [← hmp.integral_comp me.measurableEmbedding]
    simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

private lemma coordDivergence_radial_smul {n : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDivergence (fun y ↦ ρ (‖y‖ ^ 2) • F y) x =
      2 * deriv ρ (‖x‖ ^ 2) * ⟪F x, x⟫_ℝ + ρ (‖x‖ ^ 2) * coordDivergence F x := by
  have hη : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2))
      (deriv ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    (hρ.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2) * F y j) x
          (EuclideanSpace.single j 1) =
        2 * deriv ρ (‖x‖ ^ 2) * (x j * F x j) +
          ρ (‖x‖ ^ 2) * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : HasFDerivAt (fun y ↦ F y j) (fderiv ℝ (fun y ↦ F y j) x) x :=
      ((qj.contDiff.comp hF).differentiable one_ne_zero x).hasFDerivAt
    rw [(hη.fun_mul hFj).fderiv]
    simp [PiLp.inner_apply, PiLp.single_apply]
    ring
  simp only [coordDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma integral_toSphere_inner_const_eq_zero {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪v, (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := (volume : Measure E).toSphere
  let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map negIso fun x hx ↦ by simpa using hx
  have hmap_vol : (volume : Measure E).map negIso = volume :=
    negIso.measurePreserving.map_eq
  have hmap_σ : σ.map g = σ := by
    simpa [σ, g, hmap_vol] using negIso.map_toSphere (volume : Measure E)
  have hg_emb : MeasurableEmbedding g := by
    refine ⟨fun a b h ↦ Subtype.ext (negIso.injective (congrArg Subtype.val h)), ?_, ?_⟩
    · exact negIso.continuous.measurable.subtype_map _
    · intro s hs
      have hpre : g '' s = g ⁻¹' s := by
        ext u
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hgw : g (g w) = w := Subtype.ext (by simp [g, negIso, Subtype.map])
          rwa [hgw]
        · intro hu
          exact ⟨g u, hu, Subtype.ext (by simp [g, negIso, Subtype.map])⟩
      rw [hpre]
      exact (negIso.continuous.measurable.subtype_map _) hs
  let hfun : Metric.sphere (0 : E) 1 → ℝ := fun θ ↦ ⟪v, (θ : E)⟫_ℝ
  have heq : ∫ θ, hfun θ ∂σ = -∫ θ, hfun θ ∂σ := by
    calc
      ∫ θ, hfun θ ∂σ = ∫ θ, hfun θ ∂(σ.map g) := by rw [hmap_σ]
      _ = ∫ θ, hfun (g θ) ∂σ := hg_emb.integral_map hfun
      _ = ∫ θ, -hfun θ ∂σ := by
          refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only [hfun, g, negIso, Subtype.map]
          simp [inner_neg_right]
      _ = -∫ θ, hfun θ ∂σ := integral_neg hfun
  linarith

/-- $n$-dimensional Gauss--Green divergence theorem on an origin-centered open Euclidean ball
$B_R \subset \mathbb{R}^n$ ($n \ge 1$, $R > 0$) for globally $C^1$ vector fields. -/
theorem gaussGreen_ball_zero {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, coordDivergence F x =
      ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    have hn : 0 < n := NeZero.pos n
    exact ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have := congrArg (fun v : E ↦ v ⟨0, hn⟩) h
      simp at this⟩
  let σ := (volume : Measure E).toSphere
  let g : E → ℝ := coordDivergence F
  have hg_cont : Continuous g := continuous_coordDivergence hF
  let Φ : ℝ → ℝ :=
    fun r ↦ r ^ (n - 1) * ∫ θ : Metric.sphere (0 : E) 1, ⟪F (r • (θ : E)), (θ : E)⟫_ℝ ∂σ
  let γ₀ : ℝ → ℝ := fun s ↦ s ^ (n - 1) * ∫ θ : Metric.sphere (0 : E) 1, g (s • (θ : E)) ∂σ
  let γ : ℝ → ℝ := fun r ↦ γ₀ (max r 0)
  let Ψ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, γ t
  have : IsFiniteMeasure σ :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  have hΦ_cont_inner : Continuous fun r : ℝ ↦
      ∫ θ : Metric.sphere (0 : E) 1, ⟪F (r • (θ : E)), (θ : E)⟫_ℝ ∂σ := by
    have hpair : Continuous fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        ⟪F (p.1 • (p.2 : E)), (p.2 : E)⟫_ℝ :=
      (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).inner
        (𝕜 := ℝ) (continuous_subtype_val.comp continuous_snd)
    rw [continuous_iff_continuousAt]
    intro r₀
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc (a := r₀ - 1) (b := r₀ + 1) |>.prod isCompact_univ).bddAbove_image
        hpair.norm.continuousOn
    refine continuousAt_of_dominated
      (bound := fun _ ↦ B)
      (Eventually.of_forall fun r ↦ (hpair.comp (Continuous.prodMk_right r)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun r hr ↦
        ae_of_all _ fun θ ↦ hB ⟨(r, θ), ⟨⟨hr.1.le, hr.2.le⟩, trivial⟩, rfl⟩)
      (integrable_const B)
      (ae_of_all _ fun θ ↦ (hpair.comp (Continuous.prodMk_left θ)).continuousAt)
  have hΦ_cont : ContinuousOn Φ (Icc 0 R) :=
    (continuousOn_id.pow (n - 1)).mul hΦ_cont_inner.continuousOn
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro r
    have hγ₀_B : ContinuousOn γ₀ (Icc 0 (|r| + 1)) :=
      (continuousOn_id.pow (n - 1)).mul (hg_cont.continuousOn.integral_toSphere_smul (μ := volume))
    exact (hγ₀_B.comp (continuous_id.max continuous_const).continuousOn fun s hs ↦
      ⟨le_max_right s 0, max_le hs (by positivity)⟩).continuousAt
        (Iic_mem_nhds (by linarith [le_abs_self r]))
  have hΨ_deriv : ∀ r : ℝ, HasDerivAt Ψ (γ r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hγ_cont.intervalIntegrable _ _)
      (hγ_cont.stronglyMeasurableAtFilter _ _) hγ_cont.continuousAt
  have hΨ_cont : Continuous Ψ := Differentiable.continuous fun r ↦ (hΨ_deriv r).differentiableAt
  have hkey : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ r, deriv ψ r • (Φ r - Ψ r) = 0 := by
    intro ψ hψ hψs
    obtain ⟨R', _, _, hψs'⟩ := TauCeti.exists_lt_tsupport_subset_Ioo hR hψs
    let ρ : ℝ → ℝ := fun t ↦ ψ (√t) / (√t) ^ 0
    have hρ : ContDiff ℝ ∞ ρ := Real.contDiff_div_sqrt_pow hψ (hψs'.trans Ioo_subset_Ioi_self) 0
    have hρ_eq : ∀ t : ℝ, ρ t = ψ (√t) := fun t ↦ by simp [ρ]
    have hψ_comp : ∀ r : ℝ, 0 < r → ψ r = ρ (r ^ 2) := fun r hr ↦ by
      rw [hρ_eq, Real.sqrt_sq hr.le]
    have hderiv_ψ : ∀ r : ℝ, 0 < r → deriv ψ r = 2 * r * deriv ρ (r ^ 2) := by
      intro r hr
      have hev : ψ =ᶠ[𝓝 r] (ρ ∘ fun s : ℝ ↦ s ^ 2) := eventually_of_mem (Ioi_mem_nhds hr) hψ_comp
      have hd := ((hρ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r (hasDerivAt_pow 2 r)
      rw [hev.deriv_eq, hd.deriv]; push_cast; ring
    let G : E → E := fun x ↦ ρ (‖x‖ ^ 2) • F x
    have hG : ContDiff ℝ 1 G := ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).smul hF
    have hGc : HasCompactSupport G := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R') ?_
      intro x hx; rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
      by_contra! hgt
      have hsq : R' ≤ √(‖x‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg x)]; exact hgt.le
      have h0 : ρ (‖x‖ ^ 2) = 0 := (hρ_eq _).trans
        (image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs' hm).2.not_ge hsq)
      exact hx (by simp [G, h0])
    obtain ⟨hGi, hGz⟩ := integral_coordDivergence_eq_zero_of_hasCompactSupport hG hGc
    have hpol := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hGi
    rw [hGz, finrank_euclideanSpace_fin] at hpol
    have hslice : ∀ r ∈ Ioi (0 : ℝ),
        (r ^ (n - 1) • ∫ θ : Metric.sphere (0 : E) 1, coordDivergence G (r • (θ : E)) ∂σ) =
          deriv ψ r * Φ r + ψ r * γ r := by
      intro r hr; rw [mem_Ioi] at hr
      have hpt : ∀ θ : Metric.sphere (0 : E) 1, coordDivergence G (r • (θ : E)) =
          (2 * deriv ρ (r ^ 2) * r) * ⟪F (r • (θ : E)), (θ : E)⟫_ℝ +
            ρ (r ^ 2) * g (r • (θ : E)) := fun θ ↦ by
        have hn : ‖r • (θ : E)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        rw [coordDivergence_radial_smul hρ hF, hn, inner_smul_right]; ring
      have hc_smul : Continuous fun θ : Metric.sphere (0 : E) 1 ↦ r • (θ : E) :=
        (continuous_const : Continuous fun _ : Metric.sphere (0 : E) 1 ↦ r).smul
          continuous_subtype_val
      have hc1 : Continuous fun θ : Metric.sphere (0 : E) 1 ↦ ⟪F (r • (θ : E)), (θ : E)⟫_ℝ :=
        (hF.continuous.comp hc_smul).inner (𝕜 := ℝ) continuous_subtype_val
      have hc2 : Continuous fun θ : Metric.sphere (0 : E) 1 ↦ g (r • (θ : E)) :=
        hg_cont.comp hc_smul
      have hi1 : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ ⟪F (r • (θ : E)), (θ : E)⟫_ℝ) σ :=
        hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ g (r • (θ : E))) σ :=
        hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt]
      rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
        smul_eq_mul, ← hψ_comp r hr, hderiv_ψ r hr]
      simp only [Φ, γ, γ₀, max_eq_left hr.le]
      ring
    have hpol' : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ r + ψ r * γ r) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi hslice).symm.trans hpol.symm
    have hsupp_ψ : ∀ r, r ∉ Ioo 0 R → ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs hm)
    have hsupp_dψ : ∀ r, r ∉ Ioo 0 R → deriv ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs (tsupport_deriv_subset hm))
    have hIoi_eq : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ r + ψ r * γ r) =
        ∫ r in (0 : ℝ)..R, (deriv ψ r * Φ r + ψ r * γ r) := by
      rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
      intro r ⟨_, hrn⟩
      rw [hsupp_ψ r hrn, hsupp_dψ r hrn, zero_mul, zero_mul, add_zero]
    rw [hIoi_eq] at hpol'
    have hiΨ : IntervalIntegrable (fun r ↦ deriv ψ r * Ψ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).mul hΨ_cont).add
        (hψ.continuous.mul hγ_cont)).intervalIntegrable 0 R
    have hibp : ∫ r in (0 : ℝ)..R, (deriv ψ r * Ψ r + ψ r * γ r) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hψ.differentiable (by simp) r).hasDerivAt.mul (hΨ_deriv r)) hiΨ]
      simp only [Pi.mul_apply, hsupp_ψ R (fun h ↦ h.2.ne rfl), hsupp_ψ 0 (fun h ↦ h.1.ne rfl),
        zero_mul, sub_self]
    have hiΦ : IntervalIntegrable (fun r ↦ deriv ψ r * Φ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).continuousOn.mul hΦ_cont).add
        (hψ.continuous.mul hγ_cont).continuousOn).intervalIntegrable_of_Icc hR.le
    have hdiff0R : ∫ r in (0 : ℝ)..R, deriv ψ r * (Φ r - Ψ r) = 0 := by
      have hsub : (fun r ↦ deriv ψ r * (Φ r - Ψ r)) =
          fun r ↦ (deriv ψ r * Φ r + ψ r * γ r) - (deriv ψ r * Ψ r + ψ r * γ r) := by
        ext r; ring
      rw [hsub, intervalIntegral.integral_sub hiΦ hiΨ, hpol', hibp, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 R) fun r hr ↦ by
      simp [hsupp_dψ r fun hm ↦ hr ⟨hm.1, hm.2.le⟩]]
    simpa [smul_eq_mul, intervalIntegral.integral_of_le hR.le] using hdiff0R
  obtain ⟨c, hc⟩ := (hΦ_cont.sub hΨ_cont.continuousOn |>.mono Ioo_subset_Icc_self
    ).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hkey
  have hcl : EqOn (Φ - Ψ) (fun _ ↦ c) (closure (Ioo 0 R)) :=
    hc.of_subset_closure (by rw [closure_Ioo hR.ne]; exact hΦ_cont.sub hΨ_cont.continuousOn)
      continuousOn_const subset_closure subset_rfl
  rw [closure_Ioo hR.ne] at hcl
  have hΦ0 : Φ 0 = 0 := by
    have hz : ∫ θ : Metric.sphere (0 : E) 1, ⟪F 0, (θ : E)⟫_ℝ ∂σ = 0 :=
      integral_toSphere_inner_const_eq_zero (F 0)
    dsimp only [Φ]
    simp only [zero_smul]
    rw [hz, mul_zero]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hc0 : c = 0 := by
    have h := (hcl (left_mem_Icc.mpr hR.le)).symm
    simpa [Pi.sub_apply, hΦ0, hΨ0] using h
  have hR_eq : Φ R = Ψ R := sub_eq_zero.mp ((hcl (right_mem_Icc.mpr hR.le)).trans hc0)
  have hΨR : Ψ R = ∫ x in Metric.ball (0 : E) R, g x := by
    have hint_g : IntegrableOn g (Metric.ball 0 R) volume :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_g, finrank_euclideanSpace_fin]
    simp only [Ψ, γ, γ₀, intervalIntegral.integral_of_le hR.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, smul_eq_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [max_eq_left hr.1.le]
  have hΦR : Φ R = ∫ x in Metric.sphere (0 : E) R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
    have hfin : n - 1 = Module.finrank ℝ E - 1 := by rw [finrank_euclideanSpace_fin]
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hR, hfin,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).integral_map,
      ← hfin, smul_eq_mul]
    dsimp only [Φ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    have hn : ‖(0 : E) + R • (θ : E)‖ = R := by
      rw [zero_add, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    rw [hn, zero_add, inv_smul_smul₀ hR.ne']
  exact hΨR.symm.trans (hR_eq.symm.trans hΦR)

/-- Localized $n$-dimensional Gauss--Green divergence theorem on $B_R \subset \mathbb{R}^n$ for
vector fields that are $C^1$ at every point of $\overline{B_R}$. -/
theorem gaussGreen_ball_zero_of_contDiffAt {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ContDiffAt ℝ 1 F x) :
    IntegrableOn (coordDivergence F) (Metric.ball 0 R) volume ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, coordDivergence F x =
        ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
          ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
  let E := EuclideanSpace ℝ (Fin n)
  let U : Set E := {x : E | ContDiffAt ℝ 1 F x}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦ hx.eventually (by simp)
  have hcb_sub : Metric.closedBall (0 : E) R ⊆ U := hF
  obtain ⟨ε, hε_pos, hthick⟩ :=
    (isCompact_closedBall (0 : E) R).exists_thickening_subset_open hU_open hcb_sub
  have hthick_eq : Metric.thickening ε (Metric.closedBall (0 : E) R) =
      Metric.ball (0 : E) (R + ε) := by
    ext x
    simp only [Metric.mem_thickening_iff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball]
    constructor
    · rintro ⟨y, hy, hxy⟩
      calc ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
        _ < R + ε := by rw [← dist_eq_norm]; linarith
    · intro hx
      by_cases hxR : ‖x‖ ≤ R
      · exact ⟨x, hxR, by simpa using hε_pos⟩
      · push Not at hxR
        have hx0 : 0 < ‖x‖ := hR.trans hxR
        refine ⟨(R / ‖x‖) • x, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx0.le),
            div_mul_cancel₀ R hx0.ne']
        · have hsub : x - (R / ‖x‖) • x = ((‖x‖ - R) / ‖x‖) • x := by
            rw [sub_div, div_self hx0.ne', sub_smul, one_smul]
          rw [dist_eq_norm, hsub, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by linarith) hx0.le),
            div_mul_cancel₀ _ hx0.ne']
          linarith
  have hball_U : Metric.ball (0 : E) (R + ε) ⊆ U := hthick_eq ▸ hthick
  let χ : ContDiffBump (0 : E) := ⟨R + ε / 3, R + 2 * ε / 3, by linarith, by linarith⟩
  let G : E → E := fun x ↦ χ x • F x
  have hG : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E) (R + ε)
    · exact (χ.contDiffAt (n := 1)).smul (hball_U hx)
    · have hout : ∀ᶠ y in 𝓝 x, G y = 0 := by
        have hmem : (Metric.closedBall (0 : E) (R + 2 * ε / 3))ᶜ ∈ 𝓝 x :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦
            hx (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hm) (by linarith)))
        filter_upwards [hmem] with y hy
        have h0 : χ y = 0 := χ.zero_of_le_dist (by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
          exact hy.le)
        simp [G, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hout
  have h_eq_near : ∀ x ∈ Metric.closedBall (0 : E) R, G =ᶠ[𝓝 x] F := by
    intro x hx
    have hmem : Metric.ball (0 : E) (R + ε / 3) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)))
    filter_upwards [hmem] with y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [G, h1]
  have hdiv_eq : ∀ x ∈ Metric.ball (0 : E) R, coordDivergence G x = coordDivergence F x := by
    intro x hx
    have hev := h_eq_near x (Metric.ball_subset_closedBall hx)
    simp only [coordDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hevj : (fun y ↦ G y j) =ᶠ[𝓝 x] (fun y ↦ F y j) := hev.mono fun y hy ↦ by
      dsimp only; rw [hy]
    rw [hevj.fderiv_eq]
  have hbd_eq : ∀ x ∈ Metric.sphere (0 : E) R, G x = F x := fun x hx ↦
    (h_eq_near x (Metric.sphere_subset_closedBall hx)).self_of_nhds
  have hintG : IntegrableOn (coordDivergence G) (Metric.ball 0 R) volume :=
    ((continuous_coordDivergence hG).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hintF : IntegrableOn (coordDivergence F) (Metric.ball 0 R) volume :=
    hintG.congr_fun hdiv_eq measurableSet_ball
  refine ⟨hintF, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_ball hdiv_eq, gaussGreen_ball_zero hR hG]
  exact setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ by rw [hbd_eq x hx]

/-- $n$-dimensional Gauss--Green divergence theorem on the spherical shell
$B_\rho \setminus \overline{B_R}$ ($0 < R < \rho$) for vector fields $C^1$ outside $B_R$. -/
theorem gaussGreen_annulus {n : ℕ} [NeZero n] {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ContDiffAt ℝ 1 F x) :
    IntegrableOn (coordDivergence F)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ Metric.closedBall 0 R) volume ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ \ Metric.closedBall 0 R,
          coordDivergence F x =
        (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ,
            ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1]) -
          ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
            ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    have hn : 0 < n := NeZero.pos n
    exact ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have := congrArg (fun v : E ↦ v ⟨0, hn⟩) h
      simp at this⟩
  let U : Set E := {x : E | ContDiffAt ℝ 1 F x}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦ hx.eventually (by simp)
  let K : Set E := Metric.closedBall (0 : E) ρ \ Metric.ball 0 R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) ρ).diff Metric.isOpen_ball
  have hK_sub : K ⊆ U := fun x hx ↦ hF x hx.2
  obtain ⟨ε₀, hε₀_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  let δ : ℝ := min (R / 2) (ε₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hR) (half_pos hε₀_pos)
  have hshell_U : ∀ x : E, R - δ < ‖x‖ → ‖x‖ ≤ ρ → ContDiffAt ℝ 1 F x := by
    intro x hx1 hx2
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hxR : R ≤ ‖x‖
    · refine ⟨x, ⟨Metric.mem_closedBall.mpr (by simpa using hx2), ?_⟩, by simpa using hε₀_pos⟩
      simp [Metric.mem_ball, not_lt.mpr hxR]
    · push Not at hxR
      have hx_pos : 0 < ‖x‖ := by linarith [min_le_left (R / 2) (ε₀ / 2)]
      refine ⟨(R / ‖x‖) • x, ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le), div_mul_cancel₀ R hx_pos.ne']
        exact hRρ.le
      · rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le), div_mul_cancel₀ R hx_pos.ne']
        exact lt_irrefl R
      · have hsub : x - (R / ‖x‖) • x = -(((R - ‖x‖) / ‖x‖) • x) := by
          rw [sub_div, div_self hx_pos.ne', sub_smul, one_smul, neg_sub]
        rw [dist_eq_norm, hsub, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by linarith) hx_pos.le),
          div_mul_cancel₀ _ hx_pos.ne']
        linarith [min_le_right (R / 2) (ε₀ / 2)]
  let χ : ContDiffBump (0 : E) := ⟨R - 2 * δ / 3, R - δ / 3,
    by linarith [min_le_left (R / 2) (ε₀ / 2)], by linarith⟩
  let G : E → E := fun x ↦ (1 - χ x) • F x
  have hG_cb : ∀ x ∈ Metric.closedBall (0 : E) ρ, ContDiffAt ℝ 1 G x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    by_cases hgt : R - δ < ‖x‖
    · exact (contDiffAt_const.sub (χ.contDiffAt (n := 1))).smul (hshell_U x hgt hx)
    · push Not at hgt
      have hout : ∀ᶠ y in 𝓝 x, G y = 0 := by
        have hmem : Metric.ball (0 : E) (R - 2 * δ / 3) ∈ 𝓝 x :=
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
        filter_upwards [hmem] with y hy
        have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        simp [G, h1]
      exact contDiffAt_const.congr_of_eventuallyEq hout
  have hG_eq : ∀ x : E, R ≤ ‖x‖ → G =ᶠ[𝓝 x] F := by
    intro x hx
    have hmem : (Metric.closedBall (0 : E) (R - δ / 3))ᶜ ∈ 𝓝 x :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        linarith
    filter_upwards [hmem] with y hy
    have h0 : χ y = 0 := χ.zero_of_le_dist (by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
      exact hy.le)
    simp [G, h0]
  obtain ⟨hint_ρ, hgg_ρ⟩ := gaussGreen_ball_zero_of_contDiffAt (hR.trans hRρ) hG_cb
  obtain ⟨hint_R, hgg_R⟩ := gaussGreen_ball_zero_of_contDiffAt hR fun x hx ↦
    hG_cb x (Metric.closedBall_subset_closedBall hRρ.le hx)
  let A : Set E := Metric.ball (0 : E) ρ \ Metric.closedBall 0 R
  have hdiv_A : ∀ x ∈ A, coordDivergence G x = coordDivergence F x := by
    intro x hx
    have hxR : R ≤ ‖x‖ := le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall] using hx.2))
    have hev := hG_eq x hxR
    simp only [coordDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hevj : (fun y ↦ G y j) =ᶠ[𝓝 x] (fun y ↦ F y j) := hev.mono fun y hy ↦ by
      dsimp only; rw [hy]
    rw [hevj.fderiv_eq]
  have hint_GA : IntegrableOn (coordDivergence G) A volume :=
    hint_ρ.mono_set Set.sdiff_subset
  have hint_FA : IntegrableOn (coordDivergence F) A volume :=
    hint_GA.congr_fun hdiv_A (measurableSet_ball.diff measurableSet_closedBall)
  refine ⟨hint_FA, ?_⟩
  have hunion : Metric.ball (0 : E) ρ =
      (Metric.ball (0 : E) R ∪ Metric.sphere (0 : E) R) ∪ A := by
    ext x
    simp only [A, Set.mem_union, Set.mem_sdiff, Metric.mem_ball, Metric.mem_sphere,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      rcases lt_trichotomy ‖x‖ R with hlt | rfl | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hx, not_le.mpr hgt⟩
    · rintro ((hlt | rfl) | ⟨hx, _⟩) <;> linarith
  have hnull_sph : volume (Metric.sphere (0 : E) R) = 0 :=
    Measure.addHaar_sphere volume (0 : E) R
  have hcb_eq : Metric.ball (0 : E) R ∪ Metric.sphere (0 : E) R = Metric.closedBall (0 : E) R :=
    Metric.ball_union_sphere
  have hdisj1 : Disjoint (Metric.ball (0 : E) R) (Metric.sphere (0 : E) R) :=
    Set.disjoint_left.mpr fun x hxb hxs ↦ (Metric.mem_ball.mp hxb).ne (Metric.mem_sphere.mp hxs)
  have hdisj2 : Disjoint (Metric.closedBall (0 : E) R) A :=
    Set.disjoint_left.mpr fun x hxcb hxA ↦ hxA.2 hxcb
  have hint_cb : IntegrableOn (coordDivergence G) (Metric.closedBall (0 : E) R) volume :=
    hint_ρ.mono_set (Metric.closedBall_subset_ball hRρ)
  have hsplit_ρ : ∫ x in Metric.ball (0 : E) ρ, coordDivergence G x =
      (∫ x in Metric.ball (0 : E) R, coordDivergence G x) + ∫ x in A, coordDivergence G x := by
    rw [hunion, hcb_eq, setIntegral_union hdisj2
      (measurableSet_ball.diff measurableSet_closedBall) hint_cb hint_GA]
    rw [← hcb_eq, setIntegral_union hdisj1 Metric.isClosed_sphere.measurableSet
      hint_R (hint_cb.mono_set Metric.sphere_subset_closedBall),
      setIntegral_measure_zero _ hnull_sph, add_zero]
  have hA_int : ∫ x in A, coordDivergence F x = ∫ x in A, coordDivergence G x :=
    setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall)
      fun x hx ↦ (hdiv_A x hx).symm
  have hbd_ρ : ∫ x in Metric.sphere (0 : E) ρ, ⟪G x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] =
      ∫ x in Metric.sphere (0 : E) ρ, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
    have hxR : R ≤ ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp hx]; exact hRρ.le
    rw [(hG_eq x hxR).self_of_nhds]
  have hbd_R : ∫ x in Metric.sphere (0 : E) R, ⟪G x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] =
      ∫ x in Metric.sphere (0 : E) R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] := by
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
    have hxR : R ≤ ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp hx]
    rw [(hG_eq x hxR).self_of_nhds]
  linarith [hsplit_ρ, hgg_ρ, hgg_R, hA_int, hbd_ρ, hbd_R]

/-! ### Complex Green's Second Identity on $B_R$ and Boundary Fourier Formula -/

private lemma laplacian_eq_sum_coord_second {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ u x = ∑ j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j 1 :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ j
  rw [hb, iteratedFDeriv_two_apply]
  let eval_j : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1))
      (eval_j.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    eval_j.hasFDerivAt.comp x hd.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- Complex Green's second identity on the open Euclidean ball $B_R \subset \mathbb{R}^n$:
for $u, \varphi \in C^2(\mathbb{R}^n; \mathbb{C})$ and $R > 0$,
$$\int_{B_R} \left(\varphi(x)\,\Delta u(x) - u(x)\,\Delta \varphi(x)\right) dx
  = \int_{\partial B_R} \left(\varphi(x)\,\partial_\nu u(x) - u(x)\,\partial_\nu \varphi(x)\right)
    d\mathcal{H}^{n-1}(x).$$ -/
theorem green_second_identity_ball {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R)
    {u φ : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, (φ x * Δ u x - u x * Δ φ x) =
      ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        (φ x * radialDeriv u x - u x * radialDeriv φ x) ∂μHE[n - 1] := by
  let E := EuclideanSpace ℝ (Fin n)
  let ej : Fin n → E := fun j ↦ EuclideanSpace.single j 1
  -- Construct the complex flux components `W j x = φ x * ∂_j u x - u x * ∂_j φ x`.
  let W : Fin n → E → ℂ := fun j x ↦ φ x * fderiv ℝ u x (ej j) - u x * fderiv ℝ φ x (ej j)
  have hW_c1 : ∀ j : Fin n, ContDiff ℝ 1 (W j) := by
    intro j
    let eval_j : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (ej j)
    have hdu : ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x (ej j)) :=
      eval_j.contDiff.comp (hu.fderiv_right (by norm_num))
    have hdφ : ContDiff ℝ 1 (fun x ↦ fderiv ℝ φ x (ej j)) :=
      eval_j.contDiff.comp (hφ.fderiv_right (by norm_num))
    exact ((hφ.of_le one_le_two).mul hdu).sub ((hu.of_le one_le_two).mul hdφ)
  let Fre : E → E := fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (W j x).re
  let Fim : E → E := fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (W j x).im
  have hFre_c1 : ContDiff ℝ 1 Fre := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
    exact Complex.reCLM.contDiff.comp (hW_c1 j)
  have hFim_c1 : ContDiff ℝ 1 Fim := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
    exact Complex.imCLM.contDiff.comp (hW_c1 j)
  have hW_deriv : ∀ (j : Fin n) (x : E),
      fderiv ℝ (W j) x (ej j) =
        φ x * fderiv ℝ (fun y ↦ fderiv ℝ u y (ej j)) x (ej j) -
          u x * fderiv ℝ (fun y ↦ fderiv ℝ φ y (ej j)) x (ej j) := by
    intro j x
    let eval_j : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (ej j)
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) x :=
      (hφ.differentiable (by norm_num) x).hasFDerivAt
    have h2 : HasFDerivAt u (fderiv ℝ u x) x :=
      (hu.differentiable (by norm_num) x).hasFDerivAt
    have h3 : HasFDerivAt (fun y ↦ fderiv ℝ u y (ej j))
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (ej j)) x) x :=
      ((eval_j.contDiff.comp (hu.fderiv_right (by norm_num))).differentiable one_ne_zero
        x).hasFDerivAt
    have h4 : HasFDerivAt (fun y ↦ fderiv ℝ φ y (ej j))
        (fderiv ℝ (fun y ↦ fderiv ℝ φ y (ej j)) x) x :=
      ((eval_j.contDiff.comp (hφ.fderiv_right (by norm_num))).differentiable one_ne_zero
        x).hasFDerivAt
    have hW_eq : W j = fun y ↦ φ y * fderiv ℝ u y (ej j) - u y * fderiv ℝ φ y (ej j) := rfl
    rw [hW_eq, ((h1.fun_mul h3).fun_sub (h2.fun_mul h4)).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hFre_j : ∀ (j : Fin n) (y : E), Fre y j = (W j y).re := fun _ _ ↦ rfl
  have hFim_j : ∀ (j : Fin n) (y : E), Fim y j = (W j y).im := fun _ _ ↦ rfl
  have hdiv_complex : ∀ x : E,
      (coordDivergence Fre x : ℂ) + Complex.I * (coordDivergence Fim x : ℂ) =
        φ x * Δ u x - u x * Δ φ x := by
    intro x
    rw [laplacian_eq_sum_coord_second hu x, laplacian_eq_sum_coord_second hφ x,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [coordDivergence_apply, hFre_j, hFim_j]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hre : fderiv ℝ (fun y ↦ (W j y).re) x (ej j) = (fderiv ℝ (W j) x (ej j)).re := by
      have hd := (Complex.reCLM.hasFDerivAt.comp x
        ((hW_c1 j).differentiable one_ne_zero x).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hd (ej j)
    have him : fderiv ℝ (fun y ↦ (W j y).im) x (ej j) = (fderiv ℝ (W j) x (ej j)).im := by
      have hd := (Complex.imCLM.hasFDerivAt.comp x
        ((hW_c1 j).differentiable one_ne_zero x).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hd (ej j)
    dsimp only [ej] at hre him
    rw [hre, him, ← hW_deriv j x]
    simp [ej, mul_comm Complex.I]
  have hflux_complex : ∀ x : E,
      (⟪Fre x, ‖x‖⁻¹ • x⟫_ℝ : ℂ) + Complex.I * (⟪Fim x, ‖x‖⁻¹ • x⟫_ℝ : ℂ) =
        φ x * radialDeriv u x - u x * radialDeriv φ x := by
    intro x
    have hexp_vec : ∀ v : E, v = ∑ j : Fin n, v j • ej j := fun v ↦ by
      have h := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
      simpa [ej, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
    have hdu : radialDeriv u x = ∑ j : Fin n, ((‖x‖⁻¹ • x) j : ℂ) * fderiv ℝ u x (ej j) := by
      conv_lhs => rw [radialDeriv_apply, hexp_vec (‖x‖⁻¹ • x), map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, Complex.real_smul]
    have hdφ : radialDeriv φ x = ∑ j : Fin n, ((‖x‖⁻¹ • x) j : ℂ) * fderiv ℝ φ x (ej j) := by
      conv_lhs => rw [radialDeriv_apply, hexp_vec (‖x‖⁻¹ • x), map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, Complex.real_smul]
    rw [hdu, hdφ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hinner_re : ⟪Fre x, ‖x‖⁻¹ • x⟫_ℝ = ∑ j : Fin n, (‖x‖⁻¹ • x) j * (W j x).re := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hFre_j]
    have hinner_im : ⟪Fim x, ‖x‖⁻¹ • x⟫_ℝ = ∑ j : Fin n, (‖x‖⁻¹ • x) j * (W j x).im := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hFim_j]
    rw [hinner_re, hinner_im]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hWj : ((W j x).re : ℂ) + Complex.I * ((W j x).im : ℂ) = W j x := by
      simp [mul_comm Complex.I]
    calc
      ((‖x‖⁻¹ • x) j : ℂ) * ((W j x).re : ℂ) +
          Complex.I * (((‖x‖⁻¹ • x) j : ℂ) * ((W j x).im : ℂ)) =
        ((‖x‖⁻¹ • x) j : ℂ) * (((W j x).re : ℂ) + Complex.I * ((W j x).im : ℂ)) := by ring
      _ = ((‖x‖⁻¹ • x) j : ℂ) * W j x := by rw [hWj]
      _ = φ x * (((‖x‖⁻¹ • x) j : ℂ) * fderiv ℝ u x (ej j)) -
            u x * (((‖x‖⁻¹ • x) j : ℂ) * fderiv ℝ φ x (ej j)) := by
          dsimp only [W]; ring
  have hi_re : IntegrableOn (coordDivergence Fre) (Metric.ball 0 R) volume :=
    ((continuous_coordDivergence hFre_c1).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hi_im : IntegrableOn (coordDivergence Fim) (Metric.ball 0 R) volume :=
    ((continuous_coordDivergence hFim_c1).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  let μsph : Measure E := (μHE[n - 1] : Measure E).restrict (Metric.sphere 0 R)
  have : IsFiniteMeasure μsph := by
    refine ⟨?_⟩
    have hdim : n - 1 = Module.finrank ℝ E - 1 := by rw [finrank_euclideanSpace_fin]
    rw [Measure.restrict_apply_univ, hdim, TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hR,
      finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hcomp_sph : IsCompact (Metric.sphere (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset Metric.isClosed_sphere
      Metric.sphere_subset_closedBall
  have hbi_re : IntegrableOn (fun x : E ↦ ⟪Fre x, ‖x‖⁻¹ • x⟫_ℝ) (Metric.sphere 0 R) μHE[n - 1] := by
    let g_re : E → ℝ := fun x ↦ ⟪Fre x, R⁻¹ • x⟫_ℝ
    have hc : Continuous g_re :=
      hFre_c1.continuous.inner (𝕜 := ℝ) (continuous_const_smul R⁻¹)
    obtain ⟨B, hB⟩ := hcomp_sph.bddAbove_image hc.norm.continuousOn
    have hint_g : Integrable g_re μsph :=
      Integrable.of_bound hc.aestronglyMeasurable B
        ((ae_restrict_mem Metric.isClosed_sphere.measurableSet).mono fun x hx ↦
          hB ⟨x, hx, rfl⟩)
    exact hint_g.congr ((ae_restrict_mem Metric.isClosed_sphere.measurableSet).mono fun x hx ↦ by
      dsimp only [g_re]
      rw [mem_sphere_zero_iff_norm.mp hx])
  have hbi_im : IntegrableOn (fun x : E ↦ ⟪Fim x, ‖x‖⁻¹ • x⟫_ℝ) (Metric.sphere 0 R) μHE[n - 1] := by
    let g_im : E → ℝ := fun x ↦ ⟪Fim x, R⁻¹ • x⟫_ℝ
    have hc : Continuous g_im :=
      hFim_c1.continuous.inner (𝕜 := ℝ) (continuous_const_smul R⁻¹)
    obtain ⟨B, hB⟩ := hcomp_sph.bddAbove_image hc.norm.continuousOn
    have hint_g : Integrable g_im μsph :=
      Integrable.of_bound hc.aestronglyMeasurable B
        ((ae_restrict_mem Metric.isClosed_sphere.measurableSet).mono fun x hx ↦
          hB ⟨x, hx, rfl⟩)
    exact hint_g.congr ((ae_restrict_mem Metric.isClosed_sphere.measurableSet).mono fun x hx ↦ by
      dsimp only [g_im]
      rw [mem_sphere_zero_iff_norm.mp hx])
  simp_rw [← hdiv_complex, ← hflux_complex]
  have hint_lhs : ∫ x in Metric.ball (0 : E) R,
      ((coordDivergence Fre x : ℂ) + Complex.I * (coordDivergence Fim x : ℂ)) =
        ((∫ x in Metric.ball (0 : E) R, coordDivergence Fre x : ℝ) : ℂ) +
          Complex.I * ((∫ x in Metric.ball (0 : E) R, coordDivergence Fim x : ℝ) : ℂ) := by
    have h1 : Integrable (fun x : E ↦ (coordDivergence Fre x : ℂ))
        (volume.restrict (Metric.ball 0 R)) :=
      Complex.ofRealCLM.integrable_comp hi_re
    have h2 : Integrable (fun x : E ↦ Complex.I * (coordDivergence Fim x : ℂ))
        (volume.restrict (Metric.ball 0 R)) :=
      (Complex.ofRealCLM.integrable_comp hi_im).const_mul Complex.I
    rw [integral_add h1 h2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  have hint_rhs : ∫ x in Metric.sphere (0 : E) R,
      ((⟪Fre x, ‖x‖⁻¹ • x⟫_ℝ : ℂ) + Complex.I * (⟪Fim x, ‖x‖⁻¹ • x⟫_ℝ : ℂ)) ∂μHE[n - 1] =
        ((∫ x in Metric.sphere (0 : E) R, ⟪Fre x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] : ℝ) : ℂ) +
          Complex.I *
            ((∫ x in Metric.sphere (0 : E) R, ⟪Fim x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1] : ℝ) : ℂ) := by
    have h1 : Integrable (fun x : E ↦ (⟪Fre x, ‖x‖⁻¹ • x⟫_ℝ : ℂ)) μsph :=
      Complex.ofRealCLM.integrable_comp hbi_re
    have h2 : Integrable (fun x : E ↦ Complex.I * (⟪Fim x, ‖x‖⁻¹ • x⟫_ℝ : ℂ)) μsph :=
      (Complex.ofRealCLM.integrable_comp hbi_im).const_mul Complex.I
    rw [integral_add h1 h2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  rw [hint_lhs, hint_rhs, gaussGreen_ball_zero hR hFre_c1, gaussGreen_ball_zero hR hFim_c1]

/-- Boundary surface-integral representation of the angular-frequency Fourier transform
$\widehat{f}(\xi)$ at $\|\xi\| = k > 0$ for any radiated solution $u$ of
$\Delta u + k^2 u = f$ with $\mathrm{tsupport}(f) \subseteq B_R$:
$$\widehat{f}(\xi) = \int_{\partial B_R} e^{-i \langle \xi, x\rangle_{\mathbb{R}}}
  \left(\partial_\nu u(x) + i \langle \xi, \|x\|^{-1} x\rangle_{\mathbb{R}}\,u(x)\right)
  d\mathcal{H}^{n-1}(x).$$ -/
theorem angularFourier_eq_sphere_integral_of_helmholtz {n : ℕ} [NeZero n]
    {R k : ℝ} (hR : 0 < R) {f u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hsupp : tsupport f ⊆ Metric.ball 0 R)
    (hu : IsRadiatedHelmholtzSolution k f u)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = k) :
    angularFourier f ξ =
      ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          (radialDeriv u x + Complex.I * (⟪ξ, ‖x‖⁻¹ • x⟫_ℝ : ℂ) * u x) ∂μHE[n - 1] := by
  rcases isRadiatedHelmholtzSolution_iff.mp hu with ⟨hu_c2, hu_pde, -⟩
  let E := EuclideanSpace ℝ (Fin n)
  let φ : E → ℂ := fun x ↦ Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))
  let hlin : E →L[ℝ] ℂ :=
    (-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))
  have hφ_eq : φ = fun x ↦ Complex.exp (hlin x) := by
    ext x
    simp [φ, hlin]
  have hφ_c2 : ContDiff ℝ 2 φ := by
    rw [hφ_eq]
    exact Complex.contDiff_exp.comp hlin.contDiff
  have hφ_fderiv : ∀ x v : E,
      fderiv ℝ φ x v = -Complex.I * (⟪ξ, v⟫_ℝ : ℂ) * φ x := by
    intro x v
    have hd : HasFDerivAt φ (Complex.exp (hlin x) • hlin) x := by
      rw [hφ_eq]
      exact (Complex.hasDerivAt_exp (hlin x)).comp_hasFDerivAt x hlin.hasFDerivAt
    rw [hd.fderiv]
    simp [φ, hlin, smul_eq_mul]
    ring
  have hφ_second : ∀ (j : Fin n) (x : E),
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) = -((ξ j : ℂ) ^ 2) * φ x := by
    intro j x
    have h1 : (fun y : E ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) =
        fun y ↦ (-Complex.I * (⟪ξ, EuclideanSpace.single j 1⟫_ℝ : ℂ)) * φ y := by
      ext y; exact hφ_fderiv y (EuclideanSpace.single j 1)
    have hinn : ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ξ j := by
      simp [PiLp.inner_apply, PiLp.single_apply]
    rw [h1, hinn]
    have hd : HasFDerivAt (fun y ↦ (-Complex.I * (ξ j : ℂ)) * φ y)
        ((-Complex.I * (ξ j : ℂ)) • fderiv ℝ φ x) x :=
      ((hφ_c2.differentiable (by norm_num) x).hasFDerivAt).const_mul (-Complex.I * (ξ j : ℂ))
    rw [hd.fderiv, smul_apply, hφ_fderiv x (EuclideanSpace.single j 1), hinn]
    simp only [smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((ξ j : ℂ) ^ 2 * φ x) * hI2
  have hφ_lap : ∀ x : E, Δ φ x = -((k : ℂ) ^ 2) * φ x := by
    intro x
    rw [laplacian_eq_sum_coord_second hφ_c2 x,
      Finset.sum_congr rfl fun j _ ↦ hφ_second j x, ← Finset.sum_mul]
    have hsum_sq : (∑ j : Fin n, -((ξ j : ℂ) ^ 2)) = -((k : ℂ) ^ 2) := by
      have hn_sq : ∑ j : Fin n, (ξ j) ^ 2 = k ^ 2 := by
        rw [← hξ, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
        exact (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]).symm
      rw [Finset.sum_neg_distrib]
      congr 1
      exact_mod_cast hn_sq
    rw [hsum_sq]
  have hsupp_zero : ∀ x ∉ Metric.ball (0 : E) R,
      f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) = 0 := by
    intro x hx
    have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)
    simp [h0]
  rw [angularFourier_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero]
  have hint_eq : ∀ x ∈ Metric.ball (0 : E) R,
      f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
        φ x * Δ u x - u x * Δ φ x := by
    intro x _
    rw [hφ_lap x, ← hu_pde x]
    dsimp only [φ]
    ring
  rw [setIntegral_congr_fun measurableSet_ball hint_eq,
    green_second_identity_ball hR hu_c2 hφ_c2]
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x _ ↦ ?_
  have hrd : radialDeriv φ x = -Complex.I * (⟪ξ, ‖x‖⁻¹ • x⟫_ℝ : ℂ) * φ x := by
    rw [radialDeriv_apply]
    exact hφ_fderiv x (‖x‖⁻¹ • x)
  rw [hrd]
  dsimp only [φ]
  ring

end Papers.arxiv_2402_15976
