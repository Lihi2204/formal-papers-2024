module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import Papers.arxiv_2410_21890.ContinuousSystem

import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Continuous Multi-Dimensional Hyperbolic Lyapunov Decay Theorem

This module proves the continuous exponentially weighted $L^2$ Lyapunov decay theorem
(Theorem 2.3, `\label{Hauptresultat}` of `arXiv:2410.21890v1`) over general bounded domains of
locally finite De Giorgi perimeter and bounded Lipschitz domains, together with the two-sided
equivalence between weighted Lyapunov decay and $L^2(\Omega)$ exponential stability.

## Main declarations

* `Papers.arxiv_2410_21890.integral_pointwiseDiv_eq_reducedBoundary`,
  `Papers.arxiv_2410_21890.integrableOn_reducedBoundary_inner_outerNormal`:
  De Giorgi–Gauss–Green divergence identity and boundary integrability on $\partial^*\Omega$ for
  $C^1$ fields.
* `Papers.arxiv_2410_21890.exponential_stability_lyapunov`,
  `Papers.arxiv_2410_21890.exponential_stability_lyapunov_matrix`: continuous Lyapunov
  differential inequality $\frac{d}{dt} L(t) \le -C_L L(t)$ and exponential decay
  $L(t) \le \exp(-C_L t) L(0)$ on $[0, T)$ over bounded open domains of locally finite perimeter,
  in both rowwise and matrix weight-equation forms.
* `Papers.arxiv_2410_21890.exponential_stability_lyapunov_lipschitz`: specialization of
  `exponential_stability_lyapunov` to bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$.
* `Papers.arxiv_2410_21890.l2NormSq_decay_of_lyapunov_decay`,
  `Papers.arxiv_2410_21890.isL2ExpStable_of_lyapunov_zero_weight`: weighted-to-$L^2$ norm
  bounds and exponential stability when $\mu \equiv 0$.

## Source correspondence

* `AIMS_HHMT-arxiv-v1.tex` (`arXiv:2410.21890v1`), Section 2:
  * Theorem 2.3 (`\label{Hauptresultat}`, lines 337–382; quadratic form vector
    $\mathbf{v} \in \mathbb{R}^m$ matching the $m \times m$ matrices $\mathbf{B},
    \mathcal{E}(\mu), \mathcal{D}$):
    `exponential_stability_lyapunov`, `exponential_stability_lyapunov_matrix`,
    `exponential_stability_lyapunov_lipschitz`, `l2NormSq_decay_of_lyapunov_decay`,
    `isL2ExpStable_of_lyapunov_zero_weight`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_21890

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology intervalIntegral

section LyapunovDecay

variable {d m : ℕ}

/-- De Giorgi–Gauss–Green divergence formula on a bounded open set $\Omega$ of locally finite
perimeter for a vector field $\varphi \in C^1(U; \mathbb{R}^d)$ on an open neighborhood $U$ of
$\overline{\Omega}$. -/
theorem integral_pointwiseDiv_eq_reducedBoundary
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hper : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume (⊤ : Opens _) Ω)
    (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ x in Ω, TauCeti.PDE.pointwiseDiv φ x =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens _) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens _) Ω y⟫_ℝ ∂μHE[d - 1] := by
  obtain ⟨ψ, hψ, _, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
    hbdd.isCompact_closure.exists_contDiff_cutoff hU hcl
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ L (φ x) (ψ x)
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    L.contDiff_of_tsupport_subset_right hφ (hψ.contDiffOn.of_le (by simp)) hU hψ_tsupp
  have hΦ_cpt : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun x hx ↦
      subset_tsupport ψ (Function.mem_support.mpr fun h0 ↦
        (Function.mem_support.mp hx) (by simp [Φ, L, h0]))
  have heq_cl : ∀ x ∈ closure Ω, Φ =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hψ_one hx)] with z hz
    have hz1 : ψ z = 1 := hz
    simp [Φ, L, hz1]
  have hGG := hper.integral_trace_fderiv_eq_integral_inner_outerNormal hΦ_cd hΦ_cpt (subset_univ _)
  rw [finrank_euclideanSpace_fin] at hGG
  have hlhs : ∫ x in Ω, TauCeti.PDE.pointwiseDiv φ x =
      ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Φ x : _ →ₗ[ℝ] _) :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
      simp [TauCeti.PDE.pointwiseDiv_apply, (heq_cl x (subset_closure hx)).fderiv_eq]
  have hrhs : ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens _) Ω,
        ⟪Φ y, TauCeti.outerNormal volume (⊤ : Opens _) Ω y⟫_ℝ ∂μHE[d - 1] =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens _) Ω,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens _) Ω y⟫_ℝ ∂μHE[d - 1] :=
    setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ by
      have hycl := frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy)
      rw [(heq_cl y hycl).eq_of_nhds]
  rw [hlhs, hGG, hrhs]

/-- $\mathcal{H}^{d-1}$-integrability of $\langle \varphi, \boldsymbol{\nu}_\Omega \rangle$ on
$\partial^*\Omega$ when $\Omega$ is bounded and $\varphi$ is continuous on an open neighborhood $U$
of $\overline{\Omega}$. -/
theorem integrableOn_reducedBoundary_inner_outerNormal
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ U) :
    IntegrableOn (fun y ↦ ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens _) Ω y⟫_ℝ)
      (TauCeti.reducedBoundary volume (⊤ : Opens _) Ω) μHE[d - 1] := by
  let R := TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
  have hR_sub : R ⊆ closure Ω :=
    TauCeti.reducedBoundary_subset_frontier.trans frontier_subset_closure
  have hR_fin : μHE[d - 1] R < (⊤ : ℝ≥0∞) := by
    have hlt := TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := ⊤) Ω
      hbdd.isCompact_closure (subset_univ _)
    rwa [finrank_euclideanSpace_fin, inter_eq_self_of_subset_left hR_sub] at hlt
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn (hφ.mono hcl)
  have hmeas_ind : Measurable (U.indicator φ) := by
    refine measurable_of_restrict_of_restrict_compl hU.measurableSet ?_ ?_
    · have heq : U.domRestrict (U.indicator φ) = U.domRestrict φ :=
        funext fun x ↦ indicator_of_mem x.2 φ
      rw [heq]; exact (continuousOn_iff_continuous_domRestrict.1 hφ).measurable
    · have heq : Uᶜ.domRestrict (U.indicator φ) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) :=
        funext fun x ↦ indicator_of_notMem x.2 φ
      rw [heq]; exact measurable_const
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ⟪U.indicator φ y, TauCeti.outerNormalBorel volume (⊤ : Opens _) Ω y⟫_ℝ
  have hg_meas : Measurable g :=
    continuous_inner.measurable.comp (hmeas_ind.prodMk TauCeti.measurable_outerNormalBorel)
  have hg_int : IntegrableOn g R μHE[d - 1] := by
    refine Measure.integrableOn_of_bounded hR_fin.ne hg_meas.aestronglyMeasurable
      (M := max M 0) ?_
    filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with y hy
    have hycl : y ∈ closure Ω := hR_sub hy
    have hyU : y ∈ U := hcl hycl
    have hnorm1 : ‖TauCeti.outerNormal volume (⊤ : Opens _) Ω y‖ = 1 :=
      TauCeti.norm_outerNormal hy
    simp only [g, indicator_of_mem hyU, TauCeti.outerNormalBorel_of_mem hy, Real.norm_eq_abs]
    calc |⟪φ y, TauCeti.outerNormal volume (⊤ : Opens _) Ω y⟫_ℝ|
        ≤ ‖φ y‖ * ‖TauCeti.outerNormal volume (⊤ : Opens _) Ω y‖ := abs_real_inner_le_norm _ _
      _ = ‖φ y‖ := by rw [hnorm1, mul_one]
      _ ≤ max M 0 := (hM y hycl).trans (le_max_left M 0)
  exact hg_int.congr_fun (fun y hy ↦ by
    have hyU : y ∈ U := hcl (hR_sub hy)
    simp [g, indicator_of_mem hyU, TauCeti.outerNormalBorel_of_mem hy])
    TauCeti.measurableSet_reducedBoundary_measurability

private lemma continuousOn_pointwiseDiv_of_contDiffOn
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (TauCeti.PDE.pointwiseDiv φ) U := by
  have heq : EqOn (TauCeti.PDE.pointwiseDiv φ)
      (fun x ↦ ∑ k : Fin d, fderiv ℝ (fun y ↦ φ y k) x (EuclideanSpace.single k 1)) U :=
    fun x hx ↦ pointwiseDiv_eq_sum_fderiv_single
      ((hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
  refine (continuousOn_finsetSum Finset.univ fun k _ ↦ ?_).congr heq
  have hφk : ContDiffOn ℝ 1 (fun y ↦ φ y k) U := by
    change ContDiffOn ℝ 1 ((EuclideanSpace.proj k) ∘ φ) U
    exact (EuclideanSpace.proj k).contDiff.comp_contDiffOn hφ
  exact (hφk.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

private lemma quadratic_reaction_sum_eq
    (B : Matrix (Fin m) (Fin m) ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin m → ℝ) :
    -(dotProduct v (((Bᵀ * lyapunovWeight μ x + lyapunovWeight μ x * B)) *ᵥ v)) =
      -(∑ i : Fin m, 2 * v i * (∑ j : Fin m, B i j * v j) * Real.exp (μ i x)) := by
  simp only [lyapunovWeight_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  have h1 : (∑ i : Fin m, v i * ∑ j : Fin m, B j i * Real.exp (μ j x) * v j) =
      ∑ j : Fin m, v j * (∑ i : Fin m, B j i * v i) * Real.exp (μ j x) := by
    calc (∑ i : Fin m, v i * ∑ j : Fin m, B j i * Real.exp (μ j x) * v j)
        = ∑ i : Fin m, ∑ j : Fin m, v i * (B j i * Real.exp (μ j x) * v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
      _ = ∑ j : Fin m, ∑ i : Fin m, v j * (B j i * v i) * Real.exp (μ j x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin m, v j * (∑ i : Fin m, B j i * v i) * Real.exp (μ j x) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : (∑ i : Fin m, v i * ∑ j : Fin m, Real.exp (μ i x) * B i j * v j) =
      ∑ i : Fin m, v i * (∑ j : Fin m, B i j * v j) * Real.exp (μ i x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hadd : (∑ i : Fin m, v i * ∑ j : Fin m, (B j i * Real.exp (μ j x) +
        Real.exp (μ i x) * B i j) * v j) =
      (∑ i : Fin m, v i * ∑ j : Fin m, B j i * Real.exp (μ j x) * v j) +
        (∑ i : Fin m, v i * ∑ j : Fin m, Real.exp (μ i x) * B i j * v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hadd, h1, h2, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma diagonal_quadratic_eq
    {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.IsDiag)
    (μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin m → ℝ) :
    dotProduct v ((D * lyapunovWeight μ x) *ᵥ v) =
      ∑ i : Fin m, (v i) ^ 2 * D i i * Real.exp (μ i x) := by
  simp only [lyapunovWeight_def, Matrix.mul_diagonal, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [hD hji.symm]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma hasDerivAt_lyapunovFunctional
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {W : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) W)
    {Uμ : Set (EuclideanSpace ℝ (Fin d))} (hclμ : closure Ω ⊆ Uμ)
    {μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hμ : ∀ i, ContDiffOn ℝ 1 (μ i) Uμ)
    {t₀ : ℝ} (ht₀ : ∀ x ∈ closure Ω, (t₀, x) ∈ W) :
    HasDerivAt (lyapunovFunctional Ω μ w)
      (∫ x in Ω, ∑ i : Fin m, 2 * w t₀ x i * deriv (fun τ ↦ w τ x i) t₀ * Real.exp (μ i x))
      t₀ := by
  have hsub : ({t₀} : Set ℝ) ×ˢ closure Ω ⊆ W := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain rfl : t = t₀ := ht
    exact ht₀ x hx
  obtain ⟨Vt, Vx, hVt, _, ht₀Vt, hclVx, hVtVx⟩ :=
    generalized_tube_lemma isCompact_singleton hbdd.isCompact_closure hW hsub
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVt.mem_nhds (ht₀Vt (mem_singleton t₀)))
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hK_sub : closedBall t₀ δ ×ˢ closure Ω ⊆ W := fun z hz ↦
    hVtVx ⟨hball (closedBall_subset_ball (half_lt_self hε) hz.1), hclVx hz.2⟩
  let wt : ℝ × EuclideanSpace ℝ (Fin d) → Fin m → ℝ := fun p i ↦
    (EuclideanSpace.proj i) (fderiv ℝ (Function.uncurry w) p (1, 0))
  have hwt_cont : ∀ i, ContinuousOn (fun p ↦ wt p i) W := fun i ↦
    (EuclideanSpace.proj i).continuous.comp_continuousOn
      ((hw.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const)
  have hhasDeriv : ∀ p ∈ W, ∀ i : Fin m,
      HasDerivAt (fun τ ↦ w τ p.2 i) (wt p i) p.1 := fun p hp i ↦ by
    have hfd : HasFDerivAt (Function.uncurry w) (fderiv ℝ (Function.uncurry w) p) p :=
      ((hw.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have hproj : HasFDerivAt
        (fun q ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (Function.uncurry w q))
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
          (fderiv ℝ (Function.uncurry w) p)) p :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp p hfd
    exact hproj.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ∑ i : Fin m, (w t x i) ^ 2 * Real.exp (μ i x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ∑ i : Fin m, 2 * w t x i * wt (t, x) i * Real.exp (μ i x)
  have hF'_contK : ContinuousOn (Function.uncurry F') (closedBall t₀ δ ×ˢ closure Ω) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hw_i : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.1 p.2 i) W := by
      change ContinuousOn ((EuclideanSpace.proj i) ∘ Function.uncurry w) W
      exact (EuclideanSpace.proj i).continuous.comp_continuousOn hw.continuousOn
    have hexp_i : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (μ i p.2))
        (closedBall t₀ δ ×ˢ closure Ω) :=
      Real.continuous_exp.comp_continuousOn
        (((hμ i).continuousOn.mono hclμ).comp continuousOn_snd fun _ hp ↦ hp.2)
    exact (((continuousOn_const.mul (hw_i.mono hK_sub)).mul
      ((hwt_cont i).mono hK_sub)).mul hexp_i)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ δ).prod hbdd.isCompact_closure)
    |>.exists_bound_of_continuousOn hF'_contK
  have hslice_int : ∀ t ∈ closedBall t₀ δ, IntegrableOn (F t) Ω volume := fun t ht ↦ by
    have hcont_cl : ContinuousOn (F t) (closure Ω) := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hw_slice : ContinuousOn (fun x ↦ w t x i) (closure Ω) := by
        have h1 : ContinuousOn (fun x ↦ Function.uncurry w (t, x)) (closure Ω) :=
          hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            (s := closure Ω) fun x hx ↦ hK_sub ⟨ht, hx⟩
        exact (EuclideanSpace.proj i).continuous.comp_continuousOn h1
      exact (hw_slice.pow 2).mul
        (Real.continuous_exp.comp_continuousOn ((hμ i).continuousOn.mono hclμ))
    exact hcont_cl.integrableOn_compact hbdd.isCompact_closure |>.mono_set subset_closure
  have hF'_slice : ContinuousOn (F' t₀) (closure Ω) :=
    hF'_contK.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨mem_closedBall_self hδ.le, hx⟩
  have hF'0_int : IntegrableOn (F' t₀) Ω volume :=
    (hF'_slice.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hΩ_fin : volume Ω < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hbdd.isCompact_closure.measure_lt_top
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := F) (F' := F') (x₀ := t₀) (s := closedBall t₀ δ) (bound := fun _ ↦ max M 0)
    (closedBall_mem_nhds t₀ hδ)
    (eventually_of_mem (closedBall_mem_nhds t₀ hδ) fun t ht ↦
      (hslice_int t ht).aestronglyMeasurable)
    (hslice_int t₀ (mem_closedBall_self hδ.le))
    hF'0_int.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx t ht
      exact (hM (t, x) ⟨ht, subset_closure hx⟩).trans (le_max_left M 0))
    (integrableOn_const hΩ_fin.ne)
    (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx t ht
      have hpt : ∀ i : Fin m,
          HasDerivAt (fun τ ↦ (w τ x i) ^ 2 * Real.exp (μ i x))
            (2 * w t x i * wt (t, x) i * Real.exp (μ i x)) t := fun i ↦ by
        have hd := hhasDeriv (t, x) (hK_sub ⟨ht, subset_closure hx⟩) i
        have hsq : HasDerivAt (fun τ ↦ (w τ x i) ^ 2) (2 * w t x i * wt (t, x) i) t := by
          simpa [sq, two_mul, add_mul, mul_comm, mul_left_comm, mul_assoc] using hd.fun_mul hd
        exact hsq.mul_const (Real.exp (μ i x))
      exact HasDerivAt.fun_sum fun i _ ↦ hpt i)
  have hcongr : ∫ x in Ω, F' t₀ x =
      ∫ x in Ω, ∑ i : Fin m, 2 * w t₀ x i * deriv (fun τ ↦ w τ x i) t₀ * Real.exp (μ i x) :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [(hhasDeriv (t₀, x) (ht₀ x (subset_closure hx)) i).deriv]
  have hlyap_eq : (fun t ↦ ∫ x in Ω, F t x) = lyapunovFunctional Ω μ w := rfl
  rw [hlyap_eq, hcongr] at hres
  exact hres.2

private lemma pointwise_lyapunov_pde_le
    {Ω Ua Uμ : Set (EuclideanSpace ℝ (Fin d))}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hUa : IsOpen Ua) (hUμ : IsOpen Uμ)
    {T s : ℝ} (hs : s ∈ Ico 0 T) (hsW : ∀ x ∈ closure Ω, (s, x) ∈ W)
    (hclUa : closure Ω ⊆ Ua) (hclUμ : closure Ω ⊆ Uμ)
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cd : ∀ i, ContDiffOn ℝ 1 (a i) Ua)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) W)
    (hsol : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ_cd : ∀ i, ContDiffOn ℝ 1 (μ i) Uμ)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD_diag : D.IsDiag) {C_L : ℝ}
    (hBed_mu : ∀ x ∈ Ω, ∀ i : Fin m,
      ⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i ≤ -C_L)
    (hBed_D : ∀ x ∈ Ω, ∀ v : Fin m → ℝ,
      -(dotProduct v (((B x)ᵀ * lyapunovWeight μ x + lyapunovWeight μ x * B x) *ᵥ v)) ≤
        dotProduct v ((D * lyapunovWeight μ x) *ᵥ v))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    (∑ i : Fin m, 2 * w s x i * deriv (fun τ ↦ w τ x i) s * Real.exp (μ i x)) ≤
      -(∑ i : Fin m, TauCeti.PDE.pointwiseDiv
          (fun y ↦ ((w s y i) ^ 2 * Real.exp (μ i y)) • a i y) x) +
        (-C_L) * ∑ i : Fin m, (w s x i) ^ 2 * Real.exp (μ i x) := by
  have hxcl : x ∈ closure Ω := subset_closure hx
  let Uw : Set (EuclideanSpace ℝ (Fin d)) := {y | (s, y) ∈ W}
  have hUw : IsOpen Uw := hW.preimage (continuous_const.prodMk continuous_id)
  have hdiv_i : ∀ i : Fin m,
      TauCeti.PDE.pointwiseDiv (fun y ↦ ((w s y i) ^ 2 * Real.exp (μ i y)) • a i y) x =
        2 * w s x i * (∑ k : Fin d, a i x k *
            fderiv ℝ (fun y ↦ w s y i) x (EuclideanSpace.single k 1)) * Real.exp (μ i x) +
          (w s x i) ^ 2 * (⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x) *
            Real.exp (μ i x) := fun i ↦ by
    have hwi_d : DifferentiableAt ℝ (fun y ↦ w s y i) x := by
      have h1 : ContDiffOn ℝ 1 (fun y ↦ Function.uncurry w (s, y)) Uw :=
        hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := Uw) fun _ hy ↦ hy
      have hwi : ContDiffOn ℝ 1 (fun y ↦ w s y i) Uw :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn h1
      exact (hwi.contDiffAt (hUw.mem_nhds (hsW x hxcl))).differentiableAt one_ne_zero
    have hμi_d : DifferentiableAt ℝ (μ i) x :=
      ((hμ_cd i).contDiffAt (hUμ.mem_nhds (hclUμ hxcl))).differentiableAt one_ne_zero
    have hai_d : DifferentiableAt ℝ (a i) x :=
      ((ha_cd i).contDiffAt (hUa.mem_nhds (hclUa hxcl))).differentiableAt one_ne_zero
    have hf_d : DifferentiableAt ℝ (fun y ↦ (w s y i) ^ 2 * Real.exp (μ i y)) x :=
      (hwi_d.pow 2).mul (Real.differentiable_exp.differentiableAt.comp x hμi_d)
    rw [pointwiseDiv_smul hf_d hai_d, inner_gradient_sq_mul_exp (a i x) hwi_d hμi_d,
      inner_gradient_eq_sum_fderiv_single (a i x)]
    ring
  have hpde_sum : (∑ i : Fin m, 2 * w s x i * deriv (fun τ ↦ w τ x i) s * Real.exp (μ i x)) =
      -(∑ i : Fin m, TauCeti.PDE.pointwiseDiv
          (fun y ↦ ((w s y i) ^ 2 * Real.exp (μ i y)) • a i y) x) +
        (∑ i : Fin m, (w s x i) ^ 2 *
          (⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x) * Real.exp (μ i x)) -
        (∑ i : Fin m, 2 * w s x i * (∑ j : Fin m, B x i j * w s x j) * Real.exp (μ i x)) := by
    simp_rw [hdiv_i, Finset.sum_add_distrib]
    have hzero : ∀ i : Fin m,
        deriv (fun τ ↦ w τ x i) s =
          -(∑ k : Fin d, a i x k * fderiv ℝ (fun y ↦ w s y i) x (EuclideanSpace.single k 1)) -
            ∑ j : Fin m, B x i j * w s x j := fun i ↦ by linarith [hsol.pde hs hx i]
    simp_rw [hzero]
    rw [neg_add, add_assoc]
    have hcancel :
        -(∑ i : Fin m, (w s x i) ^ 2 *
            (⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x) * Real.exp (μ i x)) +
          (∑ i : Fin m, (w s x i) ^ 2 *
            (⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x) * Real.exp (μ i x)) = 0 :=
      neg_add_cancel _
    rw [hcancel, add_zero, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hB_le : -(∑ i : Fin m, 2 * w s x i * (∑ j : Fin m, B x i j * w s x j) *
      Real.exp (μ i x)) ≤ ∑ i : Fin m, (w s x i) ^ 2 * D i i * Real.exp (μ i x) := by
    have hq := hBed_D x hx (w s x).ofLp
    rwa [quadratic_reaction_sum_eq, diagonal_quadratic_eq hD_diag] at hq
  have hmu_le : (∑ i : Fin m, (w s x i) ^ 2 *
        (⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i) *
          Real.exp (μ i x)) ≤
      (-C_L) * ∑ i : Fin m, (w s x i) ^ 2 * Real.exp (μ i x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ (w s x i) ^ 2 * Real.exp (μ i x) :=
      mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    nlinarith [hBed_mu x hx i]
  have hcomb : (∑ i : Fin m, (w s x i) ^ 2 *
          (⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x) * Real.exp (μ i x)) +
        (∑ i : Fin m, (w s x i) ^ 2 * D i i * Real.exp (μ i x)) =
      ∑ i : Fin m, (w s x i) ^ 2 *
        (⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i) *
          Real.exp (μ i x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Continuous Exponential Lyapunov Decay**: For any bounded open domain
$\Omega \subseteq \mathbb{R}^d$ of locally finite perimeter, smooth diagonal advection fields
$\mathbf{a}_i$, coupling matrix field $\mathbf{B}$, smooth Lyapunov exponent weights $\mu_i$,
constant diagonal matrix $\mathcal{D}$, and rate $C_L \in \mathbb{R}$, if
1. $\langle \mathbf{a}_i(\mathbf{x}), \nabla \mu_i(\mathbf{x}) \rangle +
   \mathrm{div}\,\mathbf{a}_i(\mathbf{x}) + \mathcal{D}_{ii} \le -C_L$ on $\Omega$,
2. $-\mathbf{v}^T (\mathbf{B}(\mathbf{x})^T \mathcal{E}(\mu(\mathbf{x})) +
   \mathcal{E}(\mu(\mathbf{x})) \mathbf{B}(\mathbf{x})) \mathbf{v} \le \mathbf{v}^T \mathcal{D}
   \mathcal{E}(\mu(\mathbf{x})) \mathbf{v}$ for all $\mathbf{x} \in \Omega$ and
   $\mathbf{v} \in \mathbb{R}^m$, and
3. the inflow control $\mathbf{u}$ satisfies the boundary dissipation inequality
   $-\sum_{i=1}^m \int_{\Gamma_i^-} u_i(t, \mathbf{x})^2 \langle \mathbf{a}_i(\mathbf{x}),
   \boldsymbol{\nu}_\Omega(\mathbf{x}) \rangle \exp(\mu_i(\mathbf{x})) \, d\mathcal{H}^{d-1} \le
   \sum_{i=1}^m \int_{\Gamma_i^+} w_i(t, \mathbf{x})^2 \langle \mathbf{a}_i(\mathbf{x}),
   \boldsymbol{\nu}_\Omega(\mathbf{x}) \rangle \exp(\mu_i(\mathbf{x})) \, d\mathcal{H}^{d-1}$ for
   all $t \in [0, T)$,
then $L(t) = \int_\Omega \sum_{i=1}^m w_i(t, \mathbf{x})^2 \exp(\mu_i(\mathbf{x})) \, d\mathbf{x}$
is differentiable on $[0, T)$ and satisfies both $\frac{d}{dt} L(t) \le -C_L L(t)$ and
$L(t) \le \exp(-C_L t) L(0)$ for all $t \in [0, T)$. -/
theorem exponential_stability_lyapunov
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hper : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume (⊤ : Opens _) Ω)
    {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : ∃ Ua : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen Ua ∧ closure Ω ⊆ Ua ∧ ∀ i, ContDiffOn ℝ 1 (a i) Ua)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsol : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : ∃ Uμ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen Uμ ∧ closure Ω ⊆ Uμ ∧ ∀ i, ContDiffOn ℝ 1 (μ i) Uμ)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD_diag : D.IsDiag)
    {C_L : ℝ}
    (hBed_mu : ∀ x ∈ Ω, ∀ i : Fin m,
      ⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i ≤ -C_L)
    (hBed_D : ∀ x ∈ Ω, ∀ v : Fin m → ℝ,
      -(dotProduct v (((B x)ᵀ * lyapunovWeight μ x + lyapunovWeight μ x * B x) *ᵥ v)) ≤
        dotProduct v ((D * lyapunovWeight μ x) *ᵥ v))
    (hBed_u : ∀ t ∈ Ico 0 T,
      - ∑ i : Fin m, ∫ x in inflowBoundary Ω a i,
          (u t x i) ^ 2 * ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (μ i x) ∂μHE[d - 1] ≤
        ∑ i : Fin m, ∫ x in outflowBoundary Ω a i,
          (w t x i) ^ 2 * ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (μ i x) ∂μHE[d - 1]) :
    ∀ t ∈ Ico 0 T,
      DifferentiableAt ℝ (lyapunovFunctional Ω μ w) t ∧
      deriv (lyapunovFunctional Ω μ w) t ≤ -C_L * lyapunovFunctional Ω μ w t ∧
      lyapunovFunctional Ω μ w t ≤ Real.exp (-C_L * t) * lyapunovFunctional Ω μ w 0 := by
  obtain ⟨W, hW, hsubW, hw⟩ := hsol.exists_open_contDiffOn
  obtain ⟨Ua, hUa, hclUa, ha_cd⟩ := ha
  obtain ⟨Uμ, hUμ, hclUμ, hμ_cd⟩ := hμ
  have hstep : ∀ s ∈ Ico 0 T,
      HasDerivAt (lyapunovFunctional Ω μ w)
        (∫ x in Ω, ∑ i : Fin m, 2 * w s x i * deriv (fun τ ↦ w τ x i) s * Real.exp (μ i x)) s ∧
      (∫ x in Ω, ∑ i : Fin m, 2 * w s x i * deriv (fun τ ↦ w τ x i) s * Real.exp (μ i x)) ≤
        -C_L * lyapunovFunctional Ω μ w s := by
    intro s hs
    have hsW : ∀ x ∈ closure Ω, (s, x) ∈ W := fun x hx ↦ hsubW ⟨hs, hx⟩
    refine ⟨hasDerivAt_lyapunovFunctional hΩ hbdd hW hw hclUμ hμ_cd hsW, ?_⟩
    let Uw : Set (EuclideanSpace ℝ (Fin d)) := {x | (s, x) ∈ W}
    have hUw : IsOpen Uw := hW.preimage (continuous_const.prodMk continuous_id)
    let U : Set (EuclideanSpace ℝ (Fin d)) := Uw ∩ (Ua ∩ Uμ)
    have hU : IsOpen U := hUw.inter (hUa.inter hUμ)
    have hclU : closure Ω ⊆ U := fun x hx ↦ ⟨hsW x hx, hclUa hx, hclUμ hx⟩
    let flux : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i x ↦
      ((w s x i) ^ 2 * Real.exp (μ i x)) • a i x
    have hflux_cd : ∀ i, ContDiffOn ℝ 1 (flux i) U := fun i ↦ by
      have h1 : ContDiffOn ℝ 1 (fun x ↦ Function.uncurry w (s, x)) U :=
        hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := U) fun _ hx ↦ hx.1
      have hwi : ContDiffOn ℝ 1 (fun x ↦ w s x i) U :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn h1
      have hexpi : ContDiffOn ℝ 1 (fun x ↦ Real.exp (μ i x)) U :=
        Real.contDiff_exp.comp_contDiffOn ((hμ_cd i).mono fun _ hx ↦ hx.2.2)
      exact ((hwi.pow 2).mul hexpi).smul ((ha_cd i).mono fun _ hx ↦ hx.2.1)
    have hlhs_int : IntegrableOn
        (fun x ↦ ∑ i : Fin m, 2 * w s x i * deriv (fun τ ↦ w τ x i) s * Real.exp (μ i x))
        Ω volume := by
      have hwt_cont : ∀ i, ContinuousOn (fun x ↦ deriv (fun τ ↦ w τ x i) s) U := fun i ↦ by
        have hcongr : EqOn (fun x ↦ deriv (fun τ ↦ w τ x i) s)
            (fun x ↦ (EuclideanSpace.proj i) (fderiv ℝ (Function.uncurry w) (s, x) (1, 0))) U :=
          fun x hx ↦ by
            have hfd :=
              ((hw.contDiffAt (hW.mem_nhds hx.1)).differentiableAt one_ne_zero).hasFDerivAt
            have hproj : HasFDerivAt
                (fun q ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
                  (Function.uncurry w q))
                ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
                  (fderiv ℝ (Function.uncurry w) (s, x))) (s, x) :=
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp
                (s, x) hfd
            exact (hproj.comp_hasDerivAt s
              (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s x))).deriv
        have h1 : ContinuousOn
            (fun x ↦ fderiv ℝ (Function.uncurry w) (s, x) (1, 0)) U :=
          ((hw.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const).comp
            (continuous_const.prodMk continuous_id).continuousOn (s := U) fun _ hx ↦ hx.1
        exact ((EuclideanSpace.proj i).continuous.comp_continuousOn h1).congr hcongr
      have hcont_sum : ContinuousOn
          (fun x ↦ ∑ i : Fin m, 2 * w s x i * deriv (fun τ ↦ w τ x i) s * Real.exp (μ i x))
          (closure Ω) := by
        refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
        have hwi : ContinuousOn (fun x ↦ w s x i) (closure Ω) := by
          have h1 : ContinuousOn (fun x ↦ Function.uncurry w (s, x)) (closure Ω) :=
            hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
              (s := closure Ω) hsW
          exact (EuclideanSpace.proj i).continuous.comp_continuousOn h1
        exact (((continuousOn_const.mul hwi).mul ((hwt_cont i).mono hclU)).mul
          (Real.continuous_exp.comp_continuousOn ((hμ_cd i).continuousOn.mono hclUμ)))
      exact (hcont_sum.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
    have hdiv_int : ∀ i, IntegrableOn (TauCeti.PDE.pointwiseDiv (flux i)) Ω volume := fun i ↦
      (((continuousOn_pointwiseDiv_of_contDiffOn hU (hflux_cd i)).mono hclU).integrableOn_compact
        hbdd.isCompact_closure).mono_set subset_closure
    have hw_int : IntegrableOn
        (fun x ↦ ∑ i : Fin m, (w s x i) ^ 2 * Real.exp (μ i x)) Ω volume := by
      have hcont : ContinuousOn
          (fun x ↦ ∑ i : Fin m, (w s x i) ^ 2 * Real.exp (μ i x)) (closure Ω) := by
        refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
        have hwi : ContinuousOn (fun x ↦ w s x i) (closure Ω) := by
          have h1 : ContinuousOn (fun x ↦ Function.uncurry w (s, x)) (closure Ω) :=
            hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
              (s := closure Ω) hsW
          exact (EuclideanSpace.proj i).continuous.comp_continuousOn h1
        exact (hwi.pow 2).mul
          (Real.continuous_exp.comp_continuousOn ((hμ_cd i).continuousOn.mono hclUμ))
      exact (hcont.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
    have hrhs_int : IntegrableOn
        (fun x ↦ -(∑ i : Fin m, TauCeti.PDE.pointwiseDiv (flux i) x) +
          (-C_L) * ∑ i : Fin m, (w s x i) ^ 2 * Real.exp (μ i x)) Ω volume :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hdiv_int i).neg.add (hw_int.const_mul (-C_L))
    have hint_le := setIntegral_mono_on hlhs_int hrhs_int hΩ.measurableSet fun x hx ↦
      pointwise_lyapunov_pde_le hW hUa hUμ hs hsW hclUa hclUμ ha_cd hw hsol hμ_cd hD_diag
        hBed_mu hBed_D hx
    rw [integral_add
        (f := fun x ↦ -(∑ i : Fin m, TauCeti.PDE.pointwiseDiv (flux i) x))
        (g := fun x ↦ (-C_L) * ∑ i : Fin m, (w s x i) ^ 2 * Real.exp (μ i x))
        (integrable_finsetSum Finset.univ fun i _ ↦ hdiv_int i).neg
        (hw_int.const_mul (-C_L)),
      integral_neg (f := fun x ↦ ∑ i : Fin m, TauCeti.PDE.pointwiseDiv (flux i) x),
      integral_finsetSum Finset.univ (fun i _ ↦ hdiv_int i),
      integral_const_mul, ← lyapunovFunctional_def] at hint_le
    have hbdy_nonneg : 0 ≤ ∑ i : Fin m, ∫ x in Ω, TauCeti.PDE.pointwiseDiv (flux i) x := by
      have hsum_eq : (∑ i : Fin m, ∫ x in Ω, TauCeti.PDE.pointwiseDiv (flux i) x) =
          (∑ i : Fin m, ∫ y in inflowBoundary Ω a i,
            (u s y i) ^ 2 * ⟪a i y, TauCeti.outerNormal volume (⊤ : Opens _) Ω y⟫_ℝ *
              Real.exp (μ i y) ∂μHE[d - 1]) +
          (∑ i : Fin m, ∫ y in outflowBoundary Ω a i,
            (w s y i) ^ 2 * ⟪a i y, TauCeti.outerNormal volume (⊤ : Opens _) Ω y⟫_ℝ *
              Real.exp (μ i y) ∂μHE[d - 1]) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_pointwiseDiv_eq_reducedBoundary hΩ hbdd hper hU hclU (hflux_cd i)]
        have hintR := integrableOn_reducedBoundary_inner_outerNormal hbdd hU hclU
          (hflux_cd i).continuousOn
        have hm_in := measurableSet_inflowBoundary hUa hclUa (ha_cd i).continuousOn
        have hm_out := measurableSet_outflowBoundary hUa hclUa (ha_cd i).continuousOn
        rw [← inflowBoundary_union_outflowBoundary Ω a i,
          setIntegral_union (disjoint_inflowBoundary_outflowBoundary Ω a i) hm_out
            (hintR.mono_set (by
              rw [← inflowBoundary_union_outflowBoundary Ω a i]
              exact subset_union_left))
            (hintR.mono_set (by
              rw [← inflowBoundary_union_outflowBoundary Ω a i]
              exact subset_union_right))]
        congr 1
        · refine setIntegral_congr_fun hm_in fun y hy ↦ ?_
          simp only [flux, real_inner_smul_left, hsol.inflow_bc hs i hy]; ring
        · refine setIntegral_congr_fun hm_out fun y _ ↦ ?_
          simp only [flux, real_inner_smul_left]; ring
      linarith [hBed_u s hs]
    linarith
  intro t ht
  refine ⟨(hstep t ht).1.differentiableAt, (hstep t ht).1.deriv.symm ▸ (hstep t ht).2, ?_⟩
  have hIcc_sub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont : ContinuousOn (lyapunovFunctional Ω μ w) (Icc 0 t) := fun s hs ↦
    (hstep s (hIcc_sub hs)).1.continuousAt.continuousWithinAt
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hcont
    (q := fun _ ↦ -C_L) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hstep s (hIcc_sub (Ioo_subset_Icc_self hs))).1)
    (fun s hs ↦ (hstep s (hIcc_sub (Ioo_subset_Icc_self hs))).2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (-C_L), mul_comm] at hcomp
  exact hcomp

/-- **Matrix-Form Continuous Exponential Lyapunov Decay**: Direct counterpart of
`exponential_stability_lyapunov` stated in terms of the $m \times m$ matrix weight equation
$\sum_{k=1}^d (\mathcal{M}^{(k)}(\mathbf{x}) \mathbf{A}^{(k)}(\mathbf{x}) +
\partial_{x_k} \mathbf{A}^{(k)}(\mathbf{x})) + \mathcal{D} = -\mathrm{diag}(c_i(\mathbf{x}))$
with $c_i(\mathbf{x}) \ge C_L$ on a nonempty bounded open domain $\Omega$ of locally finite
perimeter. -/
theorem exponential_stability_lyapunov_matrix
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hper : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume (⊤ : Opens _) Ω)
    (hne : Ω.Nonempty)
    {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : ∃ Ua : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen Ua ∧ closure Ω ⊆ Ua ∧ ∀ i, ContDiffOn ℝ 1 (a i) Ua)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsol : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : ∃ Uμ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen Uμ ∧ closure Ω ⊆ Uμ ∧ ∀ i, ContDiffOn ℝ 1 (μ i) Uμ)
    {D : Matrix (Fin m) (Fin m) ℝ}
    {C_L : ℝ}
    (hBed_mu_mat : ∀ x ∈ Ω, ∃ c : Fin m → ℝ, (∀ i, C_L ≤ c i) ∧
      ∑ k : Fin d,
        (weightDerivMatrix μ k x * advectionDiagMatrix a k x +
          Matrix.diagonal fun i ↦ fderiv ℝ (fun y ↦ a i y k) x (EuclideanSpace.single k 1)) +
        D = -Matrix.diagonal c)
    (hBed_D : ∀ x ∈ Ω, ∀ v : Fin m → ℝ,
      -(dotProduct v (((B x)ᵀ * lyapunovWeight μ x + lyapunovWeight μ x * B x) *ᵥ v)) ≤
        dotProduct v ((D * lyapunovWeight μ x) *ᵥ v))
    (hBed_u : ∀ t ∈ Ico 0 T,
      - ∑ i : Fin m, ∫ x in inflowBoundary Ω a i,
          (u t x i) ^ 2 * ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (μ i x) ∂μHE[d - 1] ≤
        ∑ i : Fin m, ∫ x in outflowBoundary Ω a i,
          (w t x i) ^ 2 * ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (μ i x) ∂μHE[d - 1]) :
    ∀ t ∈ Ico 0 T,
      DifferentiableAt ℝ (lyapunovFunctional Ω μ w) t ∧
      deriv (lyapunovFunctional Ω μ w) t ≤ -C_L * lyapunovFunctional Ω μ w t ∧
      lyapunovFunctional Ω μ w t ≤ Real.exp (-C_L * t) * lyapunovFunctional Ω μ w 0 := by
  obtain ⟨Ua, hUa, hclUa, ha_cd⟩ := ha
  have ha_diff : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (a i) x := fun x hx i ↦
    ((ha_cd i).contDiffAt (hUa.mem_nhds (hclUa (subset_closure hx)))).differentiableAt one_ne_zero
  obtain ⟨x₀, hx₀⟩ := hne
  have hD_diag : D.IsDiag :=
    ((matrix_lyapunov_condition_iff (ha_diff x₀ hx₀)).mp (hBed_mu_mat x₀ hx₀)).1
  have hBed_mu : ∀ x ∈ Ω, ∀ i : Fin m,
      ⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i ≤ -C_L :=
    fun x hx ↦ ((matrix_lyapunov_condition_iff (ha_diff x hx)).mp (hBed_mu_mat x hx)).2
  exact exponential_stability_lyapunov hΩ hbdd hper ⟨Ua, hUa, hclUa, ha_cd⟩ hsol hμ hD_diag
    hBed_mu hBed_D hBed_u

/-- **Continuous Exponential Lyapunov Decay on Bounded Lipschitz Domains**: Direct specialization of
`exponential_stability_lyapunov` to any bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^d$. -/
theorem exponential_stability_lyapunov_lipschitz
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {T : ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : ∃ Ua : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen Ua ∧ closure Ω ⊆ Ua ∧ ∀ i, ContDiffOn ℝ 1 (a i) Ua)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsol : IsHyperbolicIBVPSolution Ω T a B w₀ u w)
    {μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : ∃ Uμ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen Uμ ∧ closure Ω ⊆ Uμ ∧ ∀ i, ContDiffOn ℝ 1 (μ i) Uμ)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD_diag : D.IsDiag)
    {C_L : ℝ}
    (hBed_mu : ∀ x ∈ Ω, ∀ i : Fin m,
      ⟪a i x, ∇ (μ i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (a i) x + D i i ≤ -C_L)
    (hBed_D : ∀ x ∈ Ω, ∀ v : Fin m → ℝ,
      -(dotProduct v (((B x)ᵀ * lyapunovWeight μ x + lyapunovWeight μ x * B x) *ᵥ v)) ≤
        dotProduct v ((D * lyapunovWeight μ x) *ᵥ v))
    (hBed_u : ∀ t ∈ Ico 0 T,
      - ∑ i : Fin m, ∫ x in inflowBoundary Ω a i,
          (u t x i) ^ 2 * ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (μ i x) ∂μHE[d - 1] ≤
        ∑ i : Fin m, ∫ x in outflowBoundary Ω a i,
          (w t x i) ^ 2 * ⟪a i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (μ i x) ∂μHE[d - 1]) :
    ∀ t ∈ Ico 0 T,
      DifferentiableAt ℝ (lyapunovFunctional Ω μ w) t ∧
      deriv (lyapunovFunctional Ω μ w) t ≤ -C_L * lyapunovFunctional Ω μ w t ∧
      lyapunovFunctional Ω μ w t ≤ Real.exp (-C_L * t) * lyapunovFunctional Ω μ w 0 :=
  exponential_stability_lyapunov hΩ.isOpen
    (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ)
    hΩ.hasLocallyFinitePerimeterOn ha hsol hμ hD_diag hBed_mu hBed_D hBed_u

/-- Two-sided equivalence between `lyapunovFunctional` and `l2NormSq` whenever the weight exponents
$\mu_i(\mathbf{x})$ lie in $[M_{\min}, M_{\max}]$ on $\Omega$, together with the resulting
exponential $L^2(\Omega)$ decay estimate from $L(t) \le \exp(-C_L t) L(0)$. -/
theorem l2NormSq_decay_of_lyapunov_decay
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {μ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {M_min M_max C_L t : ℝ}
    (hInt_sq : IntegrableOn (fun x ↦ ∑ i : Fin m, (w t x i) ^ 2) Ω volume)
    (hInt_sq0 : IntegrableOn (fun x ↦ ∑ i : Fin m, (w 0 x i) ^ 2) Ω volume)
    (hInt_L : IntegrableOn (fun x ↦ ∑ i : Fin m, (w t x i) ^ 2 * Real.exp (μ i x)) Ω volume)
    (hInt_L0 : IntegrableOn (fun x ↦ ∑ i : Fin m, (w 0 x i) ^ 2 * Real.exp (μ i x)) Ω volume)
    (hμ_bounds : ∀ x ∈ Ω, ∀ i : Fin m, M_min ≤ μ i x ∧ μ i x ≤ M_max)
    (hL_decay : lyapunovFunctional Ω μ w t ≤ Real.exp (-C_L * t) * lyapunovFunctional Ω μ w 0) :
    Real.exp M_min * l2NormSq Ω (w t) ≤ lyapunovFunctional Ω μ w t ∧
      lyapunovFunctional Ω μ w 0 ≤ Real.exp M_max * l2NormSq Ω (w 0) ∧
      l2NormSq Ω (w t) ≤ Real.exp (M_max - M_min) * Real.exp (-C_L * t) * l2NormSq Ω (w 0) := by
  have hlow : Real.exp M_min * l2NormSq Ω (w t) ≤ lyapunovFunctional Ω μ w t := by
    rw [l2NormSq_eq_integral_sum_sq, ← integral_const_mul, lyapunovFunctional_def]
    refine setIntegral_mono_on (hInt_sq.const_mul _) hInt_L hΩ fun x hx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (Real.exp M_min)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hμ_bounds x hx i).1) (sq_nonneg _)
  have hhigh : lyapunovFunctional Ω μ w 0 ≤ Real.exp M_max * l2NormSq Ω (w 0) := by
    rw [l2NormSq_eq_integral_sum_sq, ← integral_const_mul, lyapunovFunctional_def]
    refine setIntegral_mono_on hInt_L0 (hInt_sq0.const_mul _) hΩ fun x hx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (Real.exp M_max)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hμ_bounds x hx i).2) (sq_nonneg _)
  refine ⟨hlow, hhigh, ?_⟩
  have hcomb : Real.exp M_min * l2NormSq Ω (w t) ≤
      Real.exp (-C_L * t) * (Real.exp M_max * l2NormSq Ω (w 0)) :=
    hlow.trans (hL_decay.trans (mul_le_mul_of_nonneg_left hhigh (Real.exp_nonneg _)))
  rw [← le_div_iff₀' (Real.exp_pos M_min)] at hcomb
  refine hcomb.trans_eq ?_
  rw [Real.exp_sub]; ring

/-- When the Lyapunov weight exponent vanishes identically ($\mu \equiv 0$), exponential decay of
`lyapunovFunctional` with rate $C_L > 0$ directly implies `IsL2ExpStable Ω T w`. -/
theorem isL2ExpStable_of_lyapunov_zero_weight
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T C_L : ℝ} (hCL : 0 < C_L)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hdecay : ∀ t ∈ Ico 0 T,
      lyapunovFunctional Ω (fun _ _ ↦ 0) w t ≤
        Real.exp (-C_L * t) * lyapunovFunctional Ω (fun _ _ ↦ 0) w 0) :
    IsL2ExpStable Ω T w := by
  rw [isL2ExpStable_iff_sq]
  refine ⟨C_L, hCL, fun t ht ↦ ?_⟩
  have hL : ∀ s, lyapunovFunctional Ω (fun _ _ ↦ 0) w s = l2NormSq Ω (w s) := fun s ↦ by
    simp [lyapunovFunctional_def, l2NormSq_eq_integral_sum_sq]
  simpa only [hL] using hdecay t ht

end LyapunovDecay

end Papers.arxiv_2410_21890

end
