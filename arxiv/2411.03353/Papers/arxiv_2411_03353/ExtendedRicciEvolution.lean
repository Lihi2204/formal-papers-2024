module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Evolution of
   Functionals Under Extended Ricci Flow", arXiv:2411.03353, https://arxiv.org/abs/2411.03353.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03353.MetricVariations
public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckField

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature and Laplacian Evolution Under Extended Ricci Flow

This module formalizes the flow definitions and Section 5, Theorem 1 scalar/Laplacian
evolution equations of `arXiv:2411.03353` (Bernard List's extended Ricci flow and its
DeTurck-modified gauge-fixed flow), together with List's Bianchi-type divergence identity for
$S = \mathrm{Ric} - d\Phi \otimes d\Phi$ and the resulting evolution equations for scalar
curvature $R$, extended scalar curvature $S = R - \|\nabla\Phi\|^2$, and the evolving
Laplace–Beltrami operator $\Delta_{g(t)} u(t)$:

1. **Flow predicates**: `IsSmoothExtendedRicciFlowOn` ($\partial_t g = -2S$,
   $\partial_t \Phi = \Delta\Phi$) and `IsSmoothDeTurckExtendedRicciFlowOn`
   ($\partial_t g = -2S + \mathcal{L}_W g$, $\partial_t \Phi = \Delta\Phi + d\Phi(W)$).
2. **List's divergence identity**:
   - `tensorDivergence_ricciTensorCLM`: $\mathrm{div}\,\mathrm{Ric} = \frac{1}{2} dR$.
   - `tensorDivergence_extendedRicciTensor`:
     $\mathrm{div}\,S = \frac{1}{2} dS - (\Delta\Phi)\,d\Phi$.
   - `div_neg_two_extendedRicciTensor_sub_half_grad_trace`:
     $\mathrm{div}(-2S) - \frac{1}{2} d(\mathrm{tr}_g(-2S)) = 2(\Delta\Phi)\,d\Phi$.
   - `sum_secondCovariantDerivative_extendedRicciTensor`:
     $\sum_i (\nabla^2 S)(v, e_i)(w, e_i) = \frac{1}{2}\mathrm{Hess}\,S(v, w)
     - d(\Delta\Phi)(v)\,d\Phi(w) - (\Delta\Phi)\,\mathrm{Hess}\,\Phi(v, w)$.
3. **Curvature and Laplacian evolution (Theorem 1)**:
   - `IsSmoothExtendedRicciFlowOn.hasDerivAt_scalarCurvature`:
     $\partial_t R = \Delta R + 2|\mathrm{Ric}|^2 - 4\mathrm{Ric}(\nabla\Phi, \nabla\Phi)
     - 2|\nabla^2\Phi|^2 + 2(\Delta\Phi)^2$.
   - `IsSmoothExtendedRicciFlowOn.hasDerivAt_extendedScalarCurvature`,
     `extendedScalarCurvatureFlowRHS`, and
     `IsSmoothExtendedRicciFlowOn.hasDerivAt_extendedScalarCurvature_eq_rhs`:
     $\partial_t S = \Delta R + 2|\mathrm{Ric}|^2 - 6\mathrm{Ric}(\nabla\Phi, \nabla\Phi)
     - 2|\nabla^2\Phi|^2 + 2(\Delta\Phi)^2 - 2\langle\nabla\Delta\Phi, \nabla\Phi\rangle
     + 2\|\nabla\Phi\|^4$.
   - `IsSmoothExtendedRicciFlowOn.hasDerivAt_laplaceBeltrami`:
     $\partial_t (\Delta_{g(t)} u(t)) = \Delta u_t + 2\langle S, \mathrm{Hess}\,u\rangle
     - 2(\Delta\Phi)\langle\nabla\Phi, \nabla u\rangle$.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module
  Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2411_03353

/-! ### 1. Bernard List's Extended Ricci Flow and DeTurck-Modified Extended Ricci Flow -/

section FlowDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Bernard List's extended Ricci flow** on an open time interval `U ⊆ ℝ`:
`∂_t g = -2 (Ric_g - dΦ ⊗ dΦ)` and `∂_t Φ = Δ_g Φ`. -/
structure IsSmoothExtendedRicciFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : ℝ → M → ℝ) (U : Set ℝ) : Prop where
  smooth_g : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2))
    (U ×ˢ Set.univ)
  smooth_phi : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ)
  deriv_g : ∀ t ∈ U, ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-2 * (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
             let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
             extendedRicciTensor I (Φ t) x u v)) t
  deriv_phi : ∀ t ∈ U, ∀ x : M,
    HasDerivAt (fun τ ↦ Φ τ x)
      (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
       let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
       laplaceBeltrami I (Φ t) x) t

/-- Unfolding lemma for `IsSmoothExtendedRicciFlowOn`. -/
theorem isSmoothExtendedRicciFlowOn_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} :
    IsSmoothExtendedRicciFlowOn g Φ U ↔
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          q.2 ((g q.1).inner q.2))
        (U ×ˢ Set.univ) ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ) ∧
      (∀ t ∈ U, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-2 * (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
                 let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
                 extendedRicciTensor I (Φ t) x u v)) t) ∧
      (∀ t ∈ U, ∀ x : M,
        HasDerivAt (fun τ ↦ Φ τ x)
          (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
           let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
           laplaceBeltrami I (Φ t) x) t) :=
  ⟨fun h ↦ ⟨h.smooth_g, h.smooth_phi, h.deriv_g, h.deriv_phi⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **DeTurck-modified extended Ricci flow** relative to a background metric `g₀` (Section 5,
Theorem 1): `∂_t g = -2 S + ℒ_W g` and `∂_t Φ = Δ_g Φ + dΦ(W)` where
`W(t) = deTurckField (g t) g₀`. -/
structure IsSmoothDeTurckExtendedRicciFlowOn
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : ℝ → M → ℝ) (U : Set ℝ) : Prop where
  smooth_g : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2))
    (U ×ˢ Set.univ)
  smooth_phi : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ)
  deriv_g : ∀ t ∈ U, ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-2 * (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
             let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
             extendedRicciTensor I (Φ t) x u v) +
        lieDerivMetric (g t) (deTurckField (g t) g₀) x u v) t
  deriv_phi : ∀ t ∈ U, ∀ x : M,
    HasDerivAt (fun τ ↦ Φ τ x)
      ((let _ := RiemannianBundle.mk (g t).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
        laplaceBeltrami I (Φ t) x) +
        mvfderiv I (Φ t) x (deTurckField (g t) g₀ x)) t

/-- Any solution of the pure extended Ricci flow solves the DeTurck-modified extended Ricci flow
on any subset where `g t = g₀` (since `deTurckField g₀ g₀ = 0`). -/
theorem IsSmoothExtendedRicciFlowOn.isSmoothDeTurckExtendedRicciFlowOn_of_eq
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    (heq : ∀ t ∈ U, g t = g₀) :
    IsSmoothDeTurckExtendedRicciFlowOn g₀ g Φ U where
  smooth_g := hg.smooth_g
  smooth_phi := hg.smooth_phi
  deriv_g t ht x u v := by
    have hW : deTurckField (g t) g₀ = fun _ ↦ 0 := by
      ext y; rw [heq t ht, deTurckField_self]
    rw [hW, lieDerivMetric_zero, add_zero]
    exact hg.deriv_g t ht x u v
  deriv_phi t ht x := by
    rw [heq t ht, deTurckField_self, map_zero, add_zero]
    have h0 := hg.deriv_phi t ht x
    rwa [heq t ht] at h0

/-- Smoothness of `Φ t : M → ℝ` at any `t ∈ U` for a smooth family `Φ`. -/
theorem IsSmoothExtendedRicciFlowOn.contMDiff_phi
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (Φ t) :=
  contMDiffOn_univ.mp
    (hg.smooth_phi.comp ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn
      fun y _ ↦ ⟨ht, mem_univ y⟩)

/-- Smoothness of `Φ t : M → ℝ` at any `t ∈ U` under DeTurck-modified extended Ricci flow. -/
theorem IsSmoothDeTurckExtendedRicciFlowOn.contMDiff_phi
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hg : IsSmoothDeTurckExtendedRicciFlowOn g₀ g Φ U)
    {t : ℝ} (ht : t ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (Φ t) :=
  contMDiffOn_univ.mp
    (hg.smooth_phi.comp ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn
      fun y _ ↦ ⟨ht, mem_univ y⟩)

end FlowDefinitions

/-! ### 2. List's Divergence Identity & Second Covariant Derivative Contraction -/

section ListDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Contracted second Bianchi identity** in terms of `tensorDivergence`:
`div(Ric)_x(w) = (1 / 2) dR_x(w)`. -/
theorem tensorDivergence_ricciTensorCLM (x : M) (w : TangentSpace I x) :
    tensorDivergence I (ricciTensorCLM I M) x w =
      (1 / 2 : ℝ) * mvfderiv I (leviCivitaConnection I M).scalarCurvature x w := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hbianchi := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
    (torsion_leviCivitaConnection_eq_zero I) x b w
  have hsum : tensorDivergence I (ricciTensorCLM I M) x w =
      ∑ i, (leviCivitaConnection I M).derivRicciTensor x (b i) w (b i) := by
    rw [tensorDivergence_eq_sum I _ x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := bilinTensorConn_apply I M
      ((contMDiff_ricciTensorCLM I M x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E w) (b i)
    have h2 := (leviCivitaConnection I M).derivRicciTensor_apply
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E w) (b i)
    simp only [FiberBundle.extend_apply_self, ricciTensorCLM_apply] at h1 h2
    rw [h1, h2]
  linarith

/-- Divergence of the gradient outer product `dΦ ⊗ dΦ`:
`div(dΦ ⊗ dΦ)_x(w) = (Δ Φ)(x) dΦ_x(w) + (1 / 2) d(‖∇Φ‖²)_x(w)`. -/
theorem tensorDivergence_gradOuter {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (w : TangentSpace I x) :
    tensorDivergence I (fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)) x w =
      laplaceBeltrami I Φ x * mvfderiv I Φ x w +
        (1 / 2 : ℝ) * mvfderiv I (fun y ↦ ‖mgradient I Φ y‖ ^ 2) x w := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)
  have hT_smooth : CMDiff ∞ (bilinTensorSection I M T) := by
    apply (TauCeti.Manifold.contMDiff_hom_iff T).2
    intro X hX
    apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ T y (X y))).2
    intro Y hY z
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    have h2 := ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hX) z
    have h3 := ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hY) z
    exact (h2.mul h3).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp only [T, Function.comp_def]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
        rfl)
  have hterm (i : Fin (finrank ℝ (TangentSpace I x))) :
      bilinTensorConn I M T x (b i) (b i) w =
        hessian I Φ x (b i) (b i) * mvfderiv I Φ x w +
          mvfderiv I Φ x (b i) * hessian I Φ x (b i) w := by
    obtain ⟨Xi, hXi, hXix⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    obtain ⟨Ws, hWs, hWsx⟩ := exists_contMDiff_section_eq I E ∞ w
    have hXi_diff : MDiffAt (T% Xi) x := (hXi x).mdifferentiableAt (by simp)
    have hWs_diff : MDiffAt (T% Ws) x := (hWs x).mdifferentiableAt (by simp)
    have hconn := bilinTensorConn_apply I M ((hT_smooth x).mdifferentiableAt (by simp))
      hXi_diff hWs_diff (b i)
    simp only [hXix, hWsx] at hconn
    have hd_prod :
        mvfderiv I (fun y ↦ T y (Xi y) (Ws y)) x (b i) =
          mvfderiv I (fun y ↦ mvfderiv I Φ y (Xi y)) x (b i) * mvfderiv I Φ x w +
            mvfderiv I Φ x (b i) * mvfderiv I (fun y ↦ mvfderiv I Φ y (Ws y)) x (b i) := by
      have ha : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I Φ y (Xi y)) x :=
        (((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hXi) x).mdifferentiableAt (by simp)
      have hb : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I Φ y (Ws y)) x :=
        (((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hWs) x).mdifferentiableAt (by simp)
      have hm := mvfderiv_fun_mul ha hb
      have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i)) hm
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        hXix, hWsx] at happ
      have hcongr : (fun y ↦ T y (Xi y) (Ws y)) =
          fun y ↦ mvfderiv I Φ y (Xi y) * mvfderiv I Φ y (Ws y) := by
        funext y
        dsimp only [T]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      rw [hcongr]
      exact happ.trans (by ring)
    have hhess1 := hessian_apply_eq_mvfderiv_sub x ((hΦ x).of_le (m := 2) (by simp)) Xi Xi
      hXi_diff
    have hhess2 := hessian_apply_eq_mvfderiv_sub x ((hΦ x).of_le (m := 2) (by simp)) Xi Ws
      hWs_diff
    simp only [hXix, hWsx] at hhess1 hhess2
    rw [hconn, hd_prod, hhess1, hhess2]
    simp only [T, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    ring
  have hgrad_norm :
      mvfderiv I (fun y ↦ ‖mgradient I Φ y‖ ^ 2) x w =
        2 * ∑ i, mvfderiv I Φ x (b i) * hessian I Φ x (b i) w := by
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hgm : MDiffAt (T% (mgradient I Φ)) x :=
      (contMDiff_mgradient (n := ∞) hΦ x).mdifferentiableAt (by simp)
    have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend E w) hgm hgm
    simp only [extend_apply_self, real_inner_self_eq_norm_sq] at hm
    have hm2 : mvfderiv I (fun y ↦ ‖mgradient I Φ y‖ ^ 2) x w =
        2 * inner ℝ (leviCivitaConnection I M (mgradient I Φ) x w) (mgradient I Φ x) := by
      rw [hm, real_inner_comm (mgradient I Φ x)]; ring
    rw [hm2, ← b.sum_inner_mul_inner
      (leviCivitaConnection I M (mgradient I Φ) x w) (mgradient I Φ x)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : inner ℝ (b i) (mgradient I Φ x) = mvfderiv I Φ x (b i) := by
      rw [real_inner_comm, inner_mgradient]
    rw [hbi, mul_comm]
    congr 1
    have hhess_symm := hessian_symm x ((hΦ x).of_le (m := 2) (by simp)) w (b i)
    rw [← hhess_symm, hessian_def]
  rw [tensorDivergence_eq_sum I _ x b]
  dsimp only [T] at hterm
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← laplaceBeltrami_eq_sum_hessian I Φ x b,
    hgrad_norm]
  ring

/-- **List's divergence identity for `S = Ric - dΦ ⊗ dΦ`**:
`div(S)_x(w) = (1 / 2) dS_x(w) - (Δ Φ)(x) dΦ_x(w)`. -/
theorem tensorDivergence_extendedRicciTensor {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (w : TangentSpace I x) :
    tensorDivergence I (extendedRicciTensor I Φ) x w =
      (1 / 2 : ℝ) * mvfderiv I (extendedScalarCurvature I Φ) x w -
        laplaceBeltrami I Φ x * mvfderiv I Φ x w := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (mvfderiv I Φ y).smulRight (mvfderiv I Φ y)
  have hT_smooth : CMDiff ∞ (bilinTensorSection I M T) := by
    apply (TauCeti.Manifold.contMDiff_hom_iff T).2
    intro X hX
    apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ T y (X y))).2
    intro Y hY z
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    have h2 := ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hX) z
    have h3 := ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hY) z
    exact (h2.mul h3).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp only [T, Function.comp_def]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
        rfl)
  have hsub :
      tensorDivergence I (extendedRicciTensor I Φ) x w =
        tensorDivergence I (ricciTensorCLM I M) x w -
          tensorDivergence I T x w := by
    rw [tensorDivergence_eq_sum I _ x b, tensorDivergence_eq_sum I _ x b,
      tensorDivergence_eq_sum I _ x b, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := bilinTensorConn_apply I M
      ((contMDiff_extendedRicciTensor I hΦ x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E w) (b i)
    have h2 := bilinTensorConn_apply I M
      ((contMDiff_ricciTensorCLM I M x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E w) (b i)
    have h3 := bilinTensorConn_apply I M
      ((hT_smooth x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E w) (b i)
    simp only [extend_apply_self] at h1 h2 h3
    rw [h1, h2, h3]
    have hfn : (fun y ↦ extendedRicciTensor I Φ y (FiberBundle.extend E (b i) y)
          (FiberBundle.extend E w y)) =
        (fun y ↦ ricciTensorCLM I M y (FiberBundle.extend E (b i) y)
            (FiberBundle.extend E w y) -
          T y (FiberBundle.extend E (b i) y) (FiberBundle.extend E w y)) :=
      funext fun y ↦ by
        rw [extendedRicciTensor_apply]
        dsimp only [T]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
          ricciTensorCLM_apply, smul_eq_mul]
    have hd_ric : MDifferentiableAt I 𝓘(ℝ)
        (fun y ↦ ricciTensorCLM I M y (FiberBundle.extend E (b i) y)
          (FiberBundle.extend E w y)) x := by
      have hc := (((contMDiff_ricciTensorCLM I M x).mdifferentiableAt (by simp)).clm_bundle_apply
        (mdifferentiableAt_extend I E (b i))).clm_bundle_apply
        (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (mdifferentiableAt_extend I E w)
      rw [mdifferentiableAt_totalSpace] at hc; exact hc.2
    have hd_T : MDifferentiableAt I 𝓘(ℝ)
        (fun y ↦ T y (FiberBundle.extend E (b i) y) (FiberBundle.extend E w y)) x := by
      have hc := (((hT_smooth x).mdifferentiableAt (by simp)).clm_bundle_apply
        (mdifferentiableAt_extend I E (b i))).clm_bundle_apply
        (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (mdifferentiableAt_extend I E w)
      rw [mdifferentiableAt_totalSpace] at hc; exact hc.2
    have hsub_d := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i))
      (mvfderiv_fun_sub hd_ric hd_T)
    rw [hfn, hsub_d]
    simp only [extendedRicciTensor_apply, ricciTensorCLM_apply, T,
      ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply, smul_eq_mul]
    ring
  have hdS : mvfderiv I (extendedScalarCurvature I Φ) x w =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x w -
        mvfderiv I (fun y ↦ ‖mgradient I Φ y‖ ^ 2) x w := by
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I Φ y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient (n := ∞) hΦ hΦ
    have hd1 := ((leviCivitaConnection I M).contMDiff_scalarCurvature x).mdifferentiableAt (by simp)
    have hd2 := (hnorm x).mdifferentiableAt (by simp)
    have hsub_f : extendedScalarCurvature I Φ =
        fun y ↦ (leviCivitaConnection I M).scalarCurvature y - ‖mgradient I Φ y‖ ^ 2 :=
      funext fun y ↦ extendedScalarCurvature_def I Φ y
    rw [hsub_f]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) (mvfderiv_fun_sub hd1 hd2)
  rw [hsub, tensorDivergence_ricciTensorCLM I x w, tensorDivergence_gradOuter I hΦ x w, hdS]
  ring

/-- **List's cancellation in Besse's Laplace–Beltrami variation**: for `h = -2 S`,
`div(-2 S)_x(∇u) - (1 / 2) d(tr_g(-2 S))_x(∇u) = 2 (Δ Φ)(x) ⟪∇Φ(x), ∇u(x)⟫`. -/
theorem div_neg_two_extendedRicciTensor_sub_half_grad_trace
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) (u : M → ℝ) (x : M) :
    tensorDivergence I ((-2 : ℝ) • extendedRicciTensor I Φ) x (mgradient I u x) -
        (1 / 2 : ℝ) * mvfderiv I
          (fun y ↦ TauCeti.bilinFormTrace
            (ContinuousLinearMap.toLinearMap₁₂ (((-2 : ℝ) • extendedRicciTensor I Φ) y)))
          x (mgradient I u x) =
      2 * laplaceBeltrami I Φ x * inner ℝ (mgradient I Φ x) (mgradient I u x) := by
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I Φ
  have hh_smooth : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_const.smul_section (contMDiff_extendedRicciTensor I hΦ)
  have hdiv : tensorDivergence I h x (mgradient I u x) =
      -2 * tensorDivergence I (extendedRicciTensor I Φ) x (mgradient I u x) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [tensorDivergence_eq_sum I _ x b, tensorDivergence_eq_sum I _ x b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := bilinTensorConn_apply I M
      ((hh_smooth x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E (mgradient I u x)) (b i)
    have h2 := bilinTensorConn_apply I M
      ((contMDiff_extendedRicciTensor I hΦ x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E (mgradient I u x)) (b i)
    simp only [extend_apply_self] at h1 h2
    rw [h1, h2]
    have hfn : (fun y ↦ h y (FiberBundle.extend E (b i) y)
          (FiberBundle.extend E (mgradient I u x) y)) =
        (-2 : ℝ) • (fun y ↦ extendedRicciTensor I Φ y (FiberBundle.extend E (b i) y)
          (FiberBundle.extend E (mgradient I u x) y)) :=
      funext fun y ↦ by simp [h]
    rw [hfn, mvfderiv_const_smul_field]
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
    ring
  have htr : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) =
      (-2 : ℝ) • extendedScalarCurvature I Φ := by
    funext y
    let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.bilinFormTrace_eq_sum _ by_, Pi.smul_apply, smul_eq_mul,
      extendedScalarCurvature_eq_sum I Φ y by_, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [h]
  have hdtr : mvfderiv I
      (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
      x (mgradient I u x) =
      -2 * mvfderiv I (extendedScalarCurvature I Φ) x (mgradient I u x) := by
    rw [htr, mvfderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hdiv, hdtr, tensorDivergence_extendedRicciTensor I hΦ x (mgradient I u x), inner_mgradient]
  ring

/-- **Covariant derivative of the tensor divergence**: for any smooth symmetric `(0, 2)`-tensor
field `h` and smooth vector field `Z`,
`∑_i (∇² h)_x(v, b_i)(Z(x), b_i) = v((div h)(Z)) - (div h)_x(∇_v Z)`. -/
theorem sum_secondCovariantDerivative_eq_mvfderiv_tensorDivergence {ι : Type*} [Fintype ι]
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hsymm : ∀ (y : M) (a c : TangentSpace I y), h y a c = h y c a)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
    ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        h x v (b i) (Z x) (b i) =
      mvfderiv I (fun y ↦ tensorDivergence I h y (Z y)) x v -
        tensorDivergence I h x (leviCivitaConnection I M Z x v) := by
  have hdh := contMDiff_bilinTensorConn_section hh
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hdiv_ev : (fun y ↦ ∑ i, bilinTensorConn I M h y (u i y) (u i y) (Z y)) =ᶠ[𝓝 x]
      fun y ↦ tensorDivergence I h y (Z y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    let by_ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
      OrthonormalBasis.mk (hu_ortho y hy)
        ((hu_ortho y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by simp only [Fintype.card_fin]; rfl)).ge
    rw [tensorDivergence_eq_sum I h y by_ (Z y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : by_ i = u i y := by simp [by_, OrthonormalBasis.coe_mk]
    rw [hbi]
  let bx : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hu_ortho x hxU)
      ((hu_ortho x hxU).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin]; rfl)).ge
  have hbx (i : Fin (finrank ℝ E)) : bx i = u i x := by simp [bx, OrthonormalBasis.coe_mk]
  have hterm_diff (i : Fin (finrank ℝ E)) :
      MDiffAt (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x := by
    have hu_i := hu_frame.contMDiffAt hU hxU i
    have hc := (((hdh x).clm_bundle_apply hu_i).clm_bundle_apply hu_i).clm_bundle_apply
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hZ x)
    exact (contMDiffAt_totalSpace_iff.mp hc).2.mdifferentiableAt (by simp)
  have hsum_deriv :
      mvfderiv I (fun y ↦ ∑ i, bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) =
        ∑ i, mvfderiv I (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) := by
    classical
    have hind : ∀ s : Finset (Fin (finrank ℝ E)),
        mvfderiv I (fun y ↦ ∑ i ∈ s, bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) =
          ∑ i ∈ s, mvfderiv I
            (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x))
          (mvfderiv_const (I := I) (c := (0 : ℝ)))
      | insert i s hi ih =>
        have hsd : MDiffAt
            (fun y ↦ ∑ j ∈ s, bilinTensorConn I M h y (u j y) (u j y) (Z y)) x := by
          clear hi ih
          induction s using Finset.induction_on with
          | empty => simpa using mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ)) (c := (0 : ℝ))
          | insert j t hjt iht =>
            exact ((hterm_diff j).add iht).congr_of_eventuallyEq
              (Eventually.of_forall fun y ↦ by simp [Finset.sum_insert hjt])
        have hadd := mvfderiv_fun_add (hterm_diff i) hsd
        have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x)) hadd
        simp only [Finset.sum_insert hi, add_apply] at happ ⊢
        rw [happ, ih]
    exact hind Finset.univ
  have hterm_val (i : Fin (finrank ℝ E)) :
      mvfderiv I (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) =
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) (u i x) (u i x) (Z x) +
          bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
          bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x) +
          bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x)) := by
    have hu_i : CMDiffAt ∞ (T% (u i)) x := hu_frame.contMDiffAt hU hxU i
    let β : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      fun y ↦ bilinTensorConn I M h y (u i y)
    have hβ_at : MDiffAt (bilinTensorSection I M β) x :=
      ((hdh x).clm_bundle_apply hu_i).mdifferentiableAt (by simp)
    have h1 := bilinTensorConn_apply I M hβ_at (hu_i.mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp)) (X x)
    obtain ⟨ρ, -, hρ_supp⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hxU)
    let Ui : Π y : M, TangentSpace I y := (ρ : M → ℝ) • u i
    have hUi_smooth : CMDiff ∞ (T% Ui) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ_supp (hu_frame.contMDiffOn i)
    have hUi_eq : ∀ᶠ y in 𝓝 x, u i y = Ui y := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      change u i y = ρ y • u i y
      rw [show ρ y = 1 from hy, one_smul]
    have hβ_eq : ∀ᶠ y in 𝓝 x,
        bilinTensorConn I M h y (u i y) = bilinTensorConn I M h y (Ui y) := by
      filter_upwards [hUi_eq] with y hy; rw [hy]
    have hUi_x : Ui x = u i x := hUi_eq.self_of_nhds.symm
    have hlc_eq : leviCivitaConnection I M (u i) x (X x) = leviCivitaConnection I M Ui x (X x) :=
      congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (X x))
        ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (hu_i.mdifferentiableAt (by simp)) ((hUi_smooth x).mdifferentiableAt (by simp))
          Filter.univ_mem hUi_eq)
    have hconn_eq : bilinTensorConn I M β x (X x) =
        bilinTensorConn I M (fun y ↦ bilinTensorConn I M h y (Ui y)) x (X x) :=
      congrArg (fun L ↦ L (X x))
        ((bilinTensorConn I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hβ_at
          (((hdh x).clm_bundle_apply (hUi_smooth x)).mdifferentiableAt (by simp))
          Filter.univ_mem hβ_eq)
    have h2 := congrArg
      (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (u i x) (Z x))
      (CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
        (leviCivitaConnection I M) hh x hUi_smooth (X x))
    simp only [FunLike.coe_sub, Pi.sub_apply, hUi_x, ← hlc_eq, ← hconn_eq] at h2
    change mvfderiv I (fun y ↦ β y (u i y) (Z y)) x (X x) = _
    dsimp only [β] at h1
    linarith
  have hskew (i j : Fin (finrank ℝ E)) :
      inner ℝ (leviCivitaConnection I M (u i) x (X x)) (u j x) +
        inner ℝ (u i x) (leviCivitaConnection I M (u j) x (X x)) = 0 := by
    have hconst : (fun y ↦ inner ℝ (u i y) (u j y)) =ᶠ[𝓝 x]
        fun _ ↦ if i = j then (1 : ℝ) else 0 := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact orthonormal_iff_ite.mp (hu_ortho y hy) i j
    have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (extend E (X x)) ((hu_frame.contMDiffAt hU hxU i).mdifferentiableAt (by simp))
      ((hu_frame.contMDiffAt hU hxU j).mdifferentiableAt (by simp))
    rw [hconst.mvfderiv_eq, mvfderiv_const] at hm
    simpa [extend_apply_self] using hm.symm
  have hcancel :
      ∑ i, (bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
        bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x)) = 0 := by
    have h1 (i : Fin (finrank ℝ E)) :
        bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) =
          ∑ j, inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
            bilinTensorConn I M h x (u j x) (u i x) (Z x) := by
      conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u i) x (X x))]
      simp only [hbx, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    have h2 (i : Fin (finrank ℝ E)) :
        bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x) =
          ∑ j, inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
            bilinTensorConn I M h x (u i x) (u j x) (Z x) := by
      conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u i) x (X x))]
      simp only [hbx, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    simp_rw [h1, h2]
    rw [Finset.sum_comm (f := fun i j ↦
      inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
        bilinTensorConn I M h x (u j x) (u i x) (Z x)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hs := hskew j i
    rw [real_inner_comm _ (u i x)]
    calc
      inner ℝ (leviCivitaConnection I M (u j) x (X x)) (u i x) *
          bilinTensorConn I M h x (u i x) (u j x) (Z x) +
        inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
          bilinTensorConn I M h x (u i x) (u j x) (Z x)
        = (inner ℝ (leviCivitaConnection I M (u j) x (X x)) (u i x) +
            inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x))) *
          bilinTensorConn I M h x (u i x) (u j x) (Z x) := by ring
      _ = 0 := by rw [hs, zero_mul]
  have hZ_term :
      ∑ i, bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x)) =
        tensorDivergence I h x (leviCivitaConnection I M Z x (X x)) := by
    rw [tensorDivergence_eq_sum I h x bx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbx i]
  have hbasis_eq :
      ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (X x) (b i) (Z x) (b i) =
        ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (X x) (u i x) (u i x) (Z x) := by
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun a c ↦ (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (X x) a c (Z x))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have htr : ∑ i, B (b i) (b i) = ∑ i, B (bx i) (bx i) := by
      rw [← TauCeti.bilinFormTrace_eq_sum B b, TauCeti.bilinFormTrace_eq_sum B bx]
    have hcomm (a : TangentSpace I x) :
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) a (Z x) a = B a a :=
      secondCovariantDerivative_bilinTensor_comm_args hsymm hh x (X x) a (Z x) a
    simp_rw [hcomm, htr, hbx]; rfl
  have hderiv_rhs :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x)) hdiv_ev.mvfderiv_eq
  rw [hsum_deriv] at hderiv_rhs
  simp_rw [hterm_val] at hderiv_rhs
  have hsplit :
      (∑ i, ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) (u i x) (u i x) (Z x) +
          bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
          bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x) +
          bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x)))) =
      (∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) (u i x) (u i x) (Z x)) +
        (∑ i, (bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
          bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x))) +
        (∑ i, bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x))) := by
    simp only [Finset.sum_add_distrib]; ring
  rw [hsplit, hcancel, add_zero, hZ_term] at hderiv_rhs
  rw [hbasis_eq]
  linarith

/-- Second-covariant-derivative contraction for the extended Ricci tensor `S = Ric - dΦ ⊗ dΦ`:
`∑_i (∇² S)_x(v, b_i)(w, b_i) = (1/2) Hess S(v, w) - d(Δ Φ)_x(v) dΦ_x(w) - (Δ Φ)(x) Hess Φ(v, w)`.
-/
theorem sum_secondCovariantDerivative_extendedRicciTensor {ι : Type*} [Fintype ι]
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        (extendedRicciTensor I Φ) x v (b i) w (b i) =
      (1 / 2 : ℝ) * hessian I (extendedScalarCurvature I Φ) x v w -
        mvfderiv I (laplaceBeltrami I Φ) x v * mvfderiv I Φ x w -
        laplaceBeltrami I Φ x * hessian I Φ x v w := by
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [sum_secondCovariantDerivative_eq_mvfderiv_tensorDivergence I
    (contMDiff_extendedRicciTensor I hΦ) (extendedRicciTensor_comm I Φ) x b v hZ]
  have hdiv_fn : (fun y ↦ tensorDivergence I (extendedRicciTensor I Φ) y (Z y)) =
      (fun y ↦ (1 / 2 : ℝ) * mvfderiv I (extendedScalarCurvature I Φ) y (Z y) -
        laplaceBeltrami I Φ y * mvfderiv I Φ y (Z y)) :=
    funext fun y ↦ tensorDivergence_extendedRicciTensor I hΦ y (Z y)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hS_smooth : ContMDiff I 𝓘(ℝ) ∞ (extendedScalarCurvature I Φ) :=
    contMDiff_extendedScalarCurvature I hΦ
  have hlap_smooth : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I Φ) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl (hΦ.of_le (by simp))
  have hd1 : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ mvfderiv I (extendedScalarCurvature I Φ) y (Z y)) x :=
    (((hS_smooth.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hZ) x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt I 𝓘(ℝ) (laplaceBeltrami I Φ) x :=
    (hlap_smooth x).mdifferentiableAt (by simp)
  have hd3 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I Φ y (Z y)) x :=
    (((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hZ) x).mdifferentiableAt (by simp)
  have hsmul_d : MDiffAt
      (fun y ↦ (1 / 2 : ℝ) * mvfderiv I (extendedScalarCurvature I Φ) y (Z y)) x :=
    hd1.const_smul (1 / 2 : ℝ)
  have hmul_d : MDiffAt (fun y ↦ laplaceBeltrami I Φ y * mvfderiv I Φ y (Z y)) x :=
    hd2.mul hd3
  have hdiff := mvfderiv_fun_sub hsmul_d hmul_d
  have hsmul_fn : (fun y ↦ (1 / 2 : ℝ) * mvfderiv I (extendedScalarCurvature I Φ) y (Z y)) =
      (1 / 2 : ℝ) • fun y ↦ mvfderiv I (extendedScalarCurvature I Φ) y (Z y) := rfl
  rw [hsmul_fn, mvfderiv_const_smul_field, mvfderiv_fun_mul hd2 hd3] at hdiff
  have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) hdiff
  simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at happ
  obtain ⟨V, hV, hVx⟩ := exists_contMDiff_section_eq I E ∞ v
  have hhessS := hessian_apply_eq_mvfderiv_sub x ((hS_smooth x).of_le (m := 2) (by simp))
    V Z ((hZ x).mdifferentiableAt (by simp))
  have hhessΦ := hessian_apply_eq_mvfderiv_sub x ((hΦ x).of_le (m := 2) (by simp))
    V Z ((hZ x).mdifferentiableAt (by simp))
  simp only [hVx] at hhessS hhessΦ
  rw [hdiv_fn, happ, tensorDivergence_extendedRicciTensor I hΦ x (leviCivitaConnection I M Z x v),
    hhessS, hhessΦ]
  ring

end ListDivergence

/-! ### 3. Theorem 1: Curvature & Laplacian Evolution Under Extended Ricci Flow -/

section CurvatureAndLaplacianEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma let_bundle_congr {α : Sort*}
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [instRB : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [instCB : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hgt : ∀ y (v w : TangentSpace I y), g₀.inner y v w = inner ℝ v w)
    (F : ∀ [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
           [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)], α) :
    (let _ := RiemannianBundle.mk g₀.toRiemannianMetric
     let _ := Bundle.instIsContMDiffRiemannianBundle g₀
     F) = F := by
  have hbund : RiemannianBundle.mk g₀.toRiemannianMetric = instRB := by
    rcases instRB with ⟨⟨inn, _, _, _, _⟩⟩
    congr 1
    rcases hrm : g₀.toRiemannianMetric with ⟨inn₀, _, _, _, _⟩
    congr 1
    funext z
    ext u v
    exact (congrArg (fun m ↦ m.inner z u v) hrm).symm.trans (hgt z u v)
  subst hbund
  have hinst : Bundle.instIsContMDiffRiemannianBundle g₀ = instCB := Subsingleton.elim _ _
  rw [hinst]

private lemma IsSmoothExtendedRicciFlowOn.deriv_g_congr
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (y : M) (a c : TangentSpace I y) :
    HasDerivAt (fun r ↦ (g r).inner y a c)
      (((-2 : ℝ) • extendedRicciTensor I (Φ t)) y a c) t := by
  have hd := hg.deriv_g t ht y a c
  have heq : (-2 * (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
                    let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
                    extendedRicciTensor I (Φ t) y a c)) =
      (((-2 : ℝ) • extendedRicciTensor I (Φ t)) y a c) := by
    rw [let_bundle_congr (g t) hgt (fun [RiemannianBundle _]
      [IsContMDiffRiemannianBundle I ∞ E _] ↦ extendedRicciTensor I (Φ t) y a c)]
    simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
  rwa [heq] at hd

/-- **Section 5, Theorem 1 (`∂_t R` under pure extended Ricci flow)**:
`∂_t R = Δ R + 2 |Ric|² - 4 Ric(∇Φ, ∇Φ) - 2 |∇² Φ|² + 2 (Δ Φ)²`. -/
theorem IsSmoothExtendedRicciFlowOn.hasDerivAt_scalarCurvature
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt (fun r ↦ metricScalarCurvature (g r) x)
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        4 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (Φ t) x) (mgradient I (Φ t) x) -
        2 * hessianNormSq I (Φ t) x +
        2 * laplaceBeltrami I (Φ t) x ^ 2) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I (Φ t)
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_const.smul_section (contMDiff_extendedRicciTensor I hΦt)
  have hscal := hasDerivAt_scalarCurvature_variation hU hg.smooth_g ht hgt hh
    (hg.deriv_g_congr ht hgt) x b
  have htr : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) =
      (-2 : ℝ) • extendedScalarCurvature I (Φ t) := by
    funext y
    let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.bilinFormTrace_eq_sum _ by_, Pi.smul_apply, smul_eq_mul,
      extendedScalarCurvature_eq_sum I (Φ t) y by_, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [h]
  have hlap_tr :
      laplaceBeltrami I
        (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x =
        -2 * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
          4 * hessianNormSq I (Φ t) x +
          4 * inner ℝ (mgradient I (laplaceBeltrami I (Φ t)) x) (mgradient I (Φ t) x) +
          4 * (leviCivitaConnection I M).ricciTensor x
            (mgradient I (Φ t) x) (mgradient I (Φ t) x) := by
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I (Φ t) y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient (n := ∞) hΦt hΦt
    have heq_S : extendedScalarCurvature I (Φ t) =
        (leviCivitaConnection I M).scalarCurvature - fun y ↦ ‖mgradient I (Φ t) y‖ ^ 2 :=
      funext fun y ↦ extendedScalarCurvature_def I (Φ t) y
    rw [htr, laplaceBeltrami_smul I (-2 : ℝ)
      ((contMDiff_extendedScalarCurvature I hΦt).of_le (m := 2) (by simp)) x, heq_S,
      laplaceBeltrami_sub I
        ((leviCivitaConnection I M).contMDiff_scalarCurvature.of_le (m := 2) (by simp))
        (hnorm.of_le (m := 2) (by simp)) x,
      laplaceBeltrami_norm_sq_mgradient hΦt x b, ← inner_mgradient,
      hessianNormSq_eq_sum I (Φ t) x b]
    ring
  have h2_smul (a c d f : TangentSpace I x) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x a c d f =
        -2 * (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (extendedRicciTensor I (Φ t)) x a c d f := by
    have hsm := (bilinTensorConn I M).secondCovariantDerivative_const_smul
      (leviCivitaConnection I M) (σ := extendedRicciTensor I (Φ t)) (-2 : ℝ) x
    have happ := congrArg (fun T ↦ T a c d f) hsm
    simpa only [h, LinearMap.smul_apply, smul_apply, smul_eq_mul] using happ
  have hdiv_div :
      ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (b i) (b j) (b i) (b j) =
        -laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
          2 * laplaceBeltrami I (Φ t) x ^ 2 +
          4 * inner ℝ (mgradient I (laplaceBeltrami I (Φ t)) x) (mgradient I (Φ t) x) +
          2 * hessianNormSq I (Φ t) x +
          2 * (leviCivitaConnection I M).ricciTensor x
            (mgradient I (Φ t) x) (mgradient I (Φ t) x) := by
    simp_rw [h2_smul, ← Finset.mul_sum,
      sum_secondCovariantDerivative_extendedRicciTensor I hΦt x b]
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I (Φ t) y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient (n := ∞) hΦt hΦt
    have heq_S : extendedScalarCurvature I (Φ t) =
        (leviCivitaConnection I M).scalarCurvature - fun y ↦ ‖mgradient I (Φ t) y‖ ^ 2 :=
      funext fun y ↦ extendedScalarCurvature_def I (Φ t) y
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← laplaceBeltrami_eq_sum_hessian I (extendedScalarCurvature I (Φ t)) x b,
      ← laplaceBeltrami_eq_sum_hessian I (Φ t) x b, heq_S,
      laplaceBeltrami_sub I
        ((leviCivitaConnection I M).contMDiff_scalarCurvature.of_le (m := 2) (by simp))
        (hnorm.of_le (m := 2) (by simp)) x,
      laplaceBeltrami_norm_sq_mgradient hΦt x b, ← inner_mgradient,
      hessianNormSq_eq_sum I (Φ t) x b]
    have hgrad_sum :
        ∑ x_1, mvfderiv I (laplaceBeltrami I (Φ t)) x (b x_1) * mvfderiv I (Φ t) x (b x_1) =
          inner ℝ (mgradient I (laplaceBeltrami I (Φ t)) x) (mgradient I (Φ t) x) := by
      rw [← b.sum_inner_mul_inner (mgradient I (laplaceBeltrami I (Φ t)) x) (mgradient I (Φ t) x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 : inner ℝ (b i) (mgradient I (Φ t) x) = mvfderiv I (Φ t) x (b i) := by
        rw [real_inner_comm, inner_mgradient]
      rw [inner_mgradient, h2]
    rw [hgrad_sum]
    ring
  have hinner_S : bilinTensorInner I M (ricciTensorCLM I M x) (h x) =
      -2 * bilinTensorNormSq I M (ricciTensorCLM I M x) +
        2 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (Φ t) x) (mgradient I (Φ t) x) := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b, bilinTensorInner_eq_sum I M b]
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, extendedRicciTensor_apply,
      ricciTensorCLM_apply]
    have h1 :
        ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) *
            (-2 * ((leviCivitaConnection I M).ricciTensor x (b i) (b j) -
              mvfderiv I (Φ t) x (b i) * mvfderiv I (Φ t) x (b j))) =
          -2 * ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j) +
            2 * ∑ i, ∑ j, mvfderiv I (Φ t) x (b i) *
              (mvfderiv I (Φ t) x (b j) *
                (leviCivitaConnection I M).ricciTensor x (b i) (b j)) := by
      have hterm_eq : ∀ i j,
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) *
              (-2 * ((leviCivitaConnection I M).ricciTensor x (b i) (b j) -
                mvfderiv I (Φ t) x (b i) * mvfderiv I (Φ t) x (b j))) =
            -2 * ((leviCivitaConnection I M).ricciTensor x (b i) (b j) *
                (leviCivitaConnection I M).ricciTensor x (b i) (b j)) +
              2 * (mvfderiv I (Φ t) x (b i) *
                (mvfderiv I (Φ t) x (b j) *
                  (leviCivitaConnection I M).ricciTensor x (b i) (b j))) :=
        fun _ _ ↦ by ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hgrad_repr : mgradient I (Φ t) x = ∑ i, mvfderiv I (Φ t) x (b i) • b i := by
      conv_lhs => rw [← b.sum_repr' (mgradient I (Φ t) x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : inner ℝ (b i) (mgradient I (Φ t) x) = mvfderiv I (Φ t) x (b i) := by
        rw [real_inner_comm, inner_mgradient]
      rw [hbi]
    have hric_grad :
        ∑ i, ∑ j, mvfderiv I (Φ t) x (b i) *
            (mvfderiv I (Φ t) x (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j)) =
          (leviCivitaConnection I M).ricciTensor x
            (mgradient I (Φ t) x) (mgradient I (Φ t) x) := by
      conv_rhs => rw [hgrad_repr]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
        x (b i) (b j)]
    rw [h1, hric_grad]
  have hval :
      (-laplaceBeltrami I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x +
        ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) -
        bilinTensorInner I M (ricciTensorCLM I M x) (h x)) =
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        4 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (Φ t) x) (mgradient I (Φ t) x) -
        2 * hessianNormSq I (Φ t) x +
        2 * laplaceBeltrami I (Φ t) x ^ 2 := by
    rw [hlap_tr, hdiv_div, hinner_S]
    ring
  rw [← hval]
  exact hscal

/-- **Repaired evolution of the extended scalar curvature `S = R - ‖∇Φ‖²` under pure extended
Ricci flow** (repairing Section 5, Theorem 2 line 414 / Theorem 3 line 593):
`∂_t S = Δ R + 2 |Ric|² - 6 Ric(∇Φ, ∇Φ) - 2 |∇² Φ|² + 2 (Δ Φ)² - 2 ⟪∇(Δ Φ), ∇Φ⟫ + 2 ‖∇Φ‖⁴`. -/
theorem IsSmoothExtendedRicciFlowOn.hasDerivAt_extendedScalarCurvature
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        extendedScalarCurvature I (Φ r) x)
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        6 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (Φ t) x) (mgradient I (Φ t) x) -
        2 * hessianNormSq I (Φ t) x +
        2 * laplaceBeltrami I (Φ t) x ^ 2 -
        2 * inner ℝ (mgradient I (laplaceBeltrami I (Φ t)) x) (mgradient I (Φ t) x) +
        2 * ‖mgradient I (Φ t) x‖ ^ 4) t := by
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  have hR := hg.hasDerivAt_scalarCurvature hU ht hgt x
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I (Φ t)
  have hderiv_Φ : ∀ y : M, HasDerivAt (fun r ↦ Φ r y) (laplaceBeltrami I (Φ t) y) t := fun y ↦ by
    have hd := hg.deriv_phi t ht y
    have heq : (let _ := RiemannianBundle.mk (g t).toRiemannianMetric
                let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
                laplaceBeltrami I (Φ t) y) = laplaceBeltrami I (Φ t) y :=
      let_bundle_congr (g t) hgt (fun [RiemannianBundle _]
        [IsContMDiffRiemannianBundle I ∞ E _] ↦ laplaceBeltrami I (Φ t) y)
    rwa [heq] at hd
  have hgrad := hasDerivAt_gradNormSq_variation hU ht hgt
    (hg.deriv_g_congr ht hgt) hg.smooth_phi hderiv_Φ x
  have hcongr :
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        extendedScalarCurvature I (Φ r) x) =
      fun r ↦ metricScalarCurvature (g r) x - metricGradNormSq (g r) (Φ r) x := by
    funext r
    let _ := RiemannianBundle.mk (g r).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
    rw [extendedScalarCurvature_def,
      metricScalarCurvature_eq_scalarCurvature (g r) (fun _ _ _ ↦ rfl),
      metricGradNormSq_def]
  rw [hcongr]
  have hgrad_val :
      h x (mgradient I (Φ t) x) (mgradient I (Φ t) x) =
        -2 * (leviCivitaConnection I M).ricciTensor x
            (mgradient I (Φ t) x) (mgradient I (Φ t) x) +
          2 * ‖mgradient I (Φ t) x‖ ^ 4 := by
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, extendedRicciTensor_apply,
      ← inner_mgradient, real_inner_self_eq_norm_sq]
    ring
  have hval :
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        4 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (Φ t) x) (mgradient I (Φ t) x) -
        2 * hessianNormSq I (Φ t) x +
        2 * laplaceBeltrami I (Φ t) x ^ 2) -
      (2 * inner ℝ (mgradient I (laplaceBeltrami I (Φ t)) x) (mgradient I (Φ t) x) -
        h x (mgradient I (Φ t) x) (mgradient I (Φ t) x)) =
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        6 * (leviCivitaConnection I M).ricciTensor x
          (mgradient I (Φ t) x) (mgradient I (Φ t) x) -
        2 * hessianNormSq I (Φ t) x +
        2 * laplaceBeltrami I (Φ t) x ^ 2 -
        2 * inner ℝ (mgradient I (laplaceBeltrami I (Φ t)) x) (mgradient I (Φ t) x) +
        2 * ‖mgradient I (Φ t) x‖ ^ 4 := by
    rw [hgrad_val]; ring
  rw [← hval]
  exact hR.sub hgrad

/-- Right-hand side of the extended scalar curvature evolution equation under extended Ricci flow:
`Δ R + 2 |Ric|² - 6 Ric(∇Φ, ∇Φ) - 2 |∇² Φ|² + 2 (Δ Φ)² - 2 ⟪∇(Δ Φ), ∇Φ⟫ + 2 ‖∇Φ‖⁴`. -/
def extendedScalarCurvatureFlowRHS
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Φ : M → ℝ) (x : M) : ℝ :=
  laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
    2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
    6 * (leviCivitaConnection I M).ricciTensor x (mgradient I Φ x) (mgradient I Φ x) -
    2 * hessianNormSq I Φ x +
    2 * laplaceBeltrami I Φ x ^ 2 -
    2 * inner ℝ (mgradient I (laplaceBeltrami I Φ) x) (mgradient I Φ x) +
    2 * ‖mgradient I Φ x‖ ^ 4

/-- Unfolding lemma for `extendedScalarCurvatureFlowRHS`. -/
@[simp, grind =]
theorem extendedScalarCurvatureFlowRHS_def
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Φ : M → ℝ) (x : M) :
    extendedScalarCurvatureFlowRHS (I := I) Φ x =
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        6 * (leviCivitaConnection I M).ricciTensor x (mgradient I Φ x) (mgradient I Φ x) -
        2 * hessianNormSq I Φ x +
        2 * laplaceBeltrami I Φ x ^ 2 -
        2 * inner ℝ (mgradient I (laplaceBeltrami I Φ) x) (mgradient I Φ x) +
        2 * ‖mgradient I Φ x‖ ^ 4 := by
  rw [extendedScalarCurvatureFlowRHS]

/-- **Repaired evolution of `S = R - ‖∇Φ‖²` under pure extended Ricci flow**, packaged via
`extendedScalarCurvatureFlowRHS`. -/
theorem IsSmoothExtendedRicciFlowOn.hasDerivAt_extendedScalarCurvature_eq_rhs
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        extendedScalarCurvature I (Φ r) x)
      (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x) t := by
  rw [extendedScalarCurvatureFlowRHS_def]
  exact hg.hasDerivAt_extendedScalarCurvature hU ht hgt x

/-- **Evolution of the evolving Laplace–Beltrami operator `Δ_{g(t)} u(t)` under extended Ricci
flow** (repairing Section 5, Theorem 2 line 402 / Theorem 3 line 556):
`∂_t (Δ_{g(t)} u(t)) = Δ u_t + 2 ⟨S, Hess u⟩ - 2 (Δ Φ) ⟪∇Φ, ∇u⟫`. -/
theorem IsSmoothExtendedRicciFlowOn.hasDerivAt_laplaceBeltrami
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    {u_t : M → ℝ} (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (u_t y) t)
    (x : M) :
    HasDerivAt
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        laplaceBeltrami I (u r) x)
      (laplaceBeltrami I u_t x +
        2 * bilinHessianInner I (extendedRicciTensor I (Φ t)) (u t) x -
        2 * laplaceBeltrami I (Φ t) x *
          inner ℝ (mgradient I (Φ t) x) (mgradient I (u t) x)) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hΦt : ContMDiff I 𝓘(ℝ) ∞ (Φ t) := hg.contMDiff_phi ht
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • extendedRicciTensor I (Φ t)
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_const.smul_section (contMDiff_extendedRicciTensor I hΦt)
  have hlap := hasDerivAt_laplaceBeltrami_variation hU hg.smooth_g ht hgt hh
    (hg.deriv_g_congr ht hgt) hu hderiv_u x b
  have hbilin : bilinHessianInner I h (u t) x =
      -2 * bilinHessianInner I (extendedRicciTensor I (Φ t)) (u t) x := by
    rw [bilinHessianInner_eq_sum I h (u t) x b,
      bilinHessianInner_eq_sum I (extendedRicciTensor I (Φ t)) (u t) x b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]; ring
  have hcancel := div_neg_two_extendedRicciTensor_sub_half_grad_trace I hΦt (u t) x
  have hval :
      (laplaceBeltrami I u_t x - bilinHessianInner I h (u t) x -
        (tensorDivergence I h x (mgradient I (u t) x) -
          (1 / 2 : ℝ) * mvfderiv I
            (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
            x (mgradient I (u t) x))) =
      laplaceBeltrami I u_t x +
        2 * bilinHessianInner I (extendedRicciTensor I (Φ t)) (u t) x -
        2 * laplaceBeltrami I (Φ t) x *
          inner ℝ (mgradient I (Φ t) x) (mgradient I (u t) x) := by
    rw [hbilin, hcancel]
    ring
  rw [← hval]
  exact hlap

end CurvatureAndLaplacianEvolution

end Papers.arxiv_2411_03353
