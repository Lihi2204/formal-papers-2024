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

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Metric Variation Formulas and Extended Ricci Tensor Calculus

This module formalizes the Riemannian first-variation identities from Section 4 (citing Besse,
*Einstein Manifolds*, 1987) together with the extended Ricci tensor
$S = \mathrm{Ric} - d\Phi \otimes d\Phi$ and its scalar trace $S = R - \|\nabla \Phi\|^2$ on
smooth Riemannian manifolds:

1. **Extended Ricci tensor & tensor contractions**: `extendedRicciTensor`,
   `extendedScalarCurvature`, `tensorDivergence`, `hessianCLM`, `bilinHessianInner`, and
   `hessianNormSq`, with basis-independence lemmas.
2. **Besse's seven metric-variation formulas** along a smooth 1-parameter family of metrics
   `g(τ)` with `∂_τ g = h`:
   - Connection variation (`hasDerivAt_leviCivita_variation`),
   - Riemann curvature variation (`hasDerivAt_riemannCurvature_variation` and
     `hasDerivAt_riemannCurvatureTensor_variation`),
   - Ricci curvature variation (`hasDerivAt_ricci_variation`),
   - Scalar curvature variation (`hasDerivAt_scalarCurvature_variation`),
   - Riemannian volume variation (`hasDerivAt_volume_variation`),
   - Hessian variation (`hasDerivAt_hessian_variation`),
   - Laplace–Beltrami variation (`hasDerivAt_laplaceBeltrami_variation`, together with its
     time-independent-`Φ` specialization `hasDerivAt_laplaceBeltrami_const_fun`).
3. **Gradient squared-norm variation** (`hasDerivAt_gradNormSq_variation`):
   `∂_t ‖∇_{g(t)} Φ(t)‖² = 2 ⟪∇(∂_t Φ), ∇Φ⟫ - h(∇Φ, ∇Φ)`.

## Main declarations

- `Papers.arxiv_2411_03353.extendedRicciTensor`,
  `Papers.arxiv_2411_03353.extendedScalarCurvature`,
  `Papers.arxiv_2411_03353.tensorDivergence`,
  `Papers.arxiv_2411_03353.hessianCLM`,
  `Papers.arxiv_2411_03353.bilinHessianInner`,
  `Papers.arxiv_2411_03353.hessianNormSq`
- `Papers.arxiv_2411_03353.hasDerivAt_leviCivita_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_riemannCurvature_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_riemannCurvatureTensor_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_ricci_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_scalarCurvature_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_volume_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_hessian_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_laplaceBeltrami_variation`,
  `Papers.arxiv_2411_03353.hasDerivAt_laplaceBeltrami_const_fun`,
  `Papers.arxiv_2411_03353.hasDerivAt_gradNormSq_variation`

## Source correspondence

- `main.tex` (`arXiv:2411.03353`), Section 4
  (*Mathematical Preliminaries*, items 1–7): all variation formulas and tensor definitions.

## Formalization notes

- Section 4, item 7 omits the $\Delta(\partial_t \Phi)$ term when $\Phi$ depends on time;
  `hasDerivAt_laplaceBeltrami_variation` states the complete formula for time-dependent
  $\Phi(t, x)$, and `hasDerivAt_laplaceBeltrami_const_fun` records the exact specialization when
  $\partial_t \Phi = 0$. See `README.md#formalization-notes`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module
  Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2411_03353

/-! ### 1. Extended Ricci Tensor, Divergence, and Hessian Contractions -/

section TensorOperations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **extended Ricci tensor** $S_x(v, w) = \mathrm{Ric}_x(v, w) - d\Phi_x(v)\,d\Phi_x(w)$
associated to a scalar field $\Phi : M \to \mathbb{R}$. -/
def extendedRicciTensor (Φ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ricciTensorCLM I M x - (mvfderiv I Φ x).smulRight (mvfderiv I Φ x)

/-- Evaluation formula for `extendedRicciTensor`:
`S_x(v, w) = Ric_x(v, w) - dΦ_x(v) * dΦ_x(w)`. -/
@[simp, grind =]
theorem extendedRicciTensor_apply (Φ : M → ℝ) (x : M) (v w : TangentSpace I x) :
    extendedRicciTensor I Φ x v w =
      (leviCivitaConnection I M).ricciTensor x v w -
        mvfderiv I Φ x v * mvfderiv I Φ x w := by
  simp only [extendedRicciTensor, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ricciTensorCLM_apply, smul_eq_mul]

/-- Symmetry of `extendedRicciTensor`: `S_x(v, w) = S_x(w, v)`. -/
theorem extendedRicciTensor_comm (Φ : M → ℝ) (x : M) (v w : TangentSpace I x) :
    extendedRicciTensor I Φ x v w = extendedRicciTensor I Φ x w v := by
  simp only [extendedRicciTensor_apply, mul_comm (mvfderiv I Φ x v)]
  rw [IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x v w]

/-- Smoothness of `x ↦ extendedRicciTensor I Φ x` for a smooth scalar field `Φ`. -/
theorem contMDiff_extendedRicciTensor {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) :
    CMDiff ∞ (bilinTensorSection I M (extendedRicciTensor I Φ)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff (extendedRicciTensor I Φ)).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ extendedRicciTensor I Φ y (X y))).2
  intro Y hY x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have h1 : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ (leviCivitaConnection I M).ricciTensor y (X y) (Y y)) x :=
    (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (hX x) (hY x)
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I Φ y (X y)) x :=
    ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hX) x
  have h3 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I Φ y (Y y)) x :=
    ((hΦ.contMDiff_mvfderiv_apply (m := ∞) le_rfl).comp hY) x
  have hsub : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ (leviCivitaConnection I M).ricciTensor y (X y) (Y y) -
        mvfderiv I Φ y (X y) * mvfderiv I Φ y (Y y)) x :=
    h1.sub (h2.mul h3)
  exact hsub.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [extendedRicciTensor_apply])

/-- The **extended scalar curvature** $S(x) = R(x) - \|\nabla \Phi(x)\|^2$, equal to the trace
$\mathrm{tr}_g S_x$ of the extended Ricci tensor. -/
def extendedScalarCurvature (Φ : M → ℝ) (x : M) : ℝ :=
  (leviCivitaConnection I M).scalarCurvature x - ‖mgradient I Φ x‖ ^ 2

/-- Unfolding lemma for `extendedScalarCurvature`. -/
theorem extendedScalarCurvature_def (Φ : M → ℝ) (x : M) :
    extendedScalarCurvature I Φ x =
      (leviCivitaConnection I M).scalarCurvature x - ‖mgradient I Φ x‖ ^ 2 := by
  rw [extendedScalarCurvature]

/-- Basis trace identity: `extendedScalarCurvature I Φ x = ∑ i, S_x(b i, b i)` for any orthonormal
basis `b` of `T_x M`. -/
theorem extendedScalarCurvature_eq_sum {ι : Type*} [Fintype ι] (Φ : M → ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    extendedScalarCurvature I Φ x = ∑ i, extendedRicciTensor I Φ x (b i) (b i) := by
  rw [extendedScalarCurvature_def, (leviCivitaConnection I M).scalarCurvature_eq_sum x b,
    ← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (mgradient I Φ x),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : inner ℝ (b i) (mgradient I Φ x) = mvfderiv I Φ x (b i) := by
    rw [real_inner_comm, inner_mgradient]
  rw [extendedRicciTensor_apply, hbi, inner_mgradient]

/-- Intrinsic trace formula: `extendedScalarCurvature I Φ x = bilinFormTrace (S_x)`. -/
theorem extendedScalarCurvature_eq_bilinFormTrace (Φ : M → ℝ) (x : M) :
    extendedScalarCurvature I Φ x =
      TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (extendedRicciTensor I Φ x)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [extendedScalarCurvature_eq_sum I Φ x b, TauCeti.bilinFormTrace_eq_sum _ b]
  rfl

/-- Smoothness of `extendedScalarCurvature I Φ` for a smooth scalar field `Φ`. -/
theorem contMDiff_extendedScalarCurvature {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) :
    ContMDiff I 𝓘(ℝ) ∞ (extendedScalarCurvature I Φ) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖mgradient I Φ x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient (n := ∞) hΦ hΦ
  exact (leviCivitaConnection I M).contMDiff_scalarCurvature.sub hnorm

omit [T2Space M] in
/-- The **covariant divergence** $(\mathrm{div}\,T)_x(w) = \sum_i (\nabla_{e_i} T)_x(e_i, w)$ of a
smooth $(0, 2)$-tensor field $T$, defined using the standard orthonormal basis of $T_x M$. -/
def tensorDivergence (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (w : TangentSpace I x) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, bilinTensorConn I M T x (b i) (b i) w

omit [T2Space M] in
/-- Basis-independence of `tensorDivergence`: for any orthonormal basis `b` of `T_x M`,
`(div T)_x(w) = ∑ i, (∇_{b i} T)_x(b i, w)`. -/
theorem tensorDivergence_eq_sum {ι : Type*} [Fintype ι]
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    tensorDivergence I T x w = ∑ i, bilinTensorConn I M T x (b i) (b i) w := by
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ bilinTensorConn I M T x u v w)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  rw [tensorDivergence]
  exact (TauCeti.bilinFormTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x))).symm.trans
    (TauCeti.bilinFormTrace_eq_sum B b)

omit [T2Space M] in
/-- The **Hessian continuous bilinear form** `Hess f_x : T_x M →L[ℝ] T_x M →L[ℝ] ℝ`. -/
def hessianCLM (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (hessian I f x)
    (fun u₁ u₂ v ↦ by simp [hessian_def, map_add, inner_add_left])
    (fun c u v ↦ by simp [hessian_def, map_smul, inner_smul_left])
    (fun u v₁ v₂ ↦ by simp [hessian_def, inner_add_right])
    (fun c u v ↦ by simp [hessian_def, inner_smul_right])).toContinuousBilinearMap

omit [T2Space M] in
/-- Evaluation formula for `hessianCLM`: `hessianCLM I f x u v = hessian I f x u v`. -/
@[simp, grind =]
theorem hessianCLM_apply (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    hessianCLM I f x u v = hessian I f x u v := by
  rw [hessianCLM, LinearMap.toContinuousBilinearMap_apply]
  rfl

omit [T2Space M] in
/-- The **metric contraction** $\langle T, \mathrm{Hess}\,f \rangle_x =
\sum_{i,j} T_x(e_i, e_j)\,\mathrm{Hess}\,f_x(e_i, e_j)$ between a $(0, 2)$-tensor $T$ and the
Hessian of a scalar function $f$. -/
def bilinHessianInner (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (f : M → ℝ) (x : M) : ℝ :=
  bilinTensorInner I M (T x) (hessianCLM I f x)

omit [T2Space M] in
/-- Basis-independence of `bilinHessianInner`. -/
theorem bilinHessianInner_eq_sum {ι : Type*} [Fintype ι]
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (f : M → ℝ) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    bilinHessianInner I T f x = ∑ i, ∑ j, T x (b i) (b j) * hessian I f x (b i) (b j) := by
  rw [bilinHessianInner, bilinTensorInner_eq_sum I M b (T x) (hessianCLM I f x)]
  simp only [hessianCLM_apply]

omit [T2Space M] in
/-- The **squared Frobenius norm of the Hessian** $|\nabla^2 f|_x^2 =
\sum_{i,j} (\mathrm{Hess}\,f_x(e_i, e_j))^2$. -/
def hessianNormSq (f : M → ℝ) (x : M) : ℝ :=
  bilinHessianInner I (hessianCLM I f) f x

omit [T2Space M] in
/-- Basis-independence of `hessianNormSq`. -/
theorem hessianNormSq_eq_sum {ι : Type*} [Fintype ι] (f : M → ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hessianNormSq I f x = ∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2 := by
  rw [hessianNormSq, bilinHessianInner_eq_sum I _ f x b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hessianCLM_apply, sq]

omit [T2Space M] in
/-- `hessianNormSq` is everywhere nonnegative. -/
theorem hessianNormSq_nonneg (f : M → ℝ) (x : M) : 0 ≤ hessianNormSq I f x := by
  rw [hessianNormSq_eq_sum I f x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end TensorOperations

/-! ### 2. Besse's Seven Metric-Variation Formulas & Gradient Norm Variation -/

section BesseVariations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- **Besse Variation Formula 1 (Levi-Civita connection / Christoffel variation)**:
along a smooth family of metrics `g` with `∂_τ g = h` at `t`, the covariant derivative of a
vector field `Y` differentiates as `∂_τ (∇^τ_v Y) = connVariation h x v (Y x)`, where
`2 ⟪connVariation h x u v, w⟫ = (∇_u h)(v, w) + (∇_v h)(u, w) - (∇_w h)(u, v)`. -/
theorem hasDerivAt_leviCivita_variation
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    HasDerivAt (fun r ↦ (g r).toNondegenerateMetric.leviCivitaConnection Y x v)
      (connVariation h x v (Y x)) t :=
  hasDerivAt_leviCivitaConnection_apply_family hU hg ht hgt hh hderiv hY v

/-- **Besse Variation Formula 2 (Riemann curvature variation / Palatini identity)**:
`∂_τ R^τ(u, v)w = (∇_u A)(v, w) - (∇_v A)(u, w)` where `A = connVariation h`. -/
theorem hasDerivAt_riemannCurvature_variation
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x))
      ((leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (X x) -
          connVariation h x (leviCivitaConnection I M Y x (X x)) (Z x) -
          connVariation h x (Y x) (leviCivitaConnection I M Z x (X x))) -
        (leviCivitaConnection I M (fun y ↦ connVariation h y (X y) (Z y)) x (Y x) -
          connVariation h x (leviCivitaConnection I M X x (Y x)) (Z x) -
          connVariation h x (X x) (leviCivitaConnection I M Z x (Y x)))) t :=
  hasDerivAt_curvatureTensor_family hU hg ht hgt hh hderiv hX hY hZ x

/-- **Besse Variation Formula 2 (`(0, 4)` Riemann curvature tensor variation)**:
`∂_τ Rm^τ(u, v, z, w) = (1/2) * ((∇² h)(u, z)(v, w) + (∇² h)(v, w)(u, z) -`
`(∇² h)(u, w)(v, z) - (∇² h)(v, z)(u, w)) + (1/2) * h(R(u, v)z, w) - (1/2) * h(z, R(u, v)w)`. -/
theorem hasDerivAt_riemannCurvatureTensor_variation
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    (x : M) (u v z w : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.riemannCurvatureTensor x u v z w)
      ((1 / 2 : ℝ) *
        ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            u z v w +
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            v w u z -
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            u w v z -
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            v z u w) +
        (1 / 2 : ℝ) * h x ((leviCivitaConnection I M).curvatureTensor x u v z) w -
        (1 / 2 : ℝ) * h x z ((leviCivitaConnection I M).curvatureTensor x u v w)) t := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hG_deriv : HasDerivAt (fun r ↦ (g r).inner x) (h x) t :=
    hasDerivAt_clm_apply₂.mpr (hderiv x)
  have hR_deriv := hasDerivAt_riemannCurvature_variation hU hg ht hgt hh hderiv hX hY hZ x
  have hprod := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t
    (hG_deriv.clm_apply hR_deriv)
  have hcongr :
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.riemannCurvatureTensor
          x (X x) (Y x) (Z x) w) =
      fun r ↦
        (g r).inner x
          (let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
           (g r).toNondegenerateMetric.leviCivitaConnection.curvatureTensor
             x (X x) (Y x) (Z x)) w := by
    funext r
    let _ := RiemannianBundle.mk (g r).toRiemannianMetric
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
    rw [CovariantDerivative.riemannCurvatureTensor_apply]
    rfl
  rw [hcongr]
  have hRt :
      (let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g t)
       (g t).toNondegenerateMetric.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x)) =
      (leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x) :=
    curvatureTensor_toNondegenerateMetric_eq_leviCivita (g t) hgt x (X x) (Y x) (Z x)
  have h1 := two_mul_inner_deriv_connVariation hh hY hZ x (X x) w
  have h2 := two_mul_inner_deriv_connVariation hh hX hZ x (Y x) w
  have hsw := secondCovariantDerivative_bilinTensor_sub_swap I M hh x (X x) (Y x) (Z x) w
  have hval :
      (h x
          (let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g t)
           (g t).toNondegenerateMetric.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x))
          w +
        (g t).inner x
          ((leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (X x) -
              connVariation h x (leviCivitaConnection I M Y x (X x)) (Z x) -
              connVariation h x (Y x) (leviCivitaConnection I M Z x (X x))) -
            (leviCivitaConnection I M (fun y ↦ connVariation h y (X y) (Z y)) x (Y x) -
              connVariation h x (leviCivitaConnection I M X x (Y x)) (Z x) -
              connVariation h x (X x) (leviCivitaConnection I M Z x (Y x))))
          w) =
      (1 / 2 : ℝ) *
        ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) (Z x) (Y x) w +
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (Y x) w (X x) (Z x) -
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) w (Y x) (Z x) -
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (Y x) (Z x) (X x) w) +
        (1 / 2 : ℝ) * h x ((leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x)) w -
        (1 / 2 : ℝ) *
          h x (Z x) ((leviCivitaConnection I M).curvatureTensor x (X x) (Y x) w) := by
    rw [hRt, hgt]
    rw [inner_sub_left]
    linarith
  rw [← hval]
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, add_apply] using hprod

/-- **Besse Variation Formula 3 (Lichnerowicz first variation of Ricci curvature)**:
`2 (∂_τ Ric^τ)(v, w) = -(Δ h)(v, w) - Hess(tr_g h)(v, w) + ∑_i ((∇² h)(v, b_i)(w, b_i) +`
`(∇² h)(w, b_i)(v, b_i)) + ∑_j (Ric(v, b_j) h(w, b_j) + Ric(w, b_j) h(v, b_j))`
`- 2 ∑_{i,j} Rm(b_i, v, w, b_j) h(b_i, b_j)`. -/
theorem hasDerivAt_ricci_variation {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w)
      (-(1 / 2 : ℝ) * bilinTensorLaplacian I M h x v w -
        (1 / 2 : ℝ) * hessian I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x v w +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x v (b i) w (b i) +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x w (b i) v (b i) +
        (1 / 2 : ℝ) * ∑ j,
          ((leviCivitaConnection I M).ricciTensor x v (b j) * h x w (b j) +
            (leviCivitaConnection I M).ricciTensor x w (b j) * h x v (b j)) -
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          h x (b i) (b j)) t :=
  hasDerivAt_ricciTensor_family hU hg ht hgt hh hderiv x b v w

/-- **Besse Variation Formula 4 (First variation of scalar curvature)**:
`∂_τ Scal(g(τ)) = -Δ(tr_g h) + ∑_{i,j} (∇² h)(b_i, b_j)(b_i, b_j) - ⟪Ric, h⟫`. -/
theorem hasDerivAt_scalarCurvature_variation {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun r ↦ metricScalarCurvature (g r) x)
      (-laplaceBeltrami I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x +
        ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) -
        bilinTensorInner I M (ricciTensorCLM I M x) (h x)) t :=
  hasDerivAt_scalarCurvature_family hU hg ht hgt hh hderiv x b

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Besse Variation Formula 5 (First variation of Riemannian volume integral)**:
`∂_τ ∫_M F(τ, x) dμ_{g(τ)} = ∫_M (∂_τ F + (1/2) F tr_g h) dμ_{g(t)}`. -/
theorem hasDerivAt_volume_variation [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ))
    {F_t : M → ℝ} (hderiv_F : ∀ y : M, HasDerivAt (fun τ ↦ F τ y) (F_t y) t) :
    HasDerivAt (fun τ ↦ ∫ x, F τ x ∂metricRiemannianVolume I M (g τ))
      (∫ x, (F_t x + (1 / 2 : ℝ) * F t x *
        TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h x)))
        ∂metricRiemannianVolume I M (g t)) t := by
  refine (hasDerivAt_integral_metricFamily hU hg ht hderiv_g hF hderiv_F).congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  congr 1
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b, TauCeti.bilinFormTrace_eq_sum _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv := ((g t).toNondegenerateMetric.isInvertible x).self_apply_inverse (h x (b i))
  have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i)) hinv
  change inner ℝ (b i) (((g t).toNondegenerateMetric x).inverse (h x (b i))) = h x (b i) (b i)
  rw [real_inner_comm, ← hgt x _ (b i), ← (g t).toNondegenerateMetric_apply]
  exact happ

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Helper: intrinsic identity `(Hess_g f)_x(u, v) = u(df(Y)) - df(∇^g_u Y)` for any `C²`
function `f` and smooth vector field `Y` with `Y x = v`, independent of the installed metric. -/
private theorem hessian_withMetric_eq_mvfderiv_sub
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    (u : TangentSpace I x) {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
       Bundle.instIsContMDiffRiemannianBundle g₀
     hessian I f x u (Y x)) =
      mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x u -
        mvfderiv I f x (g₀.toNondegenerateMetric.leviCivitaConnection Y x u) := by
  dsimp only
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  have hhess := hessian_apply_eq_mvfderiv_sub x ((hf x).of_le (m := 2) (by simp)) X Y
    ((hY x).mdifferentiableAt (by simp))
  have hconn : leviCivitaConnection I M Y x (X x) =
      g₀.toNondegenerateMetric.leviCivitaConnection Y x (X x) :=
    (g₀.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ g₀.toNondegenerateMetric_apply z a b)
      ((hY x).mdifferentiableAt (by simp)) (X x)).symm
  rw [hhess, hconn]

/-- **Besse Variation Formula 6 (First variation of the Hessian)**:
along a smooth family of metrics `g` with `∂_τ g = h` and a jointly smooth scalar family `Φ`
with `∂_τ Φ = Φ_t`,
`∂_τ (Hess_{g(τ)} Φ(τ))_x(u, v) = (Hess_{g(t)} Φ_t)_x(u, v) - dΦ(t)_x(connVariation h x u v)`. -/
theorem hasDerivAt_hessian_variation
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {Φ : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ))
    {Φ_t : M → ℝ} (hderiv_Φ : ∀ y : M, HasDerivAt (fun r ↦ Φ r y) (Φ_t y) t)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g r).toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
          Bundle.instIsContMDiffRiemannianBundle (g r)
        hessian I (Φ r) x u v)
      (hessian I Φ_t x u v - mvfderiv I (Φ t) x (connVariation h x u v)) t := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hΦ_slice (r : ℝ) (hr : r ∈ U) : ContMDiff I 𝓘(ℝ) ∞ (Φ r) :=
    contMDiffOn_univ.mp (hΦ.comp ((contMDiff_const (c := r)).prodMk contMDiff_id).contMDiffOn
      fun y _ ↦ ⟨hr, mem_univ y⟩)
  have hΦt_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ_t := by
    have hP : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ mvfderiv (𝓘(ℝ).prod I) (uncurry Φ) q ((1 : ℝ), (0 : E)))
        (U ×ˢ Set.univ) := by
      intro q hq
      have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent ∞
          (fun r : ℝ ↦ (⟨r, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) q.1 :=
        (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) q.1
      have h0 : ContMDiffAt I I.tangent ∞
          (fun y : M ↦ TotalSpace.mk' E (E := TangentSpace I) y (0 : E)) q.2 :=
        contMDiff_zeroSection (𝕜 := ℝ) (F := E) (E := TangentSpace I) (n := ∞) q.2
      have hsym := contMDiff_equivTangentBundleProd_symm
        (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M) (n := ∞) (⟨q.1, (1 : ℝ)⟩, ⟨q.2, (0 : E)⟩)
      exact (((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)).contMDiffAt_mvfderiv_apply
        (m := ∞) (by simp)).comp q
        (hsym.comp q ((h1.comp q contMDiffAt_fst).prodMk
          (h0.comp q contMDiffAt_snd)))).contMDiffWithinAt
    have hPt : ContMDiff I 𝓘(ℝ) ∞
        (fun y : M ↦ mvfderiv (𝓘(ℝ).prod I) (uncurry Φ) (t, y) ((1 : ℝ), (0 : E))) :=
      contMDiffOn_univ.mp (hP.comp ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn
        fun y _ ↦ ⟨ht, mem_univ y⟩)
    refine hPt.congr fun y ↦ ?_
    have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, y)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : E))) := by
      refine ((hasMFDerivAt_id (I := 𝓘(ℝ)) t).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ)) y t)).congr_mfderiv ?_
      apply ContinuousLinearMap.ext_ring
      change ((1 : ℝ), (0 : E)) = (1 : ℝ) • ((1 : ℝ), (0 : E)); rw [one_smul]
    exact (hderiv_Φ y).unique (hasDerivAt_comp_curve
      ((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).mdifferentiableAt
        (by simp)) hpair)
  let ψ : ℝ → M → ℝ := fun r y ↦ mvfderiv I (Φ r) y (Y y)
  have hψ_smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry ψ) (U ×ˢ Set.univ) := by
    intro q hq
    let sec : ℝ × M → TangentBundle (𝓘(ℝ).prod I) (ℝ × M) :=
      fun p ↦ TotalSpace.mk' (ℝ × E) p ((0 : ℝ), Y p.2)
    have hsec : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ sec q := by
      have h0 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent ∞
          (fun r : ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) r (0 : ℝ)) q.1 :=
        contMDiff_zeroSection (𝕜 := ℝ) (F := ℝ) (E := TangentSpace 𝓘(ℝ)) (n := ∞) q.1
      have hsym := contMDiff_equivTangentBundleProd_symm
        (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M) (n := ∞) (⟨q.1, (0 : ℝ)⟩, ⟨q.2, Y q.2⟩)
      exact hsym.comp q ((h0.comp q contMDiffAt_fst).prodMk ((hY q.2).comp q contMDiffAt_snd))
    have hΦ_nhds := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      ((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)).of_le (by simp))
    have hmv : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M ↦ mvfderiv (𝓘(ℝ).prod I) (uncurry Φ) p ((0 : ℝ), Y p.2))
        (U ×ˢ Set.univ) q :=
      (((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)).contMDiffAt_mvfderiv_apply
        (m := ∞) (by simp)).comp q hsec).contMDiffWithinAt
    refine hmv.congr_of_eventuallyEq (nhdsWithin_le_nhds ?_) ?_
    · filter_upwards [hΦ_nhds] with p hp
      have hcomp := mfderiv_comp p.2 (hp.mdifferentiableAt one_ne_zero)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have happ := congrArg (fun L : TangentSpace I p.2 →L[ℝ] ℝ ↦ L (Y p.2)) hcomp
      have hpair : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (p.1, y)) p.2 (Y p.2) =
          ((0 : ℝ), Y p.2) := by
        have h12 : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (p.1, y)) p.2 =
            (0 : TangentSpace I p.2 →L[ℝ] TangentSpace 𝓘(ℝ) p.1).prod
              (ContinuousLinearMap.id ℝ (TangentSpace I p.2)) :=
          ((hasMFDerivAt_const (I := I) p.1 p.2).prodMk (hasMFDerivAt_id p.2)).mfderiv
        rw [h12]; rfl
      change mvfderiv I (Φ p.1) p.2 (Y p.2) =
        mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (uncurry Φ) p
          ((mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (p.1, y)) p.2) (Y p.2)) at happ
      rw [hpair] at happ; exact happ
    · have hcomp := mfderiv_comp q.2
        ((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)).mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have happ := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L (Y q.2)) hcomp
      have hpair : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 (Y q.2) =
          ((0 : ℝ), Y q.2) := by
        have h12 : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 =
            (0 : TangentSpace I q.2 →L[ℝ] TangentSpace 𝓘(ℝ) q.1).prod
              (ContinuousLinearMap.id ℝ (TangentSpace I q.2)) :=
          ((hasMFDerivAt_const (I := I) q.1 q.2).prodMk (hasMFDerivAt_id q.2)).mfderiv
        rw [h12]; rfl
      change mvfderiv I (Φ q.1) q.2 (Y q.2) =
        mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (uncurry Φ) q
          ((mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2) (Y q.2)) at happ
      rw [hpair] at happ; exact happ
  have hψ_deriv_y (y : M) : HasDerivAt (fun r ↦ ψ r y) (mvfderiv I Φ_t y (Y y)) t := by
    have hd := hasDerivAt_mvfderiv_apply
      ((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).of_le (by simp)) (Y y)
    have heq_fn : (fun z ↦ deriv (fun r ↦ Φ r z) t) = Φ_t :=
      funext fun z ↦ (hderiv_Φ z).deriv
    rwa [heq_fn] at hd
  have hd1 : HasDerivAt (fun r ↦ mvfderiv I (ψ r) x u)
      (mvfderiv I (fun y ↦ mvfderiv I Φ_t y (Y y)) x u) t := by
    have hd := hasDerivAt_mvfderiv_apply
      ((hψ_smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)) u
    have heq_fn : (fun y ↦ deriv (fun r ↦ ψ r y) t) =
        fun y ↦ mvfderiv I Φ_t y (Y y) :=
      funext fun y ↦ (hψ_deriv_y y).deriv
    rwa [heq_fn] at hd
  have hdL : HasDerivAt (fun r ↦ mvfderiv I (Φ r) x) (mvfderiv I Φ_t x) t := by
    refine hasDerivAt_clm_apply.mpr fun w ↦ ?_
    have hd := hasDerivAt_mvfderiv_apply
      ((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)) w
    have heq_fn : (fun z ↦ deriv (fun r ↦ Φ r z) t) = Φ_t :=
      funext fun z ↦ (hderiv_Φ z).deriv
    rwa [heq_fn] at hd
  have hdConn := hasDerivAt_leviCivitaConnection_apply_family hU hg ht hgt hh hderiv_g
    ((hY x).mdifferentiableAt (by simp)) u
  have hd2 := hdL.clm_apply hdConn
  have hconn_t : (g t).toNondegenerateMetric.leviCivitaConnection Y x u =
      leviCivitaConnection I M Y x u :=
    (g t).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ ((g t).toNondegenerateMetric_apply z a b).trans (hgt z a b))
      ((hY x).mdifferentiableAt (by simp)) u
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  have hhess_Φt := hessian_apply_eq_mvfderiv_sub x ((hΦt_smooth x).of_le (m := 2) (by simp)) X Y
    ((hY x).mdifferentiableAt (by simp))
  have hval : mvfderiv I (fun y ↦ mvfderiv I Φ_t y (Y y)) x (X x) -
      (mvfderiv I Φ_t x ((g t).toNondegenerateMetric.leviCivitaConnection Y x (X x)) +
        mvfderiv I (Φ t) x (connVariation h x (X x) (Y x))) =
      hessian I Φ_t x (X x) (Y x) - mvfderiv I (Φ t) x (connVariation h x (X x) (Y x)) := by
    rw [hconn_t, hhess_Φt]; ring
  rw [← hval]
  refine (hd1.sub hd2).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds ht] with r hr
  have heq := (hessian_withMetric_eq_mvfderiv_sub (g r) (hΦ_slice r hr) x (X x) hY).symm
  dsimp only [Pi.sub_apply] at heq ⊢
  exact heq.symm

omit [T2Space M] in
/-- Helper: trace of `dΦ_x ∘ connVariation h x` equals
`tensorDivergence I h x (mgradient I Φ x) - (1/2) * d(tr_g h)_x (mgradient I Φ x)`. -/
private theorem sum_mvfderiv_connVariation_eq_sub
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (Φ : M → ℝ) {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, mvfderiv I Φ x (connVariation h x (b i) (b i)) =
      tensorDivergence I h x (mgradient I Φ x) -
        (1 / 2 : ℝ) * mvfderiv I
          (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
          x (mgradient I Φ x) := by
  have htr_grad :
      mvfderiv I (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
        x (mgradient I Φ x) =
      ∑ i, bilinTensorConn I M h x (mgradient I Φ x) (b i) (b i) := by
    have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have htr := hmc.mvfderiv_bilinFormTrace
      (fun _ _ hσ hτ ↦ by
        have hd := ((hh x).mdifferentiableAt (by simp)).clm_bundle_apply₂
          (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hσ hτ
        rw [mdifferentiableAt_totalSpace] at hd; exact hd.2) b (mgradient I Φ x)
    rw [htr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := bilinTensorConn_apply I M ((hh x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E (b i)) (mgradient I Φ x)
    have h2 := (leviCivitaConnection I M).derivBilinearTensor_apply
      (fun _ _ hσ hτ ↦ by
        have hd := ((hh x).mdifferentiableAt (by simp)).clm_bundle_apply₂
          (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hσ hτ
        rw [mdifferentiableAt_totalSpace] at hd; exact hd.2)
      (mdifferentiableAt_extend I E (b i)) (mdifferentiableAt_extend I E (b i)) (mgradient I Φ x)
    simp only [extend_apply_self] at h1 h2
    rw [h1, h2]
  rw [tensorDivergence_eq_sum I h x b, htr_grad, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_mgradient, real_inner_comm]
  have h2 := two_mul_inner_connVariation h x (b i) (b i) (mgradient I Φ x)
  linarith

/-- **Besse Variation Formula 7 (First variation of the Laplace–Beltrami operator)**:
along a smooth family of metrics `g` with `∂_τ g = h` and a jointly smooth scalar family `Φ`
with `∂_τ Φ = Φ_t`,
`∂_τ (Δ_{g(τ)} Φ(τ))_x = (Δ_{g(t)} Φ_t)_x - bilinHessianInner I h (Φ t) x`
`- (tensorDivergence I h x (mgradient I (Φ t) x) - (1/2) * d(tr_g h)_x (mgradient I (Φ t) x))`. -/
theorem hasDerivAt_laplaceBeltrami_variation {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {Φ : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ))
    {Φ_t : M → ℝ} (hderiv_Φ : ∀ y : M, HasDerivAt (fun r ↦ Φ r y) (Φ_t y) t)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        laplaceBeltrami I (Φ r) x)
      (laplaceBeltrami I Φ_t x - bilinHessianInner I h (Φ t) x -
        (tensorDivergence I h x (mgradient I (Φ t) x) -
          (1 / 2 : ℝ) * mvfderiv I
            (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
            x (mgradient I (Φ t) x))) t := by
  have hsymm (y : M) (a c : TangentSpace I y) : h y a c = h y c a :=
    (hderiv_g y a c).unique ((hderiv_g y c a).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        dsimp only
        rw [← (g r).toNondegenerateMetric_apply, (g r).toNondegenerateMetric.apply_comm,
          (g r).toNondegenerateMetric_apply]))
  set G : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun r ↦ (g r).toNondegenerateMetric x
  set H : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun r ↦
    let _ := RiemannianBundle.mk (g r).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
    hessianCLM I (Φ r) x
  have hG_deriv : HasDerivAt G (h x) t :=
    hasDerivAt_clm_apply₂.mpr fun a c ↦ (hderiv_g x a c).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply x a c)
  have hH_pt (v w : TangentSpace I x) :
      HasDerivAt (fun r ↦ H r v w)
        (hessian I Φ_t x v w - mvfderiv I (Φ t) x (connVariation h x v w)) t := by
    dsimp only [H]
    simp only [hessianCLM_apply]
    exact hasDerivAt_hessian_variation hU hg ht hgt hh hderiv_g hΦ hderiv_Φ x v w
  have hH_diff : DifferentiableAt ℝ H t :=
    differentiableAt_clm_apply₂.mpr fun v w ↦ (hH_pt v w).differentiableAt
  have hterm (i : ι) :
      HasDerivAt (fun r ↦ inner ℝ (b i) (((g r).toNondegenerateMetric x).inverse (H r (b i))))
        (hessian I Φ_t x (b i) (b i) - mvfderiv I (Φ t) x (connVariation h x (b i) (b i)) -
          ∑ j, hessian I (Φ t) x (b i) (b j) * h x (b i) (b j)) t := by
    set u : ℝ → TangentSpace I x := fun r ↦ (G r).inverse (H r (b i))
    have hu_diff : DifferentiableAt ℝ u t :=
      (DifferentiableAt.clm_inverse_of_completeSpace hG_deriv.differentiableAt
        ((g t).toNondegenerateMetric.isInvertible x)).clm_apply
        (hH_diff.clm_apply (differentiableAt_const (b i)))
    have hGu_eq (r : ℝ) : G r (u r) (b i) = H r (b i) (b i) := by
      have hinv := ((g r).toNondegenerateMetric.isInvertible x).self_apply_inverse (H r (b i))
      exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i)) hinv
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp_hasDerivAt t
      (hG_deriv.clm_apply hu_diff.hasDerivAt)
    have heq1 : deriv (fun r ↦ G r (u r) (b i)) t = h x (u t) (b i) + G t (deriv u t) (b i) := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, add_apply] using h1.deriv
    have heq2 := ((hH_pt (b i) (b i)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hGu_eq r)).deriv
    have heq_deriv := heq1.symm.trans heq2
    have hHt_eq : H t = hessianCLM I (Φ t) x := by
      ext v w
      dsimp only [H]
      rw [hessianCLM_apply, hessianCLM_apply]
      have hΦ_t : ContMDiff I 𝓘(ℝ) ∞ (Φ t) :=
        contMDiffOn_univ.mp (hΦ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn
          fun y _ ↦ ⟨ht, mem_univ y⟩)
      obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
      have h1' := hessian_withMetric_eq_mvfderiv_sub (g t) hΦ_t x v hY
      obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      have h2' := hessian_apply_eq_mvfderiv_sub x ((hΦ_t x).of_le (m := 2) (by simp)) X Y
        ((hY x).mdifferentiableAt (by simp))
      have hconn : (g t).toNondegenerateMetric.leviCivitaConnection Y x (X x) =
          leviCivitaConnection I M Y x (X x) :=
        (g t).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
          (fun z a c ↦ ((g t).toNondegenerateMetric_apply z a c).trans (hgt z a c))
          ((hY x).mdifferentiableAt (by simp)) (X x)
      rw [h1', h2', hconn]
    have hut : u t = ∑ j, hessian I (Φ t) x (b i) (b j) • b j := by
      conv_lhs => rw [← b.sum_repr' (u t)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinv := ((g t).toNondegenerateMetric.isInvertible x).self_apply_inverse (H t (b i))
      have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b j)) hinv
      have hgt_u : inner ℝ (b j) (u t) = G t (u t) (b j) := by
        rw [real_inner_comm _ (b j), ← hgt x (u t) (b j), ← (g t).toNondegenerateMetric_apply]
      rw [hgt_u, happ, hHt_eq, hessianCLM_apply]
    have hhu : h x (u t) (b i) = ∑ j, hessian I (Φ t) x (b i) (b j) * h x (b i) (b j) := by
      rw [hut, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hsymm x (b j) (b i)]
    have hGt_du : G t (deriv u t) (b i) = inner ℝ (b i) (deriv u t) := by
      rw [real_inner_comm _ (b i), ← hgt x (deriv u t) (b i),
        ← (g t).toNondegenerateMetric_apply]
    have hinner_deriv :
        HasDerivAt (fun r ↦ inner ℝ (b i) (u r)) (inner ℝ (b i) (deriv u t)) t :=
      (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t hu_diff.hasDerivAt
    have hval : inner ℝ (b i) (deriv u t) =
        hessian I Φ_t x (b i) (b i) - mvfderiv I (Φ t) x (connVariation h x (b i) (b i)) -
          ∑ j, hessian I (Φ t) x (b i) (b j) * h x (b i) (b j) := by
      rw [hhu, hGt_du] at heq_deriv
      linarith
    rw [← hval]
    exact hinner_deriv
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hcongr :
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        laplaceBeltrami I (Φ r) x) =
      fun r ↦ ∑ i, inner ℝ (b i) (((g r).toNondegenerateMetric x).inverse (H r (b i))) := by
    funext r
    dsimp only [H]
    set L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      ((g r).toNondegenerateMetric x).inverse.toLinearMap.comp
        ((let _ := RiemannianBundle.mk (g r).toRiemannianMetric
          let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
          hessianCLM I (Φ r) x).toLinearMap)
    have htr_outer : ∑ i, inner ℝ (b i) (((g r).toNondegenerateMetric x).inverse
        ((let _ := RiemannianBundle.mk (g r).toRiemannianMetric
          let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
          hessianCLM I (Φ r) x) (b i))) = LinearMap.trace ℝ (TangentSpace I x) L :=
      (LinearMap.trace_eq_sum_inner L b).symm
    rw [htr_outer]
    let _ := RiemannianBundle.mk (g r).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
    let br := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [laplaceBeltrami_eq_sum_hessian I (Φ r) x br, LinearMap.trace_eq_sum_inner L br]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv := ((g r).toNondegenerateMetric.isInvertible x).self_apply_inverse
      (hessianCLM I (Φ r) x (br i))
    have happ := congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ (br i)) hinv
    rw [(g r).toNondegenerateMetric_apply x] at happ
    change hessian I (Φ r) x (br i) (br i) =
      inner ℝ (br i) (((g r).toNondegenerateMetric x).inverse (hessianCLM I (Φ r) x (br i)))
    rw [← hessianCLM_apply, real_inner_comm]
    exact happ.symm
  rw [hcongr]
  have hbilin_eq :
      ∑ i, ∑ j, hessian I (Φ t) x (b i) (b j) * h x (b i) (b j) =
        bilinHessianInner I h (Φ t) x := by
    rw [bilinHessianInner_eq_sum I h (Φ t) x b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hval :
      (∑ i, (hessian I Φ_t x (b i) (b i) - mvfderiv I (Φ t) x (connVariation h x (b i) (b i)) -
        ∑ j, hessian I (Φ t) x (b i) (b j) * h x (b i) (b j))) =
      laplaceBeltrami I Φ_t x - bilinHessianInner I h (Φ t) x -
        (tensorDivergence I h x (mgradient I (Φ t) x) -
          (1 / 2 : ℝ) * mvfderiv I
            (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
            x (mgradient I (Φ t) x)) := by
    simp only [Finset.sum_sub_distrib]
    rw [← laplaceBeltrami_eq_sum_hessian I Φ_t x b,
      sum_mvfderiv_connVariation_eq_sub hh (Φ t) x b, hbilin_eq]
    ring
  rw [← hval]
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp)

/-- **Besse Variation Formula 7 (Time-independent `Φ`)**: when `Φ : M → ℝ` does not depend on
time (`∂_τ Φ = 0`), `Δ(∂_τ Φ) = 0`, matching Section 4 item 7 verbatim. -/
theorem hasDerivAt_laplaceBeltrami_const_fun {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt
      (fun r ↦
        let _ := RiemannianBundle.mk (g r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
        laplaceBeltrami I Φ x)
      (-bilinHessianInner I h Φ x -
        (tensorDivergence I h x (mgradient I Φ x) -
          (1 / 2 : ℝ) * mvfderiv I
            (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
            x (mgradient I Φ x))) t := by
  have hv := hasDerivAt_laplaceBeltrami_variation hU hg ht hgt hh hderiv_g
    (Φ := fun _ ↦ Φ) (hΦ.comp contMDiff_snd).contMDiffOn
    (Φ_t := (0 : M → ℝ)) (fun y ↦ hasDerivAt_const t (Φ y)) x b
  rw [laplaceBeltrami_zero, zero_sub] at hv
  exact hv

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Variation of the squared gradient norm** along a smooth family of metrics `g` with
`∂_τ g = h` and a jointly smooth scalar family `Φ` with `∂_τ Φ = Φ_t`:
`∂_τ ‖∇_{g(τ)} Φ(τ)‖_{g(τ)}² = 2 ⟪∇(Φ_t), ∇Φ⟫ - h(∇Φ, ∇Φ)`. -/
theorem hasDerivAt_gradNormSq_variation
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hderiv_g : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {Φ : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ))
    {Φ_t : M → ℝ} (hderiv_Φ : ∀ y : M, HasDerivAt (fun r ↦ Φ r y) (Φ_t y) t)
    (x : M) :
    HasDerivAt (fun r ↦ metricGradNormSq (g r) (Φ r) x)
      (2 * inner ℝ (mgradient I Φ_t x) (mgradient I (Φ t) x) -
        h x (mgradient I (Φ t) x) (mgradient I (Φ t) x)) t := by
  set G : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun r ↦ (g r).toNondegenerateMetric x
  set α : ℝ → TangentSpace I x →L[ℝ] ℝ := fun r ↦ mvfderiv I (Φ r) x
  set u : ℝ → TangentSpace I x := fun r ↦ (G r).inverse (α r)
  have hG_deriv : HasDerivAt G (h x) t :=
    hasDerivAt_clm_apply₂.mpr fun a c ↦ (hderiv_g x a c).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply x a c)
  have hα_deriv : HasDerivAt α (mvfderiv I Φ_t x) t := by
    refine hasDerivAt_clm_apply.mpr fun v ↦ ?_
    have hd := hasDerivAt_mvfderiv_apply
      ((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)) v
    have heq_fn : (fun z ↦ deriv (fun r ↦ Φ r z) t) = Φ_t :=
      funext fun z ↦ (hderiv_Φ z).deriv
    rwa [heq_fn] at hd
  let _ : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hG_inv : DifferentiableAt ℝ (fun r ↦ (G r).inverse) t :=
    hG_deriv.differentiableAt.clm_inverse_of_completeSpace
      ((g t).toNondegenerateMetric.isInvertible x)
  have hu_diff : DifferentiableAt ℝ u t := hG_inv.clm_apply hα_deriv.differentiableAt
  have hut_eq : u t = mgradient I (Φ t) x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      (((g t).toNondegenerateMetric.isInvertible x).self_apply_inverse (α t))
    have h1 : inner ℝ (u t) v = α t v := by
      change (g t).toNondegenerateMetric x (u t) v = _ at hinv
      rwa [(g t).toNondegenerateMetric_apply, hgt] at hinv
    rw [h1]; dsimp only [α]; rw [inner_mgradient]
  have hd_Gu : HasDerivAt (fun r ↦ G r (u r) (u t))
      (h x (u t) (u t) + inner ℝ (deriv u t) (u t)) t := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (u t)).hasFDerivAt.comp_hasDerivAt t
      (hG_deriv.clm_apply hu_diff.hasDerivAt)).congr_deriv ?_
    simp only [ContinuousLinearMap.apply_apply, add_apply]
    dsimp only [G]; rw [(g t).toNondegenerateMetric_apply, hgt]
  have hdu_inner : inner ℝ (deriv u t) (u t) =
      mvfderiv I Φ_t x (u t) - h x (u t) (u t) := by
    have heq := hd_Gu.unique
      (((ContinuousLinearMap.apply ℝ ℝ (u t)).hasFDerivAt.comp_hasDerivAt t
        hα_deriv).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
        congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (u t))
          (((g r).toNondegenerateMetric.isInvertible x).self_apply_inverse (α r))))
    simp only [ContinuousLinearMap.apply_apply] at heq; linarith
  have hαt_du : α t (deriv u t) = inner ℝ (deriv u t) (u t) := by
    dsimp only [α]; rw [← inner_mgradient, ← hut_eq, real_inner_comm]
  have hval : mvfderiv I Φ_t x (u t) + α t (deriv u t) =
      2 * inner ℝ (mgradient I Φ_t x) (mgradient I (Φ t) x) -
        h x (mgradient I (Φ t) x) (mgradient I (Φ t) x) := by
    rw [hαt_du, hdu_inner, hut_eq, inner_mgradient]
    ring
  rw [← hval]
  refine ((hα_deriv.clm_apply hu_diff.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ ?_)).congr_deriv rfl
  let _ := RiemannianBundle.mk (g r).toRiemannianMetric
  let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
  rw [metricGradNormSq_eq_norm_sq (g r) (fun _ _ _ ↦ rfl), ← real_inner_self_eq_norm_sq,
    inner_mgradient]
  congr 1
  refine ext_inner_right ℝ fun v ↦ ?_
  have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
    (((g r).toNondegenerateMetric.isInvertible x).self_apply_inverse (α r))
  change (g r).toNondegenerateMetric x (u r) v = α r v at hinv
  dsimp only [α] at hinv
  rw [← inner_mgradient] at hinv
  rw [← hinv, (g r).toNondegenerateMetric_apply]
  rfl

end BesseVariations

end Papers.arxiv_2411_03353
