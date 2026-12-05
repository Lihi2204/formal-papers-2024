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

public import Papers.arxiv_2411_03353.ExtendedRicciEvolution

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pointwise Evolution and Integration by Parts for the Extended Ricci Functional

This module establishes the scalar functional $F = -\Delta u + a u \log u + B S u$, its intrinsic
metric-indexed formulation (`metricLaplaceBeltrami`, `metricExtendedScalarCurvature`,
`metricFunctionalF`), joint $C^\infty$ regularity along smooth metric families, pointwise time
evolution under Bernard List's extended Ricci flow, and compact boundaryless integration-by-parts
identities used in Section 5, Theorems 2 and 3 of `arXiv:2411.03353`:

1. **Intrinsic metric operators & joint $C^\infty$ regularity**:
   - `functionalF`, `metricLaplaceBeltrami`, `metricExtendedScalarCurvature`, `metricFunctionalF`.
   - `contMDiffOn_metricLaplaceBeltrami_family`,
     `contMDiffOn_metricExtendedScalarCurvature_family`, and
     `contMDiffOn_metricFunctionalF_family`.
2. **Pointwise evolution of $F$** (`hasDerivAt_functionalF` and
   `hasDerivAt_functionalF_conjugate`):
   under $\partial_t g = -2S$, $\partial_t \Phi = \Delta\Phi$, and $\partial_t u = -F$,
   $$\partial_t F = \Delta F - 2\langle S, \mathrm{Hess}\,u\rangle
     + 2(\Delta\Phi)\langle\nabla\Phi, \nabla u\rangle - a F(\log u + 1)
     + B\bigl((\partial_t S)u - S F\bigr).$$
3. **Integration by parts on compact boundaryless manifolds**:
   - `integral_pow_mul_laplaceBeltrami`:
     $\int_M F^{k+1} \Delta F \, d\mu = -(k + 1) \int_M F^k \|\nabla F\|^2 \, d\mu$.
   - `integral_pow_mul_bilinHessianInner`:
     $\int_M F^{k+1} \langle S, \mathrm{Hess}\,u\rangle \, d\mu =
     -(k + 1)\int_M F^k S(\nabla F, \nabla u) \, d\mu
     - \int_M F^{k+1}(\mathrm{div}\,S)(\nabla u) \, d\mu$.
   - `integral_pow_mul_bilinHessianInner_extendedRicci`: combining with List's Bianchi identity
     $\mathrm{div}\,S = \frac{1}{2} dS - (\Delta\Phi) d\Phi$ cancels
     $+2(\Delta\Phi)\langle\nabla\Phi, \nabla u\rangle$ identically.

## Main declarations

- `Papers.arxiv_2411_03353.functionalF`,
  `Papers.arxiv_2411_03353.metricLaplaceBeltrami`,
  `Papers.arxiv_2411_03353.metricExtendedScalarCurvature`,
  `Papers.arxiv_2411_03353.metricFunctionalF`
- `Papers.arxiv_2411_03353.contMDiffOn_metricLaplaceBeltrami_family`,
  `Papers.arxiv_2411_03353.contMDiffOn_metricExtendedScalarCurvature_family`,
  `Papers.arxiv_2411_03353.contMDiffOn_metricFunctionalF_family`
- `Papers.arxiv_2411_03353.hasDerivAt_functionalF`,
  `Papers.arxiv_2411_03353.hasDerivAt_functionalF_conjugate`
- `Papers.arxiv_2411_03353.integral_pow_mul_laplaceBeltrami`,
  `Papers.arxiv_2411_03353.integral_pow_mul_bilinHessianInner`,
  `Papers.arxiv_2411_03353.integral_pow_mul_bilinHessianInner_extendedRicci`

## Source correspondence

- `main.tex` (`arXiv:2411.03353`), Section 5, lines 365–485 and
  521–672: definition of $F$, pointwise differentiation of $F$, and integration-by-parts steps.

## Formalization notes

- Pointwise differentiation of $\Delta_{g(t)} u(t)$ (`main.tex` lines 392, 402, 424, 547, 556,
  598) and $\partial_t S$ (`main.tex` lines 414, 581, 587, 593) use the intrinsic tensorial
  formulas proved in `ExtendedRicciEvolution.lean`, with $u > 0$ stated explicitly for $\log u$.
  See `README.md#formalization-notes`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module
  Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2411_03353

/-! ### 1. Intrinsic Metric Operators, Joint Smoothness, and Pointwise Evolution of `F` -/

section PointwiseEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The scalar functional `F = -Δ u + a u log u + B S u` studied in Section 5 of
`arXiv:2411.03353`, where `S = R - ‖∇Φ‖²` is the extended scalar curvature. -/
def functionalF
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (a B : ℝ) (Φ u : M → ℝ) (x : M) : ℝ :=
  -laplaceBeltrami I u x + a * u x * Real.log (u x) + B * extendedScalarCurvature I Φ x * u x

/-- Unfolding lemma for `functionalF`. -/
@[simp, grind =]
theorem functionalF_def
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (a B : ℝ) (Φ u : M → ℝ) (x : M) :
    functionalF I a B Φ u x =
      -laplaceBeltrami I u x + a * u x * Real.log (u x) +
        B * extendedScalarCurvature I Φ x * u x := by
  rw [functionalF]

/-- Intrinsic Laplace–Beltrami operator `Δ_g u(x)` associated to an explicit smooth Riemannian
metric `g`. -/
def metricLaplaceBeltrami
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (x : M) : ℝ :=
  let _ := RiemannianBundle.mk g.toRiemannianMetric
  let _ := Bundle.instIsContMDiffRiemannianBundle g
  laplaceBeltrami I u x

omit [T2Space M] in
/-- Unfolding lemma for `metricLaplaceBeltrami`. -/
theorem metricLaplaceBeltrami_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (x : M) :
    metricLaplaceBeltrami I g u x =
      (let _ := RiemannianBundle.mk g.toRiemannianMetric
       let _ := Bundle.instIsContMDiffRiemannianBundle g
       laplaceBeltrami I u x) := by
  rw [metricLaplaceBeltrami]

/-- Intrinsic extended scalar curvature `S_g(Φ) = R_g - ‖∇_g Φ‖_g²` associated to an explicit
smooth Riemannian metric `g`. -/
def metricExtendedScalarCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : M → ℝ) (x : M) : ℝ :=
  let _ := RiemannianBundle.mk g.toRiemannianMetric
  let _ := Bundle.instIsContMDiffRiemannianBundle g
  extendedScalarCurvature I Φ x

/-- Unfolding lemma for `metricExtendedScalarCurvature`. -/
theorem metricExtendedScalarCurvature_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : M → ℝ) (x : M) :
    metricExtendedScalarCurvature I g Φ x =
      (let _ := RiemannianBundle.mk g.toRiemannianMetric
       let _ := Bundle.instIsContMDiffRiemannianBundle g
       extendedScalarCurvature I Φ x) := by
  rw [metricExtendedScalarCurvature]

/-- Intrinsic scalar functional `F_g = -Δ_g u + a u log u + B S_g(Φ) u` associated to an explicit
smooth Riemannian metric `g`. -/
def metricFunctionalF
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a B : ℝ) (Φ u : M → ℝ) (x : M) : ℝ :=
  -metricLaplaceBeltrami I g u x + a * u x * Real.log (u x) +
    B * metricExtendedScalarCurvature I g Φ x * u x

/-- Unfolding lemma for `metricFunctionalF`. -/
@[simp, grind =]
theorem metricFunctionalF_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a B : ℝ) (Φ u : M → ℝ) (x : M) :
    metricFunctionalF I g a B Φ u x =
      -metricLaplaceBeltrami I g u x + a * u x * Real.log (u x) +
        B * metricExtendedScalarCurvature I g Φ x * u x := by
  rw [metricFunctionalF]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Congruence helper identifying bundle-dependent expressions evaluated at `gt` with the
ambient `[RiemannianBundle]` instance when `gt.inner = inner ℝ`. -/
theorem let_bundle_congr_fn
    [instRB : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [instCB : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (gt : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hgt : ∀ y (v w : TangentSpace I y), gt.inner y v w = inner ℝ v w)
    {α : Sort*}
    (F : ∀ [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)], α) :
    (let _ := RiemannianBundle.mk gt.toRiemannianMetric
     let _ := Bundle.instIsContMDiffRiemannianBundle gt
     F) = F := by
  have hbund : RiemannianBundle.mk gt.toRiemannianMetric = instRB := by
    rcases instRB with ⟨⟨inn, _, _, _, _⟩⟩
    congr 1
    rcases hrm : gt.toRiemannianMetric with ⟨inn₀, _, _, _, _⟩
    congr 1
    funext z
    ext u v
    exact (congrArg (fun m ↦ m.inner z u v) hrm).symm.trans (hgt z u v)
  subst hbund
  have hinst : Bundle.instIsContMDiffRiemannianBundle gt = instCB := Subsingleton.elim _ _
  rw [hinst]

omit [T2Space M] in
/-- When `g` agrees with the installed `RiemannianBundle`, `metricLaplaceBeltrami I g` equals
`laplaceBeltrami I`. -/
theorem metricLaplaceBeltrami_eq_laplaceBeltrami
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w)
    (u : M → ℝ) (x : M) :
    metricLaplaceBeltrami I g u x = laplaceBeltrami I u x :=
  let_bundle_congr_fn I g hg fun [RiemannianBundle _]
    [IsContMDiffRiemannianBundle I ∞ E _] ↦ laplaceBeltrami I u x

/-- When `g` agrees with the installed `RiemannianBundle`, `metricExtendedScalarCurvature I g`
equals `extendedScalarCurvature I`. -/
theorem metricExtendedScalarCurvature_eq_extendedScalarCurvature
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w)
    (Φ : M → ℝ) (x : M) :
    metricExtendedScalarCurvature I g Φ x = extendedScalarCurvature I Φ x :=
  let_bundle_congr_fn I g hg fun [RiemannianBundle _]
    [IsContMDiffRiemannianBundle I ∞ E _] ↦ extendedScalarCurvature I Φ x

/-- Intrinsic decomposition `metricExtendedScalarCurvature I g Φ x = metricScalarCurvature g x -
metricGradNormSq g Φ x`. -/
theorem metricExtendedScalarCurvature_eq_sub
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : M → ℝ) (x : M) :
    metricExtendedScalarCurvature I g Φ x =
      metricScalarCurvature g x - metricGradNormSq g Φ x := by
  rw [metricExtendedScalarCurvature_def]
  let _ := RiemannianBundle.mk g.toRiemannianMetric
  let _ := Bundle.instIsContMDiffRiemannianBundle g
  rw [extendedScalarCurvature_def, metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl),
    metricGradNormSq_eq_norm_sq g (fun _ _ _ ↦ rfl)]

/-- When `g` agrees with the installed `RiemannianBundle`, `metricFunctionalF I g` equals
`functionalF I`. -/
theorem metricFunctionalF_eq_functionalF
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w)
    (a B : ℝ) (Φ u : M → ℝ) (x : M) :
    metricFunctionalF I g a B Φ u x = functionalF I a B Φ u x := by
  rw [metricFunctionalF_def, functionalF_def, metricLaplaceBeltrami_eq_laplaceBeltrami I g hg,
    metricExtendedScalarCurvature_eq_extendedScalarCurvature I g hg]

/-- Smoothness of `functionalF I a B Φ u` when `Φ` and `u` are smooth and `u > 0`. -/
theorem contMDiff_functionalF
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {a B : ℝ} {Φ u : M → ℝ}
    (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x : M, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (functionalF I a B Φ u) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hlap : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl (hu.of_le (by simp))
  have hlog : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.log (u y)) := fun x ↦
    (Real.contDiffAt_log.mpr (hu_pos x).ne').contMDiffAt.comp x (hu x)
  have hS : ContMDiff I 𝓘(ℝ) ∞ (extendedScalarCurvature I Φ) :=
    contMDiff_extendedScalarCurvature I hΦ
  exact hlap.neg.add ((contMDiff_const.mul hu).mul hlog) |>.add
    ((contMDiff_const.mul hS).mul hu)

private theorem exists_local_frame_around (x : M) :
    let e := trivializationAt E (TangentSpace I) x
    ∃ (V' : Set M) (_ : IsOpen V') (_ : x ∈ V') (_ : V' ⊆ e.baseSet)
      (s : Fin (finrank ℝ E) → Π y : M, TangentSpace I y) (_ : ∀ i, CMDiff ∞ (T% (s i))),
      ∀ y ∈ V', ∀ i, s i y = e.localFrame (finBasis ℝ E) i y := by
  let e := trivializationAt E (TangentSpace I) x
  obtain ⟨s, hs_sm, hs_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (finBasis ℝ E)
      (mem_baseSet_trivializationAt _ _ x)
  obtain ⟨V, hVs, hV_open, hxV⟩ := eventually_nhds_iff.mp (Filter.eventually_all.mpr hs_eq)
  exact ⟨V ∩ e.baseSet, hV_open.inter e.open_baseSet, ⟨hxV, mem_baseSet_trivializationAt _ _ x⟩,
    inter_subset_right, s, hs_sm, fun y hy i ↦ hVs y hy.1 i⟩

omit [T2Space M] in
private theorem basisAt_repr_coord {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (i : Fin (finrank ℝ E)) (v : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) x
    let b := finBasis ℝ E
    (e.basisAt b hy).repr v i = (b.coord i).toContinuousLinearMap (e ⟨y, v⟩).2 := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  change ((b.map (e.linearEquivAt ℝ y hy).symm).repr v) i = b.repr (e ⟨y, v⟩).2 i
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_spatial_mvfderiv
    {f : ℝ × M → ℝ} {X : Π y : M, TangentSpace I y} {t : ℝ} {x : M}
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (t, x)) (hX : CMDiff ∞ (T% X)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ mvfderiv I (fun y ↦ f (q.1, y)) q.2 (X q.2)) (t, x) := by
  let sec : ℝ × M → TangentBundle (𝓘(ℝ).prod I) (ℝ × M) :=
    fun q ↦ TotalSpace.mk' (ℝ × E) q ((0 : ℝ), X q.2)
  have hsec : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ sec (t, x) := by
    have h0 := contMDiff_zeroSection (𝕜 := ℝ) (F := ℝ) (E := TangentSpace 𝓘(ℝ)) (IB := 𝓘(ℝ))
      (B := ℝ) (n := ∞) t
    have hsym := contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M) (n := ∞) (⟨t, (0 : ℝ)⟩, ⟨x, X x⟩)
    exact hsym.comp (t, x)
      ((h0.comp (t, x) contMDiffAt_fst).prodMk ((hX x).comp (t, x) contMDiffAt_snd))
  refine ((hf.contMDiffAt_mvfderiv_apply (m := ∞) (by simp)).comp (t, x) hsec
    |>.congr_of_eventuallyEq ?_)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hf.of_le (by simp))]
    with q hfq
  have happ := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L (X q.2))
    (mfderiv_comp q.2 (hfq.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  have hpair : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 (X q.2) = ((0 : ℝ), X q.2) := by
    have h12 : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 =
        (0 : TangentSpace I q.2 →L[ℝ] TangentSpace 𝓘(ℝ) q.1).prod
          (ContinuousLinearMap.id ℝ (TangentSpace I q.2)) :=
      ((hasMFDerivAt_const (I := I) q.1 q.2).prodMk (hasMFDerivAt_id q.2)).mfderiv
    rw [h12]; rfl
  change mfderiv I 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 (X q.2) =
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f q
      ((mfderiv I (𝓘(ℝ).prod I) (fun y ↦ (q.1, y)) q.2) (X q.2)) at happ
  rw [hpair] at happ
  exact (mvfderiv_apply_eq_mfderiv_apply (I := I) (f := fun y ↦ f (q.1, y)) (x := q.2)
    (v := X q.2)).trans ((show (mfderiv I 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 (X q.2) : ℝ) =
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f q ((0 : ℝ), X q.2) : ℝ) from happ).trans
    (mvfderiv_apply_eq_mfderiv_apply (I := 𝓘(ℝ).prod I) (f := f) (x := q)
      (v := ((0 : ℝ), X q.2))).symm)

omit [T2Space M] in
private theorem contMDiffAt_lc_apply_of_open
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2 (X q.2))) (t, x) := by
  classical
  let P : TopologicalSpace.Opens ℝ := ⟨U, hU⟩
  let gP : P → ContMDiffNondegenerateMetric (I := I) (M := M) :=
    fun p ↦ (g p.1).toNondegenerateMetric
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : P → ℝ) := contMDiff_subtype_val
  have hgP : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
      (∞ + 1)
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (gP q.1 q.2))
      (Set.univ ×ˢ Set.univ) := by
    have hcomp := hg.comp ((hval.prodMap contMDiff_id).contMDiffOn
      (s := Set.univ ×ˢ Set.univ)) (fun q _ ↦ ⟨q.1.2, mem_univ q.2⟩)
    refine hcomp.congr fun q _ ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2) ?_
    ext u v; exact (g q.1.1).toNondegenerateMetric_apply q.2 u v
  have hcovP := contMDiffOn_covariantDerivative_of_isLeviCivitaConnection
    (g := gP) (cov := fun p ↦ (gP p).leviCivitaConnection)
    (fun p ↦ (gP p).isLeviCivitaConnection_leviCivitaConnection) (n := ∞) le_rfl isOpen_univ
    hgP (by simpa using hY.contMDiffOn)
  have hcovAtP : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((gP q.1).leviCivitaConnection Y q.2)) (⟨t, ht⟩, x) :=
    hcovP.contMDiffAt (by simp)
  let ι : ℝ → P := fun r ↦ if hr : r ∈ U then ⟨r, hr⟩ else ⟨t, ht⟩
  have hι : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ ι t := by
    rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine contMDiffWithinAt_id.congr_of_eventuallyEq ?_ (by simp [ι, ht])
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ht)] with r hr; simp [ι, hr]
  have hcovAt : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2)) (t, x) := by
    refine (hcovAtP.comp_of_eq (hι.prodMap (contMDiffAt_id (x := x)))
      (by simp [ι, ht])).congr_of_eventuallyEq ?_
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with q hq
    simp [ι, hq.1, gP]
  exact hcovAt.clm_bundle_apply ((hX x).comp (t, x) contMDiffAt_snd)

/-- Joint `C^∞` smoothness of `metricLaplaceBeltrami I (g r) (u r) x` on `U ×ˢ Set.univ`. -/
theorem contMDiffOn_metricLaplaceBeltrami_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricLaplaceBeltrami I (g q.1) (u q.1) q.2) (U ×ˢ Set.univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, hVs⟩ := exists_local_frame_around I x
  have hW_open : IsOpen (U ×ˢ V') := hU.prod hV'_open
  have hbase_triv : MapsTo Prod.snd (U ×ˢ V')
      (e.baseSet ∩ (trivializationAt ℝ (Trivial M ℝ) x).baseSet) :=
    fun _ hq ↦ ⟨hsub hq.2, by simp [Trivial.eq_trivialization]⟩
  have hdu : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (u q.1) q.2))
      (U ×ˢ V') := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt ℝ (Trivial M ℝ) x) b contMDiffOn_snd hbase_triv fun j q hq ↦ ?_
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hsp := contMDiffAt_spatial_mvfderiv I
      (hu.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ q.2⟩)) (hs_sm j)
    refine (hsp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hW_open.mem_nhds hq] with p hp
    simp only [Trivial.eq_trivialization]; rw [← hVs p.2 hp.2 j]; rfl
  have hHess_cov (i : Fin (finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          ((let _ := RiemannianBundle.mk (g q.1).toRiemannianMetric
            let _ := Bundle.instIsContMDiffRiemannianBundle (g q.1)
            hessianCLM I (u q.1) q.2) (s i q.2)))
        (U ×ˢ V') := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt ℝ (Trivial M ℝ) x) b contMDiffOn_snd hbase_triv fun j q hq ↦ ?_
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hψ_at : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M ↦ mvfderiv I (u p.1) p.2 (s j p.2)) q := by
      have hψ_nhds : ∀ᶠ p in 𝓝 q, p ∈ U ×ˢ Set.univ :=
        (hU.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ q.2⟩
      exact contMDiffAt_spatial_mvfderiv I (hu.contMDiffAt hψ_nhds) (hs_sm j)
    have h1 := contMDiffAt_spatial_mvfderiv I hψ_at (hs_sm i)
    have h2_tot := (hdu.contMDiffAt (hW_open.mem_nhds hq)).clm_bundle_apply
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
      (contMDiffAt_lc_apply_of_open I hU hg (hs_sm i) (hs_sm j) hq.1 q.2)
    have h2 := (contMDiffAt_totalSpace_iff.mp h2_tot).2
    refine ((h1.sub h2).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hW_open.mem_nhds hq] with p hp
    simp only [Trivial.eq_trivialization]
    have hu_slice : ContMDiff I 𝓘(ℝ) ∞ (u p.1) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y ↦ ⟨hp.1, mem_univ y⟩
    let _ := RiemannianBundle.mk (g p.1).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (g p.1)
    rw [← hVs p.2 hp.2 j, hessianCLM_apply,
      hessian_apply_eq_mvfderiv_sub p.2 ((hu_slice p.2).of_le (m := 2) (by simp)) (s i) (s j)
        ((hs_sm j p.2).mdifferentiableAt (by simp))]
    have hconn : leviCivitaConnection I M (s j) p.2 (s i p.2) =
        (g p.1).toNondegenerateMetric.leviCivitaConnection (s j) p.2 (s i p.2) :=
      ((g p.1).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun z a c ↦ (g p.1).toNondegenerateMetric_apply z a c)
        ((hs_sm j p.2).mdifferentiableAt (by simp)) (s i p.2)).symm
    rw [hconn]; rfl
  have hgN : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).toNondegenerateMetric q.2)) (U ×ˢ V') :=
    (hg.mono (prod_mono subset_rfl (subset_univ _))).congr fun q _ ↦
      congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2)
        (by ext v w; exact (g q.1).toNondegenerateMetric_apply q.2 v w)
  have hinv := ContMDiffOn.clm_bundle_inverse (E₁ := TangentSpace I)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (ϕ := fun q : ℝ × M ↦ (g q.1).toNondegenerateMetric q.2) hgN
    fun q _ ↦ (g q.1).toNondegenerateMetric.isInvertible q.2
  have hEnd (i : Fin (finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
          (((g q.1).toNondegenerateMetric q.2).inverse
            ((let _ := RiemannianBundle.mk (g q.1).toRiemannianMetric
              let _ := Bundle.instIsContMDiffRiemannianBundle (g q.1)
              hessianCLM I (u q.1) q.2) (s i q.2))))
        (t, x) :=
    (hinv.clm_bundle_apply (hHess_cov i)).contMDiffAt (hW_open.mem_nhds ⟨ht, hxV'⟩)
  have hsum : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ ∑ i,
        (b.coord i).toContinuousLinearMap
          (e ⟨q.2, ((g q.1).toNondegenerateMetric q.2).inverse
            ((let _ := RiemannianBundle.mk (g q.1).toRiemannianMetric
              let _ := Bundle.instIsContMDiffRiemannianBundle (g q.1)
              hessianCLM I (u q.1) q.2) (s i q.2))⟩).2)
      (t, x) := by
    refine contMDiffAt_finsetSum fun i _ ↦ ?_
    have hc := ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp (hEnd i)).2
    exact (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x) hc
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hW_open.mem_nhds ⟨ht, hxV'⟩] with q hq
  rw [metricLaplaceBeltrami_def]
  set Hq : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 →L[ℝ] ℝ :=
    let _ := RiemannianBundle.mk (g q.1).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (g q.1)
    hessianCLM I (u q.1) q.2
  set L : TangentSpace I q.2 →ₗ[ℝ] TangentSpace I q.2 :=
    ((g q.1).toNondegenerateMetric q.2).inverse.toLinearMap.comp Hq.toLinearMap
  have htr_triv :
      LinearMap.trace ℝ (TangentSpace I q.2) L =
        ∑ i, (b.coord i).toContinuousLinearMap
          (e ⟨q.2, ((g q.1).toNondegenerateMetric q.2).inverse (Hq (s i q.2))⟩).2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b (hsub hq.2))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, L, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsi : s i q.2 = e.basisAt b (hsub hq.2) i := by
      rw [hVs q.2 hq.2 i, e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
    rw [← hsi]
    exact basisAt_repr_coord I (hsub hq.2) i _
  rw [← htr_triv]
  let _ := RiemannianBundle.mk (g q.1).toRiemannianMetric
  let _ := Bundle.instIsContMDiffRiemannianBundle (g q.1)
  let br := stdOrthonormalBasis ℝ (TangentSpace I q.2)
  rw [laplaceBeltrami_eq_sum_hessian I (u q.1) q.2 br, LinearMap.trace_eq_sum_inner L br]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv_pt := ((g q.1).toNondegenerateMetric.isInvertible q.2).self_apply_inverse (Hq (br i))
  have happ := congrArg (fun φ : TangentSpace I q.2 →L[ℝ] ℝ ↦ φ (br i)) hinv_pt
  rw [(g q.1).toNondegenerateMetric_apply q.2] at happ
  change hessian I (u q.1) q.2 (br i) (br i) =
    inner ℝ (br i) (((g q.1).toNondegenerateMetric q.2).inverse (Hq (br i)))
  dsimp only [Hq] at happ ⊢
  rw [← hessianCLM_apply, real_inner_comm]
  exact happ.symm

/-- Joint `C^∞` smoothness of `metricExtendedScalarCurvature I (g r) (Φ r) x` on `U ×ˢ Set.univ`. -/
theorem contMDiffOn_metricExtendedScalarCurvature_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {Φ : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricExtendedScalarCurvature I (g q.1) (Φ q.1) q.2) (U ×ˢ Set.univ) := by
  refine ((contMDiffOn_metricScalarCurvature_family hU hg).sub
    (contMDiffOn_metricGradNormSq_family hU hg hΦ)).congr fun q _ ↦ ?_
  exact metricExtendedScalarCurvature_eq_sub I (g q.1) (Φ q.1) q.2

/-- Joint `C^∞` smoothness of `metricFunctionalF I (g r) a B (Φ r) (u r) x` on `U ×ˢ Set.univ`
when `u > 0` on `U × M`. -/
theorem contMDiffOn_metricFunctionalF_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {Φ u : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (U ×ˢ Set.univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ r ∈ U, ∀ y : M, 0 < u r y)
    (a B : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricFunctionalF I (g q.1) a B (Φ q.1) (u q.1) q.2) (U ×ˢ Set.univ) := by
  have hlap := contMDiffOn_metricLaplaceBeltrami_family I hU hg hu
  have hS := contMDiffOn_metricExtendedScalarCurvature_family I hU hg hΦ
  have hlog : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ Real.log (u q.1 q.2)) (U ×ˢ Set.univ) := fun q hq ↦
    ((Real.contDiffAt_log.mpr (hu_pos q.1 hq.1 q.2).ne').contMDiffAt.comp q
      (hu.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq))).contMDiffWithinAt
  exact hlap.neg.add ((contMDiffOn_const.mul hu).mul hlog) |>.add
    ((contMDiffOn_const.mul hS).mul hu)

private def frameOrthonormalBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {d : ℕ} {v : Fin d → V} (hv : Orthonormal ℝ v) (hd : finrank ℝ V = d) :
    OrthonormalBasis (Fin d) ℝ V :=
  OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_fin, hd])).ge

private theorem frameOrthonormalBasis_apply
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {d : ℕ} {v : Fin d → V} (hv : Orthonormal ℝ v) (hd : finrank ℝ V = d) (i : Fin d) :
    frameOrthonormalBasis hv hd i = v i := by
  simp [frameOrthonormalBasis, OrthonormalBasis.coe_mk]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
private lemma continuousAt_sum_univ {ι : Type*} [Fintype ι] {f : ι → M → ℝ} {x : M}
    (hf : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i, f i y) x := by
  classical
  have hind : ∀ s : Finset ι, ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | insert i s hi ih =>
      exact ((hf i).add ih).congr
        (Eventually.of_forall fun y ↦ by
          dsimp only [Pi.add_apply]
          exact (Finset.sum_insert (f := fun j ↦ f j y) hi).symm)
  exact hind Finset.univ

omit [T2Space M] in
private lemma continuous_bilinTensorNormSq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : CMDiff ∞ (bilinTensorSection I M T)) :
    Continuous (fun x ↦ bilinTensorNormSq I M (T x)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  have hev : (fun y ↦ bilinTensorNormSq I M (T y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, (T y (u i y) (u j y)) ^ 2 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [bilinTensorNormSq_def,
      bilinTensorInner_eq_sum I M
        (frameOrthonormalBasis (hu_ortho y hy) (TauCeti.finrank_tangentSpace y))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frameOrthonormalBasis_apply, frameOrthonormalBasis_apply, sq]
  refine ContinuousAt.congr ?_ hev.symm
  refine continuousAt_sum_univ fun i ↦ continuousAt_sum_univ fun j ↦ ?_
  have hui := hu_frame.contMDiffAt hU hxU i
  have huj := hu_frame.contMDiffAt hU hxU j
  have hc := ((hT x).clm_bundle_apply hui).clm_bundle_apply
    (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) huj
  exact (contMDiffAt_totalSpace_iff.mp hc).2.continuousAt.pow 2

omit [T2Space M] in
private lemma continuous_hessianNormSq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    Continuous (hessianNormSq I f) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  have hev : hessianNormSq I f =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, hessian I f y (u i y) (u j y) ^ 2 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [hessianNormSq_eq_sum I f y
      (frameOrthonormalBasis (hu_ortho y hy) (TauCeti.finrank_tangentSpace y))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frameOrthonormalBasis_apply, frameOrthonormalBasis_apply]
  refine ContinuousAt.congr ?_ hev.symm
  refine continuousAt_sum_univ fun i ↦ continuousAt_sum_univ fun j ↦ ?_
  have hhess : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ hessian I f y (u i y) (u j y)) x :=
    contMDiffAt_hessian_pair (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) isOpen_univ
      (hf.of_le (m := ∞ + 2) (by simp)).contMDiffOn (mem_univ x)
      (hu_frame.contMDiffAt hU hxU i) (hu_frame.contMDiffAt hU hxU j)
  exact hhess.continuousAt.pow 2

omit [T2Space M] in
/-- Continuity of the metric contraction `x ↦ ⟪S x, Hess u x⟫` for a smooth `(0, 2)`-tensor
field `S` and smooth scalar function `u`. -/
theorem continuous_bilinHessianInner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hS : CMDiff ∞ (bilinTensorSection I M S))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    Continuous (bilinHessianInner I S u) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, v, hv_frame, hv_ortho⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  have hev : bilinHessianInner I S u =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, S y (v i y) (v j y) * hessian I u y (v i y) (v j y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [bilinHessianInner_eq_sum I S u y
      (frameOrthonormalBasis (hv_ortho y hy) (TauCeti.finrank_tangentSpace y))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frameOrthonormalBasis_apply, frameOrthonormalBasis_apply]
  refine ContinuousAt.congr ?_ hev.symm
  refine continuousAt_sum_univ fun i ↦ continuousAt_sum_univ fun j ↦ ?_
  have hvi := hv_frame.contMDiffAt hU hxU i
  have hvj := hv_frame.contMDiffAt hU hxU j
  have hS_ij := ((hS x).clm_bundle_apply hvi).clm_bundle_apply
    (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) hvj
  have hhess : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ hessian I u y (v i y) (v j y)) x :=
    contMDiffAt_hessian_pair (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) isOpen_univ
      (hu.of_le (m := ∞ + 2) (by simp)).contMDiffOn (mem_univ x) hvi hvj
  exact (contMDiffAt_totalSpace_iff.mp hS_ij).2.continuousAt.mul hhess.continuousAt

private lemma continuous_tensorDivergence_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hS : CMDiff ∞ (bilinTensorSection I M S))
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
    Continuous (fun y ↦ tensorDivergence I S y (Z y)) := by
  have hdS := contMDiff_bilinTensorConn_section hS
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, v, hv_frame, hv_ortho⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  have hev : (fun y ↦ tensorDivergence I S y (Z y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, bilinTensorConn I M S y (v i y) (v i y) (Z y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [tensorDivergence_eq_sum I S y
      (frameOrthonormalBasis (hv_ortho y hy) (TauCeti.finrank_tangentSpace y)) (Z y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frameOrthonormalBasis_apply]
  refine ContinuousAt.congr ?_ hev.symm
  refine continuousAt_sum_univ fun i ↦ ?_
  have hvi := hv_frame.contMDiffAt hU hxU i
  have hc := (((hdS x).clm_bundle_apply hvi).clm_bundle_apply hvi).clm_bundle_apply
    (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hZ x)
  exact (contMDiffAt_totalSpace_iff.mp hc).2.continuousAt

/-- Continuity of `extendedScalarCurvatureFlowRHS Φ` for a smooth scalar field `Φ`. -/
theorem continuous_extendedScalarCurvatureFlowRHS
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) :
    Continuous (extendedScalarCurvatureFlowRHS (I := I) Φ) := by
  have hfn : extendedScalarCurvatureFlowRHS (I := I) Φ = fun x ↦
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        6 * (leviCivitaConnection I M).ricciTensor x (mgradient I Φ x) (mgradient I Φ x) -
        2 * hessianNormSq I Φ x +
        2 * laplaceBeltrami I Φ x ^ 2 -
        2 * inner ℝ (mgradient I (laplaceBeltrami I Φ) x) (mgradient I Φ x) +
        2 * ‖mgradient I Φ x‖ ^ 4 :=
    funext fun x ↦ extendedScalarCurvatureFlowRHS_def Φ x
  rw [hfn]
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hlapR : ContMDiff I 𝓘(ℝ) ∞
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl
      ((leviCivitaConnection I M).contMDiff_scalarCurvature.of_le (by simp))
  have hlapΦ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I Φ) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl (hΦ.of_le (by simp))
  have hgradΦ : ContMDiff I I.tangent ∞ (T% (mgradient I Φ)) :=
    contMDiff_mgradient (I := I) (n := ∞) (by simpa using hΦ)
  have hric_norm : Continuous (fun x ↦ bilinTensorNormSq I M (ricciTensorCLM I M x)) :=
    continuous_bilinTensorNormSq I (contMDiff_ricciTensorCLM I M)
  have hric_grad : Continuous (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (mgradient I Φ x) (mgradient I Φ x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((leviCivitaConnection I M).contMDiffAt_ricciTensor_apply
        (hgradΦ x) (hgradΦ x)).continuousAt
  have hhess_norm : Continuous (hessianNormSq I Φ) :=
    continuous_hessianNormSq I hΦ
  have hinner_lap : Continuous (fun x ↦
      inner ℝ (mgradient I (laplaceBeltrami I Φ) x) (mgradient I Φ x)) :=
    (contMDiff_inner_mgradient (n := ∞) (by simpa using hlapΦ) (by simpa using hΦ)).continuous
  have hnorm4 : Continuous (fun x ↦ ‖mgradient I Φ x‖ ^ 4) := by
    have hnorm2 : Continuous (fun x ↦ ‖mgradient I Φ x‖ ^ 2) :=
      ((contMDiff_inner_mgradient (n := ∞)
        (by simpa using hΦ) (by simpa using hΦ)).continuous).congr
        fun x ↦ real_inner_self_eq_norm_sq (mgradient I Φ x)
    exact (hnorm2.pow 2).congr fun x ↦ by dsimp only [Pi.pow_apply]; ring
  exact (((((hlapR.continuous.add (continuous_const.mul hric_norm)).sub
    (continuous_const.mul hric_grad)).sub (continuous_const.mul hhess_norm)).add
    (continuous_const.mul (hlapΦ.continuous.pow 2))).sub
    (continuous_const.mul hinner_lap)).add (continuous_const.mul hnorm4)

/-- **Pointwise evolution of `F = -Δ u + a u log u + B S u` under List's extended Ricci flow**
for a general smooth positive time-dependent function `u(t, x)` with `∂_t u = u_t`
(Section 5, lines 378–411 and 535–565). -/
theorem hasDerivAt_functionalF
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    {u_t : M → ℝ} (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (u_t y) t)
    (a B : ℝ) (x : M) (hu_pos : 0 < u t x) :
    HasDerivAt (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x)
      (-laplaceBeltrami I u_t x -
        2 * bilinHessianInner I (extendedRicciTensor I (Φ t)) (u t) x +
        2 * laplaceBeltrami I (Φ t) x *
          inner ℝ (mgradient I (Φ t) x) (mgradient I (u t) x) +
        a * u_t x * (Real.log (u t x) + 1) +
        B * (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x +
          extendedScalarCurvature I (Φ t) x * u_t x)) t := by
  have hlap := (hg.hasDerivAt_laplaceBeltrami hU ht hgt hu hderiv_u x).neg
  have hlog : HasDerivAt (fun r ↦ a * u r x * Real.log (u r x))
      (a * u_t x * (Real.log (u t x) + 1)) t := by
    have hd1 : HasDerivAt (fun r ↦ a * u r x) (a * u_t x) t := (hderiv_u x).const_mul a
    have hd2 := (Real.hasDerivAt_log hu_pos.ne').comp t (hderiv_u x)
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hne : u t x ≠ 0 := hu_pos.ne'
    field_simp [hne]
  have hS := hg.hasDerivAt_extendedScalarCurvature_eq_rhs hU ht hgt x
  have hSu : HasDerivAt
      (fun r ↦ B * metricExtendedScalarCurvature I (g r) (Φ r) x * u r x)
      (B * (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x +
        extendedScalarCurvature I (Φ t) x * u_t x)) t := by
    have hS' : HasDerivAt (fun r ↦ metricExtendedScalarCurvature I (g r) (Φ r) x)
        (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x) t := hS
    refine ((hS'.const_mul B).mul (hderiv_u x)).congr_deriv ?_
    rw [metricExtendedScalarCurvature_eq_extendedScalarCurvature I (g t) hgt]
    ring
  have hfn :
      (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x) =
      fun r ↦
        -(let _ := RiemannianBundle.mk (g r).toRiemannianMetric
          let _ := Bundle.instIsContMDiffRiemannianBundle (g r)
          laplaceBeltrami I (u r) x) +
        a * u r x * Real.log (u r x) +
        B * metricExtendedScalarCurvature I (g r) (Φ r) x * u r x :=
    funext fun r ↦ metricFunctionalF_def I (g r) a B (Φ r) (u r) x
  rw [hfn]
  refine ((hlap.add hlog).add hSu).congr_deriv ?_
  ring

/-- **Pointwise evolution of `F` under the backward-heat ansatz `∂_t u = -F`**
(repairing Section 5, Theorem 2 line 420 and Theorem 3 line 598):
`∂_t F = Δ F - 2 ⟨S, Hess u⟩ + 2 (Δ Φ) ⟪∇Φ, ∇u⟫ - a F (log u + 1) + B ((∂_t S) u - S F)`. -/
theorem hasDerivAt_functionalF_conjugate
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Φ : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothExtendedRicciFlowOn g Φ U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (U ×ˢ Set.univ))
    (hu_pos : ∀ y : M, 0 < u t y)
    (a B : ℝ)
    (hderiv_u : ∀ y : M, HasDerivAt (fun r ↦ u r y) (-functionalF I a B (Φ t) (u t) y) t)
    (x : M) :
    HasDerivAt (fun r ↦ metricFunctionalF I (g r) a B (Φ r) (u r) x)
      (laplaceBeltrami I (functionalF I a B (Φ t) (u t)) x -
        2 * bilinHessianInner I (extendedRicciTensor I (Φ t)) (u t) x +
        2 * laplaceBeltrami I (Φ t) x *
          inner ℝ (mgradient I (Φ t) x) (mgradient I (u t) x) -
        a * functionalF I a B (Φ t) (u t) x * (Real.log (u t x) + 1) +
        B * (extendedScalarCurvatureFlowRHS (I := I) (Φ t) x * u t x -
          extendedScalarCurvature I (Φ t) x * functionalF I a B (Φ t) (u t) x)) t := by
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hF_smooth : ContMDiff I 𝓘(ℝ) ∞ (functionalF I a B (Φ t) (u t)) :=
    contMDiff_functionalF I (hg.contMDiff_phi ht) hut hu_pos
  have hlap_neg :
      laplaceBeltrami I (-functionalF I a B (Φ t) (u t)) x =
        -laplaceBeltrami I (functionalF I a B (Φ t) (u t)) x :=
    laplaceBeltrami_neg I (hF_smooth.of_le (by simp)) x
  refine (hasDerivAt_functionalF I hU hg ht hgt hu hderiv_u a B x (hu_pos x)).congr_deriv ?_
  have hneg_fn : (fun y ↦ -functionalF I a B (Φ t) (u t) y) = -functionalF I a B (Φ t) (u t) := rfl
  rw [hneg_fn, hlap_neg]
  ring

end PointwiseEvolution

/-! ### 2. Integration by Parts on Compact Boundaryless Manifolds -/

section IntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
private theorem mgradient_pow_succ (k : ℕ) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) (x : M) :
    mgradient I (fun y ↦ F y ^ (k + 1)) x =
      ((k + 1 : ℝ) * F x ^ k) • mgradient I F x := by
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  rw [real_inner_smul_left, inner_mgradient]
  induction k with
  | zero =>
    have hfn1 : (fun y ↦ F y ^ 1) = F := funext fun _ ↦ pow_one _
    rw [hfn1]; simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one]; exact one_mul _
  | succ k ih =>
    have hd_pow : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ F y ^ (k + 1)) x :=
      (((hF.of_le (by simp)).pow (k + 1)) x).mdifferentiableAt one_ne_zero
    have hd_F : MDifferentiableAt I 𝓘(ℝ) F x := (hF x).mdifferentiableAt (by simp)
    have hfn : (fun y ↦ F y ^ (k + 2)) = fun y ↦ F y ^ (k + 1) * F y :=
      funext fun _ ↦ by ring
    have hmul := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (mvfderiv_fun_mul hd_pow hd_F)
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hmul
    rw [hfn, hmul, ← ih]
    push_cast
    ring

/-- **Power-Laplacian integration by parts on a compact boundaryless manifold**
(Section 5, lines 443–449 for `k = 4` and lines 615–621 for `k = 6`):
`∫_M F^{k+1} Δ F dμ = -(k + 1) ∫_M F^k ‖∇F‖² dμ`. -/
theorem integral_pow_mul_laplaceBeltrami (k : ℕ) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) :
    ∫ x, F x ^ (k + 1) * laplaceBeltrami I F x ∂riemannianVolume I M =
      -(k + 1 : ℝ) * ∫ x, F x ^ k * ‖mgradient I F x‖ ^ 2 ∂riemannianVolume I M := by
  have hFp : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ F x ^ (k + 1)) := (hF.of_le (by simp)).pow (k + 1)
  have h := integral_mul_laplaceBeltrami hFp (HasCompactSupport.of_compactSpace _)
    (hF.of_le (by simp))
  have hpt : (fun x ↦ inner ℝ (mgradient I (fun y ↦ F y ^ (k + 1)) x) (mgradient I F x)) =
      fun x ↦ (k + 1 : ℝ) * (F x ^ k * ‖mgradient I F x‖ ^ 2) := by
    funext x
    rw [mgradient_pow_succ I k hF x, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [h, hpt, integral_const_mul]
  ring

/-- **Power-weighted symmetric-tensor integration by parts on a compact boundaryless manifold**
(Section 5, lines 454–460 for `k = 4` and lines 626–632 for `k = 6`):
`∫_M F^{k+1} ⟨S, Hess u⟩ dμ = -(k + 1) ∫_M F^k S(∇F, ∇u) dμ - ∫_M F^{k+1} (div S)(∇u) dμ`. -/
theorem integral_pow_mul_bilinHessianInner (k : ℕ)
    {S : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hS : CMDiff ∞ (bilinTensorSection I M S))
    (hS_symm : ∀ y (u v : TangentSpace I y), S y u v = S y v u)
    {F u : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ∫ x, F x ^ (k + 1) * bilinHessianInner I S u x ∂riemannianVolume I M =
      -(k + 1 : ℝ) *
        ∫ x, F x ^ k * S x (mgradient I F x) (mgradient I u x) ∂riemannianVolume I M -
      ∫ x, F x ^ (k + 1) * tensorDivergence I S x (mgradient I u x) ∂riemannianVolume I M := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad_u : ContMDiff I I.tangent ∞ (T% (mgradient I u)) :=
    contMDiff_mgradient (I := I) (n := ∞) (by simpa using hu)
  let Y : Π y : M, TangentSpace I y :=
    fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (S y (mgradient I u y))
  have hY_smooth : ContMDiff I I.tangent ∞ (T% Y) := by
    intro x
    have hS_grad : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
          y (S y (mgradient I u y))) :=
      hS.clm_bundle_apply hgrad_u
    refine Riemannian.Tensor.contMDiffAt_rieszDual (I := I) x (mem_chart_source H x) fun j ↦ ?_
    have hframe_j : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.chartLocalFrame (I := I) x j y))
        (chartAt H x).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j
    have hc := (hS_grad x).clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
      (hframe_j.contMDiffAt ((chartAt H x).open_source.mem_nhds (mem_chart_source H x)))
    exact (contMDiffAt_totalSpace_iff.mp hc).2
  let X : Π y : M, TangentSpace I y := fun y ↦ F y ^ (k + 1) • Y y
  have hX_smooth : ContMDiff I I.tangent 1 (T% X) :=
    ((hF.of_le (by simp)).pow (k + 1)).smul_section (hY_smooth.of_le (by simp))
  have hdiv_Y (x : M) :
      divergence I Y x =
        tensorDivergence I S x (mgradient I u x) + bilinHessianInner I S u x := by
    obtain ⟨U, hU, hxU, v, hv_frame, hv_ortho⟩ :=
      exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
    let b := frameOrthonormalBasis (hv_ortho x hxU) (TauCeti.finrank_tangentSpace x)
    rw [divergence_eq_sum_inner I Y x b, tensorDivergence_eq_sum I S x b (mgradient I u x),
      bilinHessianInner_eq_sum I S u x b]
    have hterm (i : Fin (finrank ℝ E)) :
        inner ℝ (leviCivitaConnection I M Y x (b i)) (b i) =
          (bilinTensorConn I M S x (b i)) (b i) (mgradient I u x) +
            ∑ j, S x (b i) (b j) * hessian I u x (b i) (b j) := by
      have hvi_at : CMDiffAt ∞ (T% (v i)) x := hv_frame.contMDiffAt hU hxU i
      have hvi_x : v i x = b i :=
        (frameOrthonormalBasis_apply (hv_ortho x hxU) (TauCeti.finrank_tangentSpace x) i).symm
      have hcongr : (fun y ↦ inner ℝ (Y y) (v i y)) =
          fun y ↦ S y (mgradient I u y) (v i y) := by
        funext y
        exact Riemannian.Tensor.inner_rieszDual (S y (mgradient I u y)) (v i y)
      have hL := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (v i) ((hY_smooth x).mdifferentiableAt (by simp)) (hvi_at.mdifferentiableAt (by simp))
      have hR := bilinTensorConn_apply I M ((hS x).mdifferentiableAt (by simp))
        ((hgrad_u x).mdifferentiableAt (by simp)) (hvi_at.mdifferentiableAt (by simp)) (v i x)
      have heq_d : mvfderiv I (fun y ↦ inner ℝ (Y y) (v i y)) x (v i x) =
          mvfderiv I (fun y ↦ S y (mgradient I u y) (v i y)) x (v i x) := by
        rw [hcongr]
      rw [hL] at heq_d
      dsimp only at heq_d hR
      rw [hvi_x] at heq_d hR
      have hcancel : inner ℝ (Y x) (leviCivitaConnection I M (v i) x (b i)) =
          S x (mgradient I u x) (leviCivitaConnection I M (v i) x (b i)) :=
        Riemannian.Tensor.inner_rieszDual (S x (mgradient I u x))
          (leviCivitaConnection I M (v i) x (b i))
      have h1 : inner ℝ (leviCivitaConnection I M Y x (b i)) (b i) =
          (bilinTensorConn I M S x (b i)) (mgradient I u x) (b i) +
            S x (leviCivitaConnection I M (mgradient I u) x (b i)) (b i) := by
        linarith
      have hsymm_conn : (bilinTensorConn I M S x (b i)) (mgradient I u x) (b i) =
          (bilinTensorConn I M S x (b i)) (b i) (mgradient I u x) := by
        obtain ⟨W, hW, hWx⟩ := exists_contMDiff_section_eq I E ∞ (mgradient I u x)
        have hW_at : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
        have hA := bilinTensorConn_apply I M ((hS x).mdifferentiableAt (by simp))
          hW_at (hvi_at.mdifferentiableAt (by simp)) (b i)
        have hB := bilinTensorConn_apply I M ((hS x).mdifferentiableAt (by simp))
          (hvi_at.mdifferentiableAt (by simp)) hW_at (b i)
        have hfun : (fun y ↦ S y (W y) (v i y)) = fun y ↦ S y (v i y) (W y) :=
          funext fun y ↦ hS_symm y (W y) (v i y)
        rw [hfun] at hA
        simp only [hWx, hvi_x, hS_symm x] at hA hB
        linarith
      have hhess_sum : S x (leviCivitaConnection I M (mgradient I u) x (b i)) (b i) =
          ∑ j, S x (b i) (b j) * hessian I u x (b i) (b j) := by
        rw [← b.sum_repr (leviCivitaConnection I M (mgradient I u) x (b i)), map_sum,
          FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_smul, smul_apply, smul_eq_mul, hS_symm x (b j) (b i),
          hessian_def, OrthonormalBasis.repr_apply_apply, real_inner_comm (b j)]
        ring
      rw [h1, hsymm_conn, hhess_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
  have hdiv_X (x : M) :
      divergence I X x =
        F x ^ (k + 1) * bilinHessianInner I S u x +
          (k + 1 : ℝ) * (F x ^ k * S x (mgradient I F x) (mgradient I u x)) +
          F x ^ (k + 1) * tensorDivergence I S x (mgradient I u x) := by
    have hd := divergence_smul_function I (fun y ↦ F y ^ (k + 1)) Y x
      (((hF.of_le (by simp)).pow (k + 1) x).mdifferentiableAt one_ne_zero)
      ((hY_smooth x).mdifferentiableAt (by simp))
    have hgrad_prod : mvfderiv I (fun y ↦ F y ^ (k + 1)) x (Y x) =
        (k + 1 : ℝ) * (F x ^ k * S x (mgradient I F x) (mgradient I u x)) := by
      rw [← inner_mgradient, mgradient_pow_succ I k hF x, real_inner_smul_left]
      have hY_inner :
          inner ℝ (mgradient I F x) (Y x) = S x (mgradient I F x) (mgradient I u x) := by
        rw [real_inner_comm, Riemannian.Tensor.inner_rieszDual, hS_symm]
      rw [hY_inner]
      ring
    change divergence I ((fun y ↦ F y ^ (k + 1)) • Y) x = _
    rw [hd, hdiv_Y x, hgrad_prod]
    ring
  have hzero := integral_divergence_eq_zero hX_smooth (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (Eventually.of_forall hdiv_X)] at hzero
  have hint1 : Integrable (fun x ↦ F x ^ (k + 1) * bilinHessianInner I S u x)
      (riemannianVolume I M) :=
    ((hF.continuous.pow (k + 1)).mul
      (continuous_bilinHessianInner I hS hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable
      (fun x ↦ (k + 1 : ℝ) * (F x ^ k * S x (mgradient I F x) (mgradient I u x)))
      (riemannianVolume I M) := by
    refine (continuous_const.mul ((hF.continuous.pow k).mul ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hgrad_F : ContMDiff I I.tangent ∞ (T% (mgradient I F)) :=
      contMDiff_mgradient (I := I) (n := ∞) (by simpa using hF)
    have hc := (hS.clm_bundle_apply hgrad_F).clm_bundle_apply
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) hgrad_u
    exact continuous_iff_continuousAt.mpr fun z ↦
      (contMDiffAt_totalSpace_iff.mp (hc z)).2.continuousAt
  have hint3 : Integrable (fun x ↦ F x ^ (k + 1) * tensorDivergence I S x (mgradient I u x))
      (riemannianVolume I M) :=
    ((hF.continuous.pow (k + 1)).mul
      (continuous_tensorDivergence_apply I hS hgrad_u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hadd1 := integral_add (hint1.add hint2) hint3
  have hadd2 := integral_add hint1 hint2
  have hcmul := integral_const_mul (k + 1 : ℝ)
    (fun x ↦ F x ^ k * S x (mgradient I F x) (mgradient I u x)) (μ := riemannianVolume I M)
  dsimp only [Pi.add_apply] at hadd1 hadd2
  linarith

/-- **List-divergence simplification of the Hessian coupling** on a compact boundaryless
manifold: combining `integral_pow_mul_bilinHessianInner` with
`tensorDivergence_extendedRicciTensor` (`div S = (1/2) dS - (Δ Φ) dΦ`) cancels the
`2 (Δ Φ) ⟪∇Φ, ∇u⟫` term identically:
`-2 ∫_M F^{k+1} ⟨S, Hess u⟩ dμ + 2 ∫_M F^{k+1} (Δ Φ) ⟪∇Φ, ∇u⟫ dμ =
  2 (k + 1) ∫_M F^k S(∇F, ∇u) dμ + ∫_M F^{k+1} ⟪∇S, ∇u⟫ dμ`. -/
theorem integral_pow_mul_bilinHessianInner_extendedRicci (k : ℕ)
    {Φ F u : M → ℝ}
    (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) (hF : ContMDiff I 𝓘(ℝ) ∞ F) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    -2 * ∫ x, F x ^ (k + 1) * bilinHessianInner I (extendedRicciTensor I Φ) u x
        ∂riemannianVolume I M +
      2 * ∫ x, F x ^ (k + 1) *
        (laplaceBeltrami I Φ x * inner ℝ (mgradient I Φ x) (mgradient I u x))
        ∂riemannianVolume I M =
      2 * (k + 1 : ℝ) *
        ∫ x, F x ^ k * extendedRicciTensor I Φ x (mgradient I F x) (mgradient I u x)
          ∂riemannianVolume I M +
      ∫ x, F x ^ (k + 1) * inner ℝ (mgradient I (extendedScalarCurvature I Φ) x) (mgradient I u x)
        ∂riemannianVolume I M := by
  have hibp := integral_pow_mul_bilinHessianInner I k (contMDiff_extendedRicciTensor I hΦ)
    (extendedRicciTensor_comm I Φ) hF hu
  have hdiv : (fun x ↦ F x ^ (k + 1) *
      tensorDivergence I (extendedRicciTensor I Φ) x (mgradient I u x)) =
      fun x ↦ (1 / 2 : ℝ) * (F x ^ (k + 1) *
          inner ℝ (mgradient I (extendedScalarCurvature I Φ) x) (mgradient I u x)) -
        F x ^ (k + 1) * (laplaceBeltrami I Φ x * inner ℝ (mgradient I Φ x) (mgradient I u x)) := by
    funext x
    rw [tensorDivergence_extendedRicciTensor I hΦ x (mgradient I u x), inner_mgradient,
      inner_mgradient]
    ring
  rw [hibp, hdiv]
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hS_smooth : ContMDiff I 𝓘(ℝ) ∞ (extendedScalarCurvature I Φ) :=
    contMDiff_extendedScalarCurvature I hΦ
  have hlap_smooth : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I Φ) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl (hΦ.of_le (by simp))
  have hintA : Integrable (fun x ↦ (1 / 2 : ℝ) * (F x ^ (k + 1) *
      inner ℝ (mgradient I (extendedScalarCurvature I Φ) x) (mgradient I u x)))
      (riemannianVolume I M) := by
    refine (continuous_const.mul ((hF.continuous.pow (k + 1)).mul
      ?_)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (contMDiff_inner_mgradient (n := ∞)
      (by simpa using hS_smooth) (by simpa using hu)).continuous
  have hintB : Integrable (fun x ↦ F x ^ (k + 1) *
      (laplaceBeltrami I Φ x * inner ℝ (mgradient I Φ x) (mgradient I u x)))
      (riemannianVolume I M) := by
    refine ((hF.continuous.pow (k + 1)).mul
      (hlap_smooth.continuous.mul ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact (contMDiff_inner_mgradient (n := ∞)
      (by simpa using hΦ) (by simpa using hu)).continuous
  have hsub_int := integral_sub hintA hintB
  have hcmul_A := integral_const_mul (1 / 2 : ℝ)
    (fun x ↦ F x ^ (k + 1) *
      inner ℝ (mgradient I (extendedScalarCurvature I Φ) x) (mgradient I u x))
    (μ := riemannianVolume I M)
  linarith

end IntegrationByParts

end Papers.arxiv_2411_03353
