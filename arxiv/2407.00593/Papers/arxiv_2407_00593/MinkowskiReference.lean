module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Papers.arxiv_2407_00593.CanonicalGauge
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Minkowski Reference Embeddings, Time Function, Boost Splitting, and $\mathbb{R}^3$ Reduction

This module formalizes the reference-spacetime geometry in Section 2 (lines 87–108, 143–161, 180)
and Section 3.4 (lines 344–345) of Zhao, Yau, and Andersson (`arXiv:2407.00593v1`):

1. **Minkowski time function and normal decomposition** (`IsFutureTimelikeMinkowski`,
   `minkowskiTimeFunction`, `minkowskiReferenceNormalU₀`): for an isometric immersion
   $X : M \to \mathbb{R}^{3,1}$ and a future-pointing unit timelike $T_0 \in \mathbb{R}^{3,1}$,
   proves $d\tau(w) = -\langle dX(w), T_0 \rangle$ ($T_0^\top = -dX(\nabla\tau)$), constructs the
   unit timelike normal $u_0 = (T_0 + dX(\nabla\tau)) / \sqrt{1 + |\nabla\tau|^2}$ satisfying
   $T_0 = \sqrt{1 + |\nabla\tau|^2}\, u_0 - dX(\nabla\tau)$, and proves $u_0 \equiv T_0$ when
   $\tau$ is constant.
2. **Trace of the Minkowski second fundamental form**
   (`minkowskiInner_secondFundamentalForm_timeVec`,
   `minkowskiInner_meanCurvature_timeVec_eq_neg_laplaceBeltrami`): proves
   $\langle \mathrm{II}_0(w, u), T_0 \rangle = -\langle u, \nabla^M_w \nabla\tau \rangle$ and
   hence $\langle H_0, T_0 \rangle = -\Delta_M \tau$.
3. **Lorentz boost splitting and constant-$\tau$ isometric embedding into $\mathbb{R}^3$**
   (`minkowskiBoostEquiv`, `minkowskiSpatialSliceProjection`,
   `isIsometricEmbedding_spatialSlice_of_const_time`,
   `not_const_minkowskiTimeFunction_of_not_isometricEmbedding_R3`): constructs the explicit
   Lorentz boost mapping $e_0 \mapsto T_0$, proves that $\tau = -\langle X, T_0\rangle = c$
   yields a genuine Riemannian isometric embedding of $M$ into $\mathbb{R}^3$, and deduces that
   non-$\mathbb{R}^3$-embeddability precludes constant-$\tau$ Minkowski embeddings (forcing
   $\Delta_M \tau \not\equiv 0$ and $\int_M |\Delta_M \tau|\,dV > 0$ on closed connected manifolds).
4. **Canonical gauge equivalence $\langle u, H\rangle = \langle u_0, H_0\rangle$ and density**
   (`spacelike_canonical_gauge_u_iff`, `inner_spacelikeCanonicalV_meanCurvature`,
   `spacelikeMassDensity_eq_sub_inner_v`): connects $\langle T, H\rangle = \langle T_0, H_0\rangle$
   to $\langle u, H\rangle = \langle u_0, H_0\rangle$ and $\rho$ to
   $(\langle H, v\rangle - \langle H_0, v_0\rangle) / \sqrt{1 + |\nabla\tau|^2}$.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `IsFutureTimelikeMinkowski`, `isFutureTimelikeMinkowski_stdTime`,
  `IsFutureTimelikeMinkowski.one_le_zero`.
* `minkowskiTimeFunctional`, `minkowskiTimeFunction`, `mvfderiv_minkowskiTimeFunction`,
  `inner_mgradient_minkowskiTimeFunction`, `minkowskiReferenceNormalU₀`,
  `minkowskiReferenceNormalU₀_props`, `minkowskiReferenceNormalU₀_eq_of_const`,
  `minkowskiInner_mvfderiv_referenceNormalU₀_eq_zero_of_const`.
* `minkowskiInner_secondFundamentalForm_timeVec`,
  `minkowskiInner_meanCurvature_timeVec_eq_neg_laplaceBeltrami`.
* `minkowskiBoostEquiv`, `minkowskiBoostEquiv_stdBasis_zero`,
  `minkowskiInner_minkowskiBoostEquiv`, `minkowskiBoostEquiv_symm_apply_zero`,
  `IsMinkowskiIsometricEmbedding`, `minkowskiSpatialSliceProjection`,
  `isIsometricEmbedding_spatialSlice_of_const_time`,
  `not_const_minkowskiTimeFunction_of_not_isometricEmbedding_R3`,
  `exists_laplaceBeltrami_minkowskiTimeFunction_ne_zero_of_not_isometricEmbedding_R3`,
  `integral_abs_laplaceBeltrami_pos_of_not_isometricEmbedding_R3`.
* `spacelike_canonical_gauge_u_iff`, `inner_spacelikeCanonicalV_meanCurvature`,
  `spacelikeMassDensity_eq_sub_inner_v`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Section 2
(lines 87–108, 143–161), Section 3 (line 180), and Section 3.4 (lines 344–345).

## Formalization notes

See `README.md#formalization-notes` regarding the omitted square on $\Delta\tau$ in the
second equality on line 161 (`Main.tex:161`).
-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00593

/-! ### 1. Future-Pointing Unit Timelike Vectors and Time Function in $\mathbb{R}^{3,1}$ -/

section MinkowskiTime

/-- A vector `T₀ : Fin 4 → ℝ` is future-pointing unit timelike in Minkowski spacetime
`(ℝ^{3,1}, minkowskiInner)` if `⟨T₀, T₀⟩ = -1` and `T₀ 0 > 0`. -/
def IsFutureTimelikeMinkowski (T₀ : Fin 4 → ℝ) : Prop :=
  PseudoEuclidean.minkowskiInner T₀ T₀ = -1 ∧ 0 < T₀ 0

@[simp]
theorem isFutureTimelikeMinkowski_iff (T₀ : Fin 4 → ℝ) :
    IsFutureTimelikeMinkowski T₀ ↔ PseudoEuclidean.minkowskiInner T₀ T₀ = -1 ∧ 0 < T₀ 0 :=
  Iff.rfl

/-- The standard time axis `![1, 0, 0, 0]` is future-pointing unit timelike in
$\mathbb{R}^{3,1}$. -/
theorem isFutureTimelikeMinkowski_stdTime : IsFutureTimelikeMinkowski ![1, 0, 0, 0] := by
  rw [isFutureTimelikeMinkowski_iff, PseudoEuclidean.minkowskiInner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- Every future-pointing unit timelike vector `T₀` satisfies `1 ≤ T₀ 0`. -/
theorem IsFutureTimelikeMinkowski.one_le_zero {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀) :
    1 ≤ T₀ 0 := by
  have hinner := hT.1
  rw [PseudoEuclidean.minkowskiInner_apply] at hinner
  have hsq : 1 ≤ T₀ 0 ^ 2 := by
    nlinarith [sq_nonneg (T₀ 1), sq_nonneg (T₀ 2), sq_nonneg (T₀ 3)]
  nlinarith [hT.2]

/-- The continuous linear functional `v ↦ -⟨v, T₀⟩` on `Fin 4 → ℝ` measuring time along `T₀`. -/
def minkowskiTimeFunctional (T₀ : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ -PseudoEuclidean.minkowskiInner v T₀
     map_add' := fun u v ↦ by
       simp only [PseudoEuclidean.minkowskiInner_apply, Pi.add_apply]; ring
     map_smul' := fun c v ↦ by
       simp only [PseudoEuclidean.minkowskiInner_apply, Pi.smul_apply, smul_eq_mul,
         RingHom.id_apply]
       ring } : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
theorem minkowskiTimeFunctional_apply (T₀ v : Fin 4 → ℝ) :
    minkowskiTimeFunctional T₀ v = -PseudoEuclidean.minkowskiInner v T₀ :=
  rfl

section ManifoldTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] in
/-- The Minkowski reference time function `τ(x) = -⟨X(x), T₀⟩` of a map `X : M → Fin 4 → ℝ`
along `T₀ : Fin 4 → ℝ`. -/
def minkowskiTimeFunction (X : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ) (x : M) : ℝ :=
  -PseudoEuclidean.minkowskiInner (X x) T₀

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] in
theorem minkowskiTimeFunction_def (X : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ) (x : M) :
    minkowskiTimeFunction X T₀ x = -PseudoEuclidean.minkowskiInner (X x) T₀ :=
  rfl

omit [IsManifold I 1 M] in
/-- Directional derivative of `τ = -⟨X, T₀⟩`: `dτ_x(w) = -⟨dX_x(w), T₀⟩`. -/
theorem mvfderiv_minkowskiTimeFunction {X : M → Fin 4 → ℝ} (T₀ : Fin 4 → ℝ) {x : M}
    (hX : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) X x) (w : TangentSpace I x) :
    mvfderiv I (minkowskiTimeFunction X T₀) x w =
      -PseudoEuclidean.minkowskiInner (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w) T₀ := by
  have hd : HasMFDerivAt I 𝓘(ℝ) (minkowskiTimeFunction X T₀) x
      ((minkowskiTimeFunctional T₀).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x)) :=
    (minkowskiTimeFunctional T₀).hasMFDerivAt.comp x hX.hasMFDerivAt
  change (mfderiv I 𝓘(ℝ) (minkowskiTimeFunction X T₀) x) w = _
  rw [hd.mfderiv]
  rfl

/-- Riemannian gradient characterization of `τ = -⟨X, T₀⟩`:
`⟪∇τ(x), w⟫ = -⟨dX_x(w), T₀⟩`, i.e., the tangential projection of `T₀` is `-dX_x(∇τ(x))`. -/
theorem inner_mgradient_minkowskiTimeFunction [FiniteDimensional ℝ E]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {X : M → Fin 4 → ℝ} (T₀ : Fin 4 → ℝ) {x : M}
    (hX : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) X x) (w : TangentSpace I x) :
    inner ℝ (TauCeti.Manifold.mgradient I (minkowskiTimeFunction X T₀) x) w =
      -PseudoEuclidean.minkowskiInner (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w) T₀ := by
  rw [TauCeti.Manifold.inner_mgradient, mvfderiv_minkowskiTimeFunction I T₀ hX w]

/-- The canonical unit timelike normal `u₀(x) = (T₀ + dX_x(∇τ(x))) / √(1 + ‖∇τ(x)‖²)` along
`Σ₀ = X(M)` in Minkowski spacetime $\mathbb{R}^{3,1}$. -/
def minkowskiReferenceNormalU₀ [FiniteDimensional ℝ E]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (X : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ) (x : M) : Fin 4 → ℝ :=
  (1 / Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (minkowskiTimeFunction X T₀) x‖ ^ 2)) •
    (T₀ + mvfderiv I X x (TauCeti.Manifold.mgradient I (minkowskiTimeFunction X T₀) x))

/-- **Reference normal decomposition (`T₀ = √(1 + ‖∇τ‖²) u₀ - dX(∇τ)`).** For a differentiable
isometric immersion `X : M → ℝ^{3,1}` and future-pointing unit timelike `T₀`, `u₀` is unit
timelike, orthogonal to `dX_x(T_x M)`, and decomposes `T₀`. -/
theorem minkowskiReferenceNormalU₀_props [FiniteDimensional ℝ E]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {X : M → Fin 4 → ℝ} {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀) {x : M}
    (hX : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) X x)
    (hiso : ∀ u w : TangentSpace I x,
      PseudoEuclidean.minkowskiInner (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x u)
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w) = inner ℝ u w) :
    let τ := minkowskiTimeFunction X T₀
    let u₀ := minkowskiReferenceNormalU₀ I X T₀ x
    T₀ = Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) • u₀ -
        mvfderiv I X x (TauCeti.Manifold.mgradient I τ x) ∧
      (∀ w : TangentSpace I x,
        PseudoEuclidean.minkowskiInner u₀ (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w) = 0) ∧
      PseudoEuclidean.minkowskiInner u₀ u₀ = -1 := by
  intro τ u₀
  set g := TauCeti.Manifold.mgradient I τ x
  set dXg : Fin 4 → ℝ := mvfderiv I X x g
  set s := Real.sqrt (1 + ‖g‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ‖g‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hu₀_eq : u₀ = (1 / s) • (T₀ + dXg) := rfl
  have hdecomp : T₀ = s • u₀ - dXg := by
    rw [hu₀_eq, smul_smul, mul_one_div_cancel hs_pos.ne', one_smul, add_sub_cancel_right]
  have hortho : ∀ w : TangentSpace I x,
      PseudoEuclidean.minkowskiInner u₀ (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w) = 0 := by
    intro w
    set dXw : Fin 4 → ℝ := mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w
    have h1 : PseudoEuclidean.minkowskiInner T₀ dXw = -inner ℝ g w := by
      rw [PseudoEuclidean.minkowskiInner_comm]
      have hgrad := inner_mgradient_minkowskiTimeFunction I T₀ hX w
      dsimp only [g, τ, dXw] at *
      linarith
    have h2 : PseudoEuclidean.minkowskiInner dXg dXw = inner ℝ g w := by
      dsimp only [dXg, dXw]
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact hiso g w
    rw [hu₀_eq, PseudoEuclidean.minkowskiInner_def, PseudoEuclidean.signedInner_smul_left,
      PseudoEuclidean.signedInner_add_left, ← PseudoEuclidean.minkowskiInner_def,
      ← PseudoEuclidean.minkowskiInner_def, h1, h2]
    ring
  have hunit : PseudoEuclidean.minkowskiInner u₀ u₀ = -1 := by
    have hTg : PseudoEuclidean.minkowskiInner T₀ dXg = -‖g‖ ^ 2 := by
      rw [PseudoEuclidean.minkowskiInner_comm]
      have hgrad := inner_mgradient_minkowskiTimeFunction I T₀ hX g
      rw [real_inner_self_eq_norm_sq] at hgrad
      dsimp only [g, τ, dXg] at *
      rw [mvfderiv_apply_eq_mfderiv_apply]
      linarith
    have hgg : PseudoEuclidean.minkowskiInner dXg dXg = ‖g‖ ^ 2 := by
      dsimp only [dXg]
      rw [mvfderiv_apply_eq_mfderiv_apply, hiso g g, real_inner_self_eq_norm_sq]
    have hsum_norm : PseudoEuclidean.minkowskiInner (T₀ + dXg) (T₀ + dXg) = -(1 + ‖g‖ ^ 2) := by
      simp only [PseudoEuclidean.minkowskiInner_def, PseudoEuclidean.signedInner_add_left,
        PseudoEuclidean.signedInner_add_right]
      simp only [← PseudoEuclidean.minkowskiInner_def, PseudoEuclidean.minkowskiInner_comm dXg T₀,
        hT.1, hTg, hgg]
      ring
    rw [hu₀_eq, PseudoEuclidean.minkowskiInner_def, PseudoEuclidean.signedInner_smul_left,
      PseudoEuclidean.signedInner_smul_right, ← PseudoEuclidean.minkowskiInner_def, hsum_norm]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp [hs_ne]
    nlinarith [hs_sq]
  exact ⟨hdecomp, hortho, hunit⟩

/-- When the reference time function `τ = -⟨X, T₀⟩` is constant, `minkowskiReferenceNormalU₀`
reduces identically to `T₀`. -/
theorem minkowskiReferenceNormalU₀_eq_of_const [FiniteDimensional ℝ E]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {X : M → Fin 4 → ℝ} {T₀ : Fin 4 → ℝ} {c : ℝ}
    (hconst : ∀ y : M, minkowskiTimeFunction X T₀ y = c) (x : M) :
    minkowskiReferenceNormalU₀ I X T₀ x = T₀ := by
  have hτ_eq : minkowskiTimeFunction X T₀ = fun _ : M ↦ c := funext hconst
  rw [minkowskiReferenceNormalU₀, hτ_eq, TauCeti.Manifold.mgradient_const, Pi.zero_apply,
    map_zero, add_zero, norm_zero]
  simp

/-- When the reference time function `τ = -⟨X, T₀⟩` is constant, any differentiable normal
section `v₀ : M → Fin 4 → ℝ` orthogonal to `u₀` has `⟨dv₀(w), u₀⟩ = 0` (`α_{v₀} = 0`,
`Main.tex:150, 345`). -/
theorem minkowskiInner_mvfderiv_referenceNormalU₀_eq_zero_of_const [FiniteDimensional ℝ E]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {X v₀ : M → Fin 4 → ℝ} {T₀ : Fin 4 → ℝ} {c : ℝ}
    (hconst : ∀ y : M, minkowskiTimeFunction X T₀ y = c)
    (hortho : ∀ y : M,
      PseudoEuclidean.minkowskiInner (v₀ y) (minkowskiReferenceNormalU₀ I X T₀ y) = 0)
    {x : M} (hv₀ : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) v₀ x) (w : TangentSpace I x) :
    PseudoEuclidean.minkowskiInner (mvfderiv I v₀ x w) (minkowskiReferenceNormalU₀ I X T₀ x) =
      0 := by
  have hu₀ : ∀ y : M, minkowskiReferenceNormalU₀ I X T₀ y = T₀ :=
    minkowskiReferenceNormalU₀_eq_of_const I hconst
  have hzero : (minkowskiTimeFunctional T₀ ∘ v₀) = fun _ : M ↦ (0 : ℝ) := by
    funext y
    dsimp only [Function.comp_apply]
    rw [minkowskiTimeFunctional_apply, ← hu₀ y, hortho y, neg_zero]
  have hd : HasMFDerivAt I 𝓘(ℝ) (minkowskiTimeFunctional T₀ ∘ v₀) x
      ((minkowskiTimeFunctional T₀).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) v₀ x)) :=
    (minkowskiTimeFunctional T₀).hasMFDerivAt.comp x hv₀.hasMFDerivAt
  have h1 : (mfderiv I 𝓘(ℝ) (minkowskiTimeFunctional T₀ ∘ v₀) x) w =
      -PseudoEuclidean.minkowskiInner (mvfderiv I v₀ x w) T₀ := by
    rw [hd.mfderiv]
    change -PseudoEuclidean.minkowskiInner (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) v₀ x w) T₀ = _
    rw [mvfderiv_apply_eq_mfderiv_apply]
  have h2 : (mfderiv I 𝓘(ℝ) (minkowskiTimeFunctional T₀ ∘ v₀) x) w = 0 := by
    rw [hzero, mfderiv_const, zero_apply]
  rw [hu₀ x]
  exact neg_eq_zero.mp (h1.symm.trans h2)

end ManifoldTime

end MinkowskiTime

/-! ### 2. Minkowski Second Fundamental Form & Mean Curvature Trace `⟨H₀, T₀⟩ = -Δτ` -/

section SecondFundamentalFormTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Second fundamental form pairing with `T₀`:** for a $C^2$ immersion
`X : M → ℝ^{3,1}` with Gauss formula `D_w(dX(W)) = dX(∇^M_w W) + II₀(w, W)` along a
metric-compatible connection `cov` on `M`, pairing `II₀(w, u)` with `T₀` yields
`-⟪u, ∇^M_w(∇τ)⟫`. -/
theorem minkowskiInner_secondFundamentalForm_timeVec
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov_metric : ∀ (U W : ∀ x : M, TangentSpace I x) (x : M),
      MDiffAt (T% U) x → MDiffAt (T% W) x →
      ∀ w : TangentSpace I x,
        mvfderiv I (fun y ↦ inner ℝ (U y) (W y)) x w =
          inner ℝ (cov U x w) (W x) + inner ℝ (U x) (cov W x w))
    {X : M → Fin 4 → ℝ} (T₀ : Fin 4 → ℝ)
    (hX : ContMDiff I 𝓘(ℝ, Fin 4 → ℝ) 2 X)
    {x : M} (II₀ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (Fin 4 → ℝ))
    (hgauss : ∀ (W : ∀ y : M, TangentSpace I y),
      MDiffAt (T% W) x →
      ∀ w : TangentSpace I x,
        mvfderiv I (fun y ↦ mvfderiv I X y (W y)) x w =
          mvfderiv I X x (cov W x w) + II₀ w (W x))
    (w u : TangentSpace I x) :
    PseudoEuclidean.minkowskiInner (II₀ w u) T₀ =
      -inner ℝ u (cov (TauCeti.Manifold.mgradient I (minkowskiTimeFunction X T₀)) x w) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let τ := minkowskiTimeFunction X T₀
  have hτ : ContMDiff I 𝓘(ℝ) 2 τ :=
    (minkowskiTimeFunctional T₀).contDiff.contMDiff.comp hX
  have hτ_11 : ContMDiff I 𝓘(ℝ) (1 + 1) τ := by simpa only [one_add_one_eq_two] using hτ
  have hgrad_md : MDiff (T% (TauCeti.Manifold.mgradient I τ)) :=
    (TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1) hτ_11).mdifferentiable one_ne_zero
  let W : ∀ y : M, TangentSpace I y := FiberBundle.extend E u
  have hW_md : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E u
  have hWx : W x = u := FiberBundle.extend_apply_self E u
  have hX_md : MDifferentiable I 𝓘(ℝ, Fin 4 → ℝ) X :=
    hX.mdifferentiable two_ne_zero
  have hd_pair : mvfderiv I (fun y ↦ -PseudoEuclidean.minkowskiInner
      (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X y (W y)) T₀) x w =
      -PseudoEuclidean.minkowskiInner (mvfderiv I (fun y ↦ mvfderiv I X y (W y)) x w) T₀ := by
    have hfun : (fun y ↦ -PseudoEuclidean.minkowskiInner
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X y (W y)) T₀) =
        minkowskiTimeFunctional T₀ ∘ (fun y ↦ mvfderiv I X y (W y)) := by
      funext y
      simp only [mvfderiv_apply_eq_mfderiv_apply]
      rfl
    have hX_cont : ContMDiff I 𝓘(ℝ, Fin 4 → ℝ) (1 + 1) X := by
      simpa only [one_add_one_eq_two] using hX
    have hW_cont : ContMDiffAt I I.tangent 1 (T% W) x :=
      FiberBundle.contMDiffAt_extend (k := 1) I E u
    have hdiff : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ mvfderiv I X y (W y)) x := by
      have htm : ContMDiffAt I (𝓘(ℝ, Fin 4 → ℝ)).tangent 1
          (fun y ↦ tangentMap I 𝓘(ℝ, Fin 4 → ℝ) X ⟨y, W y⟩) x :=
        ((hX_cont x).contMDiffAt_tangentMap (m := 1) le_rfl).comp x hW_cont
      have hsnd : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ))
          𝓘(ℝ, Fin 4 → ℝ) 1 (fun q : ModelProd (Fin 4 → ℝ) (Fin 4 → ℝ) ↦ q.2) := by
        rw [contMDiff_iff]
        refine ⟨continuous_snd, fun _ _ ↦ ?_⟩
        exact contDiffOn_snd
      have htriv : ContMDiff (𝓘(ℝ, Fin 4 → ℝ)).tangent 𝓘(ℝ, Fin 4 → ℝ) 1
          (fun p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ↦
            (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, Fin 4 → ℝ)) p).2) :=
        hsnd.comp contMDiff_tangentBundleModelSpaceHomeomorph
      have heq : (fun y ↦ mvfderiv I X y (W y)) =
          (fun p : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ↦
            (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, Fin 4 → ℝ)) p).2) ∘
          (fun y ↦ tangentMap I 𝓘(ℝ, Fin 4 → ℝ) X ⟨y, W y⟩) := by
        funext y
        simp only [Function.comp_apply, tangentMap, mvfderiv_apply_eq_mfderiv_apply]
        rfl
      rw [heq]
      exact (htriv.contMDiffAt.comp x htm).mdifferentiableAt one_ne_zero
    have hd : HasMFDerivAt I 𝓘(ℝ) (minkowskiTimeFunctional T₀ ∘
        (fun y ↦ mvfderiv I X y (W y))) x
        ((minkowskiTimeFunctional T₀).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ mvfderiv I X y (W y)) x)) :=
      (minkowskiTimeFunctional T₀).hasMFDerivAt.comp x hdiff.hasMFDerivAt
    rw [hfun]
    change (mfderiv I 𝓘(ℝ) (minkowskiTimeFunctional T₀ ∘
        (fun y ↦ mvfderiv I X y (W y))) x) w = _
    rw [hd.mfderiv]
    rfl
  have hpair_eq : (fun y ↦ -PseudoEuclidean.minkowskiInner
      (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X y (W y)) T₀) =
      fun y ↦ inner ℝ (W y) (TauCeti.Manifold.mgradient I τ y) := by
    funext y
    rw [real_inner_comm, inner_mgradient_minkowskiTimeFunction I T₀ (hX_md y) (W y)]
  rw [hpair_eq, hcov_metric W (TauCeti.Manifold.mgradient I τ) x hW_md (hgrad_md x) w] at hd_pair
  rw [hgauss W hW_md w, hWx] at hd_pair
  rw [PseudoEuclidean.minkowskiInner_def, PseudoEuclidean.signedInner_add_left,
    ← PseudoEuclidean.minkowskiInner_def, ← PseudoEuclidean.minkowskiInner_def] at hd_pair
  simp only [mvfderiv_apply_eq_mfderiv_apply] at hd_pair
  have htang : -PseudoEuclidean.minkowskiInner
      (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x (cov W x w)) T₀ =
      inner ℝ (cov W x w) (TauCeti.Manifold.mgradient I τ x) := by
    rw [real_inner_comm, inner_mgradient_minkowskiTimeFunction I T₀ (hX_md x) (cov W x w)]
  linarith

/-- **Minkowski mean curvature trace identity (`⟨H₀, T₀⟩ = -Δτ`).** Summing `II₀(e_i, e_i)` over
any orthonormal basis `{e_i}` of `T_x M` gives `⟨H₀(x), T₀⟩ = -laplaceBeltrami I τ x`. -/
theorem minkowskiInner_meanCurvature_timeVec_eq_neg_laplaceBeltrami
    {X : M → Fin 4 → ℝ} (T₀ : Fin 4 → ℝ)
    (hX : ContMDiff I 𝓘(ℝ, Fin 4 → ℝ) 2 X)
    {x : M} (II₀ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] (Fin 4 → ℝ))
    (hgauss : ∀ (W : ∀ y : M, TangentSpace I y),
      MDiffAt (T% W) x →
      ∀ w : TangentSpace I x,
        mvfderiv I (fun y ↦ mvfderiv I X y (W y)) x w =
          mvfderiv I X x ((CovariantDerivative.leviCivitaConnection I M) W x w) + II₀ w (W x))
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    PseudoEuclidean.minkowskiInner (∑ i : ι, II₀ (b i) (b i)) T₀ =
      -TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X T₀) x := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [PseudoEuclidean.minkowskiInner_def, PseudoEuclidean.signedInner_sum_left,
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I (minkowskiTimeFunction X T₀) x b,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← PseudoEuclidean.minkowskiInner_def, TauCeti.Manifold.hessian_def]
  rw [minkowskiInner_secondFundamentalForm_timeVec I cov
    (fun U W y hU hW w ↦ hmc.mvfderiv_inner_eq (fun _ ↦ w) hU hW) T₀ hX II₀ hgauss
    (b i) (b i), real_inner_comm]

end SecondFundamentalFormTrace

/-! ### 3. Lorentz Boost Splitting & Constant-$\tau$ Isometric Embedding into $\mathbb{R}^3$ -/

section LorentzBoostReduction

/-- Forward Lorentz boost formula mapping `![1, 0, 0, 0]` to `T₀`. -/
def minkowskiBoostFwd (T₀ x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let γ := T₀ 0
  let vx := T₀ 1 * x 1 + T₀ 2 * x 2 + T₀ 3 * x 3
  ![γ * x 0 + vx,
    x 0 * T₀ 1 + x 1 + (vx / (γ + 1)) * T₀ 1,
    x 0 * T₀ 2 + x 2 + (vx / (γ + 1)) * T₀ 2,
    x 0 * T₀ 3 + x 3 + (vx / (γ + 1)) * T₀ 3]

/-- Inverse Lorentz boost formula mapping `T₀` back to `![1, 0, 0, 0]`. -/
def minkowskiBoostInv (T₀ y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let γ := T₀ 0
  let vy := T₀ 1 * y 1 + T₀ 2 * y 2 + T₀ 3 * y 3
  ![γ * y 0 - vy,
    -y 0 * T₀ 1 + y 1 + (vy / (γ + 1)) * T₀ 1,
    -y 0 * T₀ 2 + y 2 + (vy / (γ + 1)) * T₀ 2,
    -y 0 * T₀ 3 + y 3 + (vy / (γ + 1)) * T₀ 3]

private lemma boostFwd_spatial_dot {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (x : Fin 4 → ℝ) :
    T₀ 1 * minkowskiBoostFwd T₀ x 1 + T₀ 2 * minkowskiBoostFwd T₀ x 2 +
        T₀ 3 * minkowskiBoostFwd T₀ x 3 =
      x 0 * (T₀ 0 ^ 2 - 1) + T₀ 0 * (T₀ 1 * x 1 + T₀ 2 * x 2 + T₀ 3 * x 3) := by
  have hinner : -T₀ 0 * T₀ 0 + T₀ 1 * T₀ 1 + T₀ 2 * T₀ 2 + T₀ 3 * T₀ 3 + 1 = 0 := by
    have h1 := hT.1
    rw [PseudoEuclidean.minkowskiInner_apply] at h1
    linarith
  have hγ : 0 < T₀ 0 + 1 := by linarith [hT.2]
  simp [minkowskiBoostFwd]
  field_simp [hγ.ne']
  linear_combination
    (x 0 * (T₀ 0 + 1) + (T₀ 1 * x 1 + T₀ 2 * x 2 + T₀ 3 * x 3)) * hinner

private lemma boostInv_spatial_dot {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (y : Fin 4 → ℝ) :
    T₀ 1 * minkowskiBoostInv T₀ y 1 + T₀ 2 * minkowskiBoostInv T₀ y 2 +
        T₀ 3 * minkowskiBoostInv T₀ y 3 =
      -y 0 * (T₀ 0 ^ 2 - 1) + T₀ 0 * (T₀ 1 * y 1 + T₀ 2 * y 2 + T₀ 3 * y 3) := by
  have hinner : -T₀ 0 * T₀ 0 + T₀ 1 * T₀ 1 + T₀ 2 * T₀ 2 + T₀ 3 * T₀ 3 + 1 = 0 := by
    have h1 := hT.1
    rw [PseudoEuclidean.minkowskiInner_apply] at h1
    linarith
  have hγ : 0 < T₀ 0 + 1 := by linarith [hT.2]
  simp [minkowskiBoostInv]
  field_simp [hγ.ne']
  linear_combination
    (-y 0 * (T₀ 0 + 1) + (T₀ 1 * y 1 + T₀ 2 * y 2 + T₀ 3 * y 3)) * hinner

/-- Left-inverse property of `minkowskiBoostFwd` and `minkowskiBoostInv` for future-pointing unit
timelike `T₀`. -/
theorem minkowskiBoostInv_boostFwd {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (x : Fin 4 → ℝ) :
    minkowskiBoostInv T₀ (minkowskiBoostFwd T₀ x) = x := by
  have hγ : 0 < T₀ 0 + 1 := by linarith [hT.2]
  have hdot := boostFwd_spatial_dot hT x
  ext i
  fin_cases i
  · simp only [minkowskiBoostInv, Fin.zero_eta, Matrix.cons_val_zero]
    rw [hdot]
    simp [minkowskiBoostFwd]
    ring
  · simp only [minkowskiBoostInv, Fin.mk_one, Matrix.cons_val_one]
    rw [hdot]
    simp [minkowskiBoostFwd]
    field_simp [hγ.ne']
    ring
  · change minkowskiBoostInv T₀ (minkowskiBoostFwd T₀ x) 2 = x 2
    simp only [minkowskiBoostInv, Matrix.cons_val_two]
    rw [hdot]
    simp [minkowskiBoostFwd]
    field_simp [hγ.ne']
    ring
  · change minkowskiBoostInv T₀ (minkowskiBoostFwd T₀ x) 3 = x 3
    simp only [minkowskiBoostInv, Matrix.cons_val_three]
    rw [hdot]
    simp [minkowskiBoostFwd]
    field_simp [hγ.ne']
    ring

/-- Right-inverse property of `minkowskiBoostFwd` and `minkowskiBoostInv` for future-pointing
unit timelike `T₀`. -/
theorem minkowskiBoostFwd_boostInv {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (y : Fin 4 → ℝ) :
    minkowskiBoostFwd T₀ (minkowskiBoostInv T₀ y) = y := by
  have hγ : 0 < T₀ 0 + 1 := by linarith [hT.2]
  have hdot := boostInv_spatial_dot hT y
  ext i
  fin_cases i
  · simp only [minkowskiBoostFwd, Fin.zero_eta, Matrix.cons_val_zero]
    rw [hdot]
    simp [minkowskiBoostInv]
    ring
  · simp only [minkowskiBoostFwd, Fin.mk_one, Matrix.cons_val_one]
    rw [hdot]
    simp [minkowskiBoostInv]
    field_simp [hγ.ne']
    ring
  · change minkowskiBoostFwd T₀ (minkowskiBoostInv T₀ y) 2 = y 2
    simp only [minkowskiBoostFwd, Matrix.cons_val_two]
    rw [hdot]
    simp [minkowskiBoostInv]
    field_simp [hγ.ne']
    ring
  · change minkowskiBoostFwd T₀ (minkowskiBoostInv T₀ y) 3 = y 3
    simp only [minkowskiBoostFwd, Matrix.cons_val_three]
    rw [hdot]
    simp [minkowskiBoostInv]
    field_simp [hγ.ne']
    ring

/-- Explicit Lorentz boost linear equivalence on `Fin 4 → ℝ` mapping the standard time vector
`![1, 0, 0, 0]` to any future-pointing unit timelike vector `T₀` (`IsFutureTimelikeMinkowski T₀`).
When `¬ IsFutureTimelikeMinkowski T₀`, defaults to the identity equivalence. -/
def minkowskiBoostEquiv (T₀ : Fin 4 → ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := by
  classical
  exact if hT : IsFutureTimelikeMinkowski T₀ then
    { toFun := minkowskiBoostFwd T₀
      invFun := minkowskiBoostInv T₀
      left_inv := minkowskiBoostInv_boostFwd hT
      right_inv := minkowskiBoostFwd_boostInv hT
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [minkowskiBoostFwd] <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [minkowskiBoostFwd] <;> ring }
  else LinearEquiv.refl ℝ (Fin 4 → ℝ)

/-- Evaluation of `minkowskiBoostEquiv T₀` when `IsFutureTimelikeMinkowski T₀`. -/
theorem minkowskiBoostEquiv_apply {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (x : Fin 4 → ℝ) :
    minkowskiBoostEquiv T₀ x = minkowskiBoostFwd T₀ x := by
  simp only [minkowskiBoostEquiv]
  split_ifs
  rfl

/-- Evaluation of `(minkowskiBoostEquiv T₀).symm` when `IsFutureTimelikeMinkowski T₀`. -/
theorem minkowskiBoostEquiv_symm_apply {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (y : Fin 4 → ℝ) :
    (minkowskiBoostEquiv T₀).symm y = minkowskiBoostInv T₀ y := by
  simp only [minkowskiBoostEquiv]
  split_ifs
  rfl

/-- `minkowskiBoostEquiv T₀` maps `![1, 0, 0, 0]` to `T₀` whenever
`IsFutureTimelikeMinkowski T₀`. -/
theorem minkowskiBoostEquiv_stdBasis_zero {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀) :
    minkowskiBoostEquiv T₀ ![1, 0, 0, 0] = T₀ := by
  rw [minkowskiBoostEquiv_apply hT]
  ext i
  fin_cases i <;>
    simp [minkowskiBoostFwd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]

/-- `minkowskiBoostEquiv T₀` preserves the Minkowski inner product on `Fin 4 → ℝ`. -/
theorem minkowskiInner_minkowskiBoostEquiv {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (x y : Fin 4 → ℝ) :
    PseudoEuclidean.minkowskiInner (minkowskiBoostEquiv T₀ x) (minkowskiBoostEquiv T₀ y) =
      PseudoEuclidean.minkowskiInner x y := by
  have hinner : -T₀ 0 * T₀ 0 + T₀ 1 * T₀ 1 + T₀ 2 * T₀ 2 + T₀ 3 * T₀ 3 + 1 = 0 := by
    have h1 := hT.1
    rw [PseudoEuclidean.minkowskiInner_apply] at h1
    linarith
  have hγ : 0 < T₀ 0 + 1 := by linarith [hT.2]
  rw [minkowskiBoostEquiv_apply hT, minkowskiBoostEquiv_apply hT]
  simp [minkowskiBoostFwd, PseudoEuclidean.minkowskiInner_apply]
  field_simp [hγ.ne']
  set vx := T₀ 1 * x 1 + T₀ 2 * x 2 + T₀ 3 * x 3
  set vy := T₀ 1 * y 1 + T₀ 2 * y 2 + T₀ 3 * y 3
  linear_combination
    (x 0 * y 0 * (T₀ 0 + 1) ^ 2 + (x 0 * vy + y 0 * vx) * (T₀ 0 + 1) + vx * vy) * hinner

/-- The `0`-th coordinate of `(minkowskiBoostEquiv T₀).symm v` is `-⟨v, T₀⟩`. -/
theorem minkowskiBoostEquiv_symm_apply_zero {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀)
    (v : Fin 4 → ℝ) :
    (minkowskiBoostEquiv T₀).symm v 0 = -PseudoEuclidean.minkowskiInner v T₀ := by
  rw [minkowskiBoostEquiv_symm_apply hT]
  simp only [minkowskiBoostInv, PseudoEuclidean.minkowskiInner_apply, Matrix.cons_val_zero]
  ring

/-- Spatial projection `ℝ^{3,1} → EuclideanSpace ℝ (Fin 3)` onto the orthogonal complement `T₀^⊥`
via `(minkowskiBoostEquiv T₀).symm`. -/
def minkowskiSpatialSliceProjection (T₀ : Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j : Fin 3 ↦ (minkowskiBoostEquiv T₀).symm v j.succ)

/-- Continuous linear map underlying `minkowskiSpatialSliceProjection T₀`. -/
def minkowskiSpatialSliceCLM (T₀ : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := minkowskiSpatialSliceProjection T₀
     map_add' := fun u v ↦ by
       ext j
       simp [minkowskiSpatialSliceProjection]
     map_smul' := fun c v ↦ by
       ext j
       simp [minkowskiSpatialSliceProjection] } :
    (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap

section EmbeddingReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A `C^r` isometric embedding of a Riemannian manifold `M` into 4D Minkowski spacetime
`(ℝ^{3,1}, minkowskiInner)`. -/
def IsMinkowskiIsometricEmbedding (r : ℕ∞ω) (X : M → Fin 4 → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, Fin 4 → ℝ) r X ∧ Topology.IsEmbedding X ∧
    ∀ x (u w : TangentSpace I x),
      PseudoEuclidean.minkowskiInner (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x u)
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w) = inner ℝ u w

/-- **Constant-time Minkowski embeddings induce $\mathbb{R}^3$ isometric embeddings.** If
`X : M → ℝ^{3,1}` is a `C^r` (`1 ≤ r`) Minkowski isometric embedding whose time function
`τ = -⟨X, T₀⟩` is constant (`τ ≡ c`), then projecting onto `T₀^⊥` yields a `C^r` Riemannian
isometric embedding of `M` into `EuclideanSpace ℝ (Fin 3)`. -/
theorem isIsometricEmbedding_spatialSlice_of_const_time [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    {X : M → Fin 4 → ℝ} {T₀ : Fin 4 → ℝ} {c : ℝ}
    (hX : IsMinkowskiIsometricEmbedding I r X)
    (hT : IsFutureTimelikeMinkowski T₀)
    (hconst : ∀ x : M, minkowskiTimeFunction X T₀ x = c) :
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r
      (minkowskiSpatialSliceProjection T₀ ∘ X) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  let proj := minkowskiSpatialSliceCLM T₀
  have hproj_apply : minkowskiSpatialSliceProjection T₀ ∘ X = proj ∘ X := rfl
  let ι : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ :=
    fun y ↦ minkowskiBoostEquiv T₀ (Fin.cons c (WithLp.ofLp y))
  have hι_cont : Continuous ι :=
    (minkowskiBoostEquiv T₀).toLinearMap.continuous_of_finiteDimensional.comp
      ((continuous_pi fun i ↦ by
        cases i using Fin.cases with
        | zero => exact continuous_const
        | succ j =>
          exact (continuous_apply j).comp
            (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).continuous_of_finiteDimensional))
  have hretract : ∀ x : M, ι (proj (X x)) = X x := by
    intro x
    have h0 : (minkowskiBoostEquiv T₀).symm (X x) 0 = c := by
      rw [minkowskiBoostEquiv_symm_apply_zero hT, ← minkowskiTimeFunction_def, hconst x]
    have hcons : Fin.cons c (WithLp.ofLp (proj (X x))) = (minkowskiBoostEquiv T₀).symm (X x) := by
      ext i
      cases i using Fin.cases with
      | zero => exact h0.symm
      | succ j => rfl
    dsimp only [ι]
    rw [hcons, (minkowskiBoostEquiv T₀).apply_symm_apply]
  have hemb_top : Topology.IsEmbedding (proj ∘ X) := by
    have hcomp_emb : Topology.IsEmbedding (ι ∘ (proj ∘ X)) := by
      have hfun : ι ∘ (proj ∘ X) = X := funext hretract
      rw [hfun]
      exact hX.2.1
    exact hcomp_emb.of_comp (proj.continuous.comp hX.2.1.continuous) hι_cont
  have hsmooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r (proj ∘ X) :=
    proj.contDiff.contMDiff.comp hX.1
  have hmf : ∀ (x : M) (u : TangentSpace I x),
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (proj ∘ X) x u =
        proj (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x u) := by
    intro x u
    have hX_md : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) X x :=
      hX.1.mdifferentiable hr0 x
    have hcomp : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (proj ∘ X) x
        (proj.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x)) :=
      proj.hasMFDerivAt.comp x hX_md.hasMFDerivAt
    rw [hcomp.mfderiv]; rfl
  have hinner : ∀ (x : M) (u w : TangentSpace I x),
      inner ℝ (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (proj ∘ X) x u)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (proj ∘ X) x w) = inner ℝ u w := by
    intro x u w
    have hX_md : MDifferentiableAt I 𝓘(ℝ, Fin 4 → ℝ) X x :=
      hX.1.mdifferentiable hr0 x
    set dXu : Fin 4 → ℝ := mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x u
    set dXw : Fin 4 → ℝ := mfderiv I 𝓘(ℝ, Fin 4 → ℝ) X x w
    have hzero_u : (minkowskiBoostEquiv T₀).symm dXu 0 = 0 := by
      rw [minkowskiBoostEquiv_symm_apply_zero hT]
      dsimp only [dXu]
      rw [← mvfderiv_minkowskiTimeFunction I T₀ hX_md u]
      have hτ_eq : minkowskiTimeFunction X T₀ = fun _ : M ↦ c := funext hconst
      rw [hτ_eq, mvfderiv_const, zero_apply]
    have hzero_w : (minkowskiBoostEquiv T₀).symm dXw 0 = 0 := by
      rw [minkowskiBoostEquiv_symm_apply_zero hT]
      dsimp only [dXw]
      rw [← mvfderiv_minkowskiTimeFunction I T₀ hX_md w]
      have hτ_eq : minkowskiTimeFunction X T₀ = fun _ : M ↦ c := funext hconst
      rw [hτ_eq, mvfderiv_const, zero_apply]
    rw [hmf x u, hmf x w]
    change inner ℝ (minkowskiSpatialSliceProjection T₀ dXu)
        (minkowskiSpatialSliceProjection T₀ dXw) = inner ℝ u w
    rw [← hX.2.2 x u w]
    change inner ℝ (minkowskiSpatialSliceProjection T₀ dXu)
        (minkowskiSpatialSliceProjection T₀ dXw) =
      PseudoEuclidean.minkowskiInner dXu dXw
    nth_rw 2 [← (minkowskiBoostEquiv T₀).apply_symm_apply dXu,
      ← (minkowskiBoostEquiv T₀).apply_symm_apply dXw]
    rw [minkowskiInner_minkowskiBoostEquiv hT,
      EuclideanSpace.inner_eq_star_dotProduct, PseudoEuclidean.minkowskiInner_apply,
      dotProduct, Fin.sum_univ_three]
    simp [minkowskiSpatialSliceProjection, hzero_u, hzero_w]
    ring
  rw [hproj_apply,
    PaperLib.Geometry.Riemannian.isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding]
  refine ⟨?_, hemb_top⟩
  rw [PaperLib.Geometry.Riemannian.isIsometricImmersion_iff_contMDiff_inner_mfderiv hr]
  exact ⟨hsmooth, hinner⟩

/-- **Non-$\mathbb{R}^3$-embeddability precludes constant-$\tau$ Minkowski embeddings.** If `M`
admits no `C^r` (`1 ≤ r`) isometric embedding into `EuclideanSpace ℝ (Fin 3)`, then for every
`C^r` Minkowski isometric embedding `X : M → ℝ^{3,1}` and every future-pointing unit timelike
`T₀`, the reference time function `τ = -⟨X, T₀⟩` is non-constant on `M`. -/
theorem not_const_minkowskiTimeFunction_of_not_isometricEmbedding_R3 [I.Boundaryless]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r)
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r X₀)
    {X : M → Fin 4 → ℝ} (hX : IsMinkowskiIsometricEmbedding I r X)
    {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀) :
    ¬ ∃ c : ℝ, ∀ x : M, minkowskiTimeFunction X T₀ x = c := by
  rintro ⟨c, hconst⟩
  exact hno_emb ⟨minkowskiSpatialSliceProjection T₀ ∘ X,
    isIsometricEmbedding_spatialSlice_of_const_time I hr hX hT hconst⟩

/-- On a closed connected smooth Riemannian manifold `M` admitting no `C^∞` isometric embedding into
`EuclideanSpace ℝ (Fin 3)`, for every `C^∞` Minkowski isometric embedding `X : M → ℝ^{3,1}` and
every future-pointing unit timelike `T₀`, the Laplacian `Δ_M τ` of `τ = -⟨X, T₀⟩` cannot vanish
identically on `M`. -/
theorem exists_laplaceBeltrami_minkowskiTimeFunction_ne_zero_of_not_isometricEmbedding_R3
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X₀)
    {X : M → Fin 4 → ℝ} (hX : IsMinkowskiIsometricEmbedding I ∞ X)
    {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀) :
    ∃ x : M, TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X T₀) x ≠ 0 := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by decide)
  by_contra hall
  push Not at hall
  let τ := minkowskiTimeFunction X T₀
  have hτ : ContMDiff I 𝓘(ℝ) ∞ τ :=
    (minkowskiTimeFunctional T₀).contDiff.contMDiff.comp hX.1
  have hτ_11 : ContMDiff I 𝓘(ℝ) (1 + 1) τ := hτ.of_le (by decide)
  have hgrad_cont : Continuous (fun x : M ↦
      (⟨x, TauCeti.Manifold.mgradient I τ x⟩ : TangentBundle I M)) :=
    (TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1) hτ_11).continuous
  have hnorm_cont : Continuous (fun x : M ↦ ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hgrad_cont).pow 2
  have hibp := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
    (hτ.of_le (by norm_num)) (HasCompactSupport.of_compactSpace τ) (hτ.of_le (by norm_num))
  have hlap_zero : ∫ x : M, τ x * TauCeti.Manifold.laplaceBeltrami I τ x
      ∂TauCeti.riemannianVolume I M = 0 := by
    simp only [τ, hall, mul_zero]
    exact MeasureTheory.integral_zero M ℝ
  rw [hlap_zero] at hibp
  have hibp' : ∫ x : M, ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2
      ∂TauCeti.riemannianVolume I M = 0 := by
    have hnorm_eq : (fun x : M ↦ ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) =
        fun x : M ↦ inner ℝ (TauCeti.Manifold.mgradient I τ x)
          (TauCeti.Manifold.mgradient I τ x) := by
      funext x; exact (real_inner_self_eq_norm_sq _).symm
    rw [hnorm_eq]
    linarith
  have hint : Integrable (fun x : M ↦ ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
      (TauCeti.riemannianVolume I M) :=
    hnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae_zero :
      (fun x : M ↦ ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) =ᵐ[TauCeti.riemannianVolume I M] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hibp'
  have hall_sq_zero : ∀ x : M, ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 = 0 :=
    fun x ↦ congrFun (hnorm_cont.ae_eq_iff_eq (TauCeti.riemannianVolume I M) continuous_const
      |>.mp hae_zero) x
  have hgrad_zero : ∀ x : M, TauCeti.Manifold.mgradient I τ x = 0 := fun x ↦ by
    have hsq := hall_sq_zero x
    rwa [sq_eq_zero_iff, norm_eq_zero] at hsq
  have hτ_md : MDifferentiable I 𝓘(ℝ) τ := (hτ.of_le (by norm_num)).mdifferentiable one_ne_zero
  have hloc : IsLocallyConstant τ := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    rw [isOpen_iff_mem_nhds]
    intro z hz
    change τ z = c at hz
    let e := extChartAt I z
    have hopen : IsOpen (e.target ∩ (τ ∘ e.symm) ⁻¹' {c}) := by
      refine (isOpen_extChartAt_target z).isOpen_inter_preimage_of_fderiv_eq_zero (𝕜 := ℝ)
        (fun w hw ↦ ?_) (fun w hw ↦ ?_) {c}
      · have hmd_symm : MDifferentiableWithinAt 𝓘(ℝ, E) I e.symm (Set.range I) w :=
          mdifferentiableWithinAt_extChartAt_symm hw
        rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hmd_symm
        exact ((hτ_md (e.symm w)).comp w hmd_symm).differentiableAt.differentiableWithinAt
      · change fderiv ℝ (τ ∘ e.symm) w = 0
        have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I e.symm w := by
          have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) I e.symm (Set.range I) w :=
            mdifferentiableWithinAt_extChartAt_symm hw
          rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h1
        ext v
        simp only [zero_apply]
        let v' : TangentSpace 𝓘(ℝ, E) w := v
        have hcomp := mvfderiv_comp_apply w (hτ_md (e.symm w)) hmd_symm (v := v')
        have hm := TauCeti.Manifold.inner_mgradient (I := I) (f := τ)
          (mfderiv 𝓘(ℝ, E) I e.symm w v')
        rw [hgrad_zero (e.symm w), inner_zero_left] at hm
        exact (TauCeti.mvfderiv_eq_fderiv_apply (τ ∘ e.symm) w v').symm.trans
          (hcomp.trans hm.symm)
    have hpre : IsOpen (e.source ∩ e ⁻¹' (e.target ∩ (τ ∘ e.symm) ⁻¹' {c})) :=
      (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z) hopen
    refine Filter.mem_of_superset (hpre.mem_nhds ⟨mem_extChartAt_source z,
      mem_extChartAt_target z,
      by simp [Function.comp_apply, e.left_inv (mem_extChartAt_source z), hz]⟩)
      fun y ⟨hy_src, _, hy_val⟩ ↦ ?_
    simp only [Set.mem_preimage, Function.comp_apply, e.left_inv hy_src,
      Set.mem_singleton_iff] at hy_val
    exact hy_val
  rcases isEmpty_or_nonempty M with hempty | hne
  · exact not_const_minkowskiTimeFunction_of_not_isometricEmbedding_R3 I (r := ∞) (by norm_num)
      hno_emb hX hT ⟨0, fun x ↦ hempty.elim x⟩
  · obtain ⟨x₀⟩ := hne
    exact not_const_minkowskiTimeFunction_of_not_isometricEmbedding_R3 I (r := ∞) (by norm_num)
      hno_emb hX hT ⟨τ x₀, fun x ↦ congrFun (hloc.eq_const x₀) x⟩

/-- On a closed connected smooth Riemannian manifold `M` admitting no `C^∞` isometric embedding into
`EuclideanSpace ℝ (Fin 3)`, for every `C^∞` Minkowski isometric embedding `X : M → ℝ^{3,1}` and
every future-pointing unit timelike `T₀`, `∫_M |Δ_M τ| dV > 0` for `τ = -⟨X, T₀⟩`. -/
theorem integral_abs_laplaceBeltrami_pos_of_not_isometricEmbedding_R3
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X₀)
    {X : M → Fin 4 → ℝ} (hX : IsMinkowskiIsometricEmbedding I ∞ X)
    {T₀ : Fin 4 → ℝ} (hT : IsFutureTimelikeMinkowski T₀) :
    0 < ∫ x : M, |TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X T₀) x|
      ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨x₀, hx₀⟩ :=
    exists_laplaceBeltrami_minkowskiTimeFunction_ne_zero_of_not_isometricEmbedding_R3
      I hno_emb hX hT
  have hτ : ContMDiff I 𝓘(ℝ) 2 (minkowskiTimeFunction X T₀) :=
    ((minkowskiTimeFunctional T₀).contDiff.contMDiff.comp hX.1).of_le (by norm_num)
  have hcont : Continuous (fun x : M ↦
      |TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X T₀) x|) :=
    (TauCeti.Manifold.continuous_laplaceBeltrami hτ).abs
  have hint : Integrable (fun x : M ↦
      |TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X T₀) x|)
      (TauCeti.riemannianVolume I M) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlint_pos : 0 < ∫⁻ x : M, ENNReal.ofReal
      |TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X T₀) x|
      ∂TauCeti.riemannianVolume I M :=
    TauCeti.lintegral_riemannianVolume_pos hcont ⟨x₀, abs_pos.mpr hx₀⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_pos] at hlint_pos
  exact hlint_pos

end EmbeddingReduction

end LorentzBoostReduction

/-! ### 4. Equivalence $\langle u, H\rangle = \langle u_0, H_0\rangle$ (`Main.tex:156–161`) -/

section CanonicalGaugeU

/-- **Equivalent canonical gauge condition `⟨u, H⟩ = ⟨u₀, H₀⟩` (`Main.tex:158`).** When `gradTau`
and `gradTau₀` have equal squared norms (`B gradTau gradTau = B₀ gradTau₀ gradTau₀ ≥ 0`) and are
orthogonal to `H` and `H₀`, the canonical gauge `⟨T, H⟩ = ⟨T₀, H₀⟩` is equivalent to
`⟨u, H⟩ = ⟨u₀, H₀⟩`. -/
theorem spacelike_canonical_gauge_u_iff {V V₀ : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V₀] [Module ℝ V₀]
    {B : LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V₀}
    {u H gradTau : V} {u₀ H₀ gradTau₀ : V₀}
    (hgn : B gradTau gradTau = B₀ gradTau₀ gradTau₀) (hgnn : 0 ≤ B gradTau gradTau)
    (hgH : B gradTau H = 0) (hgH₀ : B₀ gradTau₀ H₀ = 0) :
    B (spacelikeRegimeGaugeVector B u gradTau) H =
        B₀ (spacelikeRegimeGaugeVector B₀ u₀ gradTau₀) H₀ ↔
      B u H = B₀ u₀ H₀ := by
  simp only [spacelikeRegimeGaugeVector_def, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hgH, hgH₀, sub_zero, hgn]
  exact mul_left_cancel_iff_of_pos (Real.sqrt_pos.mpr (by linarith))

/-- Pairing of `H = -|H| e_H` with `v = cosh θ · e_H - sinh θ · e_J`:
`⟨H, v⟩ = -|H| cosh θ`. -/
theorem inner_spacelikeCanonicalV_meanCurvature {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {eH eJ : V} (heH : B eH eH = 1) (heHJ : B eH eJ = 0)
    (absH θ : ℝ) :
    B (-absH • eH) (spacelikeCanonicalV eH eJ θ) = -absH * Real.cosh θ := by
  rw [spacelikeCanonicalV_def]
  simp only [map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, heH, heHJ]
  ring

/-- **Canonical mass density inner-product formula (`Main.tex:161`).** In the canonical frames,
`(⟨H, v⟩ - ⟨H₀, v₀⟩) / √(1 + |∇τ|²) = spacelikeMassDensity J normH₀ normH τ x`. -/
theorem spacelikeMassDensity_eq_sub_inner_v
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J 1 F (fun x : M ↦ TangentSpace J x)]
    {V V₀ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₀] [Module ℝ V₀]
    {B : LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V₀}
    {eH eJ : V} (heH : B eH eH = 1) (heHJ : B eH eJ = 0)
    {eH₀ eJ₀ : V₀} (heH₀ : B₀ eH₀ eH₀ = 1) (heHJ₀ : B₀ eH₀ eJ₀ = 0)
    {normH₀ normH τ : M → ℝ} {x : M} (h0 : 0 < normH₀ x) (h : 0 < normH x)
    {θ₀ θ : ℝ}
    (hθ₀ : Real.sinh θ₀ = -TauCeti.Manifold.laplaceBeltrami J τ x /
      (normH₀ x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x))))
    (hθ : Real.sinh θ = -TauCeti.Manifold.laplaceBeltrami J τ x /
      (normH x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
        (TauCeti.Manifold.mgradient J τ x)))) :
    let H := -(normH x) • eH
    let v := spacelikeCanonicalV eH eJ θ
    let H₀ := -(normH₀ x) • eH₀
    let v₀ := spacelikeCanonicalV eH₀ eJ₀ θ₀
    (B H v - B₀ H₀ v₀) /
        Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient J τ x)
          (TauCeti.Manifold.mgradient J τ x)) =
      spacelikeMassDensity J normH₀ normH τ x := by
  dsimp only
  rw [inner_spacelikeCanonicalV_meanCurvature heH heHJ (normH x) θ,
    inner_spacelikeCanonicalV_meanCurvature heH₀ heHJ₀ (normH₀ x) θ₀,
    spacelikeMassDensity_eq_canonical_cosh J (θ₀ := fun _ ↦ θ₀) (θ := fun _ ↦ θ) h0 h hθ₀ hθ]
  ring

end CanonicalGaugeU

end Papers.arxiv_2407_00593
end
