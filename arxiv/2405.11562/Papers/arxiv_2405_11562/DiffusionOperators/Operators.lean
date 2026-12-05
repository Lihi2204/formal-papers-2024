module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Musical Isomorphisms and Riemannian Diffusion Operators

This module formalizes the musical isomorphisms, the codifferential divergence identity, and the
second-order Riemannian diffusion operators in Section 2.2 ("Navier-Stokes equations") of Jukka
Tuomela, *On the restriction of various Laplace operators on submanifolds* (`arXiv:2405.11562`):

* **Musical isomorphisms & divergence**: `flatForm` (`u^♭`), `flatSmooth`, `sharpField` (`α^♯`),
  and `div u = -δ(u^♭)`.
* **Diffusion operators**: `bochnerLaplacian` (`Δ_B u = tr(∇² u)`), `ricciOp` (`Ri(u)`),
  `hodgeLaplacianVec` (`Δ_H u = -♯(dδ + δd)♭ u`), `deformationTensor` (`Σ u`), `tensorDivergence`,
  `symmetricLaplacian` (`L u = div(Σ u)`), and `unifiedDiffusion` (`A_β u = Δ_B u + β Ri(u)`).

## Source correspondence

- `laplace.tex`, Section 2.2 (`\subsection{Navier-Stokes
  equations}`, `\label{ns}`): definitions and basic equivariance/linearity properties of the
  musical isomorphisms and diffusion operators.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2405_11562

/-! ### 1. Musical Isomorphisms and Codifferential Divergence -/

section MusicalIsomorphisms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **musical flat one-form** `u^♭` of a vector field `u`: `u^♭_x(v) = ⟪u x, v 0⟫_ℝ`. -/
def flatForm (u : (x : M) → TangentSpace I x) : RoughForm I M ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (innerSL ℝ (u x))

theorem flatForm_def (u : (x : M) → TangentSpace I x) (x : M) :
    flatForm I u x = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ
      (0 : Fin 1) (innerSL ℝ (u x)) := (rfl)

@[simp, grind =]
theorem flatForm_apply (u : (x : M) → TangentSpace I x) (x : M) (v : Fin 1 → TangentSpace I x) :
    flatForm I u x v = ⟪u x, v 0⟫_ℝ := (rfl)

@[simp]
theorem flatForm_zero : flatForm I (0 : (x : M) → TangentSpace I x) = 0 := by ext x v; simp

theorem flatForm_add (u w : (x : M) → TangentSpace I x) :
    flatForm I (u + w) = flatForm I u + flatForm I w := by ext x v; simp [inner_add_left]

theorem flatForm_smul (c : ℝ) (u : (x : M) → TangentSpace I x) :
    flatForm I (c • u) = c • flatForm I u := by ext x v; simp [real_inner_smul_left]

theorem flatForm_neg (u : (x : M) → TangentSpace I x) :
    flatForm I (-u) = -flatForm I u := by ext x v; simp

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

variable (I) in
/-- The **musical sharp vector field** `α^♯` of a one-form `α`, uniquely determined by
`⟪α^♯ x, v⟫_ℝ = α x ![v]`. -/
def sharpField (α : RoughForm I M ℝ 1) (x : M) : TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
      (0 : Fin 1)).symm (α x))

theorem sharpField_def (α : RoughForm I M ℝ 1) (x : M) :
    sharpField I α x = Riemannian.Tensor.rieszDual (I := I) x
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
        (0 : Fin 1)).symm (α x)) := (rfl)

@[simp, grind =]
theorem inner_sharpField (α : RoughForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    ⟪sharpField I α x, v⟫_ℝ = α x ![v] := by
  rw [sharpField_def, Riemannian.Tensor.inner_rieszDual]
  change α x (fun _ ↦ v) = α x ![v]
  congr 1; ext i; fin_cases i; rfl

@[simp]
theorem sharpField_zero : sharpField I (0 : RoughForm I M ℝ 1) = 0 := by
  funext x; exact ext_inner_right ℝ fun _ ↦ by simp

theorem sharpField_add (α β : RoughForm I M ℝ 1) :
    sharpField I (α + β) = sharpField I α + sharpField I β := by
  funext x; exact ext_inner_right ℝ fun _ ↦ by simp [inner_add_left]

theorem sharpField_smul (c : ℝ) (α : RoughForm I M ℝ 1) :
    sharpField I (c • α) = c • sharpField I α := by
  funext x; exact ext_inner_right ℝ fun _ ↦ by simp [real_inner_smul_left]

@[simp]
theorem sharpField_neg (α : RoughForm I M ℝ 1) : sharpField I (-α) = -sharpField I α := by
  funext x; exact ext_inner_right ℝ fun _ ↦ by simp

@[simp]
theorem sharpField_flatForm (u : (x : M) → TangentSpace I x) :
    sharpField I (flatForm I u) = u := by
  funext x; exact ext_inner_right ℝ fun _ ↦ by simp

@[simp]
theorem flatForm_sharpField (α : RoughForm I M ℝ 1) : flatForm I (sharpField I α) = α := by
  ext x v; rw [flatForm_apply, inner_sharpField]
  congr 1; ext i; fin_cases i; rfl

theorem sharpField_eq_zero_iff (α : RoughForm I M ℝ 1) : sharpField I α = 0 ↔ α = 0 :=
  ⟨fun h ↦ by rw [← flatForm_sharpField (I := I) α, h, flatForm_zero],
   fun h ↦ by rw [h, sharpField_zero]⟩

end MusicalIsomorphisms

section SmoothMusical

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The musical flat one-form of a smooth vector field is smooth. -/
theorem isSmoothForm_flatForm {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) :
    IsSmoothForm I ∞ (flatForm I u) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  let e := trivializationAt E (TangentSpace I) x
  have he : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x)
  let s : (y : M) → TangentSpace I y := fun y ↦
    ∑ j, (Module.finBasis ℝ E).repr (v 0) j • e.localFrame (Module.finBasis ℝ E) j y
  have hs : CMDiffAt ∞ (T% s) x := ContMDiffAt.sum_section fun j _ ↦ contMDiffAt_const.smul_section
    ((e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) j).contMDiffAt he)
  have hinner : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ⟪u y, s y⟫_ℝ) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (b := id) (hu x) hs
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  have heq : e.symmL ℝ y (v 0) = s y := by
    conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr (v 0), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame _ hy j]
  change ⟪u y, e.symmL ℝ y (v 0)⟫_ℝ = ⟪u y, s y⟫_ℝ; rw [heq]

variable (I) in
/-- The smooth musical flat one-form `u^♭` associated to a smooth vector field `u`. -/
def flatSmooth {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) : SmoothForm I M ℝ 1 :=
  ⟨flatForm I u, mem_smoothBundleForms.mpr ((isSmoothBundleForm_def ∞ _).mpr
    ((isSmoothForm_def ∞ _).mp (isSmoothForm_flatForm hu)))⟩

@[simp]
theorem coe_flatSmooth {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) :
    (flatSmooth I hu : RoughForm I M ℝ 1) = flatForm I u := (rfl)

theorem flatSmooth_apply {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (x : M) (v : Fin 1 → TangentSpace I x) : (flatSmooth I hu).1 x v = ⟪u x, v 0⟫_ℝ := (rfl)

/-- The musical sharp vector field of a smooth one-form is smooth. -/
theorem contMDiff_sharpField {α : RoughForm I M ℝ 1} (hα : IsSmoothForm I ∞ α) :
    CMDiff ∞ (T% (sharpField I α)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  refine Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) x (mem_chart_source H x)
    fun j ↦ (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp hα x
      (fun _ ↦ Module.finBasis ℝ E j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
  change α y (fun _ ↦ Riemannian.Tensor.chartLocalFrame (I := I) x j y) =
    α y ((trivializationAt E (TangentSpace I) x).symmL ℝ y ∘ fun _ ↦ Module.finBasis ℝ E j)
  congr 1; ext _; exact Riemannian.Tensor.chartLocalFrame_eq_symmL x y j

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Expression of `flatForm I u x` under `alternatingFormEquiv`. -/
theorem flatForm_eq_alternatingFormEquiv (u : (x : M) → TangentSpace I x) (x : M) :
    flatForm I u x = alternatingFormEquiv (TangentSpace I x) 1
      (exteriorPower.ιMulti ℝ 1 ![u x]) := by
  ext v; rw [flatForm_apply, alternatingFormEquiv_ιMulti_apply, Matrix.det_unique,
    Matrix.of_apply, Fin.default_eq_zero, Matrix.cons_val_zero]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an oriented Riemannian manifold of dimension `l + 1`, the Hodge star of `u^♭` is the
contraction of the Riemannian volume form with `u`: `⋆(u^♭) = ι_u vol`. -/
theorem hodgeStar_flatForm_eq_interior_riemannianVolumeForm {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (l + 1))) (hl : 1 + l = l + 1)
    (u : (x : M) → TangentSpace I x) :
    RoughForm.hodgeStar o hl (flatForm I u) = (riemannianVolumeForm o).interior u := by
  funext x; let _ := o.fact_finrank_tangentSpace x; ext w
  rw [RoughForm.hodgeStar_apply, flatForm_eq_alternatingFormEquiv u x,
    _root_.Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, RoughForm.interior_apply,
    riemannianVolumeForm_apply, Fin.append_left_eq_cons]; rfl

/-- **Codifferential of a flat one-form**: for a smooth vector field `u` on an oriented Riemannian
manifold of dimension `m`, `δ(u^♭) = -div(u)`. -/
theorem codifferential_flatSmooth {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : 0 + 1 + l = m) {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) :
    (SmoothForm.codifferential o hkl (flatSmooth I hu) : RoughForm I M ℝ 0) =
      RoughForm.ofFunction I (-TauCeti.Manifold.divergence I u) := by
  obtain rfl : m = l + 1 := by omega
  rw [SmoothForm.codifferential_apply o hkl (by omega), Odd.neg_one_pow ⟨l + 1, by ring⟩]
  simp only [SetLike.val_smul, SmoothForm.coe_hodgeStar, mextDerivₗ_apply, coe_flatSmooth]
  rw [hodgeStar_flatForm_eq_interior_riemannianVolumeForm o (by omega) u,
    mextDeriv_interior_riemannianVolumeForm o (hu.mdifferentiable (by simp)),
    RoughForm.hodgeStar_smul_riemannianVolumeForm]
  funext x; ext v; simp

@[simp]
theorem codifferential_flatSmooth_apply {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : 0 + 1 + l = m) {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (x : M) (v : Fin 0 → TangentSpace I x) :
    (SmoothForm.codifferential o hkl (flatSmooth I hu)).1 x v =
      -TauCeti.Manifold.divergence I u x := by
  rw [codifferential_flatSmooth o hkl hu]; simp

/-- The Riemannian divergence of a smooth vector field is minus the codifferential of its flat
one-form: `div(u) = -δ(u^♭)`. -/
theorem divergence_eq_neg_codifferential_flatSmooth {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : 0 + 1 + l = m) {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M) :
    TauCeti.Manifold.divergence I u x =
      -(SmoothForm.codifferential o hkl (flatSmooth I hu)).1 x 0 := by
  rw [codifferential_flatSmooth_apply, neg_neg]

end SmoothMusical

/-! ### 2. Diffusion Operators, Deformation Tensor, and Unified Family -/

section Helpers

private def mkBilinCLM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V → ℝ)
    (hadd₁ : ∀ v₁ v₂ w, f (v₁ + v₂) w = f v₁ w + f v₂ w)
    (hsmul₁ : ∀ c v w, f (c • v) w = c * f v w)
    (hadd₂ : ∀ v w₁ w₂, f v (w₁ + w₂) = f v w₁ + f v w₂)
    (hsmul₂ : ∀ c v w, f v (c • w) = c * f v w) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ f v w, map_add' := hadd₂ v,
          map_smul' := fun c w ↦ by simpa [smul_eq_mul] using hsmul₂ c v w }
      map_add' := fun v₁ v₂ ↦ by ext w; exact hadd₁ v₁ v₂ w
      map_smul' := fun c v ↦ by ext w; simpa [smul_eq_mul] using hsmul₁ c v w }

@[simp]
private theorem mkBilinCLM_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V → ℝ)
    (hadd₁ : ∀ v₁ v₂ w, f (v₁ + v₂) w = f v₁ w + f v₂ w)
    (hsmul₁ : ∀ c v w, f (c • v) w = c * f v w)
    (hadd₂ : ∀ v w₁ w₂, f v (w₁ + w₂) = f v w₁ + f v w₂)
    (hsmul₂ : ∀ c v w, f v (c • w) = c * f v w) (v w : V) :
    mkBilinCLM f hadd₁ hsmul₁ hadd₂ hsmul₂ v w = f v w := (rfl)

end Helpers

section DiffusionOperators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **Bochner Laplacian** `Δ_B u = g^{ij} u^k_{;ij} = tr(∇² u)` of a vector field `u`,
defined with the analyst sign opposite to `CovariantDerivative.roughLaplacian`. -/
def bochnerLaplacian (u : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  -(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) u x

theorem bochnerLaplacian_def (u : (x : M) → TangentSpace I x) (x : M) :
    bochnerLaplacian I u x =
      -(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) u x := (rfl)

/-- In any orthonormal basis `(b i)` of `T_x M`, `Δ_B u(x) = ∑ i, (∇² u)_x(b i, b i)`. -/
theorem bochnerLaplacian_eq_sum {ι : Type*} [Fintype ι]
    (u : (x : M) → TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    bochnerLaplacian I u x = ∑ i, (leviCivitaConnection I M).secondCovariantDerivative
      (leviCivitaConnection I M) u x (b i) (b i) := by
  rw [bochnerLaplacian_def,
    (leviCivitaConnection I M).roughLaplacian_eq_sum (leviCivitaConnection I M) u x b, neg_neg]

@[simp]
theorem bochnerLaplacian_zero (x : M) :
    bochnerLaplacian I (0 : (y : M) → TangentSpace I y) x = 0 := by
  rw [bochnerLaplacian_def, CovariantDerivative.roughLaplacian_zero, neg_zero]

theorem bochnerLaplacian_of_not_contMDiff {u : (x : M) → TangentSpace I x}
    (hu : ¬CMDiff ∞ (T% u)) (x : M) : bochnerLaplacian I u x = 0 := by
  rw [bochnerLaplacian_def, (leviCivitaConnection I M).roughLaplacian_of_not_contMDiff _ hu,
    neg_zero]

theorem bochnerLaplacian_add {u w : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (hw : CMDiff ∞ (T% w)) (x : M) :
    bochnerLaplacian I (u + w) x = bochnerLaplacian I u x + bochnerLaplacian I w x := by
  simp only [bochnerLaplacian_def, (leviCivitaConnection I M).roughLaplacian_add _ hu hw x, neg_add]

theorem bochnerLaplacian_const_smul (c : ℝ) (u : (x : M) → TangentSpace I x) (x : M) :
    bochnerLaplacian I (c • u) x = c • bochnerLaplacian I u x := by
  simp only [bochnerLaplacian_def, (leviCivitaConnection I M).roughLaplacian_const_smul _ c x,
    smul_neg]

variable (I) in
/-- The **Ricci operator** `Ri(u)` on vector fields, obtained by raising an index of the Ricci
tensor: `⟪Ri(u)(x), w⟫_ℝ = Ric_x(u x, w)`. -/
def ricciOp (u : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x
    (((leviCivitaConnection I M).ricciTensor x (u x)).toContinuousLinearMap)

theorem ricciOp_def (u : (x : M) → TangentSpace I x) (x : M) :
    ricciOp I u x = Riemannian.Tensor.rieszDual (I := I) x
      (((leviCivitaConnection I M).ricciTensor x (u x)).toContinuousLinearMap) := (rfl)

@[simp, grind =]
theorem inner_ricciOp (u : (x : M) → TangentSpace I x) (x : M) (w : TangentSpace I x) :
    ⟪ricciOp I u x, w⟫_ℝ = (leviCivitaConnection I M).ricciTensor x (u x) w := by
  rw [ricciOp_def, Riemannian.Tensor.inner_rieszDual]; rfl

theorem ricciOp_self_adjoint (u w : (x : M) → TangentSpace I x) (x : M) :
    ⟪ricciOp I u x, w x⟫_ℝ = ⟪u x, ricciOp I w x⟫_ℝ := by
  rw [inner_ricciOp, real_inner_comm, inner_ricciOp]
  exact CovariantDerivative.IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection (M := M) I)
    (torsion_leviCivitaConnection_eq_zero (M := M) I) x (u x) (w x)

@[simp]
theorem ricciOp_zero (x : M) : ricciOp I (0 : (y : M) → TangentSpace I y) x = 0 := by
  exact ext_inner_right ℝ fun _ ↦ by simp

theorem ricciOp_add (u w : (x : M) → TangentSpace I x) (x : M) :
    ricciOp I (u + w) x = ricciOp I u x + ricciOp I w x :=
  ext_inner_right ℝ fun _ ↦ by simp [inner_add_left]

theorem ricciOp_const_smul (c : ℝ) (u : (x : M) → TangentSpace I x) (x : M) :
    ricciOp I (c • u) x = c • ricciOp I u x :=
  ext_inner_right ℝ fun _ ↦ by simp [real_inner_smul_left]

theorem ricciOp_neg (u : (x : M) → TangentSpace I x) (x : M) :
    ricciOp I (-u) x = -ricciOp I u x :=
  ext_inner_right ℝ fun _ ↦ by simp

/-- The Ricci operator preserves smoothness of vector fields. -/
theorem contMDiff_ricciOp {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) :
    CMDiff ∞ (T% (ricciOp I u)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  refine Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) x (mem_chart_source H x)
    fun j ↦ (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (hu x)
      ((Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
        ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E _ x)))

omit [T2Space M] in
/-- The **Hodge Laplacian** on vector fields `Δ_H u = -♯ (dδ + δd) ♭ u` on an oriented
Riemannian manifold of dimension `m = 1 + l`; it returns `0` when `u` is not smooth. -/
def hodgeLaplacianVec {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (u : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x := by
  classical
  exact if hu : CMDiff ∞ (T% u) then
    -sharpField I (SmoothForm.hodgeLaplacian o h1l (flatSmooth I hu)).1 x else 0

omit [T2Space M] in
theorem hodgeLaplacianVec_apply {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M) :
    hodgeLaplacianVec o h1l u x =
      -sharpField I (SmoothForm.hodgeLaplacian o h1l (flatSmooth I hu)).1 x := by
  classical
  rw [hodgeLaplacianVec, dite_eq_left_of_eq_true (eq_true hu)]

omit [T2Space M] in
theorem hodgeLaplacianVec_of_not_contMDiff {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {u : (x : M) → TangentSpace I x} (hu : ¬CMDiff ∞ (T% u)) (x : M) :
    hodgeLaplacianVec o h1l u x = 0 := by
  classical
  rw [hodgeLaplacianVec, dite_eq_right_of_eq_false (eq_false hu)]

omit [T2Space M] in
@[simp]
theorem hodgeLaplacianVec_neg_orientation {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (u : (x : M) → TangentSpace I x) :
    hodgeLaplacianVec (-o) h1l u = hodgeLaplacianVec o h1l u := by
  classical
  funext x
  by_cases hu : CMDiff ∞ (T% u)
  · rw [hodgeLaplacianVec_apply (-o) h1l hu, hodgeLaplacianVec_apply o h1l hu,
      SmoothForm.hodgeLaplacian_neg_orientation]
  · rw [hodgeLaplacianVec_of_not_contMDiff (-o) h1l hu, hodgeLaplacianVec_of_not_contMDiff o h1l hu]

omit [T2Space M] in
@[simp]
theorem hodgeLaplacianVec_zero {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (x : M) :
    hodgeLaplacianVec o h1l (0 : (y : M) → TangentSpace I y) x = 0 := by
  have hz : CMDiff ∞ (T% (0 : (y : M) → TangentSpace I y)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  rw [hodgeLaplacianVec_apply o h1l hz]
  have hf : flatSmooth I hz = 0 := by ext y v; simp
  rw [hf, map_zero, ZeroMemClass.coe_zero, sharpField_zero, Pi.zero_apply, neg_zero]

variable (I) in
/-- The **deformation tensor** `Σ u` (symmetric part of `∇ u`, equivalently the metric Lie
derivative `ℒ_u g`), in lowered covariant form `(Σ u)_x(v, w) = ⟪∇_v u, w⟫ + ⟪v, ∇_w u⟫`. -/
def deformationTensor (u : (x : M) → TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  mkBilinCLM (fun v w ↦ ⟪leviCivitaConnection I M u x v, w⟫_ℝ +
      ⟪v, leviCivitaConnection I M u x w⟫_ℝ)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left]; ring)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_right]; ring)

omit [T2Space M] in
@[simp, grind =]
theorem deformationTensor_apply (u : (x : M) → TangentSpace I x) (x : M) (v w : TangentSpace I x) :
    deformationTensor I u x v w =
      ⟪leviCivitaConnection I M u x v, w⟫_ℝ + ⟪v, leviCivitaConnection I M u x w⟫_ℝ := (rfl)

omit [T2Space M] in
theorem deformationTensor_comm (u : (x : M) → TangentSpace I x) (x : M) (v w : TangentSpace I x) :
    deformationTensor I u x v w = deformationTensor I u x w v := by
  simp only [deformationTensor_apply, real_inner_comm]; ring

omit [T2Space M] in
@[simp]
theorem deformationTensor_zero (x : M) :
    deformationTensor I (0 : (y : M) → TangentSpace I y) x = 0 := by
  ext v w; simp [CovariantDerivative.zero]

omit [T2Space M] in
/-- Trace of the deformation tensor: `∑ i, (Σ u)_x(b i, b i) = 2 * div(u)(x)`. -/
theorem sum_deformationTensor_self {ι : Type*} [Fintype ι]
    (u : (x : M) → TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, deformationTensor I u x (b i) (b i) = 2 * TauCeti.Manifold.divergence I u x := by
  rw [TauCeti.Manifold.divergence_eq_sum_inner I u x b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deformationTensor_apply, real_inner_comm (b i)]; ring

/-- A vector field is Killing if and only if it is smooth and its deformation tensor vanishes
identically: `Σ u = 0`. -/
theorem isKillingField_iff_deformationTensor_eq_zero {u : (x : M) → TangentSpace I x} :
    TauCeti.Manifold.IsKillingField I u ↔
      CMDiff ∞ (T% u) ∧ ∀ x : M, deformationTensor I u x = 0 := by
  rw [(isMetricCompatible_leviCivitaConnection (M := M) I).isKillingField_iff
    (torsion_leviCivitaConnection_eq_zero (M := M) I)]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x v w ↦ ?_⟩
  · ext v w; rw [deformationTensor_apply, zero_apply, zero_apply, add_eq_zero_iff_eq_neg]
    exact h x v w
  · have hvw := congrFun (congrArg (fun L ↦ L v) (h x)) w
    simpa [deformationTensor_apply, add_eq_zero_iff_eq_neg] using hvw

variable (I) in
/-- The **metric divergence** `div(T)` of a field of continuous bilinear forms `T`, uniquely
determined by `⟪div(T)(x), w⟫_ℝ = ∑ i, (∇_{b i} T)_x(b i, w)`. -/
def tensorDivergence (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) : TangentSpace I x :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  Riemannian.Tensor.rieszDual (I := I) x (LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ∑ i, (leviCivitaConnection I M).derivBilinearTensor T x (b i) w (b i)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by simp [Finset.mul_sum] })

omit [T2Space M] in
theorem tensorDivergence_def
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    tensorDivergence I T x = Riemannian.Tensor.rieszDual (I := I) x (LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ∑ i, (leviCivitaConnection I M).derivBilinearTensor T x
          (stdOrthonormalBasis ℝ (TangentSpace I x) i) w
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c _ ↦ by simp [Finset.mul_sum] }) := (rfl)

omit [T2Space M] in
/-- For any orthonormal basis `(b i)` of `T_x M`,
`⟪div(T)(x), w⟫_ℝ = ∑ i, (∇_{b i} T)_x(b i, w)`. -/
theorem inner_tensorDivergence_eq_sum {ι : Type*} [Fintype ι]
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    ⟪tensorDivergence I T x, w⟫_ℝ =
      ∑ i, (leviCivitaConnection I M).derivBilinearTensor T x (b i) w (b i) := by
  rw [tensorDivergence_def, Riemannian.Tensor.inner_rieszDual]
  change ∑ i, (leviCivitaConnection I M).derivBilinearTensor T x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i) w (stdOrthonormalBasis ℝ (TangentSpace I x) i) = _
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun a c ↦ (leviCivitaConnection I M).derivBilinearTensor T x a w c)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  simpa [B] using (bilinFormTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x))).symm.trans
    (bilinFormTrace_eq_sum B b)

variable (I) in
/-- The **symmetric Laplacian** `L u = div(Σ u)` of a vector field `u`. -/
def symmetricLaplacian (u : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  tensorDivergence I (deformationTensor I u) x

omit [T2Space M] in
theorem symmetricLaplacian_def (u : (x : M) → TangentSpace I x) (x : M) :
    symmetricLaplacian I u x = tensorDivergence I (deformationTensor I u) x := (rfl)

omit [T2Space M] in
theorem inner_symmetricLaplacian_eq_sum {ι : Type*} [Fintype ι]
    (u : (x : M) → TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    ⟪symmetricLaplacian I u x, w⟫_ℝ = ∑ i,
      (leviCivitaConnection I M).derivBilinearTensor (deformationTensor I u) x (b i) w (b i) :=
  inner_tensorDivergence_eq_sum (deformationTensor I u) x b w

variable (I) in
/-- The **unified diffusion operator** `A_β u = Δ_B u + β Ri(u)` parametrized by `β : ℝ`,
covering the Hodge Laplacian (`β = -1`), the Bochner Laplacian (`β = 0`), and the symmetric
Laplacian on divergence-free fields (`β = 1`). -/
def unifiedDiffusion (β : ℝ) (u : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  bochnerLaplacian I u x + β • ricciOp I u x

theorem unifiedDiffusion_def (β : ℝ) (u : (x : M) → TangentSpace I x) (x : M) :
    unifiedDiffusion I β u x = bochnerLaplacian I u x + β • ricciOp I u x := (rfl)

@[simp]
theorem unifiedDiffusion_zero (u : (x : M) → TangentSpace I x) :
    unifiedDiffusion I 0 u = bochnerLaplacian I u := by funext x; simp [unifiedDiffusion_def]

end DiffusionOperators

end Papers.arxiv_2405_11562
