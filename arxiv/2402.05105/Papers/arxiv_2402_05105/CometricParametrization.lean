module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v1), https://arxiv.org/abs/2402.05105v1, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.Defs
public import TauCeti.Geometry.Manifold.Distribution.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Parametrisation of Twistless-Torsional Newton--Cartan Geometries up to Gauge

This module formalizes Subsection 4.1 (`\label{thm:param_TTNC}` and `\label{thm:param_TTNC_Sigma}`,
Eqs. 4.1–4.4) of von Blanckenburg and Schwartz (2025), establishing the two canonical forward
parametrisations of twistless-torsional Newton--Cartan (`TTNC`) geometries up to gauge:

1. **Riemannian cometric from space metric and unit timelike field (`cometricOfSpaceMetric`)**:
   given a Galilei manifold `(M, τ, h)` and a unit timelike vector field `v`, the contravariant
   `2`-tensor `γ = h + v ⊗ v` is symmetric and positive definite everywhere.
2. **Recovery of the clock form from `(h, v)` (`existsUnique_clockForm_of_spaceMetric_timelike`,
   Eq. 4.1)**: conversely, given a `C^r` symmetric positive-semidefinite contravariant `2`-tensor
   `h` of rank `n` and a `C^r` vector field `v` on an `(n + 1)`-dimensional manifold `M` (`n ≥ 1`)
   such that `γ = h + v ⊗ v` is a Riemannian cometric, there exists a unique nowhere-vanishing
   `C^r` clock `1`-form `τ` with `τ(v) = 1` and `h(τ, ·) = 0`, and `h(α, α) = 0 ↔ α ∈ ℝ · τ`.
3. **Algebraic and Lie-bracket characterizations of twistless torsion (Eq. 4.2)**:
   `isTwistlessTorsional_iff_ker_le_mextDeriv` and `isTwistlessTorsional_iff_spaceMetric_condition`
   prove the equivalence of `τ ∧ dτ = 0`, vanishing of `dτ` on `ker τ × ker τ`, vanishing of
   `dτ(h^♯(α), h^♯(β))`, and `(γ⁻¹)(v, [h^♯(α), h^♯(β)]) = 0`.
4. **Canonical zero-representative Bargmann form and Theorem 2 (`zeroBargmannForm`,
   `thm_param_TTNC_forward`)**: constructing the canonical `BargmannForm` whose local
   representative with respect to `v` vanishes (`a_v = 0`) and transforming under Milne boosts via
   `a_{v'} = β + (1/2) h(β, β) τ`.
5. **Local parametrisation from an involutive distribution and Riemannian cometric
   (`existsUnique_clockForm_of_integrableDistribution`, `thm_param_TTNC_Sigma_forward`,
   Eqs. 4.3–4.4)**: given a `C^{r+1}` involutive hyperplane distribution `D` and a `C^{r+1}`
   Riemannian cometric `γ`, locally around any cooriented point `(x₀, u₀ ∉ D_{x₀})` there exists
   a unique unit-conorm clock form `τ` with `ker τ = D`, `γ(τ, τ) = 1`, `τ(u₀) > 0`, and
   `τ ∧ dτ = 0`, inducing a local `TTNC` Galilei manifold `(U, τ, h := γ - v ⊗ v)` with
   `v = γ^♯(τ)` and canonical Bargmann form `a_v = 0`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section TensorOperations

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- Dimension of each tangent fiber equals `Module.finrank ℝ E`. -/
theorem finrank_tangentSpace_eq [IsManifold I 1 M] (x : M) :
    Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
  ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)).finrank_eq

/-- Dimension of each cotangent fiber equals `Module.finrank ℝ E`. -/
theorem finrank_cotangentSpace_eq [IsManifold I 1 M] (x : M) :
    Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = Module.finrank ℝ E := by
  let e : (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    { toFun := LinearMap.toContinuousLinearMap, invFun := ContinuousLinearMap.toLinearMap
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq, Subspace.dual_finrank_eq, finrank_tangentSpace_eq x]

/-- Construct a curried continuous bilinear form `V →L[ℝ] V →L[ℝ] ℝ` on a finite-dimensional real
Hausdorff topological vector space from a bilinear function `V → V → ℝ`. -/
def mkBilinear {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (B : V → V → ℝ)
    (hadd₁ : ∀ u₁ u₂ w, B (u₁ + u₂) w = B u₁ w + B u₂ w)
    (hsmul₁ : ∀ (c : ℝ) u w, B (c • u) w = c * B u w)
    (hadd₂ : ∀ u w₁ w₂, B u (w₁ + w₂) = B u w₁ + B u w₂)
    (hsmul₂ : ∀ (c : ℝ) u w, B u (c • w) = c * B u w) :
    V →L[ℝ] V →L[ℝ] ℝ where
  toFun u :=
    { toFun := B u
      map_add' := hadd₂ u
      map_smul' := fun c w ↦ hsmul₂ c u w
      cont := LinearMap.continuous_of_finiteDimensional
        { toFun := B u, map_add' := hadd₂ u, map_smul' := fun c w ↦ hsmul₂ c u w } }
  map_add' u₁ u₂ := by ext w; exact hadd₁ u₁ u₂ w
  map_smul' c u := by ext w; exact hsmul₁ c u w
  cont := LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun u ↦
        { toFun := B u
          map_add' := hadd₂ u
          map_smul' := fun c w ↦ hsmul₂ c u w
          cont := LinearMap.continuous_of_finiteDimensional
            ({ toFun := B u, map_add' := hadd₂ u, map_smul' := fun c w ↦ hsmul₂ c u w } :
              V →ₗ[ℝ] ℝ) }
       map_add' := fun u₁ u₂ ↦ by ext w; exact hadd₁ u₁ u₂ w
       map_smul' := fun c u ↦ by ext w; exact hsmul₁ c u w } : V →ₗ[ℝ] (V →L[ℝ] ℝ))

@[simp]
theorem mkBilinear_apply {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (B : V → V → ℝ)
    (hadd₁ : ∀ u₁ u₂ w, B (u₁ + u₂) w = B u₁ w + B u₂ w)
    (hsmul₁ : ∀ (c : ℝ) u w, B (c • u) w = c * B u w)
    (hadd₂ : ∀ u w₁ w₂, B u (w₁ + w₂) = B u w₁ + B u w₂)
    (hsmul₂ : ∀ (c : ℝ) u w, B u (c • w) = c * B u w) (u w : V) :
    mkBilinear B hadd₁ hsmul₁ hadd₂ hsmul₂ u w = B u w := rfl

/-- Pointwise addition of two contravariant `2`-tensors. -/
def cometricAdd (h₁ h₂ : ContravariantTwoTensor I M) : ContravariantTwoTensor I M :=
  fun x ↦ mkBilinear (fun α β ↦ h₁ x α β + h₂ x α β)
    (fun _ _ _ ↦ by simp only [map_add, add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

@[simp]
theorem cometricAdd_apply (h₁ h₂ : ContravariantTwoTensor I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    cometricAdd h₁ h₂ x α β = h₁ x α β + h₂ x α β := rfl

/-- Pointwise subtraction of two contravariant `2`-tensors. -/
def cometricSub (h₁ h₂ : ContravariantTwoTensor I M) : ContravariantTwoTensor I M :=
  fun x ↦ mkBilinear (fun α β ↦ h₁ x α β - h₂ x α β)
    (fun _ _ _ ↦ by simp only [map_add, add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

@[simp]
theorem cometricSub_apply (h₁ h₂ : ContravariantTwoTensor I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    cometricSub h₁ h₂ x α β = h₁ x α β - h₂ x α β := rfl

/-- Raising an index with a contravariant `2`-tensor `h` at `x`. -/
def sharpOfTensor (h : ContravariantTwoTensor I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x :=
  (Module.evalEquiv ℝ (TangentSpace I x)).symm
    { toFun := fun β : Module.Dual ℝ (TangentSpace I x) ↦ h x α β.toContinuousLinearMap
      map_add' := fun β₁ β₂ ↦ by
        have hsum : (β₁ + β₂).toContinuousLinearMap =
            β₁.toContinuousLinearMap + β₂.toContinuousLinearMap := by ext w; rfl
        rw [hsum, map_add]
      map_smul' := fun c β ↦ by
        have hsmul : (c • β).toContinuousLinearMap = c • β.toContinuousLinearMap := by ext w; rfl
        rw [hsmul, map_smul, RingHom.id_apply] }

@[simp]
theorem apply_sharpOfTensor (h : ContravariantTwoTensor I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    β (sharpOfTensor h x α) = h x α β :=
  LinearMap.congr_fun
    ((Module.evalEquiv ℝ (TangentSpace I x)).apply_symm_apply
      { toFun := fun γ : Module.Dual ℝ (TangentSpace I x) ↦ h x α γ.toContinuousLinearMap
        map_add' := fun γ₁ γ₂ ↦ by
          have hsum : (γ₁ + γ₂).toContinuousLinearMap =
              γ₁.toContinuousLinearMap + γ₂.toContinuousLinearMap := by ext w; rfl
          rw [hsum, map_add]
        map_smul' := fun c γ ↦ by
          have hsmul : (c • γ).toContinuousLinearMap = c • γ.toContinuousLinearMap := by ext w; rfl
          rw [hsmul, map_smul, RingHom.id_apply] }) β.toLinearMap

theorem sharpOfTensor_ext {x : M} {u v : TangentSpace I x}
    (h : ∀ β : TangentSpace I x →L[ℝ] ℝ, β u = β v) : u = v :=
  (Module.evalEquiv ℝ (TangentSpace I x)).injective
    (LinearMap.ext fun β ↦ h β.toContinuousLinearMap)

@[simp]
theorem sharpOfTensor_zero (h : ContravariantTwoTensor I M) (x : M) :
    sharpOfTensor h x 0 = 0 :=
  sharpOfTensor_ext fun β ↦ by simp [apply_sharpOfTensor]

@[simp]
theorem sharpOfTensor_add (h : ContravariantTwoTensor I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    sharpOfTensor h x (α + β) = sharpOfTensor h x α + sharpOfTensor h x β :=
  sharpOfTensor_ext fun γ ↦ by simp [apply_sharpOfTensor, add_apply]

@[simp]
theorem sharpOfTensor_smul (h : ContravariantTwoTensor I M) (x : M) (c : ℝ)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    sharpOfTensor h x (c • α) = c • sharpOfTensor h x α :=
  sharpOfTensor_ext fun γ ↦ by simp [apply_sharpOfTensor, smul_apply]

/-- Linear-map view of `sharpOfTensor h x` on the cotangent space at `x`. -/
def sharpOfTensorₗ (h : ContravariantTwoTensor I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x where
  toFun := sharpOfTensor h x
  map_add' := sharpOfTensor_add h x
  map_smul' c α := by simp

@[simp]
theorem sharpOfTensorₗ_apply (h : ContravariantTwoTensor I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    sharpOfTensorₗ h x α = sharpOfTensor h x α := rfl

/-- Evaluation of covectors at `u : TangentSpace I x` as a continuous linear functional. -/
def evalCovectorAt (x : M) (u : TangentSpace I x) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α : TangentSpace I x →L[ℝ] ℝ ↦ α u
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The rank-one contravariant `2`-tensor `v ⊗ v` defined by `(v ⊗ v)(α, β) = α(v) β(v)`. -/
def rankOneTensor (v : ∀ x : M, TangentSpace I x) : ContravariantTwoTensor I M :=
  fun x ↦ (evalCovectorAt x (v x)).smulRight (evalCovectorAt x (v x))

@[simp]
theorem rankOneTensor_apply (v : ∀ x : M, TangentSpace I x) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    rankOneTensor v x α β = α (v x) * β (v x) := rfl

/-- The Riemannian cometric `γ = h + v ⊗ v` determined by a Galilei manifold `(M, τ, h)` and a
unit timelike vector field `v`. -/
def cometricOfSpaceMetric [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (v : ∀ x : M, TangentSpace I x) :
    ContravariantTwoTensor I M :=
  cometricAdd G.spaceMetric (rankOneTensor v)

@[simp]
theorem cometricOfSpaceMetric_apply [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (v : ∀ x : M, TangentSpace I x) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    cometricOfSpaceMetric G v x α β = G.spaceMetric x α β + α (v x) * β (v x) := rfl

/-- For any Galilei manifold `(M, τ, h)` and unit timelike vector field `v`, `γ = h + v ⊗ v` is a
Riemannian cometric everywhere on `M`. -/
theorem isRiemannianCometric_cometricOfSpaceMetric [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) :
    IsRiemannianCometricOn (cometricOfSpaceMetric G v) univ := by
  refine ⟨fun x _ α β ↦ ?_, fun x _ α ↦ ?_, fun x _ α hα ↦ ?_⟩
  · simp only [cometricOfSpaceMetric_apply]; rw [G.spaceMetric_symm, mul_comm]
  · simp only [cometricOfSpaceMetric_apply]
    exact add_nonneg (G.spaceMetric_nonneg x α) (mul_self_nonneg _)
  · simp only [cometricOfSpaceMetric_apply] at hα
    have hh0 : G.spaceMetric x α α = 0 :=
      le_antisymm (by linarith [mul_self_nonneg (α (v x))]) (G.spaceMetric_nonneg x α)
    have hav : α (v x) = 0 := mul_self_eq_zero.mp (by linarith)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (G.spaceMetric_ker_eq_span_clockForm x α hh0)
    have hc : c = 0 := by
      have h1 : (c • covectorAt G.clockForm x) (v x) = 0 := hav
      simpa [covectorAt_apply, hv x trivial] using h1
    rw [hc, zero_smul]

omit [FiniteDimensional ℝ E] in
/-- Pairing a `C^r` `1`-form on open `U` with a `C^r` vector field on `U` is `C^r` on `U`. -/
theorem contMDiffOn_eval_oneForm [IsManifold I 1 M] {r : ℕ∞} {U : Set M} (hU : IsOpen U)
    {α : RoughForm I M ℝ 1}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (α x)) U)
    {v : ∀ x : M, TangentSpace I x}
    (hv : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U) :
    ContMDiffOn I 𝓘(ℝ) r (fun x ↦ covectorAt α x (v x)) U := by
  intro x hx
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hint : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] ℝ) y (α.interior v y)) x :=
    RoughForm.contMDiffAt_interior (hv.contMDiffAt hnhds) (hα.contMDiffAt hnhds)
  rw [contMDiffAt_section_iff] at hint
  have h0 : ContDiff ℝ r (fun f : E [⋀^Fin 0]→L[ℝ] ℝ ↦ f ![]) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (![] : Fin 0 → E)).contDiff
  have hval (y : M) : covectorAt α y (v y) =
      (fun f : E [⋀^Fin 0]→L[ℝ] ℝ ↦ f ![])
        (trivializationAt (E [⋀^Fin 0]→L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z [⋀^Fin 0]→L[ℝ] ℝ) x ⟨y, α.interior v y⟩).2 := by
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x),
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hempty :
        (⇑((trivializationAt E (TangentSpace I) x).symmL ℝ y) ∘ (![] : Fin 0 → E)) =
        (![] : Fin 0 → TangentSpace I y) := Subsingleton.elim _ _
    have hvec : Matrix.vecCons (v y) (![] : Fin 0 → TangentSpace I y) = ![v y] := by
      ext i; fin_cases i; rfl
    rw [hempty, ContinuousLinearMap.id_compContinuousAlternatingMap]
    change covectorAt α y (v y) = RoughForm.interior v α y ![]
    rw [RoughForm.interior_apply, hvec, covectorAt_apply]
  refine (h0.contDiffAt.comp_contMDiffAt hint).contMDiffWithinAt.congr_of_eventuallyEq ?_ (hval x)
  filter_upwards [nhdsWithin_le_nhds hnhds] with y _; exact hval y

theorem isContMDiffOn_cometricAdd [IsManifold I 1 M] {r : ℕ∞}
    {h₁ h₂ : ContravariantTwoTensor I M} {U : Set M}
    (hh₁ : IsContMDiffOnContravariantTwoTensor I r h₁ U)
    (hh₂ : IsContMDiffOnContravariantTwoTensor I r h₂ U) :
    IsContMDiffOnContravariantTwoTensor I r (cometricAdd h₁ h₂) U :=
  fun hα hβ ↦ ((hh₁ hα hβ).add (hh₂ hα hβ)).congr fun _ _ ↦ rfl

theorem isContMDiffOn_cometricSub [IsManifold I 1 M] {r : ℕ∞}
    {h₁ h₂ : ContravariantTwoTensor I M} {U : Set M}
    (hh₁ : IsContMDiffOnContravariantTwoTensor I r h₁ U)
    (hh₂ : IsContMDiffOnContravariantTwoTensor I r h₂ U) :
    IsContMDiffOnContravariantTwoTensor I r (cometricSub h₁ h₂) U :=
  fun hα hβ ↦ ((hh₁ hα hβ).sub (hh₂ hα hβ)).congr fun _ _ ↦ rfl

theorem isContMDiffOn_rankOneTensor [IsManifold I 1 M] {r : ℕ∞} {U : Set M} (hU : IsOpen U)
    {v : ∀ x : M, TangentSpace I x}
    (hv : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U) :
    IsContMDiffOnContravariantTwoTensor I r (rankOneTensor v) U :=
  fun hα hβ ↦ (contMDiffOn_eval_oneForm hU hα hv).mul (contMDiffOn_eval_oneForm hU hβ hv)

/-- Extend a local `C^r` `1`-form on an open neighborhood `W` of `x₀` to a global `C^r` `1`-form
agreeing with it near `x₀` on a Hausdorff smooth manifold. -/
theorem exists_global_form_eventuallyEq [T2Space M] [IsManifold I ∞ M] {r : ℕ∞}
    {x₀ : M} {W : Set M} (hW : IsOpen W) (hx₀ : x₀ ∈ W) {α : RoughForm I M ℝ 1}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) W) :
    ∃ α' : RoughForm I M ℝ 1,
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α' y)) ∧
      ∀ᶠ y in 𝓝 x₀, α' y = α y := by
  obtain ⟨ρ, -, hρW⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hW.mem_nhds hx₀)
  refine ⟨fun y ↦ ρ y • α y,
    (ρ.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn.smul_section_of_tsupport
      hW hρW hα, ?_⟩
  filter_upwards [ρ.eventuallyEq_one] with y hy; simp [hy]

omit [FiniteDimensional ℝ E] in
theorem contMDiffAt_ofCovectorAt_comp_clm [IsManifold I 1 M] (r : ℕ∞)
    (x₀ : M) {c : M → E →L[ℝ] ℝ} (hc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r c x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
        (ofCovectorAt (c y ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y)))
      x₀ := by
  let e := trivializationAt E (TangentSpace I) x₀
  let L : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  rw [contMDiffAt_section_iff]
  refine (L.contDiff.contDiffAt.comp_contMDiffAt hc).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with
    y hy
  simp only [Function.comp_apply, FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization, L, ContinuousLinearEquiv.coe_coe]
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  have hcomp :
      (⇑((trivializationAt E (TangentSpace I) x₀).symmL ℝ y) ∘ ![v 0]) =
      ![(trivializationAt E (TangentSpace I) x₀).symmL ℝ y (v 0)] := by
    ext i; fin_cases i; rfl
  simp only [ContinuousLinearMap.id_compContinuousAlternatingMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp,
    ofCovectorAt_apply, ContinuousLinearMap.comp_apply, Matrix.cons_val_zero]
  rw [e.continuousLinearMapAt_symmL hy]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_ofCovectorAt_const_comp_clm [IsManifold I ∞ M] (r : ℕ∞)
    (x₀ : M) (c₀ : E →L[ℝ] ℝ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
        (ofCovectorAt (c₀ ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y)))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have _ : IsManifold I ((r : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 ≤ ⊤))
  have _ : ContMDiffVectorBundle r E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x₀
  let L : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let Φ : (E →L[ℝ] E) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    L.comp (ContinuousLinearMap.compL ℝ E E ℝ c₀)
  intro y hy
  let e' := trivializationAt E (TangentSpace I) y
  have hy' : y ∈ e'.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) y
  have hval : ∀ z ∈ e.baseSet ∩ e'.baseSet,
      (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
        (fun w : M ↦ TangentSpace I w [⋀^Fin 1]→L[ℝ] ℝ) y
        ⟨z, ofCovectorAt (c₀ ∘L e.continuousLinearMapAt ℝ z)⟩).2 =
      Φ (e'.coordChangeL ℝ e z : E →L[ℝ] E) := by
    intro z hz
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) y),
      Bundle.Trivial.continuousLinearMapAt_trivialization, Φ, L, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearEquiv.coe_coe]
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    have hcomp :
        (⇑((trivializationAt E (TangentSpace I) y).symmL ℝ z) ∘ ![v 0]) =
        ![(trivializationAt E (TangentSpace I) y).symmL ℝ z (v 0)] := by
      ext i; fin_cases i; rfl
    simp only [ContinuousLinearMap.id_compContinuousAlternatingMap,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp,
      ofCovectorAt_apply, ContinuousLinearMap.comp_apply, Matrix.cons_val_zero]
    change c₀ (e.continuousLinearMapAt ℝ z (e'.symmL ℝ z (v 0))) =
      c₀ ((e'.coordChangeL ℝ e z) (v 0))
    rw [e'.symmL_apply, e.continuousLinearMapAt_apply_of_mem ℝ hz.1,
      e'.coordChangeL_apply' e ⟨hz.2, hz.1⟩ (v 0), ← e'.mk_symm hz.2 (v 0)]
    exact hz.2
  rw [contMDiffWithinAt_section_iff]
  have hcc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) r (fun z ↦ (e'.coordChangeL ℝ e z : E →L[ℝ] E)) y :=
    contMDiffAt_coordChangeL hy' hy
  refine ((Φ.contDiff.contDiffAt.comp_contMDiffAt hcc).contMDiffWithinAt).congr_of_eventuallyEq
    ?_ (hval y ⟨hy, hy'⟩)
  filter_upwards [nhdsWithin_le_nhds ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hy, hy'⟩)]
    with z hz
  exact hval z hz

theorem contMDiffAt_pair_local_forms [T2Space M] [IsManifold I ∞ M] {r : ℕ∞}
    {h : ContravariantTwoTensor I M} (hh : IsContMDiffContravariantTwoTensor I r h)
    {U : Set M} (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U)
    {α β : RoughForm I M ℝ 1}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
    (hβ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) U) :
    ContMDiffAt I 𝓘(ℝ) r (fun y ↦ h y (covectorAt α y) (covectorAt β y)) x₀ := by
  obtain ⟨α', hα's, hα'eq⟩ := exists_global_form_eventuallyEq hU hx₀ hα
  obtain ⟨β', hβ's, hβ'eq⟩ := exists_global_form_eventuallyEq hU hx₀ hβ
  refine ((hh hα's.contMDiffOn hβ's.contMDiffOn).contMDiffAt univ_mem).congr_of_eventuallyEq ?_
  filter_upwards [hα'eq, hβ'eq] with y hya hyb
  have ha : covectorAt α' y = covectorAt α y := by ext w; simp [covectorAt_apply, hya]
  have hb : covectorAt β' y = covectorAt β y := by ext w; simp [covectorAt_apply, hyb]
  rw [ha, hb]

theorem contMDiffAt_form_coord [IsManifold I 1 M] {r : ℕ∞}
    (x₀ : M) {φ : RoughForm I M ℝ 1}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (φ z)) x₀)
    (i : Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) :
    ContMDiffAt I 𝓘(ℝ) r
      (fun z ↦ (Module.finBasis ℝ (E →L[ℝ] ℝ)).repr
        (covectorAt φ z ∘L (trivializationAt E (TangentSpace I) x₀).symmL ℝ z) i) x₀ := by
  rw [contMDiffAt_section_iff] at hφ
  let e := trivializationAt E (TangentSpace I) x₀
  let ev0 : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let bE := Module.finBasis ℝ (E →L[ℝ] ℝ)
  refine ((((bE.coord i).toContinuousLinearMap.comp ev0).contDiff.contDiffAt).comp_contMDiffAt
    hφ).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with
    z _
  refine congrArg (fun f : E →L[ℝ] ℝ ↦ bE.repr f i) ?_
  ext v
  have hcomp : (⇑(e.symmL ℝ z) ∘ ![v]) = ![e.symmL ℝ z v] := by
    ext i; fin_cases i; rfl
  have hconst : Function.const (Fin 1) v = ![v] := by
    ext i; fin_cases i; rfl
  simp only [ev0, ContinuousLinearMap.coe_comp, Function.comp_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_compContinuousAlternatingMap, covectorAt_apply]
  change (φ z) ![e.symmL ℝ z v] =
    ((φ z).compContinuousLinearMap (e.symmL ℝ z)) (Function.const (Fin 1) v)
  rw [hconst, ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp]

theorem contMDiffAt_tensor_basis [T2Space M] [IsManifold I ∞ M] {r : ℕ∞}
    {T : ContravariantTwoTensor I M} (hT : IsContMDiffContravariantTwoTensor I r T)
    (x₀ : M) (i j : Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) :
    ContMDiffAt I 𝓘(ℝ) r
      (fun z ↦ T z ((Module.finBasis ℝ (E →L[ℝ] ℝ)) i ∘L
          (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ z)
        ((Module.finBasis ℝ (E →L[ℝ] ℝ)) j ∘L
          (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ z)) x₀ := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hxe : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let bE := Module.finBasis ℝ (E →L[ℝ] ℝ)
  refine (contMDiffAt_pair_local_forms hT e.open_baseSet hxe
    (contMDiffOn_ofCovectorAt_const_comp_clm r x₀ (bE i))
    (contMDiffOn_ofCovectorAt_const_comp_clm r x₀ (bE j))).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ ?_)
  have hc (k : Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) :
      covectorAt (fun y ↦ ofCovectorAt (bE k ∘L e.continuousLinearMapAt ℝ y)) z =
        bE k ∘L e.continuousLinearMapAt ℝ z := by ext w; simp [covectorAt_apply]
  dsimp only; rw [hc i, hc j]

theorem tensor_pair_eq_sum_basis [IsManifold I 1 M]
    (T : ContravariantTwoTensor I M) (x₀ : M) (α β : RoughForm I M ℝ 1)
    {z : M} (hz : z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    let e := trivializationAt E (TangentSpace I) x₀
    let bE := Module.finBasis ℝ (E →L[ℝ] ℝ)
    T z (covectorAt α z) (covectorAt β z) = ∑ i, ∑ j,
      bE.repr (covectorAt α z ∘L e.symmL ℝ z) i *
        bE.repr (covectorAt β z ∘L e.symmL ℝ z) j *
        T z (bE i ∘L e.continuousLinearMapAt ℝ z) (bE j ∘L e.continuousLinearMapAt ℝ z) := by
  intro e bE
  have hrep (φ : RoughForm I M ℝ 1) : covectorAt φ z =
      ∑ i, bE.repr (covectorAt φ z ∘L e.symmL ℝ z) i • (bE i ∘L e.continuousLinearMapAt ℝ z) := by
    ext w
    have hw := congrArg (fun f : E →L[ℝ] ℝ ↦ f (e.continuousLinearMapAt ℝ z w))
      (bE.sum_repr (covectorAt φ z ∘L e.symmL ℝ z))
    rw [ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hz w] at hw
    simpa only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      covectorAt_apply] using hw.symm
  change T z (covectorAt α z) (covectorAt β z) = _
  conv_lhs => rw [hrep α, hrep β]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Lower the regularity index of a `C^s` contravariant `2`-tensor field to `C^r` (`r ≤ s`). -/
theorem IsContMDiffContravariantTwoTensor.of_le [T2Space M] [IsManifold I ∞ M] {r s : ℕ∞}
    (hrs : r ≤ s) {h : ContravariantTwoTensor I M}
    (hh : IsContMDiffContravariantTwoTensor I s h) :
    IsContMDiffContravariantTwoTensor I r h := by
  intro α β hα hβ x₀ _
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀e : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let bE := Module.finBasis ℝ (E →L[ℝ] ℝ)
  have hsum : ContMDiffAt I 𝓘(ℝ) r (fun z ↦ ∑ i, ∑ j,
      bE.repr (covectorAt α z ∘L e.symmL ℝ z) i *
        bE.repr (covectorAt β z ∘L e.symmL ℝ z) j *
        h z (bE i ∘L e.continuousLinearMapAt ℝ z) (bE j ∘L e.continuousLinearMapAt ℝ z)) x₀ :=
    ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
      ((contMDiffAt_form_coord x₀ (hα.contMDiffAt univ_mem) i).mul
        (contMDiffAt_form_coord x₀ (hβ.contMDiffAt univ_mem) j)).mul
        ((contMDiffAt_tensor_basis hh x₀ i j).of_le (WithTop.coe_le_coe.mpr hrs))
  refine hsum.contMDiffWithinAt.congr_of_eventuallyEq ?_ (tensor_pair_eq_sum_basis h x₀ α β hx₀e)
  filter_upwards [nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hx₀e)] with z hz
  exact tensor_pair_eq_sum_basis h x₀ α β hz

/-- If `h` is a global `C^r` contravariant `2`-tensor on a Hausdorff smooth manifold and `α` is a
`C^r` `1`-form on open `U`, then `h^♯(α)` is a `C^r` vector field on `U`. -/
theorem contMDiffOn_sharpOfTensor [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {U : Set M}
    (hU : IsOpen U) {h : ContravariantTwoTensor I M}
    (hh : IsContMDiffContravariantTwoTensor I r h)
    {α : RoughForm I M ℝ 1}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (α x)) U) :
    ContMDiffOn I I.tangent r
      (fun x ↦ (sharpOfTensor h x (covectorAt α x) : TangentBundle I M)) U := by
  intro x₀ hx₀
  let e := trivializationAt E (TangentSpace I) x₀
  have hxe : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hnhds : U ∩ e.baseSet ∈ 𝓝 x₀ := (hU.inter e.open_baseSet).mem_nhds ⟨hx₀, hxe⟩
  rw [contMDiffWithinAt_section_iff]
  let b := Module.finBasis ℝ E
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ) r
        (fun y ↦ b.coord i ((e ⟨y, sharpOfTensor h y (covectorAt α y)⟩).2)) x₀ := by
    intro i
    let ci : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
    let βloc : RoughForm I M ℝ 1 := fun y ↦ ofCovectorAt (ci ∘L e.continuousLinearMapAt ℝ y)
    refine (contMDiffAt_pair_local_forms hh (hU.inter e.open_baseSet) ⟨hx₀, hxe⟩
      (hα.mono inter_subset_left)
      ((contMDiffOn_ofCovectorAt_const_comp_clm r x₀ ci).mono
        inter_subset_right)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    have hβc : covectorAt βloc y = ci ∘L e.continuousLinearMapAt ℝ y := by
      ext w; simp [covectorAt_apply, βloc]
    rw [hβc, ← apply_sharpOfTensor, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_apply_of_mem ℝ hy.2]; rfl
  have hsum : ContMDiffAt I 𝓘(ℝ, E) r
      (fun y ↦ ∑ i, b.coord i ((e ⟨y, sharpOfTensor h y (covectorAt α y)⟩).2) • b i) x₀ :=
    ContMDiffAt.sum fun i _ ↦ (hcoord i).smul contMDiffAt_const
  refine hsum.contMDiffWithinAt.congr_of_eventuallyEq ?_ (b.sum_repr _).symm
  filter_upwards [nhdsWithin_le_nhds hnhds] with y _; exact (b.sum_repr _).symm

/-- The flat map `(γ⁻¹)(v, ·)` of a Riemannian cometric `γ` on a vector field `v`: at each point `x`
where `γ x` is positive definite, `cometricFlat γ v x` is the unique `1`-form `η` satisfying
`γ x (covectorAt η x) β = β (v x)` for all covectors `β`. -/
def cometricFlat (γ : ContravariantTwoTensor I M)
    (v : ∀ x : M, TangentSpace I x) : RoughForm I M ℝ 1 :=
  fun x ↦
    let b := Module.finBasis ℝ (TangentSpace I x →L[ℝ] ℝ)
    let Mγ : Matrix (Fin (Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ)))
        (Fin (Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ))) ℝ :=
      Matrix.of fun i j ↦ γ x (b i) (b j)
    let rhs : Fin (Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ)) → ℝ :=
      fun j ↦ (b j) (v x)
    ofCovectorAt (b.equivFun.symm (Mγ⁻¹.mulVec rhs))

theorem cometricFlat_congr_at {γ : ContravariantTwoTensor I M}
    {v v' : ∀ x : M, TangentSpace I x} {x : M} (h : v x = v' x) :
    cometricFlat γ v x = cometricFlat γ v' x := by
  dsimp only [cometricFlat]
  rw [h]

/-- At any point `x ∈ U` where `γ` is a Riemannian cometric, `γ(cometricFlat γ v, β) = β(v)`. -/
theorem cometricFlat_spec {γ : ContravariantTwoTensor I M} {U : Set M}
    (hγ : IsRiemannianCometricOn γ U) (v : ∀ x : M, TangentSpace I x)
    {x : M} (hx : x ∈ U) (β : TangentSpace I x →L[ℝ] ℝ) :
    γ x (covectorAt (cometricFlat γ v) x) β = β (v x) := by
  let b := Module.finBasis ℝ (TangentSpace I x →L[ℝ] ℝ)
  let Mγ : Matrix (Fin (Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ)))
      (Fin (Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ))) ℝ :=
    Matrix.of fun i j ↦ γ x (b i) (b j)
  let rhs : Fin (Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ)) → ℝ := fun j ↦ (b j) (v x)
  have hker : ∀ c, Mγ.mulVec c = 0 → c = 0 := by
    intro c hc
    let α : TangentSpace I x →L[ℝ] ℝ := b.equivFun.symm c
    have hαeq : α = ∑ i, c i • b i := b.equivFun_symm_apply c
    have hαj : ∀ j, γ x α (b j) = 0 := fun j ↦ by
      have h1 := congrFun hc j
      simp only [Mγ, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
      rw [hαeq, map_sum, sum_apply]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_apply, smul_eq_mul, hγ.1 x hx (b i) (b j), mul_comm]).trans h1
    have hα0 : α = 0 := hγ.2.2 x hx α (by
      rw [hαeq, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, smul_eq_mul, ← hαeq, hαj j, mul_zero])
    rw [← b.equivFun.apply_symm_apply c, show b.equivFun.symm c = α from rfl, hα0, map_zero]
  have hdet : IsUnit Mγ.det := isUnit_iff_ne_zero.mpr
    (Matrix.exists_mulVec_eq_zero_iff.not.mp (not_exists.mpr fun c hc ↦ hc.1 (hker c hc.2)))
  have hbasis : ∀ j, γ x (covectorAt (cometricFlat γ v) x) (b j) = (b j) (v x) := fun j ↦ by
    change γ x (covectorAt (fun z ↦ ofCovectorAt (b.equivFun.symm (Mγ⁻¹.mulVec rhs))) x) (b j) =
      rhs j
    rw [(covectorAt_ofCovectorAt _).trans (b.equivFun_symm_apply _), map_sum, sum_apply]
    have hmul : (Mγ.mulVec (Mγ⁻¹.mulVec rhs)) j = rhs j := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mγ hdet, Matrix.one_mulVec]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmul
    rw [map_smul, smul_apply, smul_eq_mul, hγ.1 x hx (b i) (b j), mul_comm]
    simp only [Mγ, Matrix.of_apply]
  rw [(b.sum_repr β).symm, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hbasis j]

/-- Uniqueness of the covector representing `β ↦ β(v x)` under a Riemannian cometric `γ`. -/
theorem cometricFlat_unique {γ : ContravariantTwoTensor I M} {U : Set M}
    (hγ : IsRiemannianCometricOn γ U) (v : ∀ y : M, TangentSpace I y)
    {x : M} (hx : x ∈ U) {η : TangentSpace I x →L[ℝ] ℝ}
    (hη : ∀ β : TangentSpace I x →L[ℝ] ℝ, γ x η β = β (v x)) :
    η = covectorAt (cometricFlat γ v) x := by
  rw [← sub_eq_zero]
  apply hγ.2.2 x hx (η - covectorAt (cometricFlat γ v) x)
  simp only [map_sub, sub_apply, hη, cometricFlat_spec hγ v hx, sub_self]

/-- Regularity of `cometricFlat γ v`: if `γ` is a global `C^r` Riemannian cometric on a Hausdorff
smooth manifold and `v` is a `C^r` vector field on open `U`, then `cometricFlat γ v` is `C^r`
on `U`. -/
theorem isContMDiffOn_cometricFlat [T2Space M] [IsManifold I ∞ M] {r : ℕ∞}
    {γ : ContravariantTwoTensor I M} {U : Set M} (hU : IsOpen U)
    (hγs : IsContMDiffContravariantTwoTensor I r γ) (hγr : IsRiemannianCometricOn γ U)
    {v : ∀ x : M, TangentSpace I x}
    (hv : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (cometricFlat γ v x)) U := by
  intro x₀ hx₀
  let e := trivializationAt E (TangentSpace I) x₀
  have hxe : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hnhds : U ∩ e.baseSet ∈ 𝓝 x₀ := (hU.inter e.open_baseSet).mem_nhds ⟨hx₀, hxe⟩
  let bE := Module.finBasis ℝ (E →L[ℝ] ℝ)
  let A : M → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := fun y ↦
    ∑ i, ∑ j,
      γ y (bE i ∘L e.continuousLinearMapAt ℝ y) (bE j ∘L e.continuousLinearMapAt ℝ y) •
        ((bE.coord i).toContinuousLinearMap.smulRight (bE j))
  have hA : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) r A x₀ :=
    ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
      (contMDiffAt_tensor_basis hγs x₀ i j).smul contMDiffAt_const
  have hpcomp (y : M) (p : E →L[ℝ] ℝ) : p ∘L e.continuousLinearMapAt ℝ y =
      ∑ i, bE.repr p i • (bE i ∘L e.continuousLinearMapAt ℝ y) := by
    conv_lhs => rw [← bE.sum_repr p]
    ext w
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, smul_eq_mul]
  have hA_apply (y : M) (p : E →L[ℝ] ℝ) :
      A y p = ∑ j, γ y (p ∘L e.continuousLinearMapAt ℝ y)
        (bE j ∘L e.continuousLinearMapAt ℝ y) • bE j := by
    simp only [A, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpcomp y p, map_sum, sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, bE.coord_apply, mul_smul, smul_comm]
  have hAinj : LinearMap.ker (A x₀).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro p hp
    have hpj : ∀ j, γ x₀ (p ∘L e.continuousLinearMapAt ℝ x₀)
        (bE j ∘L e.continuousLinearMapAt ℝ x₀) = 0 := fun j ↦
      Fintype.linearIndependent_iff.mp bE.linearIndependent _
        (by rw [← hA_apply]; exact LinearMap.mem_ker.mp hp) j
    have hp1 : p ∘L e.continuousLinearMapAt ℝ x₀ = 0 := hγr.2.2 x₀ hx₀ _ (by
      rw [hpcomp, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, smul_eq_mul, ← hpcomp, hpj j, mul_zero])
    ext w
    simpa [e.continuousLinearMapAt_symmL hxe] using
      congrArg (fun g : TangentSpace I x₀ →L[ℝ] ℝ ↦ g (e.symmL ℝ x₀ w)) hp1
  have hA0 : (A x₀).HasLeftInverse := by
    obtain ⟨g, hg⟩ := (A x₀).toLinearMap.exists_leftInverse_of_injective hAinj
    exact ⟨g.toContinuousLinearMap, fun p ↦ LinearMap.congr_fun hg p⟩
  let c : M → E →L[ℝ] ℝ := fun y ↦ covectorAt (cometricFlat γ v) y ∘L e.symmL ℝ y
  have hAc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r (fun y ↦ A y (c y)) x₀ := by
    have hvcoord : ContMDiffAt I 𝓘(ℝ, E) r (fun y ↦ e.continuousLinearMapAt ℝ y (v y)) x₀ := by
      refine ((contMDiffAt_section_iff (F := E) (s := v) x₀).mp
        (hv.contMDiffAt (hU.mem_nhds hx₀))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hxe] with y hy
      exact e.continuousLinearMapAt_apply_of_mem ℝ hy (v y)
    have hsum : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r
        (fun y ↦ ∑ j, (bE j) (e.continuousLinearMapAt ℝ y (v y)) • bE j) x₀ :=
      ContMDiffAt.sum fun j _ ↦
        ((bE j).contDiff.contDiffAt.comp_contMDiffAt hvcoord).smul contMDiffAt_const
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    rw [hA_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    have hcy : c y ∘L e.continuousLinearMapAt ℝ y = covectorAt (cometricFlat γ v) y := by
      ext w; simp only [c, ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hy.2 w]
    rw [hcy, cometricFlat_spec hγr v hy.1]; rfl
  have hc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r c x₀ := ContMDiffAt.of_clm_apply hAc hA hA0
  have heq {y : M} (hy : y ∈ e.baseSet) :
      (TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (cometricFlat γ v y) :
        TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ) (fun z : M ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ)) =
      (TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
        (ofCovectorAt (c y ∘L e.continuousLinearMapAt ℝ y)) :
        TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ) (fun z : M ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ)) := by
    congr 1; ext v1
    have hv1 : v1 = ![v1 0] := by ext i; fin_cases i; rfl
    rw [hv1, ofCovectorAt_apply, ContinuousLinearMap.comp_apply]
    simp [c, Trivialization.symmL_apply, Trivialization.linearMapAt_apply, hy,
      e.symm_apply_apply_mk hy (v1 0), covectorAt_apply]
  refine (contMDiffAt_ofCovectorAt_comp_clm r x₀ hc).contMDiffWithinAt.congr_of_eventuallyEq ?_
    (heq hxe)
  filter_upwards [nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hxe)] with y hy; exact heq hy

end TensorOperations

section ClockFormFromSpaceMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The unique clock `1`-form `τ` recovered from a symmetric positive-semidefinite space metric `h`
of rank `n` and a vector field `v` such that `γ = h + v ⊗ v` is a Riemannian cometric (Eq. 4.1). -/
def clockFormOfSpaceMetricTimelike (h : ContravariantTwoTensor I M)
    (v : ∀ x : M, TangentSpace I x) : RoughForm I M ℝ 1 :=
  cometricFlat (cometricAdd h (rankOneTensor v)) v

/-- Algebraic uniqueness and kernel characterization of the covector `τ_x` satisfying
`τ_x(v_x) = 1` and `h_x(τ_x, ·) = 0` when `h_x` is symmetric positive-semidefinite of rank `n` on
an `(n + 1)`-dimensional space and `γ_x = h_x + v_x ⊗ v_x` is positive definite (Eq. 4.1). -/
theorem covector_of_spaceMetric_timelike_props [IsManifold I 1 M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    {h : ContravariantTwoTensor I M}
    (hhsymm : ∀ x α β, h x α β = h x β α) (hhnonneg : ∀ x α, 0 ≤ h x α α)
    (hhrank : ∀ x, Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ h x)) = n)
    (v : ∀ x : M, TangentSpace I x)
    (hγ : IsRiemannianCometricOn (cometricAdd h (rankOneTensor v)) univ)
    (x : M) :
    let τx := covectorAt (clockFormOfSpaceMetricTimelike h v) x
    τx (v x) = 1 ∧ (∀ β, h x τx β = 0) ∧
      (∀ α, h x α α = 0 → α ∈ Submodule.span ℝ {τx}) ∧
      (∀ η : TangentSpace I x →L[ℝ] ℝ, η (v x) = 1 → (∀ β, h x η β = 0) → η = τx) := by
  let γ : ContravariantTwoTensor I M := cometricAdd h (rankOneTensor v)
  let τx : TangentSpace I x →L[ℝ] ℝ := covectorAt (clockFormOfSpaceMetricTimelike h v) x
  have hτxγ : ∀ β, γ x τx β = β (v x) := cometricFlat_spec hγ v trivial
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (sharpOfTensorₗ h x)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (sharpOfTensorₗ h x)
    rw [hhrank x, finrank_cotangentSpace_eq x, hdim] at hsum; omega
  have : Nontrivial (LinearMap.ker (sharpOfTensorₗ h x)) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨α₀, hα₀ker⟩, hα₀ne⟩ := exists_ne (0 : LinearMap.ker (sharpOfTensorₗ h x))
  have hα₀ : α₀ ≠ 0 := fun h0 ↦ hα₀ne (Subtype.ext h0)
  have hα₀h : ∀ β, h x α₀ β = 0 := fun β ↦ by
    have := congrArg (fun u : TangentSpace I x ↦ β u) hα₀ker
    simpa [apply_sharpOfTensor] using this
  have hα₀v : α₀ (v x) ≠ 0 := fun hv0 ↦ hα₀ (hγ.2.2 x trivial α₀ (by
    simp [cometricAdd_apply, rankOneTensor_apply, hα₀h α₀, hv0]))
  have hτv : τx (v x) = 1 := by
    have h1 := hτxγ α₀
    simp only [γ, cometricAdd_apply, rankOneTensor_apply] at h1
    rw [hhsymm x τx α₀, hα₀h τx, zero_add, mul_comm] at h1
    exact mul_left_cancel₀ hα₀v (h1.trans (mul_one _).symm)
  have hτh : ∀ β, h x τx β = 0 := fun β ↦ by
    have h1 := hτxγ β
    simp only [γ, cometricAdd_apply, rankOneTensor_apply, hτv, one_mul] at h1; linarith
  have hnull : ∀ α, h x α α = 0 → α ∈ Submodule.span ℝ {τx} := by
    intro α hαα
    have hαβ : ∀ β, h x α β = 0 := by
      intro β; by_contra hne
      have hquad (s : ℝ) : 0 ≤ 2 * s * h x α β + s ^ 2 * h x β β := by
        have hnn := hhnonneg x (α + s • β)
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hnn
        rw [hhsymm x β α, hαα] at hnn; nlinarith
      by_cases hββ : h x β β = 0
      · have h1 := hquad (-1 / h x α β)
        rw [hββ, mul_zero, add_zero] at h1
        have hcalc : 2 * (-1 / h x α β) * h x α β = -2 := by field_simp
        linarith
      · have hβpos : 0 < h x β β := lt_of_le_of_ne (hhnonneg x β) (Ne.symm hββ)
        have h1 := hquad (-h x α β / h x β β)
        have hcalc : 2 * (-h x α β / h x β β) * h x α β +
            (-h x α β / h x β β) ^ 2 * h x β β = -(h x α β) ^ 2 / h x β β := by field_simp; ring
        rw [hcalc, neg_div] at h1
        have hsq : 0 < (h x α β) ^ 2 / h x β β := div_pos (sq_pos_of_ne_zero hne) hβpos
        linarith
    have hα_eq : α = covectorAt (cometricFlat γ (fun y ↦ α (v x) • v y)) x :=
      cometricFlat_unique (U := univ) hγ (fun y ↦ α (v x) • v y) trivial fun β ↦ by
        simp [cometricAdd_apply, rankOneTensor_apply, hαβ β]
    have hτα_eq : α (v x) • τx = covectorAt (cometricFlat γ (fun y ↦ α (v x) • v y)) x :=
      cometricFlat_unique (U := univ) hγ (fun y ↦ α (v x) • v y) trivial fun β ↦ by
        simp [cometricAdd_apply, rankOneTensor_apply, hτh β, hτv]
    rw [hα_eq.trans hτα_eq.symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton τx))
  have hunique : ∀ η : TangentSpace I x →L[ℝ] ℝ, η (v x) = 1 → (∀ β, h x η β = 0) → η = τx :=
    fun η hηv hηh ↦ cometricFlat_unique (U := univ) hγ v trivial fun β ↦ by
      simp [cometricAdd_apply, rankOneTensor_apply, hηh β, hηv]
  exact ⟨hτv, hτh, hnull, hunique⟩

/-- **Equation 4.1 (`existsUnique_clockForm_of_spaceMetric_timelike`)**: given a `C^r` symmetric
positive-semidefinite contravariant `2`-tensor `h` of rank `n` and a `C^r` vector field `v` on an
`(n + 1)`-dimensional Hausdorff smooth manifold `M` (`1 ≤ n`, `2 ≤ r`) such that `γ = h + v ⊗ v` is
a Riemannian cometric, there exists a unique nowhere-vanishing `C^r` `1`-form `τ` satisfying
`τ(v) = 1` and `h(τ, ·) = 0`. -/
theorem existsUnique_clockForm_of_spaceMetric_timelike [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {h : ContravariantTwoTensor I M} (hhs : IsContMDiffContravariantTwoTensor I r h)
    (hhsymm : ∀ x α β, h x α β = h x β α) (hhnonneg : ∀ x α, 0 ≤ h x α α)
    (hhrank : ∀ x, Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ h x)) = n)
    {v : ∀ x : M, TangentSpace I x}
    (hvs : ContMDiff I I.tangent r (fun x ↦ (v x : TangentBundle I M)))
    (hγ : IsRiemannianCometricOn (cometricAdd h (rankOneTensor v)) univ) :
    ∃! τ : RoughForm I M ℝ 1,
      IsSmoothForm I r τ ∧ (∀ x, τ x ≠ 0) ∧ (∀ x, τ x ![v x] = 1) ∧
      (∀ x α, h x (covectorAt τ x) α = 0) := by
  let τ := clockFormOfSpaceMetricTimelike h v
  have hprops (x : M) :=
    covector_of_spaceMetric_timelike_props hdim hhsymm hhnonneg hhrank v hγ x
  have hγs : IsContMDiffContravariantTwoTensor I r (cometricAdd h (rankOneTensor v)) :=
    isContMDiffOn_cometricAdd hhs (isContMDiffOn_rankOneTensor isOpen_univ hvs.contMDiffOn)
  have hτs : IsSmoothForm I r τ := (isSmoothForm_def r τ).mpr
    (contMDiffOn_univ.mp (isContMDiffOn_cometricFlat isOpen_univ hγs hγ hvs.contMDiffOn))
  refine ⟨τ, ⟨hτs, fun x h0 ↦ ?_, fun x ↦ ?_, fun x ↦ (hprops x).2.1⟩,
    fun τ' ⟨_, _, hτ'v, hτ'h⟩ ↦ ?_⟩
  · have h1 := (hprops x).1; rw [covectorAt_apply] at h1
    change τ x ![v x] = 1 at h1; rw [h0] at h1; norm_num at h1
  · rw [← covectorAt_apply]; exact (hprops x).1
  · ext x w
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [hw, ← covectorAt_apply, ← covectorAt_apply]
    exact congrArg (fun f : TangentSpace I x →L[ℝ] ℝ ↦ f (w 0))
      ((hprops x).2.2.2 (covectorAt τ' x) (by rw [covectorAt_apply]; exact hτ'v x) (hτ'h x))

/-- Construct the `GalileiManifold I M r n` determined by a `C^r` symmetric positive-semidefinite
space metric `h` of rank `n` and a `C^r` vector field `v` such that `γ = h + v ⊗ v` is a
Riemannian cometric. -/
def galileiManifoldOfSpaceMetricTimelike [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (hn : 1 ≤ n) (hr : 2 ≤ r)
    {h : ContravariantTwoTensor I M} (hhs : IsContMDiffContravariantTwoTensor I r h)
    (hhsymm : ∀ x α β, h x α β = h x β α) (hhnonneg : ∀ x α, 0 ≤ h x α α)
    (hhrank : ∀ x, Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ h x)) = n)
    {v : ∀ x : M, TangentSpace I x}
    (hvs : ContMDiff I I.tangent r (fun x ↦ (v x : TangentBundle I M)))
    (hγ : IsRiemannianCometricOn (cometricAdd h (rankOneTensor v)) univ) :
    GalileiManifold I M r n where
  dim_eq := hdim
  one_le_dim := hn
  two_le_reg := hr
  clockForm := clockFormOfSpaceMetricTimelike h v
  clockForm_smooth := (isSmoothForm_def r _).mpr (contMDiffOn_univ.mp
    (isContMDiffOn_cometricFlat isOpen_univ
      (isContMDiffOn_cometricAdd hhs (isContMDiffOn_rankOneTensor isOpen_univ hvs.contMDiffOn))
      hγ hvs.contMDiffOn))
  clockForm_ne_zero x h0 := by
    have h1 := (covector_of_spaceMetric_timelike_props hdim hhsymm hhnonneg hhrank v hγ x).1
    rw [covectorAt_apply, h0] at h1; norm_num at h1
  spaceMetric := h
  spaceMetric_smooth := hhs
  spaceMetric_symm := hhsymm
  spaceMetric_nonneg := hhnonneg
  spaceMetric_clockForm x :=
    (covector_of_spaceMetric_timelike_props hdim hhsymm hhnonneg hhrank v hγ x).2.1
  spaceMetric_ker_eq_span_clockForm x :=
    (covector_of_spaceMetric_timelike_props hdim hhsymm hhnonneg hhrank v hγ x).2.2.1

theorem galileiManifoldOfSpaceMetricTimelike_isUnitTimelike [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (hn : 1 ≤ n) (hr : 2 ≤ r)
    {h : ContravariantTwoTensor I M} (hhs : IsContMDiffContravariantTwoTensor I r h)
    (hhsymm : ∀ x α β, h x α β = h x β α) (hhnonneg : ∀ x α, 0 ≤ h x α α)
    (hhrank : ∀ x, Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ h x)) = n)
    {v : ∀ x : M, TangentSpace I x}
    (hvs : ContMDiff I I.tangent r (fun x ↦ (v x : TangentBundle I M)))
    (hγ : IsRiemannianCometricOn (cometricAdd h (rankOneTensor v)) univ) :
    (galileiManifoldOfSpaceMetricTimelike
      hdim hn hr hhs hhsymm hhnonneg hhrank hvs hγ).IsUnitTimelike v := fun x _ ↦ by
  change clockFormOfSpaceMetricTimelike h v x ![v x] = 1
  rw [← covectorAt_apply]
  exact (covector_of_spaceMetric_timelike_props hdim hhsymm hhnonneg hhrank v hγ x).1

end ClockFormFromSpaceMetric

end Papers.arxiv_2402_05105
