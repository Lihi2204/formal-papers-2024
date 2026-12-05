module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2405_07224.Replicator
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Shahshahani Metrics, Matrix Inversion, Determinants, and General Gradients

This module constructs the full and effective Shahshahani Riemannian metrics via Akin's map
$x \mapsto (2\sqrt{x_a})_a$ (`TauCeti.inducedRiemannianMetric`), proves the Sherman–Morrison
inverse and determinant formulas (`App-Reduction.tex`, `App-RD.tex`), and establishes general
Riemannian gradient characterizations (`App-Geometry.tex`).

## Main declarations

- `Papers.arxiv_2405_07224.shahOrthantMetric`,
  `Papers.arxiv_2405_07224.effShahMetric`: smooth Shahshahani metrics on the positive orthant and
  open corner of cube.
- `Papers.arxiv_2405_07224.effShahMatrix_mul_inv`,
  `Papers.arxiv_2405_07224.effShahInvMatrix_mul`,
  `Papers.arxiv_2405_07224.det_fullShahMatrix`,
  `Papers.arxiv_2405_07224.det_effShahMatrix`,
  `Papers.arxiv_2405_07224.effShahMatrix_posDef`: metric matrices, Sherman–Morrison inverse
  (`eq:eff-rep-inv-shah`), determinants (`eq:det-sha-full`, `eq:det-sha-eff`), and
  positive-definiteness.
- `Papers.arxiv_2405_07224.coeff_mgradient_chartLocalFrame`,
  `Papers.arxiv_2405_07224.coord_mgradient_eq_inv_mulVec`,
  `Papers.arxiv_2405_07224.gradient_direction_maximal_change`: Lemma A.1 and Lemma A.2.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Bundle ContDiff Manifold Matrix RealInnerProductSpace

section AkinAndMetrics

/-- Coordinate type `α \ {a₀}` for a single player's effective open corner of cube. -/
abbrev EffFactor (α : Type*) (a₀ : α) : Type _ := {a : α // a ≠ a₀}

/-- Single-player open corner of cube $\mathcal{C}_i^\circ$ as an open set in
$\mathbb{R}^{\tilde{\mathcal{A}}_i}$. -/
def openCornerFactor (α : Type*) [Fintype α] [DecidableEq α] (a₀ : α) :
    TopologicalSpace.Opens (EffFactor α a₀ → ℝ) :=
  ⟨{xe | (∀ μ, 0 < xe μ) ∧ ∑ μ, xe μ < 1}, by
    have heq : {xe : EffFactor α a₀ → ℝ | (∀ μ, 0 < xe μ) ∧ ∑ μ, xe μ < 1} =
        (⋂ μ : EffFactor α a₀, {xe : EffFactor α a₀ → ℝ | 0 < xe μ}) ∩
          {xe : EffFactor α a₀ → ℝ | ∑ μ, xe μ < 1} := by
      ext xe; simp
    rw [heq]
    refine IsOpen.inter (isOpen_iInter_of_finite fun μ ↦ ?_)
      (isOpen_lt (by fun_prop) continuous_const)
    exact isOpen_lt continuous_const (continuous_apply μ)⟩

@[simp]
theorem mem_openCornerFactor_iff {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {xe : EffFactor α a₀ → ℝ} :
    xe ∈ openCornerFactor α a₀ ↔ (∀ μ, 0 < xe μ) ∧ ∑ μ, xe μ < 1 :=
  Iff.rfl

/-- Single-player simplex embedding $\iota_0 : \mathbb{R}^{\tilde{\mathcal{A}}_i} \to
\mathbb{R}^{\mathcal{A}_i}$ restoring the base coordinate $x_{a_0} = 1 - \sum_\mu \tilde{x}_\mu$. -/
def effInclusion {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) : α → ℝ :=
  fun a ↦ if h : a = a₀ then 1 - ∑ μ : EffFactor α a₀, xe μ else xe ⟨a, h⟩

@[simp]
theorem effInclusion_apply_base {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) :
    effInclusion a₀ xe a₀ = 1 - ∑ μ : EffFactor α a₀, xe μ :=
  dite_eq_left rfl

@[simp]
theorem effInclusion_apply_ne {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) {a : α} (ha : a ≠ a₀) :
    effInclusion a₀ xe a = xe ⟨a, ha⟩ :=
  dite_eq_right ha

@[simp]
theorem effInclusion_apply_eff {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) (μ : EffFactor α a₀) :
    effInclusion a₀ xe μ.1 = xe μ :=
  effInclusion_apply_ne a₀ xe μ.2

theorem effInclusion_mem_posOrthantFactor {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {xe : EffFactor α a₀ → ℝ} (hxe : xe ∈ openCornerFactor α a₀) :
    effInclusion a₀ xe ∈ posOrthantFactor α := by
  intro a
  by_cases ha : a = a₀
  · subst ha; rw [effInclusion_apply_base]; exact sub_pos.mpr hxe.2
  · rw [effInclusion_apply_ne a₀ xe ha]; exact hxe.1 ⟨a, ha⟩

/-- Linear part of `effInclusion` for differential calculus. -/
def effInclusionCLM {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    (EffFactor α a₀ → ℝ) →L[ℝ] (α → ℝ) where
  toFun v a := if h : a = a₀ then - ∑ μ : EffFactor α a₀, v μ else v ⟨a, h⟩
  map_add' v w := by
    ext a
    by_cases ha : a = a₀
    · simp [ha, Finset.sum_add_distrib]; ring
    · simp [ha]
  map_smul' c v := by
    ext a
    by_cases ha : a = a₀
    · simp [ha, Finset.mul_sum]
    · simp [ha]
  cont := by
    refine continuous_pi fun a ↦ ?_
    by_cases ha : a = a₀
    · have heq : (fun v : EffFactor α a₀ → ℝ ↦
            if h : a = a₀ then -∑ μ : EffFactor α a₀, v μ else v ⟨a, h⟩) =
          fun v ↦ -∑ μ : EffFactor α a₀, v μ := by
        ext v; simp [ha]
      rw [heq]
      fun_prop
    · have heq : (fun v : EffFactor α a₀ → ℝ ↦
            if h : a = a₀ then -∑ μ : EffFactor α a₀, v μ else v ⟨a, h⟩) =
          fun v ↦ v ⟨a, ha⟩ := by
        ext v; simp [ha]
      rw [heq]
      exact continuous_apply (⟨a, ha⟩ : EffFactor α a₀)

@[simp]
theorem effInclusionCLM_apply_base {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (v : EffFactor α a₀ → ℝ) :
    effInclusionCLM a₀ v a₀ = - ∑ μ : EffFactor α a₀, v μ :=
  dite_eq_left rfl

@[simp]
theorem effInclusionCLM_apply_eff {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (v : EffFactor α a₀ → ℝ) (μ : EffFactor α a₀) :
    effInclusionCLM a₀ v μ.1 = v μ :=
  dite_eq_right μ.2

theorem effInclusion_eq_base_add_clm {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) :
    effInclusion a₀ xe = (fun a ↦ if a = a₀ then (1 : ℝ) else 0) + effInclusionCLM a₀ xe := by
  ext a
  by_cases ha : a = a₀
  · simp [effInclusion, effInclusionCLM, ha, sub_eq_add_neg]
  · simp [effInclusion, effInclusionCLM, ha]

theorem hasFDerivAt_effInclusion {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) :
    HasFDerivAt (effInclusion a₀) (effInclusionCLM a₀) xe := by
  have heq : effInclusion a₀ =
      fun ye ↦ (fun a ↦ if a = a₀ then (1 : ℝ) else 0) + effInclusionCLM a₀ ye :=
    funext (effInclusion_eq_base_add_clm a₀)
  rw [heq]
  exact (effInclusionCLM a₀).hasFDerivAt.const_add _

theorem contDiff_effInclusion {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (effInclusion a₀) := by
  have heq : effInclusion a₀ =
      fun ye ↦ (fun a ↦ if a = a₀ then (1 : ℝ) else 0) + effInclusionCLM a₀ ye :=
    funext (effInclusion_eq_base_add_clm a₀)
  rw [heq]
  exact contDiff_const.add (effInclusionCLM a₀).contDiff

/-- Raw Akin map $x \mapsto (2\sqrt{x_a})_a$ into `EuclideanSpace ℝ α`. -/
noncomputable def akinRawMap (α : Type*) (x : α → ℝ) : EuclideanSpace ℝ α :=
  (EuclideanSpace.equiv α ℝ).symm fun a ↦ 2 * Real.sqrt (x a)

/-- Akin map on the open positive orthant `posOrthantFactor α`. -/
noncomputable def akinOrthantMap (α : Type*) [Fintype α] (x : posOrthantFactor α) :
    EuclideanSpace ℝ α :=
  akinRawMap α x.1

private theorem hasFDerivAt_akinRawMap_pos {α : Type*} [Finite α] {x : α → ℝ}
    (hx : ∀ a, 0 < x a) :
    HasFDerivAt (akinRawMap α)
      (((EuclideanSpace.equiv α ℝ).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun a ↦
          (1 / Real.sqrt (x a)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a))
      x := by
  let _ := Fintype.ofFinite α
  have hpi : HasFDerivAt (fun y : α → ℝ ↦ fun a ↦ 2 * Real.sqrt (y a))
      (ContinuousLinearMap.pi fun a ↦
        (1 / Real.sqrt (x a)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a) x := by
    refine hasFDerivAt_pi.mpr fun a ↦ ?_
    have hproj : HasFDerivAt (fun y : α → ℝ ↦ y a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a).hasFDerivAt
    have hsqrt := ((Real.hasDerivAt_sqrt (hx a).ne').comp_hasFDerivAt x hproj).const_mul 2
    refine hsqrt.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    have hsq : Real.sqrt (x a) ≠ 0 := (Real.sqrt_pos.mpr (hx a)).ne'
    field_simp [hsq]
  exact ((EuclideanSpace.equiv α ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp x hpi

private theorem contDiffAt_akinRawMap {α : Type*} [Fintype α] {x : α → ℝ}
    (hx : ∀ a, x a ≠ 0) :
    ContDiffAt ℝ ⊤ (akinRawMap α) x := by
  have hpi : ContDiffAt ℝ ⊤ (fun y : α → ℝ ↦ fun a ↦ 2 * Real.sqrt (y a)) x := by
    refine contDiffAt_pi.mpr fun a ↦ ?_
    have hsqrt : ContDiffAt ℝ ⊤ Real.sqrt (x a) := by
      simpa using (Real.contDiffAt_sqrt (hx a) (n := (⊤ : ℕ∞ω)))
    have hproj : ContDiffAt ℝ ⊤ (fun y : α → ℝ ↦ y a) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a).contDiff.contDiffAt
    exact contDiffAt_const.mul (hsqrt.comp x hproj)
  exact ((EuclideanSpace.equiv α ℝ).symm.toContinuousLinearMap.contDiff.contDiffAt).comp x hpi

theorem contMDiff_akinOrthantMap (α : Type*) [Fintype α] :
    ContMDiff 𝓘(ℝ, α → ℝ) 𝓘(ℝ, EuclideanSpace ℝ α) (⊤ + 1 : ℕ∞ω) (akinOrthantMap α) := by
  intro x
  have hcd : ContDiffAt ℝ ⊤ (akinRawMap α) x.1 :=
    contDiffAt_akinRawMap fun a ↦ (x.2 a).ne'
  have htop : (⊤ + 1 : ℕ∞ω) = ⊤ := by simp
  rw [htop]
  exact hcd.contMDiffAt.comp x (contMDiff_subtype_val x)

theorem mvfderiv_akinOrthantMap_apply {α : Type*} [Fintype α] (x : posOrthantFactor α)
    (v : TangentSpace 𝓘(ℝ, α → ℝ) x) (a : α) :
    (mvfderiv 𝓘(ℝ, α → ℝ) (akinOrthantMap α) x v) a =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv x v)) a / Real.sqrt (x.1 a) := by
  have hraw : MDifferentiableAt 𝓘(ℝ, α → ℝ) 𝓘(ℝ, EuclideanSpace ℝ α) (akinRawMap α) x.1 :=
    (hasFDerivAt_akinRawMap_pos x.2).differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, α → ℝ) 𝓘(ℝ, α → ℝ)
      (Subtype.val : posOrthantFactor α → α → ℝ) x :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero x
  have hcomp : akinOrthantMap α = akinRawMap α ∘ Subtype.val := rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply x hraw hsub v,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
    (hasFDerivAt_akinRawMap_pos x.2).fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  change (1 / Real.sqrt (x.1 a)) *
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv x v)) a = _
  ring

theorem injective_mvfderiv_akinOrthantMap {α : Type*} [Fintype α] (x : posOrthantFactor α) :
    Function.Injective (mvfderiv 𝓘(ℝ, α → ℝ) (akinOrthantMap α) x) := by
  intro v w hvw
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv x).injective
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)).injective
  ext a
  have ha := congrArg (fun z : EuclideanSpace ℝ α ↦ z a) hvw
  rw [mvfderiv_akinOrthantMap_apply, mvfderiv_akinOrthantMap_apply] at ha
  have hsq : Real.sqrt (x.1 a) ≠ 0 := (Real.sqrt_pos.mpr (x.2 a)).ne'
  exact (div_left_inj₀ hsq).mp ha

/-- Full Shahshahani Riemannian metric on `posOrthantFactor α` (`eq:sha-i-orhant`), induced as the
pullback of the Euclidean inner product along Akin's map `akinOrthantMap α`. -/
noncomputable def shahOrthantMetric (α : Type*) [Fintype α] :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, α → ℝ) ⊤ (α → ℝ)
      (fun x : posOrthantFactor α ↦ TangentSpace 𝓘(ℝ, α → ℝ) x) :=
  TauCeti.inducedRiemannianMetric (akinOrthantMap α) (contMDiff_akinOrthantMap α)
    injective_mvfderiv_akinOrthantMap

theorem shahOrthantMetric_inner {α : Type*} [Fintype α] (x : posOrthantFactor α)
    (v w : TangentSpace 𝓘(ℝ, α → ℝ) x) :
    (shahOrthantMetric α).inner x v w =
      ∑ a : α,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv x v)) a *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv x w)) a / x.1 a := by
  rw [shahOrthantMetric, TauCeti.inducedRiemannianMetric_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mvfderiv_akinOrthantMap_apply, mvfderiv_akinOrthantMap_apply]
  have hmul : Real.sqrt (x.1 a) * Real.sqrt (x.1 a) = x.1 a :=
    Real.mul_self_sqrt (x.2 a).le
  simp only [RCLike.inner_apply, conj_trivial]
  calc
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv x w)) a / Real.sqrt (x.1 a) *
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv x v)) a / Real.sqrt (x.1 a))
      = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv x v)) a *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : α → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv x w)) a /
        (Real.sqrt (x.1 a) * Real.sqrt (x.1 a)) := by ring
    _ = _ := by rw [hmul]

/-- Akin map on the effective open corner of cube `openCornerFactor α a₀`. -/
noncomputable def akinEffMap {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : openCornerFactor α a₀) : EuclideanSpace ℝ α :=
  akinRawMap α (effInclusion a₀ xe.1)

theorem contMDiff_akinEffMap {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    ContMDiff 𝓘(ℝ, EffFactor α a₀ → ℝ) 𝓘(ℝ, EuclideanSpace ℝ α) (⊤ + 1 : ℕ∞ω)
      (akinEffMap a₀) := by
  intro xe
  have hpos := effInclusion_mem_posOrthantFactor a₀ xe.2
  have hcd : ContDiffAt ℝ ⊤ (akinRawMap α) (effInclusion a₀ xe.1) :=
    contDiffAt_akinRawMap fun a ↦ (hpos a).ne'
  have hincl : ContDiffAt ℝ ⊤ (effInclusion a₀) xe.1 :=
    (contDiff_effInclusion a₀).contDiffAt
  have htop : (⊤ + 1 : ℕ∞ω) = ⊤ := by simp
  rw [htop]
  exact (hcd.comp xe.1 hincl).contMDiffAt.comp xe (contMDiff_subtype_val xe)

theorem mvfderiv_akinEffMap_apply {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : openCornerFactor α a₀) (v : TangentSpace 𝓘(ℝ, EffFactor α a₀ → ℝ) xe) (a : α) :
    (mvfderiv 𝓘(ℝ, EffFactor α a₀ → ℝ) (akinEffMap a₀) xe v) a =
      effInclusionCLM a₀
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)) a /
      Real.sqrt (effInclusion a₀ xe.1 a) := by
  have hpos := effInclusion_mem_posOrthantFactor a₀ xe.2
  have hfd_raw := hasFDerivAt_akinRawMap_pos (α := α) (x := effInclusion a₀ xe.1) hpos
  have hfd_comp := hfd_raw.comp xe.1 (hasFDerivAt_effInclusion a₀ xe.1)
  have hmd_comp : MDifferentiableAt 𝓘(ℝ, EffFactor α a₀ → ℝ) 𝓘(ℝ, EuclideanSpace ℝ α)
      (akinRawMap α ∘ effInclusion a₀) xe.1 :=
    hfd_comp.differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, EffFactor α a₀ → ℝ) 𝓘(ℝ, EffFactor α a₀ → ℝ)
      (Subtype.val : openCornerFactor α a₀ → EffFactor α a₀ → ℝ) xe :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero xe
  have hcomp : akinEffMap a₀ = (akinRawMap α ∘ effInclusion a₀) ∘ Subtype.val := rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply xe hmd_comp hsub v,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hfd_comp.fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  change (1 / Real.sqrt (effInclusion a₀ xe.1 a)) *
    effInclusionCLM a₀
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)) a = _
  ring

theorem injective_mvfderiv_akinEffMap {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : openCornerFactor α a₀) :
    Function.Injective (mvfderiv 𝓘(ℝ, EffFactor α a₀ → ℝ) (akinEffMap a₀) xe) := by
  intro v w hvw
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv xe).injective
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)).injective
  ext μ
  have hμ := congrArg (fun z : EuclideanSpace ℝ α ↦ z μ.1) hvw
  rw [mvfderiv_akinEffMap_apply, mvfderiv_akinEffMap_apply, effInclusionCLM_apply_eff,
    effInclusionCLM_apply_eff, effInclusion_apply_eff] at hμ
  have hsq : Real.sqrt (xe.1 μ) ≠ 0 := (Real.sqrt_pos.mpr (xe.2.1 μ)).ne'
  exact (div_left_inj₀ hsq).mp hμ

/-- Effective Shahshahani Riemannian metric on `openCornerFactor α a₀` (`eq:Shah-eff`). -/
noncomputable def effShahMetric (α : Type*) [Fintype α] [DecidableEq α] (a₀ : α) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EffFactor α a₀ → ℝ) ⊤ (EffFactor α a₀ → ℝ)
      (fun xe : openCornerFactor α a₀ ↦ TangentSpace 𝓘(ℝ, EffFactor α a₀ → ℝ) xe) :=
  TauCeti.inducedRiemannianMetric (akinEffMap a₀) (contMDiff_akinEffMap a₀)
    (injective_mvfderiv_akinEffMap a₀)

theorem effShahMetric_inner {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : openCornerFactor α a₀) (v w : TangentSpace 𝓘(ℝ, EffFactor α a₀ → ℝ) xe) :
    (effShahMetric α a₀).inner xe v w =
      let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
      let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
      (∑ μ : EffFactor α a₀, v' μ * w' μ / xe.1 μ) +
        (∑ μ : EffFactor α a₀, v' μ) * (∑ ν : EffFactor α a₀, w' ν) /
          (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ) := by
  let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
  let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
  rw [effShahMetric, TauCeti.inducedRiemannianMetric_inner, PiLp.inner_apply]
  have hsum : ∀ f : α → ℝ,
      (∑ a : α, f a) = f a₀ + ∑ μ : EffFactor α a₀, f μ.1 := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
    congr 1
    refine Finset.sum_bij (fun a ha ↦ (⟨a, Finset.ne_of_mem_erase ha⟩ : EffFactor α a₀))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun μ _ ↦ ⟨μ.1, Finset.mem_erase.mpr ⟨μ.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mvfderiv_akinEffMap_apply, mvfderiv_akinEffMap_apply, effInclusionCLM_apply_eff,
      effInclusionCLM_apply_eff, effInclusion_apply_eff]
    have hmul : Real.sqrt (xe.1 μ) * Real.sqrt (xe.1 μ) = xe.1 μ :=
      Real.mul_self_sqrt (xe.2.1 μ).le
    simp only [RCLike.inner_apply, conj_trivial]
    change w' μ / Real.sqrt (xe.1 μ) * (v' μ / Real.sqrt (xe.1 μ)) = v' μ * w' μ / xe.1 μ
    calc
      w' μ / Real.sqrt (xe.1 μ) * (v' μ / Real.sqrt (xe.1 μ)) =
          v' μ * w' μ / (Real.sqrt (xe.1 μ) * Real.sqrt (xe.1 μ)) := by ring
      _ = v' μ * w' μ / xe.1 μ := by rw [hmul]
  · rw [mvfderiv_akinEffMap_apply, mvfderiv_akinEffMap_apply, effInclusionCLM_apply_base,
      effInclusionCLM_apply_base, effInclusion_apply_base]
    have hmul : Real.sqrt (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ) *
        Real.sqrt (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ) = 1 - ∑ ρ : EffFactor α a₀, xe.1 ρ :=
      Real.mul_self_sqrt (sub_pos.mpr xe.2.2).le
    simp only [RCLike.inner_apply, conj_trivial]
    change (-∑ ν : EffFactor α a₀, w' ν) / Real.sqrt (1 - ∑ ρ, xe.1 ρ) *
        ((-∑ μ : EffFactor α a₀, v' μ) / Real.sqrt (1 - ∑ ρ, xe.1 ρ)) =
      (∑ μ, v' μ) * (∑ ν, w' ν) / (1 - ∑ ρ, xe.1 ρ)
    calc
      (-∑ ν, w' ν) / Real.sqrt (1 - ∑ ρ, xe.1 ρ) *
          ((-∑ μ, v' μ) / Real.sqrt (1 - ∑ ρ, xe.1 ρ)) =
          (∑ μ, v' μ) * (∑ ν, w' ν) /
            (Real.sqrt (1 - ∑ ρ, xe.1 ρ) * Real.sqrt (1 - ∑ ρ, xe.1 ρ)) := by ring
      _ = _ := by rw [hmul]

end AkinAndMetrics

section MetricTensorsAndDeterminants

/-- Full Shahshahani metric matrix $g_{ab}(x) = \delta_{ab} / x_a$ (`eq:sha-i-orhant`). -/
noncomputable def fullShahMatrix {α : Type*} [DecidableEq α] (x : α → ℝ) : Matrix α α ℝ :=
  Matrix.diagonal fun a ↦ (x a)⁻¹

@[simp]
theorem fullShahMatrix_apply {α : Type*} [DecidableEq α] (x : α → ℝ) (a b : α) :
    fullShahMatrix x a b = if a = b then (x a)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun c ↦ (x c)⁻¹) a b

/-- Determinant of the full Shahshahani metric tensor (`eq:det-sha-full`):
$\det g(x) = (\prod_a x_a)^{-1}$. -/
theorem det_fullShahMatrix {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) :
    (fullShahMatrix x).det = (∏ a : α, x a)⁻¹ := by
  rw [fullShahMatrix, Matrix.det_diagonal, Finset.prod_inv_distrib]

/-- Effective Shahshahani metric tensor matrix
$\tilde{g}_{\mu\nu}(\tilde{x}) = \delta_{\mu\nu}/\tilde{x}_\mu + 1/(1 - \sum_\rho \tilde{x}_\rho)$
(`eq:eff-rep-shah`). -/
noncomputable def effShahMatrix {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) : Matrix (EffFactor α a₀) (EffFactor α a₀) ℝ :=
  Matrix.of fun μ ν ↦ (if μ = ν then (xe μ)⁻¹ else 0) + (1 - ∑ ρ : EffFactor α a₀, xe ρ)⁻¹

@[simp]
theorem effShahMatrix_apply {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) (μ ν : EffFactor α a₀) :
    effShahMatrix a₀ xe μ ν =
      (if μ = ν then (xe μ)⁻¹ else 0) + (1 - ∑ ρ : EffFactor α a₀, xe ρ)⁻¹ :=
  rfl

theorem effShahMetric_inner_eq_matrix {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (xe : openCornerFactor α a₀) (v w : TangentSpace 𝓘(ℝ, EffFactor α a₀ → ℝ) xe) :
    (effShahMetric α a₀).inner xe v w =
      let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
      let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
      ∑ μ : EffFactor α a₀, ∑ ν : EffFactor α a₀, effShahMatrix a₀ xe.1 μ ν * v' μ * w' ν := by
  let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
  let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffFactor α a₀ → ℝ)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
  rw [effShahMetric_inner]
  simp only [effShahMatrix_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  · have hmul : (∑ μ : EffFactor α a₀, ∑ ν : EffFactor α a₀,
        (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ)⁻¹ * v' μ * w' ν) =
      (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ)⁻¹ *
        ((∑ μ : EffFactor α a₀, v' μ) * (∑ ν : EffFactor α a₀, w' ν)) := by
      calc
        ∑ μ : EffFactor α a₀, ∑ ν : EffFactor α a₀,
            (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ)⁻¹ * v' μ * w' ν
            = ∑ μ : EffFactor α a₀,
                (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ)⁻¹ * v' μ * ∑ ν : EffFactor α a₀, w' ν :=
              Finset.sum_congr rfl fun μ _ ↦ by rw [← Finset.mul_sum]
        _ = (∑ μ : EffFactor α a₀, (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ)⁻¹ * v' μ) *
              ∑ ν : EffFactor α a₀, w' ν := by rw [← Finset.sum_mul]
        _ = (1 - ∑ ρ : EffFactor α a₀, xe.1 ρ)⁻¹ *
              ((∑ μ : EffFactor α a₀, v' μ) * (∑ ν : EffFactor α a₀, w' ν)) := by
              rw [← Finset.mul_sum]; ring
    rw [hmul, div_eq_mul_inv, mul_comm]

/-- Inverse effective Shahshahani metric tensor matrix (`eq:eff-rep-inv-shah`):
$\tilde{g}^{-1}_{\mu\nu}(\tilde{x}) = \delta_{\mu\nu} \tilde{x}_\mu - \tilde{x}_\mu \tilde{x}_\nu$.
-/
def effShahInvMatrix {α : Type*} [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) : Matrix (EffFactor α a₀) (EffFactor α a₀) ℝ :=
  Matrix.of fun μ ν ↦ (if μ = ν then xe μ else 0) - xe μ * xe ν

@[simp]
theorem effShahInvMatrix_apply {α : Type*} [DecidableEq α] (a₀ : α)
    (xe : EffFactor α a₀ → ℝ) (μ ν : EffFactor α a₀) :
    effShahInvMatrix a₀ xe μ ν = (if μ = ν then xe μ else 0) - xe μ * xe ν :=
  rfl

/-- Sherman–Morrison inverse relation (`eq:eff-rep-inv-shah`): right inverse. -/
theorem effShahMatrix_mul_inv {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {xe : EffFactor α a₀ → ℝ} (hx_ne : ∀ μ, xe μ ≠ 0) (hx0 : 1 - ∑ ρ, xe ρ ≠ 0) :
    effShahMatrix a₀ xe * effShahInvMatrix a₀ xe = 1 := by
  ext μ ν
  rw [Matrix.mul_apply, Matrix.one_apply]
  let S : ℝ := ∑ ρ : EffFactor α a₀, xe ρ
  let c : ℝ := (1 - S)⁻¹
  have hsum : (∑ ρ : EffFactor α a₀, effShahMatrix a₀ xe μ ρ * effShahInvMatrix a₀ xe ρ ν) =
      (∑ ρ : EffFactor α a₀,
        (if μ = ρ then (xe μ)⁻¹ else 0) * ((if ρ = ν then xe ν else 0) - xe ρ * xe ν)) +
      (∑ ρ : EffFactor α a₀, c * ((if ρ = ν then xe ν else 0) - xe ρ * xe ν)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [effShahMatrix_apply, effShahInvMatrix_apply, S, c]
    have hite : (if ρ = ν then xe ρ else 0) = (if ρ = ν then xe ν else 0) := by
      split_ifs with h <;> simp [h]
    rw [hite]
    ring
  have h1 : (∑ ρ : EffFactor α a₀,
        (if μ = ρ then (xe μ)⁻¹ else 0) * ((if ρ = ν then xe ν else 0) - xe ρ * xe ν)) =
      (if μ = ν then (1 : ℝ) else 0) - xe ν := by
    rw [Finset.sum_eq_single μ]
    · by_cases hμν : μ = ν
      · subst hμν
        simp only [ite_true, mul_sub, inv_mul_cancel₀ (hx_ne μ), inv_mul_cancel_left₀ (hx_ne μ)]
      · simp only [ite_true, hμν, ite_false, zero_sub, mul_neg, inv_mul_cancel_left₀ (hx_ne μ)]
    · intro ρ _ hρμ
      simp [hρμ.symm]
    · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
  have h2 : (∑ ρ : EffFactor α a₀, c * ((if ρ = ν then xe ν else 0) - xe ρ * xe ν)) = xe ν := by
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← Finset.sum_mul]
    change c * (xe ν - S * xe ν) = xe ν
    have hfac : xe ν - S * xe ν = (1 - S) * xe ν := by ring
    rw [hfac, show c = (1 - S)⁻¹ from rfl, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  rw [hsum, h1, h2]
  ring

/-- Sherman–Morrison inverse relation (`eq:eff-rep-inv-shah`): left inverse. -/
theorem effShahInvMatrix_mul {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {xe : EffFactor α a₀ → ℝ} (hx_ne : ∀ μ, xe μ ≠ 0) (hx0 : 1 - ∑ ρ, xe ρ ≠ 0) :
    effShahInvMatrix a₀ xe * effShahMatrix a₀ xe = 1 := by
  have hT_inv : (effShahInvMatrix a₀ xe)ᵀ = effShahInvMatrix a₀ xe := by
    ext μ ν
    simp only [Matrix.transpose_apply, effShahInvMatrix_apply, mul_comm]
    by_cases h : ν = μ
    · subst h; simp
    · simp [h, Ne.symm h]
  have hT_mat : (effShahMatrix a₀ xe)ᵀ = effShahMatrix a₀ xe := by
    ext μ ν
    simp only [Matrix.transpose_apply, effShahMatrix_apply]
    by_cases h : ν = μ
    · subst h; simp
    · simp [h, Ne.symm h]
  calc
    effShahInvMatrix a₀ xe * effShahMatrix a₀ xe
        = ((effShahMatrix a₀ xe)ᵀ * (effShahInvMatrix a₀ xe)ᵀ)ᵀ := by
          rw [← Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (effShahMatrix a₀ xe * effShahInvMatrix a₀ xe)ᵀ := by rw [hT_mat, hT_inv]
    _ = (1 : Matrix (EffFactor α a₀) (EffFactor α a₀) ℝ)ᵀ := by
          rw [effShahMatrix_mul_inv a₀ hx_ne hx0]
    _ = 1 := Matrix.transpose_one

/-- Determinant of the effective Shahshahani metric tensor (`eq:det-sha-eff`):
$\det\tilde{g}(\tilde{x}) = ((1 - \sum_\mu \tilde{x}_\mu)\prod_\mu \tilde{x}_\mu)^{-1}$. -/
theorem det_effShahMatrix {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {xe : EffFactor α a₀ → ℝ} (hx_ne : ∀ μ, xe μ ≠ 0) (hx0 : 1 - ∑ ρ, xe ρ ≠ 0) :
    (effShahMatrix a₀ xe).det =
      ((1 - ∑ ρ : EffFactor α a₀, xe ρ) * ∏ μ : EffFactor α a₀, xe μ)⁻¹ := by
  let D : Matrix (EffFactor α a₀) (EffFactor α a₀) ℝ := Matrix.diagonal fun μ ↦ (xe μ)⁻¹
  let u : EffFactor α a₀ → ℝ := xe
  let v : EffFactor α a₀ → ℝ := fun _ ↦ (1 - ∑ ρ : EffFactor α a₀, xe ρ)⁻¹
  have hfac : effShahMatrix a₀ xe =
      D * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext μ ν
    rw [Matrix.mul_apply, Finset.sum_eq_single μ]
    · simp only [D, Matrix.diagonal_apply, ite_true, Matrix.add_apply, Matrix.one_apply,
        Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Finset.univ_unique, Finset.sum_singleton, effShahMatrix_apply, u, v]
      by_cases hμν : μ = ν
      · subst hμν
        simp only [ite_true, mul_add, mul_one]
        congr 1
        rw [← mul_assoc, inv_mul_cancel₀ (hx_ne μ), one_mul]
      · simp only [hμν, ite_false, zero_add]
        rw [← mul_assoc, inv_mul_cancel₀ (hx_ne μ), one_mul]
    · intro ρ _ hρμ
      simp [D, hρμ.symm]
    · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hDdet : D.det = (∏ μ : EffFactor α a₀, xe μ)⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_inv_distrib]
  have hdot : v ⬝ᵥ u = (1 - ∑ ρ : EffFactor α a₀, xe ρ)⁻¹ * ∑ ρ : EffFactor α a₀, xe ρ := by
    simp [dotProduct, v, u, ← Finset.mul_sum]
  rw [hDdet, hdot]
  have hsum_one : 1 + (1 - ∑ ρ : EffFactor α a₀, xe ρ)⁻¹ * ∑ ρ : EffFactor α a₀, xe ρ =
      (1 - ∑ ρ : EffFactor α a₀, xe ρ)⁻¹ := by
    field_simp [hx0]
    ring
  rw [hsum_one, mul_inv, mul_comm (∏ μ : EffFactor α a₀, xe μ)⁻¹]

theorem effShahMatrix_posDef {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {xe : EffFactor α a₀ → ℝ} (hxe : xe ∈ openCornerFactor α a₀) :
    (effShahMatrix a₀ xe).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext μ ν
    simp only [Matrix.conjTranspose_apply, effShahMatrix_apply, star_trivial]
    by_cases h : ν = μ
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hquad : (star v) ⬝ᵥ (effShahMatrix a₀ xe *ᵥ v) =
        (∑ μ : EffFactor α a₀, v μ ^ 2 / xe μ) +
          (∑ μ : EffFactor α a₀, v μ) ^ 2 / (1 - ∑ ρ : EffFactor α a₀, xe ρ) := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, effShahMatrix_apply]
      calc
        ∑ μ, v μ * ∑ ν, ((if μ = ν then (xe μ)⁻¹ else 0) + (1 - ∑ ρ, xe ρ)⁻¹) * v ν
            = ∑ μ, v μ * (v μ / xe μ + (1 - ∑ ρ, xe ρ)⁻¹ * ∑ ν, v ν) := by
              refine Finset.sum_congr rfl fun μ _ ↦ ?_
              congr 1
              simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
                Finset.mem_univ, ite_true, ← Finset.mul_sum]
              rw [div_eq_mul_inv, mul_comm (v μ)]
        _ = (∑ μ, v μ ^ 2 / xe μ) + (∑ μ, v μ) ^ 2 / (1 - ∑ ρ, xe ρ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
              congr 1
              · refine Finset.sum_congr rfl fun μ _ ↦ by ring
              · ring
    rw [hquad]
    have hnonneg2 : 0 ≤ (∑ μ : EffFactor α a₀, v μ) ^ 2 / (1 - ∑ ρ : EffFactor α a₀, xe ρ) :=
      div_nonneg (sq_nonneg _) (sub_pos.mpr hxe.2).le
    obtain ⟨μ₀, hμ₀⟩ := Function.ne_iff.mp hv
    have hsingle : 0 < v μ₀ ^ 2 / xe μ₀ := div_pos (sq_pos_of_ne_zero hμ₀) (hxe.1 μ₀)
    have hsum_pos : 0 < ∑ μ : EffFactor α a₀, v μ ^ 2 / xe μ :=
      Finset.sum_pos' (fun μ _ ↦ div_nonneg (sq_nonneg _) (hxe.1 μ).le)
        ⟨μ₀, Finset.mem_univ _, hsingle⟩
    linarith

end MetricTensorsAndDeterminants

section GeneralGradientProps

open Bundle FiberBundle Riemannian.Tensor TauCeti.Manifold

/-- Coordinate components of a Riemannian gradient in any chart-local frame
(`lemma:sharp-components-inverse-metric`): `(grad f)ᵏ = ∑ⱼ (G⁻¹)ᵏʲ ∂ⱼ f`. -/
theorem coeff_mgradient_chartLocalFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    (k : Fin (Module.finrank ℝ E)) :
    (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (mgradient I f y) =
      ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) α y k j *
          mvfderiv I f y (chartLocalFrame (I := I) α j y) := by
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hexp :
      mgradient I f y =
        ∑ k', inner ℝ (chartDualFrame (I := I) α k' y) (mgradient I f y) •
          chartLocalFrame (I := I) α k' y :=
    (sum_inner_chartDualFrame_smul (I := I) α hy (mgradient I f y)).1.symm
  have hdual : inner ℝ (chartDualFrame (I := I) α k y) (mgradient I f y) =
      ∑ j, chartInvGramMatrix (I := I) α y k j *
        mvfderiv I f y (chartLocalFrame (I := I) α j y) := by
    rw [chartDualFrame_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_mgradient_right]
  have hcoeff (k' : Fin (Module.finrank ℝ E)) :
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
          (chartLocalFrame (I := I) α k' y) = if k = k' then 1 else 0 := by
    have hext := (trivializationAt E (TangentSpace I) α).localFrameCoeff_apply_of_mem_baseSet
      (I := I) (Module.finBasis ℝ E) hy_base
      (FiberBundle.extend E (chartLocalFrame (I := I) α k' y)) k
    rw [FiberBundle.extend_apply_self] at hext
    rw [hext, chartLocalFrame_apply_of_mem_chart_source α hy k', Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hkk' : k = k'
    · subst hkk'; simp
    · simp [hkk', Ne.symm hkk']
  rw [← hdual]
  conv_lhs => rw [hexp]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, hcoeff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Coordinate matrix form of `lemma:sharp-components-inverse-metric` for an arbitrary Riemannian
metric on an open subset of `κ → ℝ` represented in the standard basis by a matrix `G`. -/
theorem coord_mgradient_eq_inv_mulVec
    {κ : Type*} [Fintype κ] [DecidableEq κ] {U : TopologicalSpace.Opens (κ → ℝ)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, κ → ℝ) ⊤ (κ → ℝ)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, κ → ℝ) x)}
    {G Ginv : (κ → ℝ) → Matrix κ κ ℝ} (x : TauCeti.WithMetric g)
    (hg : ∀ v w : TangentSpace 𝓘(ℝ, κ → ℝ) x.ofWithMetric,
      g.inner x.ofWithMetric v w =
        let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : κ → ℝ)
          (tangentSpaceOpenEquiv x.ofWithMetric v)
        let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : κ → ℝ)
          (tangentSpaceOpenEquiv x.ofWithMetric w)
        ∑ μ : κ, ∑ ν : κ, G x.ofWithMetric.1 μ ν * v' μ * w' ν)
    (hGinv : Ginv x.ofWithMetric.1 * G x.ofWithMetric.1 = 1)
    {f : (κ → ℝ) → ℝ} {df : κ → ℝ}
    (hf : HasFDerivAt f
      (∑ ν : κ, df ν • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) ν)
      x.ofWithMetric.1)
    (μ : κ) :
    let fM : TauCeti.WithMetric g → ℝ := fun z ↦ f z.ofWithMetric.1
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : κ → ℝ)
      (tangentSpaceOpenEquiv x.ofWithMetric
        (mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) TauCeti.WithMetric.ofWithMetric x
          (mgradient 𝓘(ℝ, κ → ℝ) fM x)))) μ =
      (Ginv x.ofWithMetric.1 *ᵥ df) μ := by
  let fM : TauCeti.WithMetric g → ℝ := fun z ↦ f z.ofWithMetric.1
  let e : TangentSpace 𝓘(ℝ, κ → ℝ) x.ofWithMetric ≃L[ℝ] (κ → ℝ) :=
    (tangentSpaceOpenEquiv x.ofWithMetric).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : κ → ℝ))
  let gr : κ → ℝ :=
    e (mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) TauCeti.WithMetric.ofWithMetric x
      (mgradient 𝓘(ℝ, κ → ℝ) fM x))
  have hsub : MDifferentiableAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) (Subtype.val : U → κ → ℝ)
      x.ofWithMetric :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero x.ofWithMetric
  have hrow : ∀ ν : κ, ∑ ρ : κ, G x.ofWithMetric.1 ρ ν * gr ρ = df ν := by
    intro ν
    let w₀ : TangentSpace 𝓘(ℝ, κ → ℝ) x.ofWithMetric := e.symm (Pi.single ν (1 : ℝ))
    let w : TangentSpace 𝓘(ℝ, κ → ℝ) x :=
      mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) (TauCeti.WithMetric.toWithMetric g) x.ofWithMetric w₀
    have hw_push : mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) TauCeti.WithMetric.ofWithMetric x w = w₀ := by
      have hx : x = TauCeti.WithMetric.toWithMetric g x.ofWithMetric := rfl
      rw [hx]
      exact TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x.ofWithMetric w₀
    have hw₀ : e w₀ = Pi.single ν (1 : ℝ) := e.apply_symm_apply _
    have hderiv : mvfderiv 𝓘(ℝ, κ → ℝ) fM x w = df ν := by
      have hfM : fM = (f ∘ Subtype.val) ∘ TauCeti.WithMetric.ofWithMetric := rfl
      rw [hfM, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, hw_push,
        mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply x.ofWithMetric
        hf.differentiableAt.mdifferentiableAt hsub w₀, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply, hf.fderiv]
      change (∑ ρ : κ, df ρ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) ρ)
          (e w₀) = df ν
      rw [hw₀]
      simp [Pi.single_apply]
    have hinner : g.inner x.ofWithMetric
        (mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) TauCeti.WithMetric.ofWithMetric x
          (mgradient 𝓘(ℝ, κ → ℝ) fM x)) w₀ = df ν := by
      rw [← hw_push, ← TauCeti.WithMetric.inner_def x (mgradient 𝓘(ℝ, κ → ℝ) fM x) w,
        inner_mgradient, hderiv]
    have hlhs : g.inner x.ofWithMetric
        (mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) TauCeti.WithMetric.ofWithMetric x
          (mgradient 𝓘(ℝ, κ → ℝ) fM x)) w₀ =
        ∑ ρ : κ, G x.ofWithMetric.1 ρ ν * gr ρ := by
      rw [hg]
      change ∑ ρ : κ, ∑ σ : κ, G x.ofWithMetric.1 ρ σ * gr ρ * (e w₀) σ = _
      rw [hw₀]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp [Pi.single_apply, mul_comm]
    exact hlhs.symm.trans hinner
  have hsymm : ∀ ρ ν : κ, G x.ofWithMetric.1 ρ ν = G x.ofWithMetric.1 ν ρ := by
    intro ρ ν
    have heq := g.symm x.ofWithMetric (e.symm (Pi.single ρ 1)) (e.symm (Pi.single ν 1))
    rw [hg, hg] at heq
    have hρ : e (e.symm (Pi.single ρ (1 : ℝ))) = Pi.single ρ 1 := e.apply_symm_apply _
    have hν : e (e.symm (Pi.single ν (1 : ℝ))) = Pi.single ν 1 := e.apply_symm_apply _
    change (∑ a, ∑ b, G x.ofWithMetric.1 a b * e (e.symm (Pi.single ρ 1)) a *
        e (e.symm (Pi.single ν 1)) b) =
      ∑ a, ∑ b, G x.ofWithMetric.1 a b * e (e.symm (Pi.single ν 1)) a *
        e (e.symm (Pi.single ρ 1)) b at heq
    simpa [hρ, hν, Pi.single_apply] using heq
  have hGmul : ∀ ν : κ, (G x.ofWithMetric.1 *ᵥ gr) ν = df ν := by
    intro ν
    calc
      (G x.ofWithMetric.1 *ᵥ gr) ν = ∑ ρ : κ, G x.ofWithMetric.1 ν ρ * gr ρ := rfl
      _ = ∑ ρ : κ, G x.ofWithMetric.1 ρ ν * gr ρ :=
            Finset.sum_congr rfl fun ρ _ ↦ by rw [hsymm ν ρ]
      _ = df ν := hrow ν
  have hinv : Ginv x.ofWithMetric.1 *ᵥ (G x.ofWithMetric.1 *ᵥ gr) = Ginv x.ofWithMetric.1 *ᵥ df :=
    congrArg (Ginv x.ofWithMetric.1 *ᵥ ·) (funext hGmul)
  rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec] at hinv
  exact congrFun hinv μ

/-- **Direction of maximal rate of change** (`lemma:gradient-direction-maximal-change`):
every unit tangent vector $z$ satisfies $df_x(z) \le \| \mathrm{grad}\, f(x) \|_x$. -/
theorem mvfderiv_le_norm_mgradient_of_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) {z : TangentSpace I x} (hz : ‖z‖ = 1) :
    mvfderiv I f x z ≤ ‖mgradient I f x‖ := by
  rw [← inner_mgradient]
  simpa only [hz, mul_one] using real_inner_le_norm (mgradient I f x) z

/-- When $\mathrm{grad}\, f(x) \ne 0$, the unit vector
$u = \mathrm{grad}\, f(x) / \|\mathrm{grad}\, f(x)\|_x$ is the unique maximizer of
$z \mapsto df_x(z)$ over the Riemannian unit sphere $\{z \in T_x\mathcal{M} : \|z\|_x = 1\}$
(`lemma:gradient-direction-maximal-change`). -/
theorem gradient_direction_maximal_change
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (hg : mgradient I f x ≠ 0) :
    let u : TangentSpace I x := (‖mgradient I f x‖)⁻¹ • mgradient I f x
    ‖u‖ = 1 ∧
      mvfderiv I f x u = ‖mgradient I f x‖ ∧
      (∀ z : TangentSpace I x, ‖z‖ = 1 → mvfderiv I f x z ≤ mvfderiv I f x u) ∧
      (∀ z : TangentSpace I x, ‖z‖ = 1 → mvfderiv I f x z = mvfderiv I f x u → z = u) := by
  intro u
  have hnorm_pos : 0 < ‖mgradient I f x‖ := norm_pos_iff.mpr hg
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hu_val : mvfderiv I f x u = ‖mgradient I f x‖ := by
    rw [← inner_mgradient]
    simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  refine ⟨hu_norm, hu_val, fun z hz ↦ hu_val ▸ mvfderiv_le_norm_mgradient_of_unit f x hz, ?_⟩
  intro z hz heq
  rw [hu_val, ← inner_mgradient] at heq
  have hinner : inner ℝ u z = 1 := by
    simp only [u, real_inner_smul_left, heq, inv_mul_cancel₀ hnorm_pos.ne']
  have hdiff : ‖u - z‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu_norm, hz, hinner]
    ring
  have hsq0 : ‖u - z‖ = 0 := sq_eq_zero_iff.mp hdiff
  exact (sub_eq_zero.mp (norm_eq_zero.mp hsq0)).symm

end GeneralGradientProps

end Papers.arxiv_2405_07224
