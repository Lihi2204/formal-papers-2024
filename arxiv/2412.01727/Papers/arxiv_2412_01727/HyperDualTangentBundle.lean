module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khadidja Derkaoui, Fouzi Hathout, Murat
   Bekar, Yusuf Yayli, "Ruled surfaces and hyper-dual tangent sphere bundle", arXiv:2412.01727,
   https://arxiv.org/abs/2412.01727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01727.DualHyperDualFoundations
public import PaperLib.Geometry.Manifold.IteratedTangent

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hyper-Dual Unit Sphere, Iterated Tangent Sphere Bundles, and the E. Study Hyper-Map

Complete formalization of Section 3 of K. Derkaoui, F. Hathout, M. Bekar, and Y. Yayli, *Ruled
surfaces and hyper-dual tangent sphere bundle* (`arXiv:2412.01727v1`), under standard Lean
axioms: extrinsic smooth-curve tangent bundles (`extrinsicTangentSet`), Theorem 3 (`𝕊²_{𝔻₂} ≃
T𝕊²_𝔻 ≃ TT𝕊²`), Theorem 4 (`studyHyperMapEquiv`, E. Study Hyper-Map), Corollary 5 (`U𝕊²_{𝔻₂} ≃
T₁𝕊²_𝔻 ≃ T₁(T𝕊²)`), and Remark 6 (`IteratedDualReal n`, `UnitIteratedDualSphere n`, order-`n`
E. Study map, and bijection `unitIteratedDualSphereEquivIntrinsicIterated` onto Mathlib/TauCeti's
`TauCeti.Manifold.IteratedTangentBundle n (𝓡 2) (Metric.sphere (0 : ℝ³) 1)` for all `n : ℕ`).

## Main declarations

- `Papers.arxiv_2412_01727.{extrinsicTangentSet,ExtrinsicTangentBundle,
  extrinsicTangentSet_sphere_eq_tangentSphereSet,extrinsicTangentSet_unitDualSphereSet,
  extrinsicTangentSet_tangentSphereSet,unitHyperDualSphereEquivTangentDualSphere,
  hyperDualCurveEquivTangentDualSphereCurve,extrinsicTangentDualSphereEquivDoubleTangentSphere,
  unitHyperDualSphereEquivDoubleTangentSphere}`
- `Papers.arxiv_2412_01727.{OrientedDualLine,studyHyperMapEquiv,
  dualUnitTangentDualSphereSet,DualUnitTangentDualSphere,dualUnitTangentOfTangentSphereSet,
  DualUnitTangentOfTangentSphere,unitHyperDualUnitSphereEquivDualUnitTangent,
  dualUnitTangentDualSphereEquivTangentSphere,unitHyperDualUnitSphereEquivTangentSphere}`
- `Papers.arxiv_2412_01727.{IteratedDualReal,iteratedRealPart,IteratedDualVec,iteratedBaseVec,
  iteratedInner,IsUnitIteratedDualVec,unitIteratedDualSphereSet,UnitIteratedDualSphere,
  iteratedInvSqrt,unitIteratedDualSphereStepEquiv,iteratedStudyMapEquiv,
  tangentBundleNormedDiffeomorph,iteratedTangentNormedDiffeomorph,
  iteratedModelVecEquivIteratedDualVec,unitIteratedDualSphereEquivIntrinsicIterated,
  unitHyperDualSphereEquivIntrinsicIterated2}`

## Source correspondence (`arXiv:2412.01727v1`)

- Section 3, Theorem 3, Eqs. (11)–(12): `unitHyperDualSphereEquivTangentDualSphere`,
  `hyperDualCurveEquivTangentDualSphereCurve`, `unitHyperDualSphereEquivDoubleTangentSphere`,
  `unitHyperDualSphereEquivIntrinsicIterated2`.
- Section 3, Theorem 4 (E. Study Hyper-Map): `OrientedDualLine`, `studyHyperMapEquiv`.
- Section 3, Corollary 5, Eq. (13): `unitHyperDualUnitSphereEquivDualUnitTangent`,
  `dualUnitTangentDualSphereEquivTangentSphere`, `unitHyperDualUnitSphereEquivTangentSphere`.
- Section 3, Remark 6: `IteratedDualReal`, `UnitIteratedDualSphere`,
  `unitIteratedDualSphereStepEquiv`, `iteratedStudyMapEquiv`,
  `unitIteratedDualSphereEquivIntrinsicIterated`.
-/

public section

open Bundle DualNumber Function Matrix Metric Set TauCeti.Manifold TopologicalSpace WithLp
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_01727

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def setEqEquiv {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### 1. Extrinsic smooth-curve tangent bundles -/

/-- Extrinsic smooth-curve tangent bundle of `M : Set E`: pairs `(x, v) ∈ E × E` with `x ∈ M` and
`v = γ'(0)` for some `C^∞` curve `γ : ℝ → E` in `M` with `γ(0) = x`. -/
def extrinsicTangentSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) : Set (E × E) :=
  {q | q.1 ∈ M ∧ ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ t, γ t ∈ M) ∧ γ 0 = q.1 ∧ deriv γ 0 = q.2}

/-- Definitional unfolding of `extrinsicTangentSet`. -/
theorem extrinsicTangentSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E) :
    extrinsicTangentSet M = {q | q.1 ∈ M ∧ ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧
      (∀ t, γ t ∈ M) ∧ γ 0 = q.1 ∧ deriv γ 0 = q.2} := by rfl

@[simp, grind =] theorem mem_extrinsicTangentSet_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Set E} {q : E × E} :
    q ∈ extrinsicTangentSet M ↔ q.1 ∈ M ∧ ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧
      (∀ t, γ t ∈ M) ∧ γ 0 = q.1 ∧ deriv γ 0 = q.2 := by rfl

/-- Type alias for the extrinsic smooth-curve tangent bundle of `M : Set E`. -/
abbrev ExtrinsicTangentBundle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) : Type _ := extrinsicTangentSet M

@[simp] theorem fst_mem_of_extrinsicTangentBundle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Set E} (q : ExtrinsicTangentBundle M) : q.1.1 ∈ M := q.2.1

/-- Continuous linear equivalences transport `extrinsicTangentSet` compatibly with set preimages. -/
theorem mem_extrinsicTangentSet_of_cle {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {M : Set E} {N : Set F} (hMN : ∀ x, x ∈ M ↔ e x ∈ N) (q : E × E) :
    q ∈ extrinsicTangentSet M ↔ (e q.1, e q.2) ∈ extrinsicTangentSet N := by
  simp only [mem_extrinsicTangentSet_iff]
  refine ⟨fun ⟨hq, γ, hγ, hmem, h0, hd⟩ ↦ ⟨(hMN q.1).mp hq, e ∘ γ, e.contDiff.comp hγ,
    fun t ↦ (hMN (γ t)).mp (hmem t), by simp [h0], ?_⟩,
    fun ⟨hq, δ, hδ, hmem, h0, hd⟩ ↦ ⟨(hMN q.1).mpr hq, e.symm ∘ δ, e.symm.contDiff.comp hδ,
      fun t ↦ (hMN _).mpr (by simpa using hmem t), by simpa using congrArg e.symm h0, ?_⟩⟩
  · have hγd := (hγ.differentiable (by simp)).differentiableAt.hasDerivAt.congr_deriv hd
    exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγd).deriv
  · have hδd := (hδ.differentiable (by simp)).differentiableAt.hasDerivAt.congr_deriv hd
    simpa using (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hδd).deriv

/-- Equivalence `ExtrinsicTangentBundle M ≃ ExtrinsicTangentBundle N` from `e : E ≃L[ℝ] F`. -/
def extrinsicTangentBundleCongrCLE {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {M : Set E} {N : Set F} (hMN : ∀ x, x ∈ M ↔ e x ∈ N) :
    ExtrinsicTangentBundle M ≃ ExtrinsicTangentBundle N where
  toFun q := ⟨(e q.1.1, e q.1.2), (mem_extrinsicTangentSet_of_cle e hMN q.1).mp q.2⟩
  invFun r := ⟨(e.symm r.1.1, e.symm r.1.2),
    (mem_extrinsicTangentSet_of_cle e hMN (e.symm r.1.1, e.symm r.1.2)).mpr (by simp)⟩
  left_inv _ := Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv _ := Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

@[simp, grind =] theorem extrinsicTangentBundleCongrCLE_fst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {M : Set E} {N : Set F} (hMN : ∀ x, x ∈ M ↔ e x ∈ N)
    (q : ExtrinsicTangentBundle M) : (extrinsicTangentBundleCongrCLE e hMN q).1.1 = e q.1.1 := by
  rfl
@[simp, grind =] theorem extrinsicTangentBundleCongrCLE_snd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {M : Set E} {N : Set F} (hMN : ∀ x, x ∈ M ↔ e x ∈ N)
    (q : ExtrinsicTangentBundle M) : (extrinsicTangentBundleCongrCLE e hMN q).1.2 = e q.1.2 := by
  rfl

private lemma smooth_sphere_curve_of_orthogonal {x v : ℝ³} (hx : ‖x‖ = 1) (hxv : ⟪x, v⟫ = 0) :
    let γ : ℝ → ℝ³ := fun t ↦ ‖x + t • v‖⁻¹ • (x + t • v)
    ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧ γ 0 = x ∧ HasDerivAt γ v 0 := by
  intro γ
  have hu_sq : ∀ t : ℝ, ‖x + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x v, hxv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx]; ring
  have hu_pos : ∀ t : ℝ, 0 < ‖x + t • v‖ := fun t ↦ by
    have hpos : 0 < ‖x + t • v‖ ^ 2 := by rw [hu_sq t]; positivity
    nlinarith [norm_nonneg (x + t • v)]
  have hu_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ x + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hnorm_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ ‖x + t • v‖) :=
    hu_cd.norm ℝ fun t ↦ norm_ne_zero_iff.mp (hu_pos t).ne'
  have hφ_deriv : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 :=
    (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add 1).congr_deriv (by ring)
  have hsqrt_eq : (fun t : ℝ ↦ ‖x + t • v‖) = fun t ↦ Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2) :=
    funext fun t ↦ by rw [← hu_sq t, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_deriv : HasDerivAt (fun t : ℝ ↦ ‖x + t • v‖) 0 0 := by
    rw [hsqrt_eq]; exact (hφ_deriv.sqrt (by norm_num)).congr_deriv (by simp)
  have hinv_deriv : HasDerivAt (fun t : ℝ ↦ (‖x + t • v‖)⁻¹) 0 0 :=
    (hnorm_deriv.fun_inv (by rw [zero_smul, add_zero, hx]; exact one_ne_zero)).congr_deriv (by simp)
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  exact ⟨(hnorm_cd.inv fun t ↦ (hu_pos t).ne').smul hu_cd, fun t ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hu_pos t).ne'],
    by simp [γ, hx], (hinv_deriv.smul hu_deriv).congr_deriv (by simp [hx])⟩

/-- The smooth-curve extrinsic tangent bundle of `𝕊²` equals `tangentSphereSet`. -/
theorem extrinsicTangentSet_sphere_eq_tangentSphereSet :
    extrinsicTangentSet 𝕊² = tangentSphereSet := by
  ext q; rw [mem_extrinsicTangentSet_iff, mem_tangentSphereSet_iff, mem_sphere_zero_iff_norm]
  refine ⟨fun ⟨hq1, γ, hγ, hmem, h0, hd⟩ ↦ ⟨hq1, ?_⟩, fun ⟨hq1, hq2⟩ ↦ ⟨hq1, ?_⟩⟩
  · have hdγ := (hγ.differentiable (by simp)).differentiableAt.hasDerivAt.congr_deriv hd
    have hconst : (fun t : ℝ ↦ ⟪γ t, γ t⟫) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hmem t), one_pow]
    have hinner := hdγ.inner ℝ hdγ; rw [h0, hconst] at hinner
    have hzero : ⟪q.1, q.2⟫ + ⟪q.2, q.1⟫ = 0 := hinner.unique (hasDerivAt_const 0 1)
    rw [real_inner_comm q.1 q.2] at hzero; linarith
  · obtain ⟨hcd, hnorm, h0, hderiv⟩ := smooth_sphere_curve_of_orthogonal hq1 hq2
    exact ⟨_, hcd, fun t ↦ mem_sphere_zero_iff_norm.mpr (hnorm t), h0, hderiv.deriv⟩

/-- Canonical equivalence `ExtrinsicTangentBundle 𝕊² ≃ TangentSphere2`. -/
def extrinsicTangentBundleSphereEquiv : ExtrinsicTangentBundle 𝕊² ≃ TangentSphere2 :=
  setEqEquiv extrinsicTangentSet_sphere_eq_tangentSphereSet

@[simp, grind =] theorem extrinsicTangentBundleSphereEquiv_val (q : ExtrinsicTangentBundle 𝕊²) :
    (extrinsicTangentBundleSphereEquiv q).1 = q.1 := by rfl

/-! ### 2. Hyper-dual unit sphere and double tangent bundle of `S²` -/

private def dualVecProdCLE : DualVec ≃L[ℝ] ℝ³ × ℝ³ :=
  { dualVecEquiv with
    continuous_toFun := by
      change Continuous ⇑dualVecEquiv
      rw [show ⇑dualVecEquiv =
        fun A : DualVec ↦ (toLp 2 fun i ↦ (A i).fst, toLp 2 fun i ↦ (A i).snd) from
        funext fun A ↦ by rw [dualVecEquiv_apply, dualVecFst_def, dualVecSnd_def]]
      exact ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ TrivSqZeroExt.continuous_fst.comp (continuous_apply i))).prodMk
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ TrivSqZeroExt.continuous_snd.comp (continuous_apply i)))
    continuous_invFun := by
      change Continuous ⇑dualVecEquiv.symm
      rw [show ⇑dualVecEquiv.symm =
        fun p : ℝ³ × ℝ³ ↦ fun i ↦
          (TrivSqZeroExt.inl (p.1.ofLp i) : DualReal) + TrivSqZeroExt.inr (p.2.ofLp i) from by
        funext p i; rw [dualVecEquiv_symm_apply, mkDualVec_apply]
        exact TrivSqZeroExt.ext (by simp) (by simp)]
      exact continuous_pi fun i ↦
        (TrivSqZeroExt.continuous_inl.comp
          ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp _root_.continuous_fst))).add
          (TrivSqZeroExt.continuous_inr.comp
            ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp _root_.continuous_snd))) }

private def hyperDualVecProdCLE : HyperDualVec ≃L[ℝ] DualVec × DualVec :=
  { hyperDualVecEquivDualPair with
    continuous_toFun := by
      change Continuous ⇑hyperDualVecEquivDualPair
      rw [show ⇑hyperDualVecEquivDualPair =
        fun A₂ : HyperDualVec ↦ (fun i ↦ (A₂ i).fst, fun i ↦ (A₂ i).snd) from
        funext fun A₂ ↦ by
          rw [hyperDualVecEquivDualPair_apply, hyperDualVecFst_def, hyperDualVecSnd_def]]
      exact (continuous_pi fun i ↦ TrivSqZeroExt.continuous_fst.comp (continuous_apply i)).prodMk
        (continuous_pi fun i ↦ TrivSqZeroExt.continuous_snd.comp (continuous_apply i))
    continuous_invFun := by
      change Continuous ⇑hyperDualVecEquivDualPair.symm
      rw [show ⇑hyperDualVecEquivDualPair.symm =
        fun p : DualVec × DualVec ↦ fun i ↦
          (TrivSqZeroExt.inl (p.1 i) : HyperDualReal) + TrivSqZeroExt.inr (p.2 i) from by
        funext p i; rw [hyperDualVecEquivDualPair_symm_apply, mkHyperDualVec_apply]
        exact TrivSqZeroExt.ext (by simp) (by simp)]
      exact continuous_pi fun i ↦
        (TrivSqZeroExt.continuous_inl.comp ((continuous_apply i).comp _root_.continuous_fst)).add
          (TrivSqZeroExt.continuous_inr.comp ((continuous_apply i).comp _root_.continuous_snd)) }

/-- The smooth-curve extrinsic tangent bundle of `unitDualSphereSet` is the dual-orthogonal locus
`{ (A, A*) ∈ DualVec × DualVec | IsUnitDualVec A ∧ dualInner A A* = 0 }`. -/
theorem extrinsicTangentSet_unitDualSphereSet :
    extrinsicTangentSet unitDualSphereSet =
      {p : DualVec × DualVec | IsUnitDualVec p.1 ∧ dualInner p.1 p.2 = 0} := by
  ext ⟨A, AStar⟩
  simp only [mem_extrinsicTangentSet_iff, mem_unitDualSphereSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hA, Γ, hΓ, hmem, h0, hd⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, horth⟩ ↦ ⟨hA, ?_⟩⟩
  · have hΓd := (hΓ.differentiable (by simp)).differentiableAt.hasDerivAt.congr_deriv hd
    have hd0 := hasDerivAt_dualVecFst hΓd
    have hd1 := hasDerivAt_dualVecSnd hΓd
    have hc0 : (fun t : ℝ ↦ ⟪dualVecFst (Γ t), dualVecFst (Γ t)⟫) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ by rw [real_inner_self_eq_norm_sq, (isUnitDualVec_iff.mp (hmem t)).1, one_pow]
    have hc1 : (fun t : ℝ ↦ ⟪dualVecFst (Γ t), dualVecSnd (Γ t)⟫) = fun _ ↦ (0 : ℝ) :=
      funext fun t ↦ (isUnitDualVec_iff.mp (hmem t)).2
    have hi0 := hd0.inner ℝ hd0; rw [h0, hc0] at hi0
    have eq0 := hi0.unique (hasDerivAt_const 0 1)
    rw [real_inner_comm (dualVecFst A) (dualVecFst AStar)] at eq0
    have hi1 := hd0.inner ℝ hd1; rw [h0, hc1] at hi1
    have eq1 := hi1.unique (hasDerivAt_const 0 0)
    refine TrivSqZeroExt.ext (by rw [fst_dualInner, TrivSqZeroExt.fst_zero]; linarith) ?_
    rw [snd_dualInner, TrivSqZeroExt.snd_zero,
      real_inner_comm (dualVecFst AStar) (dualVecSnd A)]; linarith
  · obtain ⟨ha₀, ha₀₁⟩ := isUnitDualVec_iff.mp hA
    have ha₀₂ : ⟪dualVecFst A, dualVecFst AStar⟫ = 0 := by
      simpa using congrArg TrivSqZeroExt.fst horth
    have ha₁₂₃ : ⟪dualVecSnd A, dualVecFst AStar⟫ + ⟪dualVecFst A, dualVecSnd AStar⟫ = 0 := by
      simpa using congrArg TrivSqZeroExt.snd horth
    obtain ⟨hγ₀_cd, hγ₀_norm, hγ₀_0, hγ₀_deriv⟩ := smooth_sphere_curve_of_orthogonal ha₀ ha₀₂
    set γ₀ : ℝ → ℝ³ := fun t ↦ ‖dualVecFst A + t • dualVecFst AStar‖⁻¹ •
      (dualVecFst A + t • dualVecFst AStar)
    set u₁ : ℝ → ℝ³ := fun t ↦ dualVecSnd A + t • dualVecSnd AStar
    set γ₁ : ℝ → ℝ³ := fun t ↦ u₁ t - ⟪γ₀ t, u₁ t⟫ • γ₀ t
    have hu₁_cd : ContDiff ℝ ∞ u₁ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ₁_cd : ContDiff ℝ ∞ γ₁ := hu₁_cd.sub ((hγ₀_cd.inner ℝ hu₁_cd).smul hγ₀_cd)
    have hΓ_cd : ContDiff ℝ ∞ (fun t ↦ mkDualVec (γ₀ t) (γ₁ t)) := by
      rw [show (fun t ↦ mkDualVec (γ₀ t) (γ₁ t)) = dualVecProdCLE.symm ∘ fun t ↦ (γ₀ t, γ₁ t) from
        funext fun t ↦ (dualVecEquiv_symm_apply (γ₀ t, γ₁ t)).symm]
      exact dualVecProdCLE.symm.contDiff.comp (hγ₀_cd.prodMk hγ₁_cd)
    have hΓ_mem : ∀ t : ℝ, IsUnitDualVec (mkDualVec (γ₀ t) (γ₁ t)) := fun t ↦ by
      rw [isUnitDualVec_iff, dualVecFst_mkDualVec, dualVecSnd_mkDualVec]
      exact ⟨hγ₀_norm t, by rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hγ₀_norm t, one_pow, mul_one, sub_self]⟩
    have hu₁_0 : u₁ 0 = dualVecSnd A := by simp [u₁]
    have hγ₁_0 : γ₁ 0 = dualVecSnd A := by
      change u₁ 0 - ⟪γ₀ 0, u₁ 0⟫ • γ₀ 0 = dualVecSnd A
      rw [hγ₀_0, hu₁_0, ha₀₁, zero_smul, sub_zero]
    have hu₁_deriv : HasDerivAt u₁ (dualVecSnd AStar) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (dualVecSnd AStar)).const_add
        (dualVecSnd A)).congr_deriv (one_smul ℝ _)
    have hinner_deriv : HasDerivAt (fun t ↦ ⟪γ₀ t, u₁ t⟫) 0 0 :=
      (hγ₀_deriv.inner ℝ hu₁_deriv).congr_deriv (by
        rw [hγ₀_0, hu₁_0, real_inner_comm (dualVecSnd A) (dualVecFst AStar)]; linarith)
    have hγ₁_deriv : HasDerivAt γ₁ (dualVecSnd AStar) 0 :=
      (hu₁_deriv.fun_sub ((hinner_deriv.smul hγ₀_deriv).congr_deriv (by
        rw [hγ₀_0, hu₁_0, ha₀₁, zero_smul, zero_smul, add_zero]))).congr_deriv (sub_zero _)
    exact ⟨fun t ↦ mkDualVec (γ₀ t) (γ₁ t), hΓ_cd, hΓ_mem,
      by dsimp only; rw [hγ₀_0, hγ₁_0, mkDualVec_dualVecFst_dualVecSnd],
      by rw [(hasDerivAt_mkDualVec hγ₀_deriv hγ₁_deriv).deriv, mkDualVec_dualVecFst_dualVecSnd]⟩

/-- Isomorphism `UnitHyperDualSphere ≃ ExtrinsicTangentBundle unitDualSphereSet` (`𝕊²_{𝔻₂} ≃ T𝕊²_𝔻`)
sending `A₂ = A + ε* A*` to `(A, A*)`. -/
def unitHyperDualSphereEquivTangentDualSphere :
    UnitHyperDualSphere ≃ ExtrinsicTangentBundle unitDualSphereSet where
  toFun A₂ := ⟨(hyperDualVecFst A₂.1, hyperDualVecSnd A₂.1), by
    rw [extrinsicTangentSet_unitDualSphereSet]
    exact isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp A₂.2)⟩
  invFun p := ⟨mkHyperDualVec p.1.1 p.1.2, by
    let q : DualVec × DualVec := p.1
    have hq : q ∈ extrinsicTangentSet unitDualSphereSet := p.2
    rw [extrinsicTangentSet_unitDualSphereSet] at hq
    rw [mem_unitHyperDualSphereSet_iff, isUnitHyperDualVec_iff_dualPair,
      hyperDualVecFst_mkHyperDualVec, hyperDualVecSnd_mkHyperDualVec]; exact hq⟩
  left_inv A₂ := Subtype.ext (mkHyperDualVec_hyperDualVecFst_hyperDualVecSnd A₂.1)
  right_inv _ := Subtype.ext
    (Prod.ext (hyperDualVecFst_mkHyperDualVec _ _) (hyperDualVecSnd_mkHyperDualVec _ _))

@[simp, grind =] theorem unitHyperDualSphereEquivTangentDualSphere_fst (A₂ : UnitHyperDualSphere) :
    (unitHyperDualSphereEquivTangentDualSphere A₂).1.1 = hyperDualVecFst A₂.1 := by rfl
@[simp, grind =] theorem unitHyperDualSphereEquivTangentDualSphere_snd (A₂ : UnitHyperDualSphere) :
    (unitHyperDualSphereEquivTangentDualSphere A₂).1.2 = hyperDualVecSnd A₂.1 := by rfl
@[simp, grind =] theorem unitHyperDualSphereEquivTangentDualSphere_symm_val
    (p : ExtrinsicTangentBundle unitDualSphereSet) :
    (unitHyperDualSphereEquivTangentDualSphere.symm p : HyperDualVec) =
      mkHyperDualVec p.1.1 p.1.2 := by rfl

/-- Curve-level correspondence between curves on `𝕊²_{𝔻₂}` and curves in `T𝕊²_𝔻`. -/
def hyperDualCurveEquivTangentDualSphereCurve :
    (ℝ → UnitHyperDualSphere) ≃ (ℝ → ExtrinsicTangentBundle unitDualSphereSet) :=
  Equiv.piCongrRight fun _ ↦ unitHyperDualSphereEquivTangentDualSphere

@[simp, grind =] theorem hyperDualCurveEquivTangentDualSphereCurve_apply
    (Γ₂ : ℝ → UnitHyperDualSphere) (t : ℝ) :
    (hyperDualCurveEquivTangentDualSphereCurve Γ₂ t).1 =
      (hyperDualVecFst (Γ₂ t).1, hyperDualVecSnd (Γ₂ t).1) := by rfl
@[simp, grind =] theorem hyperDualCurveEquivTangentDualSphereCurve_symm_apply
    (γ : ℝ → ExtrinsicTangentBundle unitDualSphereSet) (t : ℝ) :
    (hyperDualCurveEquivTangentDualSphereCurve.symm γ t : HyperDualVec) =
      mkHyperDualVec (γ t).1.1 (γ t).1.2 := by rfl

/-- Smoothness of `Γ₂` in `HyperDualVec` iff smoothness of `(A, A*)` in `DualVec × DualVec`. -/
theorem contDiff_hyperDualCurveEquivTangentDualSphereCurve_iff
    (Γ₂ : ℝ → UnitHyperDualSphere) {n : ℕ∞ω} :
    ContDiff ℝ n (fun t ↦ ((hyperDualCurveEquivTangentDualSphereCurve Γ₂ t).1 :
      DualVec × DualVec)) ↔ ContDiff ℝ n (fun t ↦ (Γ₂ t : HyperDualVec)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show (fun t ↦ (Γ₂ t : HyperDualVec)) =
      hyperDualVecProdCLE.symm ∘ fun t ↦ (hyperDualCurveEquivTangentDualSphereCurve Γ₂ t).1 from
      funext fun t ↦ by change _ = hyperDualVecEquivDualPair.symm _; simp]
    exact hyperDualVecProdCLE.symm.contDiff.comp h
  · rw [show (fun t ↦ (hyperDualCurveEquivTangentDualSphereCurve Γ₂ t).1) =
      hyperDualVecProdCLE ∘ fun t ↦ (Γ₂ t : HyperDualVec) from
      funext fun t ↦ by change _ = hyperDualVecEquivDualPair _; simp]
    exact hyperDualVecProdCLE.contDiff.comp h

private lemma mem_unitDualSphereSet_iff_dualVecProdCLE (A : DualVec) :
    A ∈ unitDualSphereSet ↔ dualVecProdCLE A ∈ tangentSphereSet := by
  rw [mem_unitDualSphereSet_iff, isUnitDualVec_iff, mem_tangentSphereSet_iff]
  change _ ↔ ‖(dualVecEquiv A).1‖ = 1 ∧ ⟪(dualVecEquiv A).1, (dualVecEquiv A).2⟫ = 0; simp

/-- Explicit four-vector characterization of `extrinsicTangentSet tangentSphereSet` (`TT𝕊²`). -/
theorem extrinsicTangentSet_tangentSphereSet : extrinsicTangentSet tangentSphereSet =
    {q : (ℝ³ × ℝ³) × (ℝ³ × ℝ³) | ‖q.1.1‖ = 1 ∧ ⟪q.1.1, q.1.2⟫ = 0 ∧
      ⟪q.1.1, q.2.1⟫ = 0 ∧ ⟪q.1.1, q.2.2⟫ = -⟪q.1.2, q.2.1⟫} := by
  ext q
  have hcle := (mem_extrinsicTangentSet_of_cle dualVecProdCLE
    mem_unitDualSphereSet_iff_dualVecProdCLE
    (dualVecProdCLE.symm q.1, dualVecProdCLE.symm q.2)).symm
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hcle
  rw [hcle, extrinsicTangentSet_unitDualSphereSet]; simp only [Set.mem_ofPred_eq]
  change (IsUnitDualVec (dualVecEquiv.symm q.1) ∧
    dualInner (dualVecEquiv.symm q.1) (dualVecEquiv.symm q.2) = 0) ↔ _
  rw [dualVecEquiv_symm_apply, dualVecEquiv_symm_apply, isUnitDualVec_iff, TrivSqZeroExt.ext_iff,
    fst_dualInner, snd_dualInner, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
    dualVecFst_mkDualVec, dualVecSnd_mkDualVec, dualVecFst_mkDualVec, dualVecSnd_mkDualVec]
  exact ⟨fun ⟨⟨h0, h1⟩, h2, h3⟩ ↦ ⟨h0, h1, h2, by linarith⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, h1⟩, h2, by linarith⟩⟩

/-- Isomorphism `ExtrinsicTangentBundle unitDualSphereSet ≃ ExtrinsicTangentBundle tangentSphereSet`
(`T𝕊²_𝔻 ≃ TT𝕊²`) induced by `dualVecEquiv`. -/
def extrinsicTangentDualSphereEquivDoubleTangentSphere :
    ExtrinsicTangentBundle unitDualSphereSet ≃ ExtrinsicTangentBundle tangentSphereSet :=
  extrinsicTangentBundleCongrCLE dualVecProdCLE mem_unitDualSphereSet_iff_dualVecProdCLE
@[simp, grind =] theorem extrinsicTangentDualSphereEquivDoubleTangentSphere_fst
    (p : ExtrinsicTangentBundle unitDualSphereSet) :
    (extrinsicTangentDualSphereEquivDoubleTangentSphere p).1.1 =
      (dualVecFst p.1.1, dualVecSnd p.1.1) := dualVecEquiv_apply _
@[simp, grind =] theorem extrinsicTangentDualSphereEquivDoubleTangentSphere_snd
    (p : ExtrinsicTangentBundle unitDualSphereSet) :
    (extrinsicTangentDualSphereEquivDoubleTangentSphere p).1.2 =
      (dualVecFst p.1.2, dualVecSnd p.1.2) := dualVecEquiv_apply _

/-- Composed isomorphism `UnitHyperDualSphere ≃ ExtrinsicTangentBundle tangentSphereSet`. -/
def unitHyperDualSphereEquivDoubleTangentSphere :
    UnitHyperDualSphere ≃ ExtrinsicTangentBundle tangentSphereSet :=
  unitHyperDualSphereEquivTangentDualSphere.trans extrinsicTangentDualSphereEquivDoubleTangentSphere
@[simp, grind =] theorem unitHyperDualSphereEquivDoubleTangentSphere_apply
    (A₂ : UnitHyperDualSphere) : (unitHyperDualSphereEquivDoubleTangentSphere A₂).1 =
      ((hdVec0 A₂.1, hdVec1 A₂.1), (hdVec2 A₂.1, hdVec3 A₂.1)) := by
  ext <;> simp [unitHyperDualSphereEquivDoubleTangentSphere, hdVec0_def, hdVec1_def, hdVec2_def,
    hdVec3_def]
@[simp, grind =] theorem unitHyperDualSphereEquivDoubleTangentSphere_symm_val
    (q : ExtrinsicTangentBundle tangentSphereSet) :
    (unitHyperDualSphereEquivDoubleTangentSphere.symm q : HyperDualVec) =
      mkHyperDualVec4 q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 := by
  rw [unitHyperDualSphereEquivDoubleTangentSphere, Equiv.symm_trans_apply, mkHyperDualVec4_def]
  change mkHyperDualVec (dualVecEquiv.symm q.1.1) (dualVecEquiv.symm q.1.2) = _; simp

/-! ### 3. The E. Study Hyper-Map (`OrientedDualLine ≃ UnitHyperDualSphere`) -/

/-- Oriented line in dual `3`-space `DualVec` with unit dual direction in `unitDualSphereSet`. -/
abbrev OrientedDualLine : Type := OrientedLineOver DualReal unitDualSphereSet

/-- **E. Study Hyper-Map (`OrientedDualLine ≃ UnitHyperDualSphere`).** -/
def studyHyperMapEquiv : OrientedDualLine ≃ UnitHyperDualSphere :=
  (orientedLineOverEquiv (S := unitDualSphereSet)
    (fun _ hA ↦ dotProduct_self_of_isUnitDualVec (mem_unitDualSphereSet_iff.mp hA))).trans
    { toFun := fun q ↦ ⟨mkHyperDualVec q.1.1 q.1.2, by
        rw [mem_unitHyperDualSphereSet_iff, isUnitHyperDualVec_iff_dualPair,
          hyperDualVecFst_mkHyperDualVec, hyperDualVecSnd_mkHyperDualVec, dualInner_def]
        exact ⟨mem_unitDualSphereSet_iff.mp q.2.1, q.2.2⟩⟩
      invFun := fun A₂ ↦ ⟨(hyperDualVecFst A₂.1, hyperDualVecSnd A₂.1), by
        obtain ⟨h1, h2⟩ := isUnitHyperDualVec_iff_dualPair.mp
          (mem_unitHyperDualSphereSet_iff.mp A₂.2)
        change hyperDualVecFst A₂.1 ∈ unitDualSphereSet ∧
          hyperDualVecFst A₂.1 ⬝ᵥ hyperDualVecSnd A₂.1 = 0
        rw [mem_unitDualSphereSet_iff, ← dualInner_def]; exact ⟨h1, h2⟩⟩
      left_inv := fun _ ↦ Subtype.ext
        (Prod.ext (hyperDualVecFst_mkHyperDualVec _ _) (hyperDualVecSnd_mkHyperDualVec _ _))
      right_inv := fun A₂ ↦ Subtype.ext (mkHyperDualVec_hyperDualVecFst_hyperDualVecSnd A₂.1) }
@[simp, grind =] theorem studyHyperMapEquiv_val (L : OrientedDualLine) :
    (studyHyperMapEquiv L : HyperDualVec) = mkHyperDualVec L.dir L.moment := by
  simp [studyHyperMapEquiv]
/-- First dual-vector component of `studyHyperMapEquiv L` equals `L.dir`. -/
theorem hyperDualVecFst_studyHyperMapEquiv (L : OrientedDualLine) :
    hyperDualVecFst (studyHyperMapEquiv L).1 = L.dir := by simp
/-- Second dual-vector component of `studyHyperMapEquiv L` equals `L.moment`. -/
theorem hyperDualVecSnd_studyHyperMapEquiv (L : OrientedDualLine) :
    hyperDualVecSnd (studyHyperMapEquiv L).1 = L.moment := by simp

/-- Evaluating the `ε*` part of `studyHyperMapEquiv L` at `P ∈ L.carrier` gives `P ⨯₃ L.dir`. -/
theorem hyperDualVecSnd_studyHyperMapEquiv_of_mem (L : OrientedDualLine) {P : DualVec}
    (hP : P ∈ L.carrier) : hyperDualVecSnd (studyHyperMapEquiv L).1 = P ⨯₃ L.dir := by
  rw [hyperDualVecSnd_studyHyperMapEquiv, L.moment_eq_cross hP]

/-- Plücker formula `studyHyperMapEquiv L = L.dir + ε* (P ⨯₃ L.dir)` for `P ∈ L.carrier`. -/
theorem studyHyperMapEquiv_apply_of_mem (L : OrientedDualLine) {P : DualVec} (hP : P ∈ L.carrier) :
    (studyHyperMapEquiv L : HyperDualVec) = mkHyperDualVec L.dir (P ⨯₃ L.dir) := by
  rw [studyHyperMapEquiv_val, L.moment_eq_cross hP]

@[simp, grind =] theorem studyHyperMapEquiv_symm_dir (A₂ : UnitHyperDualSphere) :
    (studyHyperMapEquiv.symm A₂).dir = hyperDualVecFst A₂.1 := by simp [studyHyperMapEquiv]
@[simp, grind =] theorem studyHyperMapEquiv_symm_carrier (A₂ : UnitHyperDualSphere) :
    (studyHyperMapEquiv.symm A₂).carrier =
      {Q : DualVec | ∃ U : DualReal,
        Q = (hyperDualVecFst A₂.1 ⨯₃ hyperDualVecSnd A₂.1) + U • hyperDualVecFst A₂.1} := by
  simp [studyHyperMapEquiv]

/-- Base point `A ⨯₃ A*` lies on `studyHyperMapEquiv.symm A₂` and is dual-orthogonal to `A`. -/
theorem cross_mem_studyHyperMapEquiv_symm (A₂ : UnitHyperDualSphere) :
    hyperDualVecFst A₂.1 ⨯₃ hyperDualVecSnd A₂.1 ∈ (studyHyperMapEquiv.symm A₂).carrier ∧
      dualInner (studyHyperMapEquiv.symm A₂).dir
        (hyperDualVecFst A₂.1 ⨯₃ hyperDualVecSnd A₂.1) = 0 := by
  rw [studyHyperMapEquiv_symm_carrier, studyHyperMapEquiv_symm_dir]
  exact ⟨⟨0, by simp⟩, dualInner_self_cross _ _⟩

/-! ### 4. Unit hyper-dual unit sphere `U𝕊²_{𝔻₂}` and unit tangent bundles `T₁𝕊²_𝔻`, `T₁(T𝕊²)` -/

/-- Dual-unit tangent bundle set `T₁𝕊²_𝔻 = { (A, A*) ∈ T𝕊²_𝔻 | IsUnitDualVec A* }`. -/
def dualUnitTangentDualSphereSet : Set (DualVec × DualVec) :=
  {p ∈ extrinsicTangentSet unitDualSphereSet | IsUnitDualVec p.2}
/-- Definitional unfolding of `dualUnitTangentDualSphereSet`. -/
theorem dualUnitTangentDualSphereSet_def : dualUnitTangentDualSphereSet =
    {p ∈ extrinsicTangentSet unitDualSphereSet | IsUnitDualVec p.2} := by rfl
@[simp, grind =] theorem mem_dualUnitTangentDualSphereSet_iff {p : DualVec × DualVec} :
    p ∈ dualUnitTangentDualSphereSet ↔
      p ∈ extrinsicTangentSet unitDualSphereSet ∧ IsUnitDualVec p.2 := by rfl
/-- Type alias `T₁𝕊²_𝔻` for the dual-unit tangent bundle of the unit dual sphere. -/
abbrev DualUnitTangentDualSphere : Type := dualUnitTangentDualSphereSet

/-- Algebraic characterization of `dualUnitTangentDualSphereSet`. -/
theorem dualUnitTangentDualSphereSet_eq : dualUnitTangentDualSphereSet =
    {p : DualVec × DualVec | IsUnitDualVec p.1 ∧ IsUnitDualVec p.2 ∧ dualInner p.1 p.2 = 0} := by
  ext p; simp only [mem_dualUnitTangentDualSphereSet_iff, extrinsicTangentSet_unitDualSphereSet,
    Set.mem_ofPred_eq]; tauto

/-- Dual-unit subbundle `T₁(T𝕊²)` inside `extrinsicTangentSet tangentSphereSet`. -/
def dualUnitTangentOfTangentSphereSet : Set ((ℝ³ × ℝ³) × (ℝ³ × ℝ³)) :=
  {q ∈ extrinsicTangentSet tangentSphereSet | ‖q.2.1‖ = 1 ∧ ⟪q.2.1, q.2.2⟫ = 0}
/-- Definitional unfolding of `dualUnitTangentOfTangentSphereSet`. -/
theorem dualUnitTangentOfTangentSphereSet_def : dualUnitTangentOfTangentSphereSet =
    {q ∈ extrinsicTangentSet tangentSphereSet | ‖q.2.1‖ = 1 ∧ ⟪q.2.1, q.2.2⟫ = 0} := by rfl
@[simp, grind =] theorem mem_dualUnitTangentOfTangentSphereSet_iff
    {q : (ℝ³ × ℝ³) × (ℝ³ × ℝ³)} : q ∈ dualUnitTangentOfTangentSphereSet ↔
      q ∈ extrinsicTangentSet tangentSphereSet ∧ ‖q.2.1‖ = 1 ∧ ⟪q.2.1, q.2.2⟫ = 0 := by rfl
/-- Type alias `T₁(T𝕊²)` for the dual-unit tangent bundle of `T𝕊²`. -/
abbrev DualUnitTangentOfTangentSphere : Type := dualUnitTangentOfTangentSphereSet

/-- Six-condition Euclidean characterization of `dualUnitTangentOfTangentSphereSet`. -/
theorem dualUnitTangentOfTangentSphereSet_eq : dualUnitTangentOfTangentSphereSet =
    {q : (ℝ³ × ℝ³) × (ℝ³ × ℝ³) | ‖q.1.1‖ = 1 ∧ ‖q.2.1‖ = 1 ∧ ⟪q.1.1, q.1.2⟫ = 0 ∧
      ⟪q.1.1, q.2.1⟫ = 0 ∧ ⟪q.2.1, q.2.2⟫ = 0 ∧ ⟪q.1.1, q.2.2⟫ = -⟪q.1.2, q.2.1⟫} := by
  ext q; simp only [mem_dualUnitTangentOfTangentSphereSet_iff, extrinsicTangentSet_tangentSphereSet,
    Set.mem_ofPred_eq]; tauto

/-- Isomorphism `UnitHyperDualUnitSphere ≃ DualUnitTangentDualSphere` (`U𝕊²_{𝔻₂} ≃ T₁𝕊²_𝔻`). -/
def unitHyperDualUnitSphereEquivDualUnitTangent :
    UnitHyperDualUnitSphere ≃ DualUnitTangentDualSphere where
  toFun A₂ := ⟨(hyperDualVecFst A₂.1, hyperDualVecSnd A₂.1), by
    obtain ⟨h1, h2⟩ := (isUnitHyperDualUnitVec_def _).mp
      (mem_unitHyperDualUnitSphereSet_iff.mp A₂.2)
    rw [mem_dualUnitTangentDualSphereSet_iff, extrinsicTangentSet_unitDualSphereSet]
    exact ⟨isUnitHyperDualVec_iff_dualPair.mp h1, h2⟩⟩
  invFun p := ⟨mkHyperDualVec p.1.1 p.1.2, by
    let q : DualVec × DualVec := p.1
    have hq : q ∈ extrinsicTangentSet unitDualSphereSet := p.2.1
    rw [extrinsicTangentSet_unitDualSphereSet] at hq
    rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_def,
      isUnitHyperDualVec_iff_dualPair, hyperDualVecFst_mkHyperDualVec,
      hyperDualVecSnd_mkHyperDualVec]; exact ⟨hq, p.2.2⟩⟩
  left_inv A₂ := Subtype.ext (mkHyperDualVec_hyperDualVecFst_hyperDualVecSnd A₂.1)
  right_inv _ := Subtype.ext
    (Prod.ext (hyperDualVecFst_mkHyperDualVec _ _) (hyperDualVecSnd_mkHyperDualVec _ _))
@[simp, grind =] theorem unitHyperDualUnitSphereEquivDualUnitTangent_fst
    (A₂ : UnitHyperDualUnitSphere) :
    (unitHyperDualUnitSphereEquivDualUnitTangent A₂).1.1 = hyperDualVecFst A₂.1 := by rfl
@[simp, grind =] theorem unitHyperDualUnitSphereEquivDualUnitTangent_snd
    (A₂ : UnitHyperDualUnitSphere) :
    (unitHyperDualUnitSphereEquivDualUnitTangent A₂).1.2 = hyperDualVecSnd A₂.1 := by rfl
@[simp, grind =] theorem unitHyperDualUnitSphereEquivDualUnitTangent_symm_val
    (p : DualUnitTangentDualSphere) :
    (unitHyperDualUnitSphereEquivDualUnitTangent.symm p : HyperDualVec) =
      mkHyperDualVec p.1.1 p.1.2 := by rfl

private lemma dualVecEquiv_mem_dualUnitTangent_iff (r : DualVec × DualVec) :
    r ∈ dualUnitTangentDualSphereSet ↔
      (dualVecEquiv r.1, dualVecEquiv r.2) ∈ dualUnitTangentOfTangentSphereSet := by
  rw [dualUnitTangentDualSphereSet_eq, dualUnitTangentOfTangentSphereSet_eq]
  simp only [Set.mem_ofPred_eq, dualVecEquiv_apply, isUnitDualVec_iff, TrivSqZeroExt.ext_iff,
    fst_dualInner, snd_dualInner, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
  exact ⟨fun ⟨⟨h0, h2⟩, ⟨h1, h4⟩, h3, h5⟩ ↦ ⟨h0, h1, h2, h3, h4, by linarith⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h0, h2⟩, ⟨h1, h4⟩, h3, by linarith⟩⟩

/-- Isomorphism `DualUnitTangentDualSphere ≃ DualUnitTangentOfTangentSphere`. -/
def dualUnitTangentDualSphereEquivTangentSphere :
    DualUnitTangentDualSphere ≃ DualUnitTangentOfTangentSphere where
  toFun p := ⟨(dualVecEquiv p.1.1, dualVecEquiv p.1.2),
    (dualVecEquiv_mem_dualUnitTangent_iff p.1).mp p.2⟩
  invFun q := ⟨(dualVecEquiv.symm q.1.1, dualVecEquiv.symm q.1.2),
    (dualVecEquiv_mem_dualUnitTangent_iff _).mpr (by simp)⟩
  left_inv _ := Subtype.ext
    (Prod.ext (dualVecEquiv.symm_apply_apply _) (dualVecEquiv.symm_apply_apply _))
  right_inv _ := Subtype.ext
    (Prod.ext (dualVecEquiv.apply_symm_apply _) (dualVecEquiv.apply_symm_apply _))
@[simp, grind =] theorem dualUnitTangentDualSphereEquivTangentSphere_fst
    (p : DualUnitTangentDualSphere) : (dualUnitTangentDualSphereEquivTangentSphere p).1.1 =
      (dualVecFst p.1.1, dualVecSnd p.1.1) := dualVecEquiv_apply _
@[simp, grind =] theorem dualUnitTangentDualSphereEquivTangentSphere_snd
    (p : DualUnitTangentDualSphere) : (dualUnitTangentDualSphereEquivTangentSphere p).1.2 =
      (dualVecFst p.1.2, dualVecSnd p.1.2) := dualVecEquiv_apply _

/-- Composed isomorphism `UnitHyperDualUnitSphere ≃ DualUnitTangentOfTangentSphere`. -/
def unitHyperDualUnitSphereEquivTangentSphere :
    UnitHyperDualUnitSphere ≃ DualUnitTangentOfTangentSphere :=
  unitHyperDualUnitSphereEquivDualUnitTangent.trans dualUnitTangentDualSphereEquivTangentSphere
@[simp, grind =] theorem unitHyperDualUnitSphereEquivTangentSphere_apply
    (A₂ : UnitHyperDualUnitSphere) : (unitHyperDualUnitSphereEquivTangentSphere A₂).1 =
      ((hdVec0 A₂.1, hdVec1 A₂.1), (hdVec2 A₂.1, hdVec3 A₂.1)) := by
  ext <;> simp [unitHyperDualUnitSphereEquivTangentSphere, hdVec0_def, hdVec1_def, hdVec2_def,
    hdVec3_def]
@[simp, grind =] theorem unitHyperDualUnitSphereEquivTangentSphere_symm_val
    (q : DualUnitTangentOfTangentSphere) :
    (unitHyperDualUnitSphereEquivTangentSphere.symm q : HyperDualVec) =
      mkHyperDualVec4 q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 := by
  rw [unitHyperDualUnitSphereEquivTangentSphere, Equiv.symm_trans_apply, mkHyperDualVec4_def]
  change mkHyperDualVec (dualVecEquiv.symm q.1.1) (dualVecEquiv.symm q.1.2) = _; simp

/-- Curve-level correspondence between curves on `U𝕊²_{𝔻₂}` and curves in `T₁𝕊²_𝔻`. -/
def unitHyperDualUnitCurveEquivDualUnitTangentCurve :
    (ℝ → UnitHyperDualUnitSphere) ≃ (ℝ → DualUnitTangentDualSphere) :=
  Equiv.piCongrRight fun _ ↦ unitHyperDualUnitSphereEquivDualUnitTangent
@[simp, grind =] theorem unitHyperDualUnitCurveEquivDualUnitTangentCurve_apply
    (Γ₂ : ℝ → UnitHyperDualUnitSphere) (t : ℝ) :
    (unitHyperDualUnitCurveEquivDualUnitTangentCurve Γ₂ t).1 =
      (hyperDualVecFst (Γ₂ t).1, hyperDualVecSnd (Γ₂ t).1) := by rfl

/-! ### 5. Higher-order hyper-dual spheres `𝕊²_{𝔻_n}`, `T^n 𝕊²`, and order-`n` E. Study map -/

/-- Order-`n` hyper-dual scalars `D_n`: `D_0 = ℝ` and `D_{n + 1} = DualNumber (D_n)`. -/
@[expose] def IteratedDualReal : ℕ → Type
  | 0 => ℝ
  | n + 1 => DualNumber (IteratedDualReal n)

@[simp] theorem iteratedDualReal_zero : IteratedDualReal 0 = ℝ := rfl
@[simp] theorem iteratedDualReal_succ (n : ℕ) :
    IteratedDualReal (n + 1) = DualNumber (IteratedDualReal n) := rfl

/-- Recursive `ℓ¹`-normed commutative ring structure on `IteratedDualReal n`. -/
scoped instance instNormedCommRingIteratedDualReal (n : ℕ) : NormedCommRing (IteratedDualReal n) :=
  Nat.rec (motive := fun k ↦ NormedCommRing (IteratedDualReal k))
    (inferInstanceAs (NormedCommRing ℝ)) (fun k ih ↦
      let _ : NormedCommRing (IteratedDualReal k) := ih
      inferInstanceAs (NormedCommRing (DualNumber (IteratedDualReal k)))) n

/-- Recursive `ℓ¹`-normed `ℝ`-algebra structure on `IteratedDualReal n`. -/
scoped instance instNormedAlgebraIteratedDualReal (n : ℕ) : NormedAlgebra ℝ (IteratedDualReal n) :=
  Nat.rec (motive := fun k ↦ NormedAlgebra ℝ (IteratedDualReal k))
    (inferInstanceAs (NormedAlgebra ℝ ℝ)) (fun k ih ↦
      let _ : NormedAlgebra ℝ (IteratedDualReal k) := ih
      inferInstanceAs (NormedAlgebra ℝ (DualNumber (IteratedDualReal k)))) n

private lemma iteratedDualReal_succ_ext {n : ℕ} {x y : IteratedDualReal (n + 1)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := TrivSqZeroExt.ext h1 h2
private lemma iteratedDualReal_succ_ext_iff {n : ℕ} {x y : IteratedDualReal (n + 1)} :
    x = y ↔ x.fst = y.fst ∧ x.snd = y.snd := TrivSqZeroExt.ext_iff
@[simp] private lemma snd_add_iter {n : ℕ} (x y : IteratedDualReal (n + 1)) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma fst_mul_iter {n : ℕ} (x y : IteratedDualReal (n + 1)) :
    (x * y).fst = x.fst * y.fst := rfl
@[simp] private lemma snd_mul_iter {n : ℕ} (x y : IteratedDualReal (n + 1)) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := DualNumber.snd_mul x y
@[simp] private lemma fst_one_iter {n : ℕ} : (1 : IteratedDualReal (n + 1)).fst = 1 := rfl
@[simp] private lemma snd_one_iter {n : ℕ} : (1 : IteratedDualReal (n + 1)).snd = 0 := rfl

/-- Canonical ring homomorphism projecting `IteratedDualReal n` onto its primal `ℝ` part. -/
@[expose] def iteratedRealPart : ∀ n : ℕ, IteratedDualReal n →+* ℝ
  | 0 => RingHom.id ℝ
  | n + 1 => (iteratedRealPart n).comp
      (TrivSqZeroExt.fstHom ℝ (IteratedDualReal n) (IteratedDualReal n)).toRingHom

/-- Evaluation of `iteratedRealPart 0` as the identity on `ℝ`. -/
theorem iteratedRealPart_zero (x : ℝ) : iteratedRealPart 0 x = x := rfl
/-- Step evaluation of `iteratedRealPart (n + 1)` via the first dual component. -/
theorem iteratedRealPart_succ (n : ℕ) (z : IteratedDualReal (n + 1)) :
    iteratedRealPart (n + 1) z = iteratedRealPart n z.fst := rfl
@[simp, grind =] theorem iteratedRealPart_smul_real :
    ∀ (n : ℕ) (c : ℝ) (z : IteratedDualReal n),
      iteratedRealPart n (c • z) = c * iteratedRealPart n z
  | 0, c, x => smul_eq_mul c x
  | n + 1, c, z => iteratedRealPart_smul_real n c z.fst

/-- Order-`n` hyper-dual `3`-vectors `𝔻_n = Fin 3 → IteratedDualReal n`. -/
abbrev IteratedDualVec (n : ℕ) : Type := Fin 3 → IteratedDualReal n

/-- Primal Euclidean vector component `a₀ ∈ ℝ³` of `A : IteratedDualVec n`. -/
@[expose] def iteratedBaseVec (n : ℕ) (A : IteratedDualVec n) : ℝ³ :=
  toLp 2 fun i ↦ iteratedRealPart n (A i)
/-- Definitional unfolding of `iteratedBaseVec`. -/
theorem iteratedBaseVec_def (n : ℕ) (A : IteratedDualVec n) :
    iteratedBaseVec n A = toLp 2 fun i ↦ iteratedRealPart n (A i) := rfl
@[simp, grind =] theorem ofLp_iteratedBaseVec_apply (n : ℕ) (A : IteratedDualVec n) (i : Fin 3) :
    ofLp (iteratedBaseVec n A) i = iteratedRealPart n (A i) := rfl

/-- Bilinear `IteratedDualReal n`-valued inner product `A ⬝ᵥ B` on `IteratedDualVec n`. -/
@[expose] def iteratedInner (n : ℕ) (A B : IteratedDualVec n) : IteratedDualReal n := A ⬝ᵥ B
/-- Definitional unfolding of `iteratedInner`. -/
theorem iteratedInner_def (n : ℕ) (A B : IteratedDualVec n) : iteratedInner n A B = A ⬝ᵥ B := rfl
/-- Symmetry of `iteratedInner`. -/
theorem iteratedInner_comm (n : ℕ) (A B : IteratedDualVec n) :
    iteratedInner n A B = iteratedInner n B A := dotProduct_comm A B
/-- Real part of `iteratedInner n A B` equals the Euclidean inner product of primal parts. -/
@[simp, grind =] theorem iteratedRealPart_iteratedInner (n : ℕ) (A B : IteratedDualVec n) :
    iteratedRealPart n (iteratedInner n A B) = ⟪iteratedBaseVec n A, iteratedBaseVec n B⟫ := by
  rw [iteratedInner_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]; simp

/-- Unit order-`n` hyper-dual vector predicate (`‖iteratedBaseVec n A‖ = 1`, `A ⬝ᵥ A = 1`). -/
@[expose] def IsUnitIteratedDualVec (n : ℕ) (A : IteratedDualVec n) : Prop :=
  ‖iteratedBaseVec n A‖ = 1 ∧ iteratedInner n A A = 1
/-- Definitional unfolding of `IsUnitIteratedDualVec`. -/
theorem isUnitIteratedDualVec_def (n : ℕ) (A : IteratedDualVec n) :
    IsUnitIteratedDualVec n A ↔ ‖iteratedBaseVec n A‖ = 1 ∧ iteratedInner n A A = 1 := Iff.rfl

/-- Unit order-`n` hyper-dual sphere `{ A : IteratedDualVec n | IsUnitIteratedDualVec n A }`. -/
@[expose] def unitIteratedDualSphereSet (n : ℕ) : Set (IteratedDualVec n) :=
  {A | IsUnitIteratedDualVec n A}
/-- Definitional unfolding of `unitIteratedDualSphereSet`. -/
theorem unitIteratedDualSphereSet_def (n : ℕ) :
    unitIteratedDualSphereSet n = {A : IteratedDualVec n | IsUnitIteratedDualVec n A} := rfl
@[simp, grind =] theorem mem_unitIteratedDualSphereSet_iff {n : ℕ} {A : IteratedDualVec n} :
    A ∈ unitIteratedDualSphereSet n ↔ IsUnitIteratedDualVec n A := Iff.rfl
/-- Type alias `𝕊²_{𝔻_n}` for the unit order-`n` hyper-dual sphere. -/
abbrev UnitIteratedDualSphere (n : ℕ) : Type := unitIteratedDualSphereSet n

/-- Assembles `A + ε_{n+1} A* : IteratedDualVec (n + 1)` from two `IteratedDualVec n` vectors. -/
@[expose] def mkIteratedDualVec (n : ℕ) (A AStar : IteratedDualVec n) :
    IteratedDualVec (n + 1) := fun i ↦ ⟨A i, AStar i⟩

/-- First `IteratedDualVec n` component of `A : IteratedDualVec (n + 1)`. -/
@[expose] def iteratedDualVecFst (n : ℕ) (A : IteratedDualVec (n + 1)) : IteratedDualVec n :=
  fun i ↦ (A i).fst

/-- Infinitesimal `IteratedDualVec n` component of `A : IteratedDualVec (n + 1)`. -/
@[expose] def iteratedDualVecSnd (n : ℕ) (A : IteratedDualVec (n + 1)) : IteratedDualVec n :=
  fun i ↦ (A i).snd

@[simp, grind =] theorem iteratedDualVecFst_mkIteratedDualVec (n : ℕ)
    (A AStar : IteratedDualVec n) : iteratedDualVecFst n (mkIteratedDualVec n A AStar) = A := rfl
@[simp, grind =] theorem iteratedDualVecSnd_mkIteratedDualVec (n : ℕ)
    (A AStar : IteratedDualVec n) :
    iteratedDualVecSnd n (mkIteratedDualVec n A AStar) = AStar := rfl
@[simp, grind =] theorem mkIteratedDualVec_fst_snd (n : ℕ) (A : IteratedDualVec (n + 1)) :
    mkIteratedDualVec n (iteratedDualVecFst n A) (iteratedDualVecSnd n A) = A := by
  funext i; exact TrivSqZeroExt.ext rfl rfl
@[simp, grind =] theorem iteratedBaseVec_succ (n : ℕ) (A : IteratedDualVec (n + 1)) :
    iteratedBaseVec (n + 1) A = iteratedBaseVec n (iteratedDualVecFst n A) := rfl

@[simp, grind =] theorem fst_iteratedInner_succ (n : ℕ) (A B : IteratedDualVec (n + 1)) :
    (iteratedInner (n + 1) A B).fst =
      iteratedInner n (iteratedDualVecFst n A) (iteratedDualVecFst n B) := by
  rw [iteratedInner_def, iteratedInner_def, dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_three]; rfl
@[simp, grind =] theorem snd_iteratedInner_succ (n : ℕ) (A B : IteratedDualVec (n + 1)) :
    (iteratedInner (n + 1) A B).snd =
      iteratedInner n (iteratedDualVecFst n A) (iteratedDualVecSnd n B) +
        iteratedInner n (iteratedDualVecSnd n A) (iteratedDualVecFst n B) := by
  simp only [iteratedInner_def, dotProduct, Fin.sum_univ_three, snd_add_iter, snd_mul_iter,
    iteratedDualVecFst, iteratedDualVecSnd]; ring

/-- Step characterization of `IsUnitIteratedDualVec (n + 1) A`. -/
theorem isUnitIteratedDualVec_succ_iff {n : ℕ} {A : IteratedDualVec (n + 1)} :
    IsUnitIteratedDualVec (n + 1) A ↔
      IsUnitIteratedDualVec n (iteratedDualVecFst n A) ∧
        iteratedInner n (iteratedDualVecFst n A) (iteratedDualVecSnd n A) = 0 := by
  rw [isUnitIteratedDualVec_def, isUnitIteratedDualVec_def, iteratedBaseVec_succ,
    iteratedDualReal_succ_ext_iff, fst_iteratedInner_succ, snd_iteratedInner_succ, fst_one_iter,
    snd_one_iter, iteratedInner_comm n (iteratedDualVecSnd n A) (iteratedDualVecFst n A),
    ← two_smul ℝ, smul_eq_zero, or_iff_right (two_ne_zero (α := ℝ))]; tauto

/-- Order-`0` equivalence `UnitIteratedDualSphere 0 ≃ 𝕊²`. -/
def unitIteratedDualSphereZeroEquiv : UnitIteratedDualSphere 0 ≃ 𝕊² where
  toFun a := ⟨toLp 2 a.1, mem_sphere_zero_iff_norm.mpr a.2.1⟩
  invFun x := ⟨ofLp x.1, by
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hdot : ⟪x.1, x.1⟫ = ofLp x.1 ⬝ᵥ ofLp x.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact ⟨hx, by change ofLp x.1 ⬝ᵥ ofLp x.1 = (1 : ℝ); rw [← hdot, real_inner_self_eq_norm_sq,
      hx, one_pow]⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem unitIteratedDualSphereZeroEquiv_coe (a : UnitIteratedDualSphere 0) :
    (unitIteratedDualSphereZeroEquiv a : ℝ³) = toLp 2 a.1 := by rfl

/-- Order-`1` set equality `unitIteratedDualSphereSet 1 = unitDualSphereSet`. -/
theorem unitIteratedDualSphereSet_one_eq : unitIteratedDualSphereSet 1 = unitDualSphereSet := by
  have h1 : ∀ B : DualVec, B ∈ unitDualSphereSet ↔ IsUnitIteratedDualVec 1 B := fun B ↦ by
    rw [mem_unitDualSphereSet_iff, isUnitDualVec_iff_dualInner, dualVecFst_def, dualInner_def]; rfl
  exact Set.ext fun A ↦ mem_unitIteratedDualSphereSet_iff.trans (h1 A).symm

/-- Order-`1` equivalence `UnitIteratedDualSphere 1 ≃ UnitDualSphere`. -/
def unitIteratedDualSphereOneEquiv : UnitIteratedDualSphere 1 ≃ UnitDualSphere :=
  setEqEquiv unitIteratedDualSphereSet_one_eq

@[simp, grind =] theorem unitIteratedDualSphereOneEquiv_val (A : UnitIteratedDualSphere 1) :
    (unitIteratedDualSphereOneEquiv A : DualVec) = A.1 := by rfl

/-- Order-`2` set equality `unitIteratedDualSphereSet 2 = unitHyperDualSphereSet`. -/
theorem unitIteratedDualSphereSet_two_eq :
    unitIteratedDualSphereSet 2 = unitHyperDualSphereSet := by
  have h2 : ∀ B : HyperDualVec, B ∈ unitHyperDualSphereSet ↔ IsUnitIteratedDualVec 2 B := fun B ↦ by
    rw [mem_unitHyperDualSphereSet_iff, isUnitHyperDualVec_iff_hyperDualInner, hdVec0_def,
      dualVecFst_def, hyperDualVecFst_def, hyperDualInner_def]; rfl
  exact Set.ext fun A₂ ↦ mem_unitIteratedDualSphereSet_iff.trans (h2 A₂).symm

/-- Order-`2` equivalence `UnitIteratedDualSphere 2 ≃ UnitHyperDualSphere`. -/
def unitIteratedDualSphereTwoEquiv : UnitIteratedDualSphere 2 ≃ UnitHyperDualSphere :=
  setEqEquiv unitIteratedDualSphereSet_two_eq

@[simp, grind =] theorem unitIteratedDualSphereTwoEquiv_val (A₂ : UnitIteratedDualSphere 2) :
    (unitIteratedDualSphereTwoEquiv A₂ : HyperDualVec) = A₂.1 := by rfl

/-! #### Smooth recursive inverse square root `iteratedInvSqrt` -/

private def dualNumberProdCLE (R : Type*) [NormedCommRing R] [NormedAlgebra ℝ R] :
    DualNumber R ≃L[ℝ] R × R where
  toFun z := (z.fst, z.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := TrivSqZeroExt.ext rfl rfl
  right_inv _ := rfl
  continuous_toFun := (TrivSqZeroExt.continuous_fst (R := R) (M := R)).prodMk
    (TrivSqZeroExt.continuous_snd (R := R) (M := R))
  continuous_invFun := by
    rw [show (fun p : R × R ↦ (⟨p.1, p.2⟩ : DualNumber R)) =
      fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2 from funext fun p ↦
      TrivSqZeroExt.ext (add_zero p.1).symm (zero_add p.2).symm]
    exact ((TrivSqZeroExt.continuous_inl (R := R) (M := R)).comp _root_.continuous_fst).add
      ((TrivSqZeroExt.continuous_inr (R := R) (M := R)).comp _root_.continuous_snd)

/-- Recursive inverse square root `z^{-1/2}` on `IteratedDualReal n` (totalized at `≤ 0`). -/
@[expose] def iteratedInvSqrt : ∀ n : ℕ, IteratedDualReal n → IteratedDualReal n
  | 0 => fun (x : ℝ) ↦ ((Real.sqrt x)⁻¹ : ℝ)
  | n + 1 => fun z ↦
    let u := iteratedInvSqrt n z.fst
    ⟨u, -((2⁻¹ : ℝ) • (z.snd * (u ^ 3)))⟩

@[simp, grind =] theorem iteratedInvSqrt_zero (x : ℝ) : iteratedInvSqrt 0 x = (Real.sqrt x)⁻¹ := rfl
@[simp, grind =] theorem fst_iteratedInvSqrt_succ (n : ℕ) (z : IteratedDualReal (n + 1)) :
    (iteratedInvSqrt (n + 1) z).fst = iteratedInvSqrt n z.fst := rfl
@[simp, grind =] theorem snd_iteratedInvSqrt_succ (n : ℕ) (z : IteratedDualReal (n + 1)) :
    (iteratedInvSqrt (n + 1) z).snd =
      -((2⁻¹ : ℝ) • (z.snd * (iteratedInvSqrt n z.fst ^ 3))) := rfl

/-- Primal real part of `iteratedInvSqrt n z` equals `(Real.sqrt (iteratedRealPart n z))⁻¹`. -/
@[simp, grind =] theorem iteratedRealPart_iteratedInvSqrt :
    ∀ (n : ℕ) (z : IteratedDualReal n),
      iteratedRealPart n (iteratedInvSqrt n z) = (Real.sqrt (iteratedRealPart n z))⁻¹
  | 0, _ => rfl
  | n + 1, z => iteratedRealPart_iteratedInvSqrt n z.fst

/-- Whenever `0 < iteratedRealPart n z`, `(iteratedInvSqrt n z) ^ 2 * z = 1`. -/
theorem sq_iteratedInvSqrt_mul :
    ∀ (n : ℕ) {z : IteratedDualReal n},
      0 < iteratedRealPart n z → iteratedInvSqrt n z ^ 2 * z = 1
  | 0, x, hx => by
    let x' : ℝ := x; have hx' : 0 < x' := hx
    have h : (Real.sqrt x')⁻¹ ^ 2 * x' = (1 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt hx'.le, inv_mul_cancel₀ hx'.ne']
    exact h
  | n + 1, z, hz => by
    have ih : iteratedInvSqrt n z.fst ^ 2 * z.fst = 1 := sq_iteratedInvSqrt_mul n hz
    set u : IteratedDualReal n := iteratedInvSqrt n z.fst
    refine iteratedDualReal_succ_ext ih ?_
    simp only [pow_two, snd_mul_iter, fst_mul_iter, fst_iteratedInvSqrt_succ,
      snd_iteratedInvSqrt_succ, snd_one_iter]
    have hmul : u * -((2⁻¹ : ℝ) • (z.snd * (u ^ 3))) + -((2⁻¹ : ℝ) • (z.snd * (u ^ 3))) * u =
        -(z.snd * (u ^ 4)) := by
      rw [show -((2⁻¹ : ℝ) • (z.snd * (u ^ 3))) * u = u * -((2⁻¹ : ℝ) • (z.snd * (u ^ 3))) from
        mul_comm _ _, ← two_smul ℝ, mul_neg, smul_neg, mul_smul_comm, smul_smul]; norm_num; ring_nf
    rw [hmul]
    calc (u * u) * z.snd + -(z.snd * (u ^ 4)) * z.fst
        = u ^ 2 * z.snd - z.snd * u ^ 2 * (u ^ 2 * z.fst) := by ring
      _ = u ^ 2 * z.snd - z.snd * u ^ 2 * 1 := by rw [ih]
      _ = 0 := by ring

/-- Normalization `iteratedInvSqrt n 1 = 1` at `1`. -/
@[simp, grind =] theorem iteratedInvSqrt_one : ∀ n : ℕ, iteratedInvSqrt n 1 = 1
  | 0 => by change (Real.sqrt (1 : ℝ))⁻¹ = (1 : ℝ); simp
  | n + 1 => iteratedDualReal_succ_ext (iteratedInvSqrt_one n) (by simp [snd_iteratedInvSqrt_succ])

/-- Smoothness and zero-derivative property of `t ↦ iteratedInvSqrt n (f t)`. -/
theorem contDiff_and_deriv_iteratedInvSqrt :
    ∀ (n : ℕ) {f : ℝ → IteratedDualReal n},
      ContDiff ℝ ∞ f → (∀ t, 0 < iteratedRealPart n (f t)) →
        ContDiff ℝ ∞ (fun t ↦ iteratedInvSqrt n (f t)) ∧
          (f 0 = 1 → deriv f 0 = 0 → deriv (fun t ↦ iteratedInvSqrt n (f t)) 0 = 0)
  | 0, f, hf, hpos => by
    let g : ℝ → ℝ := f; have hg : ContDiff ℝ ∞ g := hf; have hpos' : ∀ t, 0 < g t := hpos
    have hcd : ContDiff ℝ ∞ (fun t ↦ (Real.sqrt (g t))⁻¹) :=
      (hg.sqrt fun t ↦ (hpos' t).ne').inv fun t ↦ (Real.sqrt_pos.mpr (hpos' t)).ne'
    refine ⟨hcd, fun hf0 hdf0 ↦ ?_⟩
    have hg0 : g 0 = 1 := hf0; have hdg0 : deriv g 0 = 0 := hdf0
    have hdf := (hg.differentiable (by simp)).differentiableAt.hasDerivAt.congr_deriv hdg0
    have hds : HasDerivAt (fun t ↦ Real.sqrt (g t)) 0 0 :=
      (hdf.sqrt (by rw [hg0]; exact one_ne_zero)).congr_deriv (by simp)
    have hdi : HasDerivAt (fun t ↦ (Real.sqrt (g t))⁻¹) 0 0 :=
      (hds.fun_inv (by rw [hg0, Real.sqrt_one]; exact one_ne_zero)).congr_deriv (by simp)
    have hd : deriv (fun t ↦ (Real.sqrt (g t))⁻¹) 0 = (0 : ℝ) := hdi.deriv
    exact hd
  | n + 1, f, hf, hpos => by
    let cle := dualNumberProdCLE (IteratedDualReal n)
    let L₁ := (ContinuousLinearMap.fst ℝ _ _).comp cle.toContinuousLinearMap
    let L₂ := (ContinuousLinearMap.snd ℝ _ _).comp cle.toContinuousLinearMap
    let f₁ : ℝ → IteratedDualReal n := fun t ↦ (f t).fst
    let f₂ : ℝ → IteratedDualReal n := fun t ↦ (f t).snd
    have hf₁ : ContDiff ℝ ∞ f₁ := L₁.contDiff.comp hf
    have hf₂ : ContDiff ℝ ∞ f₂ := L₂.contDiff.comp hf
    obtain ⟨hu_cd, hu_d0⟩ := contDiff_and_deriv_iteratedInvSqrt n hf₁ hpos
    let u : ℝ → IteratedDualReal n := fun t ↦ iteratedInvSqrt n (f₁ t)
    let v : ℝ → IteratedDualReal n := fun t ↦ -((2⁻¹ : ℝ) • (f₂ t * (u t ^ 3)))
    have hv_cd : ContDiff ℝ ∞ v := ((hf₂.mul (hu_cd.pow 3)).const_smul (2⁻¹ : ℝ)).neg
    refine ⟨cle.symm.contDiff.comp (hu_cd.prodMk hv_cd), fun hf0 hdf0 ↦ ?_⟩
    have hdf := (hf.differentiable (by simp)).differentiableAt.hasDerivAt.congr_deriv hdf0
    have hdf₁ : HasDerivAt f₁ 0 0 := L₁.hasFDerivAt.comp_hasDerivAt 0 hdf
    have hdf₂ : HasDerivAt f₂ 0 0 := L₂.hasFDerivAt.comp_hasDerivAt 0 hdf
    have hf₁0 : f₁ 0 = 1 := congrArg TrivSqZeroExt.fst hf0
    have hf₂0 : f₂ 0 = 0 := congrArg TrivSqZeroExt.snd hf0
    have hdu : HasDerivAt u 0 0 := (hu_cd.differentiable
      (by simp)).differentiableAt.hasDerivAt.congr_deriv (hu_d0 hf₁0 hdf₁.deriv)
    have hw_diff : DifferentiableAt ℝ (fun t ↦ u t ^ 3) 0 :=
      ((hu_cd.pow 3).differentiable (by simp)).differentiableAt
    have hmul_d : HasDerivAt (fun t ↦ f₂ t * (u t ^ 3)) 0 0 :=
      (hdf₂.mul hw_diff.hasDerivAt).congr_deriv (by rw [hf₂0, zero_mul, zero_mul, add_zero])
    have hdv : HasDerivAt v 0 0 := ((hmul_d.const_smul (2⁻¹ : ℝ)).neg).congr_deriv (by simp)
    exact (cle.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hdu.prodMk hdv)).deriv

/-- Smoothness of `t ↦ iteratedInvSqrt n (f t)` when `f` is `C^∞` with positive primal part. -/
theorem contDiff_iteratedInvSqrt_comp (n : ℕ) {f : ℝ → IteratedDualReal n}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, 0 < iteratedRealPart n (f t)) :
    ContDiff ℝ ∞ (fun t ↦ iteratedInvSqrt n (f t)) :=
  (contDiff_and_deriv_iteratedInvSqrt n hf hpos).1

/-- Vanishing derivative at `0` of `t ↦ iteratedInvSqrt n (f t)` when `f 0 = 1` and `f' 0 = 0`. -/
theorem deriv_iteratedInvSqrt_comp_eq_zero (n : ℕ) {f : ℝ → IteratedDualReal n}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, 0 < iteratedRealPart n (f t))
    (hf0 : f 0 = 1) (hdf0 : deriv f 0 = 0) :
    deriv (fun t ↦ iteratedInvSqrt n (f t)) 0 = 0 :=
  (contDiff_and_deriv_iteratedInvSqrt n hf hpos).2 hf0 hdf0

/-! #### Order-`n` extrinsic tangent spheres and E. Study map -/

private lemma iteratedInner_deriv_eq_zero_of_const_one (n : ℕ) {Γ : ℝ → IteratedDualVec n}
    (hΓ : DifferentiableAt ℝ Γ 0) (hone : ∀ t, iteratedInner n (Γ t) (Γ t) = 1) :
    iteratedInner n (Γ 0) (deriv Γ 0) = 0 := by
  have hd_coord : ∀ i : Fin 3, HasDerivAt (fun t ↦ Γ t i) (deriv Γ 0 i) 0 := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ IteratedDualReal n)
      i).hasFDerivAt.comp_hasDerivAt 0 hΓ.hasDerivAt)
  have hd_sum : HasDerivAt (fun t ↦ ∑ i : Fin 3, Γ t i * Γ t i)
      (∑ i : Fin 3, (deriv Γ 0 i * Γ 0 i + Γ 0 i * deriv Γ 0 i)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (hd_coord i).mul (hd_coord i)
  rw [show (fun t ↦ ∑ i : Fin 3, Γ t i * Γ t i) = fun _ ↦ (1 : IteratedDualReal n) from
    funext hone] at hd_sum
  have hzero := hd_sum.unique (hasDerivAt_const 0 1)
  have htwo : (2 : ℝ) • iteratedInner n (Γ 0) (deriv Γ 0) = 0 := by
    rw [two_smul, iteratedInner_def, dotProduct, ← Finset.sum_add_distrib, ← hzero]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact (smul_eq_zero.mp htwo).resolve_left (two_ne_zero (α := ℝ))

/-- Extrinsic smooth-curve tangent bundle of `unitIteratedDualSphereSet n` for all `n : ℕ`. -/
theorem extrinsicTangentSet_unitIteratedDualSphereSet (n : ℕ) :
    extrinsicTangentSet (unitIteratedDualSphereSet n) =
      {p : IteratedDualVec n × IteratedDualVec n |
        IsUnitIteratedDualVec n p.1 ∧ iteratedInner n p.1 p.2 = 0} := by
  ext ⟨A, AStar⟩
  simp only [mem_extrinsicTangentSet_iff, mem_unitIteratedDualSphereSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hA, Γ, hΓ, hmem, h0, hd⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, horth⟩ ↦ ⟨hA, ?_⟩⟩
  · have h := iteratedInner_deriv_eq_zero_of_const_one n
      (hΓ.differentiable (by simp)).differentiableAt (fun t ↦ (hmem t).2)
    rwa [h0, hd] at h
  · let U : ℝ → IteratedDualVec n := fun t ↦ A + t • AStar
    let q : ℝ → IteratedDualReal n := fun t ↦ 1 + (t ^ 2) • iteratedInner n AStar AStar
    have hq_eq : ∀ t : ℝ, iteratedInner n (U t) (U t) = q t := fun t ↦ by
      have hexp : iteratedInner n (U t) (U t) =
          iteratedInner n A A + (2 * t) • iteratedInner n A AStar +
            (t ^ 2) • iteratedInner n AStar AStar := by
        simp only [iteratedInner_def, U, dotProduct, Fin.sum_univ_three, Pi.add_apply,
          Pi.smul_apply]
        simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]; ring
      rw [hexp, hA.2, horth, smul_zero, add_zero]
    have hq_pos : ∀ t : ℝ, 0 < iteratedRealPart n (q t) := fun t ↦ by
      simp only [q, map_add, map_one, iteratedRealPart_smul_real, iteratedRealPart_iteratedInner,
        real_inner_self_eq_norm_sq]; positivity
    have hq_cd : ContDiff ℝ ∞ q := contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)
    have hq0 : q 0 = 1 := by simp [q]
    have hqd0 : deriv q 0 = 0 :=
      ((((hasDerivAt_pow 2 (0 : ℝ)).smul_const (iteratedInner n AStar AStar)).const_add
        1).congr_deriv (by simp)).deriv
    let s : ℝ → IteratedDualReal n := fun t ↦ iteratedInvSqrt n (q t)
    have hs_cd : ContDiff ℝ ∞ s := contDiff_iteratedInvSqrt_comp n hq_cd hq_pos
    have hs0 : s 0 = 1 := by simp [s, hq0]
    have hsd : HasDerivAt s 0 0 :=
      (hs_cd.differentiable (by simp)).differentiableAt.hasDerivAt.congr_deriv
        (deriv_iteratedInvSqrt_comp_eq_zero n hq_cd hq_pos hq0 hqd0)
    let Γ : ℝ → IteratedDualVec n := fun t i ↦ s t * U t i
    have hU_cd : ContDiff ℝ ∞ U := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hΓ_cd : ContDiff ℝ ∞ Γ := contDiff_pi.mpr fun i ↦
      hs_cd.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ IteratedDualReal n)
        i).contDiff.comp hU_cd)
    have hΓ_mem : ∀ t : ℝ, IsUnitIteratedDualVec n (Γ t) := fun t ↦ by
      have hinner : iteratedInner n (Γ t) (Γ t) = 1 := by
        have hmul : iteratedInner n (Γ t) (Γ t) = s t ^ 2 * iteratedInner n (U t) (U t) := by
          simp only [iteratedInner_def, Γ, dotProduct, Fin.sum_univ_three]; ring
        rw [hmul, hq_eq t]; exact sq_iteratedInvSqrt_mul n (hq_pos t)
      have hnorm_sq : ‖iteratedBaseVec n (Γ t)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, ← iteratedRealPart_iteratedInner, hinner, map_one]
      exact ⟨by nlinarith [norm_nonneg (iteratedBaseVec n (Γ t))], hinner⟩
    have hΓ_deriv : HasDerivAt Γ AStar 0 := hasDerivAt_pi.mpr fun i ↦ by
      have hUi : HasDerivAt (fun t ↦ U t i) (AStar i) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (AStar i)).const_add (A i)).congr_deriv (one_smul ℝ _)
      exact (hsd.mul hUi).congr_deriv (by simp [U, hs0])
    exact ⟨Γ, hΓ_cd, hΓ_mem, funext fun i ↦ by simp [Γ, U, hs0], hΓ_deriv.deriv⟩

/-- **Step extrinsic tangent bundle isomorphism (`𝕊²_{𝔻_{n + 1}} ≃ T𝕊²_{𝔻_n}`).** -/
def unitIteratedDualSphereStepEquiv (n : ℕ) :
    UnitIteratedDualSphere (n + 1) ≃ ExtrinsicTangentBundle (unitIteratedDualSphereSet n) where
  toFun A := ⟨(iteratedDualVecFst n A.1, iteratedDualVecSnd n A.1), by
    rw [extrinsicTangentSet_unitIteratedDualSphereSet]
    exact isUnitIteratedDualVec_succ_iff.mp A.2⟩
  invFun p := ⟨mkIteratedDualVec n p.1.1 p.1.2, by
    let q : IteratedDualVec n × IteratedDualVec n := p.1
    have hq : q ∈ extrinsicTangentSet (unitIteratedDualSphereSet n) := p.2
    rw [extrinsicTangentSet_unitIteratedDualSphereSet] at hq
    exact isUnitIteratedDualVec_succ_iff.mpr hq⟩
  left_inv A := Subtype.ext (mkIteratedDualVec_fst_snd n A.1)
  right_inv _ := rfl

@[simp, grind =] theorem unitIteratedDualSphereStepEquiv_fst (n : ℕ)
    (A : UnitIteratedDualSphere (n + 1)) :
    (unitIteratedDualSphereStepEquiv n A).1.1 = iteratedDualVecFst n A.1 := by rfl
@[simp, grind =] theorem unitIteratedDualSphereStepEquiv_snd (n : ℕ)
    (A : UnitIteratedDualSphere (n + 1)) :
    (unitIteratedDualSphereStepEquiv n A).1.2 = iteratedDualVecSnd n A.1 := by rfl
@[simp, grind =] theorem unitIteratedDualSphereStepEquiv_symm_val (n : ℕ)
    (p : ExtrinsicTangentBundle (unitIteratedDualSphereSet n)) :
    ((unitIteratedDualSphereStepEquiv n).symm p : IteratedDualVec (n + 1)) =
      mkIteratedDualVec n p.1.1 p.1.2 := by rfl

private lemma dotProduct_self_of_mem_unitIteratedDualSphereSet (n : ℕ) (A : IteratedDualVec n)
    (hA : A ∈ unitIteratedDualSphereSet n) : A ⬝ᵥ A = 1 :=
  iteratedInner_def n A A ▸ ((isUnitIteratedDualVec_def n A).mp
    (mem_unitIteratedDualSphereSet_iff.mp hA)).2

/-- **Order-`n` E. Study Map (`OrientedLineOver (IteratedDualReal n) 𝕊²_{𝔻_n} ≃ 𝕊²_{𝔻_{n + 1}}`).**
Oriented lines over `IteratedDualReal n` with direction in `unitIteratedDualSphereSet n` correspond
bijectively to points of `UnitIteratedDualSphere (n + 1)`. -/
def iteratedStudyMapEquiv (n : ℕ) :
    OrientedLineOver (IteratedDualReal n) (unitIteratedDualSphereSet n) ≃
      UnitIteratedDualSphere (n + 1) :=
  (orientedLineOverEquiv (S := unitIteratedDualSphereSet n)
    (dotProduct_self_of_mem_unitIteratedDualSphereSet n)).trans
    { toFun := fun q ↦ ⟨mkIteratedDualVec n q.1.1 q.1.2, by
        rw [mem_unitIteratedDualSphereSet_iff, isUnitIteratedDualVec_succ_iff,
          iteratedDualVecFst_mkIteratedDualVec, iteratedDualVecSnd_mkIteratedDualVec,
          iteratedInner_def]; exact ⟨q.2.1, q.2.2⟩⟩
      invFun := fun A ↦ ⟨(iteratedDualVecFst n A.1, iteratedDualVecSnd n A.1), by
        obtain ⟨h1, h2⟩ := isUnitIteratedDualVec_succ_iff.mp A.2
        change iteratedDualVecFst n A.1 ∈ unitIteratedDualSphereSet n ∧
          iteratedDualVecFst n A.1 ⬝ᵥ iteratedDualVecSnd n A.1 = 0
        rw [mem_unitIteratedDualSphereSet_iff, ← iteratedInner_def]; exact ⟨h1, h2⟩⟩
      left_inv := fun q ↦ Subtype.ext
        (Prod.ext (iteratedDualVecFst_mkIteratedDualVec n q.1.1 q.1.2)
          (iteratedDualVecSnd_mkIteratedDualVec n q.1.1 q.1.2))
      right_inv := fun A ↦ Subtype.ext (mkIteratedDualVec_fst_snd n A.1) }
@[simp, grind =] theorem iteratedStudyMapEquiv_val (n : ℕ)
    (L : OrientedLineOver (IteratedDualReal n) (unitIteratedDualSphereSet n)) :
    (iteratedStudyMapEquiv n L : IteratedDualVec (n + 1)) =
      mkIteratedDualVec n L.dir L.moment := by simp [iteratedStudyMapEquiv]
@[simp, grind =] theorem iteratedStudyMapEquiv_symm_dir (n : ℕ)
    (A : UnitIteratedDualSphere (n + 1)) :
    ((iteratedStudyMapEquiv n).symm A).dir = iteratedDualVecFst n A.1 := by
  simp [iteratedStudyMapEquiv]
@[simp, grind =] theorem iteratedStudyMapEquiv_symm_carrier (n : ℕ)
    (A : UnitIteratedDualSphere (n + 1)) : ((iteratedStudyMapEquiv n).symm A).carrier =
      {Q : IteratedDualVec n | ∃ U : IteratedDualReal n,
        Q = (iteratedDualVecFst n A.1 ⨯₃ iteratedDualVecSnd n A.1) +
          U • iteratedDualVecFst n A.1} := by simp [iteratedStudyMapEquiv]

/-! #### Intrinsic Mathlib `IteratedTangentBundle` isomorphism `𝕊²_{𝔻_n} ≃ T^n 𝕊²` -/

/-- Canonical smooth diffeomorphism `TangentBundle 𝓘(ℝ, F) F ≃ₘ F × F` for any normed space `F`. -/
def tangentBundleNormedDiffeomorph (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TangentBundle 𝓘(ℝ, F) F ≃ₘ⟮𝓘(ℝ, F).tangent, 𝓘(ℝ, F × F)⟯ F × F where
  toFun p := (p.proj, NormedSpace.fromTangentSpace p.proj p.2)
  invFun q := TotalSpace.mk' F q.1 ((NormedSpace.fromTangentSpace q.1).symm q.2)
  left_inv p :=
    TotalSpace.ext rfl (heq_of_eq ((NormedSpace.fromTangentSpace p.proj).symm_apply_apply _))
  right_inv q := Prod.ext rfl ((NormedSpace.fromTangentSpace q.1).apply_symm_apply _)
  contMDiff_toFun := (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, F) : F → Type _)).prodMk_space
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F))
  contMDiff_invFun q₀ := Bundle.contMDiffAt_totalSpace_iff.mpr
    ⟨((ContinuousLinearMap.fst ℝ F F).contDiff (n := ∞)).contMDiff.contMDiffAt, by
      have hsnd :=
        ((ContinuousLinearMap.snd ℝ F F).contDiff (n := ∞)).contMDiff.contMDiffAt (x := q₀)
      refine hsnd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
      change (trivializationAt F (TangentSpace 𝓘(ℝ, F)) q₀.1
        (TotalSpace.mk' F q.1 ((NormedSpace.fromTangentSpace q.1).symm q.2))).2 = q.2
      rw [trivializationAt_model_space_apply]
      exact NormedSpace.fromTangentSpace_symm_apply q.1 q.2⟩
@[simp] theorem tangentBundleNormedDiffeomorph_apply (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (p : TangentBundle 𝓘(ℝ, F) F) :
    tangentBundleNormedDiffeomorph F p = (p.proj, NormedSpace.fromTangentSpace p.proj p.2) := by rfl
/-- Evaluation of `tangentBundleNormedDiffeomorph F` on `curveVelocityLift 𝓘(ℝ, F) γ t`. -/
theorem tangentBundleNormedDiffeomorph_curveVelocityLift (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (γ : ℝ → F) (t : ℝ) :
    tangentBundleNormedDiffeomorph F (curveVelocityLift 𝓘(ℝ, F) γ t) = (γ t, deriv γ t) := by
  rw [tangentBundleNormedDiffeomorph_apply, curveVelocityLift_proj, curveVelocityLift_snd,
    NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv]

/-- Recursive smooth diffeomorphism `IteratedTangentBundle n 𝓘(ℝ, F) F ≃ₘ IteratedModelVec n F`. -/
def iteratedTangentNormedDiffeomorph (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ n : ℕ, IteratedTangentBundle n 𝓘(ℝ, F) F ≃ₘ⟮iteratedModel n 𝓘(ℝ, F),
      𝓘(ℝ, IteratedModelVec n F)⟯ IteratedModelVec n F
  | 0 => Diffeomorph.refl 𝓘(ℝ, F) F ∞
  | n + 1 => (iteratedTangentNormedDiffeomorph F n).tangent.trans
      (tangentBundleNormedDiffeomorph (IteratedModelVec n F))
private lemma fst_iteratedTangentNormedDiffeomorph_succ (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ)
    (w : TangentBundle (iteratedModel n 𝓘(ℝ, F)) (IteratedTangentBundle n 𝓘(ℝ, F) F)) :
    (iteratedTangentNormedDiffeomorph F (n + 1) w : IteratedModelVec n F × IteratedModelVec n F).1 =
      iteratedTangentNormedDiffeomorph F n w.proj := by
  change (tangentBundleNormedDiffeomorph _ ((iteratedTangentNormedDiffeomorph F n).tangent w)).1 = _
  rw [Diffeomorph.coe_tangent, tangentBundleNormedDiffeomorph_apply]; rfl
private lemma iteratedTangentNormedDiffeomorph_one_apply (w : TangentBundle 𝓘(ℝ, ℝ³) ℝ³) :
    (iteratedTangentNormedDiffeomorph ℝ³ 1 w : IteratedModelVec 0 ℝ³ × IteratedModelVec 0 ℝ³) =
      (w.proj, NormedSpace.fromTangentSpace w.proj w.2) := by
  change tangentBundleNormedDiffeomorph ℝ³ ((Diffeomorph.refl 𝓘(ℝ, ℝ³) ℝ³ ∞).tangent w) = _
  rw [Diffeomorph.coe_tangent, Diffeomorph.coe_refl, tangentMap_id, id_eq,
    tangentBundleNormedDiffeomorph_apply]

private def euc3CLEFin3 : ℝ³ ≃L[ℝ] (Fin 3 → ℝ) :=
  { WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ) with
    continuous_toFun := PiLp.continuous_ofLp 2 _, continuous_invFun := PiLp.continuous_toLp 2 _ }
private def iteratedDualVecStepCLE (n : ℕ) :
    IteratedDualVec (n + 1) ≃L[ℝ] IteratedDualVec n × IteratedDualVec n where
  toFun A := (iteratedDualVecFst n A, iteratedDualVecSnd n A)
  invFun p := mkIteratedDualVec n p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := mkIteratedDualVec_fst_snd n
  right_inv _ := rfl
  continuous_toFun :=
    let R := IteratedDualReal n
    (continuous_pi fun i ↦
      (TrivSqZeroExt.continuous_fst (R := R) (M := R)).comp (continuous_apply i)).prodMk
      (continuous_pi fun i ↦
        (TrivSqZeroExt.continuous_snd (R := R) (M := R)).comp (continuous_apply i))
  continuous_invFun := by
    let R := IteratedDualReal n
    change Continuous fun p : IteratedDualVec n × IteratedDualVec n ↦ mkIteratedDualVec n p.1 p.2
    rw [show (fun p : IteratedDualVec n × IteratedDualVec n ↦ mkIteratedDualVec n p.1 p.2) =
      fun p i ↦ (TrivSqZeroExt.inl (p.1 i) : IteratedDualReal (n + 1)) + TrivSqZeroExt.inr (p.2 i)
      from funext fun p ↦ funext fun i ↦
        iteratedDualReal_succ_ext (add_zero (p.1 i)).symm (zero_add (p.2 i)).symm]
    exact continuous_pi fun i ↦
      ((TrivSqZeroExt.continuous_inl (R := R) (M := R)).comp
        ((continuous_apply i).comp _root_.continuous_fst)).add
        ((TrivSqZeroExt.continuous_inr (R := R) (M := R)).comp
          ((continuous_apply i).comp _root_.continuous_snd))

/-- Continuous `ℝ`-linear equivalence `IteratedModelVec n ℝ³ ≃L[ℝ] IteratedDualVec n`. -/
def iteratedModelVecEquivIteratedDualVec :
    ∀ n : ℕ, IteratedModelVec n ℝ³ ≃L[ℝ] IteratedDualVec n
  | 0 => euc3CLEFin3
  | n + 1 => ((iteratedModelVecEquivIteratedDualVec n).prodCongr
      (iteratedModelVecEquivIteratedDualVec n)).trans (iteratedDualVecStepCLE n).symm
/-- Evaluation of `iteratedModelVecEquivIteratedDualVec 0` as `WithLp.ofLp`. -/
theorem iteratedModelVecEquivIteratedDualVec_zero (x : ℝ³) :
    iteratedModelVecEquivIteratedDualVec 0 x = ofLp x := by rfl
/-- Recursive evaluation of `iteratedModelVecEquivIteratedDualVec (n + 1)` on pairs. -/
theorem iteratedModelVecEquivIteratedDualVec_succ (n : ℕ)
    (p : IteratedModelVec n ℝ³ × IteratedModelVec n ℝ³) :
    iteratedModelVecEquivIteratedDualVec (n + 1) p =
      mkIteratedDualVec n (iteratedModelVecEquivIteratedDualVec n p.1)
        (iteratedModelVecEquivIteratedDualVec n p.2) := by rfl

private def iteratedModelBaseCLM : ∀ n : ℕ, IteratedModelVec n ℝ³ →L[ℝ] ℝ³
  | 0 => ContinuousLinearMap.id ℝ ℝ³
  | n + 1 => (iteratedModelBaseCLM n).comp
      (ContinuousLinearMap.fst ℝ (IteratedModelVec n ℝ³) (IteratedModelVec n ℝ³))
private lemma iteratedModelBaseCLM_eq_iteratedBaseVec :
    ∀ (n : ℕ) (w : IteratedModelVec n ℝ³),
      iteratedModelBaseCLM n w = iteratedBaseVec n (iteratedModelVecEquivIteratedDualVec n w)
  | 0, _ => rfl
  | n + 1, w => iteratedModelBaseCLM_eq_iteratedBaseVec n w.1
private def nonzeroSphereOpen : Opens ℝ³ := ⟨{y : ℝ³ | y ≠ 0}, isOpen_ne⟩
private def nonzeroOpenModel (n : ℕ) : Opens (IteratedModelVec n ℝ³) :=
  ⟨{w | iteratedModelBaseCLM n w ≠ 0}, isOpen_ne.preimage (iteratedModelBaseCLM n).continuous⟩
private def nonzeroSphereOpenDiffeomorphZero :
    nonzeroSphereOpen ≃ₘ⟮𝓘(ℝ, ℝ³), 𝓘(ℝ, IteratedModelVec 0 ℝ³)⟯ nonzeroOpenModel 0 where
  toFun y := ⟨y.1, y.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    let fL : ℝ³ →L[ℝ] IteratedModelVec 0 ℝ³ := ContinuousLinearMap.id ℝ ℝ³
    rw [← ContMDiff.subtypeVal_comp_iff (nonzeroOpenModel 0)]
    exact fL.contDiff.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    let gL : IteratedModelVec 0 ℝ³ →L[ℝ] ℝ³ := ContinuousLinearMap.id ℝ ℝ³
    rw [← ContMDiff.subtypeVal_comp_iff nonzeroSphereOpen]
    exact gL.contDiff.contMDiff.comp contMDiff_subtype_val
private def openProdDiffeomorph (n : ℕ) :
    let En := IteratedModelVec n ℝ³
    (nonzeroOpenModel n × En) ≃ₘ⟮𝓘(ℝ, En).prod 𝓘(ℝ, En),
      𝓘(ℝ, IteratedModelVec (n + 1) ℝ³)⟯ nonzeroOpenModel (n + 1) :=
  let En := IteratedModelVec n ℝ³
  let En1 := IteratedModelVec (n + 1) ℝ³
  { toFun := fun q ↦ ⟨(q.1.1, q.2), q.1.2⟩
    invFun := fun p ↦ (⟨p.1.1, p.2⟩, p.1.2)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    contMDiff_toFun := by
      let pairL : En × En →L[ℝ] En1 := ContinuousLinearMap.id ℝ (En × En)
      rw [← ContMDiff.subtypeVal_comp_iff (nonzeroOpenModel (n + 1))]
      exact pairL.contDiff.contMDiff.comp ((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
        contMDiff_snd)
    contMDiff_invFun := by
      let fstL : En1 →L[ℝ] En := ContinuousLinearMap.fst ℝ En En
      let sndL : En1 →L[ℝ] En := ContinuousLinearMap.snd ℝ En En
      refine ContMDiff.prodMk ?_ (sndL.contDiff.contMDiff.comp contMDiff_subtype_val)
      rw [← ContMDiff.subtypeVal_comp_iff (nonzeroOpenModel n)]
      exact fstL.contDiff.contMDiff.comp contMDiff_subtype_val }
private def iteratedTangentOpenDiffeomorph :
    ∀ n : ℕ, IteratedTangentBundle n 𝓘(ℝ, ℝ³) nonzeroSphereOpen ≃ₘ⟮
      iteratedModel n 𝓘(ℝ, ℝ³), 𝓘(ℝ, IteratedModelVec n ℝ³)⟯ nonzeroOpenModel n
  | 0 => nonzeroSphereOpenDiffeomorphZero
  | n + 1 => ((iteratedTangentOpenDiffeomorph n).tangent.trans
      (tangentBundleOpenTrivialization (0 : IteratedModelVec n ℝ³) (Set.subset_univ _))).trans
      (openProdDiffeomorph n)

private lemma coe_iteratedTangentOpenDiffeomorph :
    ∀ (n : ℕ) (z : IteratedTangentBundle n 𝓘(ℝ, ℝ³) nonzeroSphereOpen),
      ((iteratedTangentOpenDiffeomorph n z : nonzeroOpenModel n) : IteratedModelVec n ℝ³) =
        iteratedTangentNormedDiffeomorph ℝ³ n
          (iteratedTangentMap n 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) (Subtype.val : nonzeroSphereOpen → ℝ³) z)
  | 0, _ => rfl
  | n + 1, z => by
    let En := IteratedModelVec n ℝ³
    let dn := iteratedTangentOpenDiffeomorph n
    let en := iteratedTangentNormedDiffeomorph ℝ³ n
    let Dnι := iteratedTangentMap n 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) (Subtype.val : nonzeroSphereOpen → ℝ³)
    let z' : TangentBundle (iteratedModel n 𝓘(ℝ, ℝ³))
      (IteratedTangentBundle n 𝓘(ℝ, ℝ³) nonzeroSphereOpen) := z
    have ih_fun : (Subtype.val : nonzeroOpenModel n → En) ∘ dn = en ∘ Dnι :=
      funext (coe_iteratedTangentOpenDiffeomorph n)
    have hDnι_cmd : ContMDiff (iteratedModel n 𝓘(ℝ, ℝ³)) (iteratedModel n 𝓘(ℝ, ℝ³)) ∞ Dnι :=
      (contMDiff_subtype_val (n := ∞)).iteratedTangentMap (by simp)
    let p : TangentBundle 𝓘(ℝ, En) (nonzeroOpenModel n) := dn.tangent z'
    have hlhs : ((iteratedTangentOpenDiffeomorph (n + 1) z : nonzeroOpenModel (n + 1)) :
        IteratedModelVec (n + 1) ℝ³) = tangentBundleNormedDiffeomorph En
          (tangentMap 𝓘(ℝ, En) 𝓘(ℝ, En) (Subtype.val : nonzeroOpenModel n → En) p) := by
      change ((p.proj : En), (trivializationAt En (TangentSpace 𝓘(ℝ, En)) (0 : En)
        ⟨(p.proj : En), tangentSpaceOpenEquiv p.proj p.2⟩).2) = _
      rw [tangentMap_subtype_val, trivializationAt_model_space_apply]; rfl
    have harg : tangentMap 𝓘(ℝ, En) 𝓘(ℝ, En) (Subtype.val : nonzeroOpenModel n → En) p =
        en.tangent (tangentMap (iteratedModel n 𝓘(ℝ, ℝ³)) (iteratedModel n 𝓘(ℝ, ℝ³)) Dnι z') :=
      calc tangentMap 𝓘(ℝ, En) 𝓘(ℝ, En) (Subtype.val : nonzeroOpenModel n → En) (dn.tangent z')
          = tangentMap (iteratedModel n 𝓘(ℝ, ℝ³)) 𝓘(ℝ, En)
              ((Subtype.val : nonzeroOpenModel n → En) ∘ dn) z' := by
            rw [Diffeomorph.coe_tangent]
            exact (tangentMap_comp_at z' ((contMDiff_subtype_val (n := ∞)).mdifferentiable
              (by simp) _) (dn.contMDiff.mdifferentiable (by simp) _)).symm
        _ = tangentMap (iteratedModel n 𝓘(ℝ, ℝ³)) 𝓘(ℝ, En) (en ∘ Dnι) z' := by rw [ih_fun]
        _ = en.tangent (tangentMap (iteratedModel n 𝓘(ℝ, ℝ³))
              (iteratedModel n 𝓘(ℝ, ℝ³)) Dnι z') := by
            rw [Diffeomorph.coe_tangent]
            exact tangentMap_comp_at z' (en.contMDiff.mdifferentiable (by simp) _)
              (hDnι_cmd.mdifferentiable (by simp) _)
    rw [hlhs, harg]; rfl

private def intrinsicIteratedToDualVec (n : ℕ)
    (Z : IteratedTangentBundle n (𝓡 2) 𝕊²) : IteratedDualVec n :=
  iteratedModelVecEquivIteratedDualVec n (iteratedTangentNormedDiffeomorph ℝ³ n
    (iteratedTangentMap n (𝓡 2) 𝓘(ℝ, ℝ³) (Subtype.val : 𝕊² → ℝ³) Z))
private lemma iteratedDualVecFst_intrinsicIteratedToDualVec_succ (n : ℕ)
    (Z : IteratedTangentBundle (n + 1) (𝓡 2) 𝕊²) :
    iteratedDualVecFst n (intrinsicIteratedToDualVec (n + 1) Z) =
      intrinsicIteratedToDualVec n (iteratedTangentProj (I := 𝓡 2) (M := 𝕊²) n Z) := by
  let w : TangentBundle (iteratedModel n 𝓘(ℝ, ℝ³)) (IteratedTangentBundle n 𝓘(ℝ, ℝ³) ℝ³) :=
    iteratedTangentMap (n + 1) (𝓡 2) 𝓘(ℝ, ℝ³) (Subtype.val : 𝕊² → ℝ³) Z
  let q : IteratedModelVec n ℝ³ × IteratedModelVec n ℝ³ :=
    iteratedTangentNormedDiffeomorph ℝ³ (n + 1) w
  have h1 : iteratedDualVecFst n (intrinsicIteratedToDualVec (n + 1) Z) =
      iteratedModelVecEquivIteratedDualVec n q.1 := by
    change iteratedDualVecFst n (iteratedModelVecEquivIteratedDualVec (n + 1) q) = _
    rw [iteratedModelVecEquivIteratedDualVec_succ, iteratedDualVecFst_mkIteratedDualVec]
  rw [h1, fst_iteratedTangentNormedDiffeomorph_succ ℝ³ n w]; rfl
private lemma contMDiff_intrinsicIteratedToDualVec (n : ℕ) :
    ContMDiff (iteratedModel n (𝓡 2)) 𝓘(ℝ, IteratedDualVec n) ∞ (intrinsicIteratedToDualVec n) :=
  (iteratedModelVecEquivIteratedDualVec n).contDiff.contMDiff.comp
    ((iteratedTangentNormedDiffeomorph ℝ³ n).contMDiff.comp
      ((contMDiff_coe_sphere (m := ∞) (n := 2)).iteratedTangentMap (by simp)))

private lemma intrinsicIteratedToDualVec_curveVelocityLift (n : ℕ)
    {γ : ℝ → IteratedTangentBundle n (𝓡 2) 𝕊²}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (iteratedModel n (𝓡 2)) γ 0) :
    intrinsicIteratedToDualVec (n + 1)
        (curveVelocityLift (iteratedModel n (𝓡 2)) γ 0 :
          TangentBundle (iteratedModel n (𝓡 2)) (IteratedTangentBundle n (𝓡 2) 𝕊²)) =
      mkIteratedDualVec n (intrinsicIteratedToDualVec n (γ 0))
        (deriv (intrinsicIteratedToDualVec n ∘ γ) 0) := by
  let Dnι := iteratedTangentMap n (𝓡 2) 𝓘(ℝ, ℝ³) (Subtype.val : 𝕊² → ℝ³)
  let en := iteratedTangentNormedDiffeomorph ℝ³ n
  let cle := iteratedModelVecEquivIteratedDualVec n
  let Z₀ : TangentBundle (iteratedModel n (𝓡 2)) (IteratedTangentBundle n (𝓡 2) 𝕊²) :=
    curveVelocityLift (iteratedModel n (𝓡 2)) γ 0
  have hDnι_cmd : ContMDiff (iteratedModel n (𝓡 2)) (iteratedModel n 𝓘(ℝ, ℝ³)) ∞ Dnι :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).iteratedTangentMap (by simp)
  have hDnι_md : MDifferentiableAt (iteratedModel n (𝓡 2)) (iteratedModel n 𝓘(ℝ, ℝ³)) Dnι (γ 0) :=
    (hDnι_cmd.mdifferentiable (by simp)) (γ 0)
  have hc_diff : DifferentiableAt ℝ (en ∘ Dnι ∘ γ) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((en.contMDiff.mdifferentiable (by simp)) (Dnι (γ 0))).comp 0 (hDnι_md.comp 0 hγ))
  have hcle_deriv : deriv (cle ∘ en ∘ Dnι ∘ γ) 0 = cle (deriv (en ∘ Dnι ∘ γ) 0) :=
    (cle.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hc_diff.hasDerivAt).deriv
  change iteratedModelVecEquivIteratedDualVec (n + 1)
    (tangentBundleNormedDiffeomorph _ (en.tangent
      (tangentMap (iteratedModel n (𝓡 2)) (iteratedModel n 𝓘(ℝ, ℝ³)) Dnι Z₀))) = _
  rw [tangentMap_curveVelocityLift hDnι_md hγ, en.tangent_curveVelocityLift,
    tangentBundleNormedDiffeomorph_curveVelocityLift, iteratedModelVecEquivIteratedDualVec_succ,
    ← hcle_deriv]; rfl

private lemma intrinsicIteratedToDualVec_mem :
    ∀ (n : ℕ) (Z : IteratedTangentBundle n (𝓡 2) 𝕊²),
      intrinsicIteratedToDualVec n Z ∈ unitIteratedDualSphereSet n
  | 0, x => by
    let x' : 𝕊² := x
    have hx : ‖(x' : ℝ³)‖ = 1 := mem_sphere_zero_iff_norm.mp x'.2
    have hdot : ⟪(x' : ℝ³), (x' : ℝ³)⟫ = ofLp (x' : ℝ³) ⬝ᵥ ofLp (x' : ℝ³) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact ⟨hx, by change ofLp (x' : ℝ³) ⬝ᵥ ofLp (x' : ℝ³) = (1 : ℝ); rw [← hdot,
      real_inner_self_eq_norm_sq, hx, one_pow]⟩
  | n + 1, Z => by
    let Z' : TangentBundle (iteratedModel n (𝓡 2)) (IteratedTangentBundle n (𝓡 2) 𝕊²) := Z
    obtain ⟨γ, hγ0, hγ_cmd, hγ_vel⟩ := exists_contMDiffAt_curveVelocity_eq
      (I := iteratedModel n (𝓡 2)) (M := IteratedTangentBundle n (𝓡 2) 𝕊²)
      (n := ∞) (by simp) Z'.proj Z'.2 (0 : ℝ)
    let Z₀ : TangentBundle (iteratedModel n (𝓡 2)) (IteratedTangentBundle n (𝓡 2) 𝕊²) :=
      curveVelocityLift (iteratedModel n (𝓡 2)) γ 0
    have hZ₀ : Z₀ = Z' := TotalSpace.ext (by rw [curveVelocityLift_proj, hγ0])
      (by rw [curveVelocityLift_snd]; exact heq_of_eq hγ_vel)
    have hZ : (Z₀ : IteratedTangentBundle (n + 1) (𝓡 2) 𝕊²) = Z := hZ₀
    rw [← hZ, intrinsicIteratedToDualVec_curveVelocityLift n (hγ_cmd.mdifferentiableAt (by simp)),
      mem_unitIteratedDualSphereSet_iff, isUnitIteratedDualVec_succ_iff,
      iteratedDualVecFst_mkIteratedDualVec, iteratedDualVecSnd_mkIteratedDualVec]
    have hΓ_diff : DifferentiableAt ℝ (intrinsicIteratedToDualVec n ∘ γ) 0 :=
      mdifferentiableAt_iff_differentiableAt.mp
        (((contMDiff_intrinsicIteratedToDualVec n).contMDiffAt.comp 0 hγ_cmd).mdifferentiableAt
          (by simp))
    exact ⟨intrinsicIteratedToDualVec_mem n (γ 0),
      iteratedInner_deriv_eq_zero_of_const_one n hΓ_diff fun t ↦
        (intrinsicIteratedToDualVec_mem n (γ t)).2⟩

private def sphereIntoNonzeroOpen : 𝕊² → nonzeroSphereOpen :=
  fun x ↦ ⟨x.1, ne_zero_of_mem_unit_sphere x⟩
private lemma contMDiff_sphereIntoNonzeroOpen : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ³) ∞ sphereIntoNonzeroOpen :=
  (ContMDiff.subtypeVal_comp_iff nonzeroSphereOpen sphereIntoNonzeroOpen).mp
    (contMDiff_coe_sphere (m := ∞) (n := 2))
private def radialRetract : nonzeroSphereOpen → 𝕊² :=
  Set.codRestrict (fun y : nonzeroSphereOpen ↦ ‖(y : ℝ³)‖⁻¹ • (y : ℝ³)) 𝕊² fun y ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]
private lemma contMDiff_radialRetract : ContMDiff 𝓘(ℝ, ℝ³) (𝓡 2) ∞ radialRetract := by
  have hg_on : ContDiffOn ℝ ∞ (fun y : ℝ³ ↦ ‖y‖⁻¹ • y) {y : ℝ³ | y ≠ 0} :=
    ((contDiffOn_id.norm ℝ fun _ hy ↦ hy).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul contDiffOn_id
  exact (hg_on.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ y.2).codRestrict_sphere _
private lemma radialRetract_comp_sphereIntoNonzeroOpen :
    radialRetract ∘ sphereIntoNonzeroOpen = id := by
  funext x; apply Subtype.ext; change ‖(x : ℝ³)‖⁻¹ • (x : ℝ³) = (x : ℝ³)
  rw [mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]
private def iteratedRadialRetractModel (n : ℕ) :
    nonzeroOpenModel n → IteratedTangentBundle n (𝓡 2) 𝕊² :=
  iteratedTangentMap n 𝓘(ℝ, ℝ³) (𝓡 2) radialRetract ∘ (iteratedTangentOpenDiffeomorph n).symm
private lemma contMDiff_iteratedRadialRetractModel (n : ℕ) :
    ContMDiff 𝓘(ℝ, IteratedModelVec n ℝ³) (iteratedModel n (𝓡 2)) ∞
      (iteratedRadialRetractModel n) :=
  (contMDiff_radialRetract.iteratedTangentMap (by simp)).comp
    (iteratedTangentOpenDiffeomorph n).symm.contMDiff
private lemma symm_mem_nonzeroOpenModel_of_unit (n : ℕ) {A : IteratedDualVec n}
    (hA : IsUnitIteratedDualVec n A) :
    (iteratedModelVecEquivIteratedDualVec n).symm A ∈ nonzeroOpenModel n := by
  change iteratedModelBaseCLM n ((iteratedModelVecEquivIteratedDualVec n).symm A) ≠ 0
  rw [iteratedModelBaseCLM_eq_iteratedBaseVec, ContinuousLinearEquiv.apply_symm_apply]
  exact norm_ne_zero_iff.mp (by rw [hA.1]; exact one_ne_zero)

private lemma iteratedRadialRetractModel_left_inv (n : ℕ)
    (Z : IteratedTangentBundle n (𝓡 2) 𝕊²) :
    iteratedRadialRetractModel n
        ⟨(iteratedModelVecEquivIteratedDualVec n).symm (intrinsicIteratedToDualVec n Z),
          symm_mem_nonzeroOpenModel_of_unit n (intrinsicIteratedToDualVec_mem n Z)⟩ = Z := by
  have hcomp_ι : iteratedTangentMap n (𝓡 2) 𝓘(ℝ, ℝ³) (Subtype.val : 𝕊² → ℝ³) =
      iteratedTangentMap n 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) (Subtype.val : nonzeroSphereOpen → ℝ³) ∘
        iteratedTangentMap n (𝓡 2) 𝓘(ℝ, ℝ³) sphereIntoNonzeroOpen :=
    iteratedTangentMap_comp ((contMDiff_subtype_val (n := ∞)).of_le (by simp))
      (contMDiff_sphereIntoNonzeroOpen.of_le (by simp))
  have hsub : (⟨(iteratedModelVecEquivIteratedDualVec n).symm (intrinsicIteratedToDualVec n Z),
      symm_mem_nonzeroOpenModel_of_unit n (intrinsicIteratedToDualVec_mem n Z)⟩ :
        nonzeroOpenModel n) =
      iteratedTangentOpenDiffeomorph n
        (iteratedTangentMap n (𝓡 2) 𝓘(ℝ, ℝ³) sphereIntoNonzeroOpen Z) := by
    apply Subtype.ext
    change (iteratedModelVecEquivIteratedDualVec n).symm (intrinsicIteratedToDualVec n Z) = _
    rw [coe_iteratedTangentOpenDiffeomorph, intrinsicIteratedToDualVec,
      ContinuousLinearEquiv.symm_apply_apply, hcomp_ι, Function.comp_apply]
  rw [hsub, iteratedRadialRetractModel, Function.comp_apply, Diffeomorph.symm_apply_apply]
  have hcomp_ρ := congrFun (iteratedTangentMap_comp (p := n)
    (contMDiff_radialRetract.of_le (by simp))
    (contMDiff_sphereIntoNonzeroOpen.of_le (by simp))) Z
  rw [radialRetract_comp_sphereIntoNonzeroOpen, iteratedTangentMap_id] at hcomp_ρ
  exact hcomp_ρ.symm

private lemma iteratedRadialRetractModel_right_inv :
    ∀ (n : ℕ) {A : IteratedDualVec n} (hA : IsUnitIteratedDualVec n A),
      intrinsicIteratedToDualVec n
        (iteratedRadialRetractModel n
          ⟨(iteratedModelVecEquivIteratedDualVec n).symm A,
            symm_mem_nonzeroOpenModel_of_unit n hA⟩) = A
  | 0, A, hA => by
    let x : 𝕊² := ⟨toLp 2 A, mem_sphere_zero_iff_norm.mpr hA.1⟩
    have hx : intrinsicIteratedToDualVec 0 x = A := rfl
    simpa only [hx] using congrArg (intrinsicIteratedToDualVec 0)
      (iteratedRadialRetractModel_left_inv 0 x)
  | n + 1, A, hA => by
    have hpair : (iteratedDualVecFst n A, iteratedDualVecSnd n A) ∈
        extrinsicTangentSet (unitIteratedDualSphereSet n) := by
      rw [extrinsicTangentSet_unitIteratedDualSphereSet]; exact isUnitIteratedDualVec_succ_iff.mp hA
    obtain ⟨_, Γ, hΓ_cd, hΓ_mem, hΓ0, hΓd⟩ := hpair
    let wCurve : ℝ → nonzeroOpenModel n := fun t ↦
      ⟨(iteratedModelVecEquivIteratedDualVec n).symm (Γ t),
        symm_mem_nonzeroOpenModel_of_unit n (hΓ_mem t)⟩
    have hw_cmd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, IteratedModelVec n ℝ³) ∞ wCurve := by
      rw [← ContMDiff.subtypeVal_comp_iff (nonzeroOpenModel n)]
      exact ((iteratedModelVecEquivIteratedDualVec n).symm.contDiff.comp hΓ_cd).contMDiff
    let γ : ℝ → IteratedTangentBundle n (𝓡 2) 𝕊² := iteratedRadialRetractModel n ∘ wCurve
    have hγ_cmd : ContMDiff 𝓘(ℝ, ℝ) (iteratedModel n (𝓡 2)) ∞ γ :=
      (contMDiff_iteratedRadialRetractModel n).comp hw_cmd
    have hΦγ : intrinsicIteratedToDualVec n ∘ γ = Γ :=
      funext fun t ↦ iteratedRadialRetractModel_right_inv n (hΓ_mem t)
    let Z₀ : TangentBundle (iteratedModel n (𝓡 2)) (IteratedTangentBundle n (𝓡 2) 𝕊²) :=
      curveVelocityLift (iteratedModel n (𝓡 2)) γ 0
    have hΦZ : intrinsicIteratedToDualVec (n + 1) Z₀ = A := by
      rw [intrinsicIteratedToDualVec_curveVelocityLift n (hγ_cmd.mdifferentiable (by simp) 0),
        show intrinsicIteratedToDualVec n (γ 0) = (intrinsicIteratedToDualVec n ∘ γ) 0 from rfl,
        hΦγ, hΓ0, hΓd, mkIteratedDualVec_fst_snd]
    simpa only [hΦZ] using congrArg (intrinsicIteratedToDualVec (n + 1))
      (iteratedRadialRetractModel_left_inv (n + 1) Z₀)

/-- **Order-`n` intrinsic iterated tangent bundle bijection (`𝕊²_{𝔻_n} ≃ T^n 𝕊²`).** -/
def unitIteratedDualSphereEquivIntrinsicIterated (n : ℕ) :
    UnitIteratedDualSphere n ≃ IteratedTangentBundle n (𝓡 2) 𝕊² where
  toFun A := iteratedRadialRetractModel n
    ⟨(iteratedModelVecEquivIteratedDualVec n).symm A.1, symm_mem_nonzeroOpenModel_of_unit n A.2⟩
  invFun Z := ⟨intrinsicIteratedToDualVec n Z, intrinsicIteratedToDualVec_mem n Z⟩
  left_inv A := Subtype.ext (iteratedRadialRetractModel_right_inv n A.2)
  right_inv Z := iteratedRadialRetractModel_left_inv n Z
@[simp, grind =] theorem iteratedBaseVec_unitIteratedDualSphereEquivIntrinsicIterated_symm
    (n : ℕ) (Z : IteratedTangentBundle n (𝓡 2) 𝕊²) :
    iteratedBaseVec n ((unitIteratedDualSphereEquivIntrinsicIterated n).symm Z).1 =
      (iteratedTangentBaseProj (I := 𝓡 2) (M := 𝕊²) n Z : ℝ³) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change iteratedBaseVec (n + 1) (intrinsicIteratedToDualVec (n + 1) Z) = _
    rw [iteratedBaseVec_succ, iteratedDualVecFst_intrinsicIteratedToDualVec_succ,
      iteratedTangentBaseProj_succ]; exact ih _
@[simp, grind =] theorem iteratedTangentBaseProj_unitIteratedDualSphereEquivIntrinsicIterated
    (n : ℕ) (A : UnitIteratedDualSphere n) :
    (iteratedTangentBaseProj (I := 𝓡 2) (M := 𝕊²) n
      (unitIteratedDualSphereEquivIntrinsicIterated n A) : ℝ³) = iteratedBaseVec n A.1 := by
  obtain ⟨Z, rfl⟩ := (unitIteratedDualSphereEquivIntrinsicIterated n).symm.surjective A
  rw [Equiv.apply_symm_apply, iteratedBaseVec_unitIteratedDualSphereEquivIntrinsicIterated_symm]

/-- Coherence at `n = 1`: `unitIteratedDualSphereEquivIntrinsicIterated 1` agrees with
`unitDualSphereEquivIntrinsic` from `DualHyperDualFoundations`. -/
theorem unitIteratedDualSphereEquivIntrinsicIterated_one_eq (A : UnitIteratedDualSphere 1) :
    unitIteratedDualSphereEquivIntrinsicIterated 1 A =
      unitDualSphereEquivIntrinsic (unitIteratedDualSphereOneEquiv A) := by
  apply (unitIteratedDualSphereEquivIntrinsicIterated 1).symm.injective
  rw [Equiv.symm_apply_apply]; apply Subtype.ext
  let Z := unitDualSphereEquivIntrinsic (unitIteratedDualSphereOneEquiv A)
  have hval : (unitDualSphereEquivIntrinsic.symm Z : DualVec) = A.1 := by
    rw [Equiv.symm_apply_apply]; rfl
  let w : TangentBundle 𝓘(ℝ, ℝ³) ℝ³ := tangentMap (𝓡 2) 𝓘(ℝ, ℝ³) (Subtype.val : 𝕊² → ℝ³) Z
  let q : IteratedModelVec 0 ℝ³ × IteratedModelVec 0 ℝ³ := iteratedTangentNormedDiffeomorph ℝ³ 1 w
  let p0 : IteratedModelVec 0 ℝ³ × IteratedModelVec 0 ℝ³ :=
    (w.proj, NormedSpace.fromTangentSpace w.proj w.2)
  have hq : q = p0 := iteratedTangentNormedDiffeomorph_one_apply w
  have hcomp : intrinsicIteratedToDualVec 1 Z =
      mkDualVec (Z.proj : ℝ³) (TauCeti.sphereTangentEquiv (n := 2) Z.proj Z.2 : ℝ³) := by
    change iteratedModelVecEquivIteratedDualVec 1 q = _
    rw [hq, iteratedModelVecEquivIteratedDualVec_succ 0 p0]
    funext i; refine iteratedDualReal_succ_ext ?_ ?_
    · rw [mkDualVec_apply]; rfl
    · rw [mkDualVec_apply, TauCeti.coe_sphereTangentEquiv_apply]; rfl
  change A.1 = intrinsicIteratedToDualVec 1 Z
  rw [hcomp, ← unitDualSphereEquivIntrinsic_symm_val, hval]

/-- **Second-order intrinsic double tangent bundle bijection (`𝕊²_{𝔻₂} ≃ T² 𝕊²`).** -/
def unitHyperDualSphereEquivIntrinsicIterated2 :
    UnitHyperDualSphere ≃ IteratedTangentBundle 2 (𝓡 2) 𝕊² :=
  unitIteratedDualSphereTwoEquiv.symm.trans (unitIteratedDualSphereEquivIntrinsicIterated 2)
/-- Base projection of `unitHyperDualSphereEquivIntrinsicIterated2 A₂` equals `hdVec0 A₂.1`. -/
theorem iteratedTangentBaseProj_unitHyperDualSphereEquivIntrinsicIterated2
    (A₂ : UnitHyperDualSphere) : (iteratedTangentBaseProj (I := 𝓡 2) (M := 𝕊²) 2
      (unitHyperDualSphereEquivIntrinsicIterated2 A₂) : ℝ³) = hdVec0 A₂.1 := by
  rw [hdVec0_def, dualVecFst_def, hyperDualVecFst_def]
  exact iteratedTangentBaseProj_unitIteratedDualSphereEquivIntrinsicIterated 2
    (unitIteratedDualSphereTwoEquiv.symm A₂)

/-- Nonemptiness of `UnitIteratedDualSphere n` for every order `n : ℕ`. -/
scoped instance instNonemptyUnitIteratedDualSphere (n : ℕ) :
    Nonempty (UnitIteratedDualSphere n) :=
  let ⟨Z⟩ := (finrank_tangentSpace_iteratedTangentBundle_sphereTwo n).1
  ⟨(unitIteratedDualSphereEquivIntrinsicIterated n).symm Z⟩

end Papers.arxiv_2412_01727

end
