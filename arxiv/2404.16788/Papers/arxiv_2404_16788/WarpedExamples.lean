module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Rectifying submanifolds of Riemannian manifolds with anti-torqued axis",
   arXiv:2404.16788, https://arxiv.org/abs/2404.16788v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16788.SubmanifoldCharacterizations
public import Papers.arxiv_2404_16788.RectifyingSubmanifolds
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Warped-Product Spherical Example (Example 5.3 and Remark 5.4)

Formalization of Example 5.3 and Remark 5.4 of Aydin, Mihai, and Özgür, *"Rectifying submanifolds
of Riemannian manifolds with anti-torqued axis"* (`arXiv:2404.16788v1`).

## Main declarations

- `Papers.arxiv_2404_16788.sphericalWarpedSurfaceMap`,
  `Papers.arxiv_2404_16788.sphericalWarpedSurface_norm_and_warpedMetric`: Example 5.3 and
  Remark 5.4, an explicit non-totally-geodesic proper rectifying surface $\Psi : (0, \infty)
  \times \mathbb{R} \to \mathbb{E}^5 \setminus \{0\}$ ($1 < n = 2 < m - 1 = 3$) satisfying
  $\|\Psi(s, t)\| = \sqrt{1 + s^2}$, inducing the warped-product metric $ds^2 + \frac{5}{2}
  s^2\,dt^2$, and defining a proper rectifying isometric immersion with radial anti-torqued
  axis $V(x) = \|x\|^{-1} x$.

## Source correspondence (`main.tex`)

- Example 5.3 & Remark 5.4 (lines 540–588): `sphericalWarpedSurfaceMap`,
  `sphericalWarpedSurface_norm_and_warpedMetric`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Metric Module Set TopologicalSpace
open PaperLib.Geometry.Riemannian
open VectorField Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2404_16788

section Helpers

private noncomputable def eucVec {d : ℕ} (f : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm f

@[simp]
private theorem eucVec_ofLp {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    (eucVec f).ofLp i = f i := rfl

private theorem eucVec_ne_zero_of_apply_ne_zero {d : ℕ} {f : Fin d → ℝ} {i : Fin d}
    (hi : f i ≠ 0) : eucVec f ≠ 0 := by
  intro h0
  exact hi (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h0)

private theorem contDiff_eucVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} (hf : ∀ i : Fin d, ContDiff ℝ ∞ (fun x ↦ f x i)) :
    ContDiff ℝ ∞ (fun x ↦ eucVec (f x)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr hf)

private theorem hasFDerivAt_eucVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} {f' : Fin d → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ i : Fin d, HasFDerivAt (fun y ↦ f y i) (f' i) x) :
    HasFDerivAt (fun y ↦ eucVec (f y))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f'))
      x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hf)

private theorem inner_eucVec {d : ℕ} (a b : Fin d → ℝ) :
    inner ℝ (eucVec a) (eucVec b) = ∑ i : Fin d, a i * b i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem mfderiv_toPunctured_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {d : ℕ} {g : M → EuclideanSpace ℝ (Fin d)} (hg : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ g)
    (hg_ne : ∀ x : M, g x ≠ 0) (x : M) (v : TangentSpace I x) :
    let ψ : M → WithMetric (puncturedEuclideanMetric d) :=
      fun y ↦ WithMetric.toWithMetric (puncturedEuclideanMetric d)
        ⟨g y, (mem_puncturedEuclideanOpens_iff d (g y)).mpr (hg_ne y)⟩
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ x v : EuclideanSpace ℝ (Fin d)) =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) g x v := by
  intro ψ
  have hsub_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun y : M ↦ (⟨g y, (mem_puncturedEuclideanOpens_iff d (g y)).mpr (hg_ne y)⟩ :
        puncturedEuclideanOpens d)) := by
    rw [← ContMDiff.subtypeVal_comp_iff (puncturedEuclideanOpens d)]
    exact hg
  have hψ_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ ψ :=
    WithMetric.contMDiff_toWithMetric.comp hsub_sm
  have h1 := mfderiv_comp_apply (ψ x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
      ((WithMetric.ofWithMetric (ψ x)) : puncturedEuclideanOpens d))
    ((WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiable (by simp) (ψ x))
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ x v)
  have h2 := mfderiv_comp_apply x
    (((contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiable (by simp) (ψ x))
    (hψ_sm.mdifferentiable (by simp) x) v
  rw [WithMetric.mfderiv_ofWithMetric_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe] at h1
  have hcomp_eq : ((Subtype.val : puncturedEuclideanOpens d → EuclideanSpace ℝ (Fin d)) ∘
      WithMetric.ofWithMetric) ∘ ψ = g := rfl
  rw [hcomp_eq] at h2
  exact (tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    (WithMetric.ofWithMetric (ψ x))
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ x v)).symm.trans (h1.symm.trans h2.symm)

private theorem puncturedEuclidean_inner_eq (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    inner ℝ v w =
      inner ℝ
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) w) := by
  rw [WithMetric.inner_def]
  have h1 := contMDiffRiemannianMetricOpen_inner (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ∞)
    (puncturedEuclideanOpens d) x.ofWithMetric
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      WithMetric.ofWithMetric x v)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      WithMetric.ofWithMetric x w)
  conv_rhs at h1 =>
    rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply,
      WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
  exact h1

private theorem mfderiv_puncturedIncl_apply (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y : WithMetric (puncturedEuclideanMetric d) ↦
        (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x v = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (Subtype.val : puncturedEuclideanOpens d → EuclideanSpace ℝ (Fin d)) x.ofWithMetric :=
    (contMDiff_subtype_val (U := puncturedEuclideanOpens d) x.ofWithMetric).mdifferentiableAt
      one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (WithMetric.ofWithMetric :
        WithMetric (puncturedEuclideanMetric d) → puncturedEuclideanOpens d) x :=
    (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      ((Subtype.val : puncturedEuclideanOpens d → EuclideanSpace ℝ (Fin d)) ∘
        WithMetric.ofWithMetric) x v = v
  rw [mfderiv_comp_apply x h1 h2 v, WithMetric.mfderiv_ofWithMetric_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  exact tangentSpaceOpenEquiv_apply x.ofWithMetric v

private noncomputable def tangentOneZero : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1

private theorem fromTangentSpace_tangentOneZero :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)) tangentOneZero = (1 : ℝ) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem mfderiv_eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v 0) :
    ((mfderiv 𝓘(ℝ) 𝓘(ℝ, E) f 0 tangentOneZero : TangentSpace 𝓘(ℝ, E) (f 0)) : E) = v := by
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  change (NormedSpace.fromTangentSpace (f 0))
    (((NormedSpace.fromTangentSpace (f 0)).symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp
        (NormedSpace.fromTangentSpace (0 : ℝ)).toContinuousLinearMap)) tangentOneZero) = v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id', id_eq, fromTangentSpace_tangentOneZero, one_smul]

private theorem mvfderiv_eq_of_hasDerivAt_zero {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0) :
    mvfderiv 𝓘(ℝ) f 0 tangentOneZero = v := by
  rw [mvfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  change (((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp
    (NormedSpace.fromTangentSpace (0 : ℝ)).toContinuousLinearMap) tangentOneZero = v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
    fromTangentSpace_tangentOneZero, one_smul]

private noncomputable def puncturedEuclideanRay (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) (t : ℝ) :
    WithMetric (puncturedEuclideanMetric d) :=
  WithMetric.toWithMetric (puncturedEuclideanMetric d)
    ⟨if ht : -1 < t then (1 + t) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d))
     else (x.ofWithMetric : EuclideanSpace ℝ (Fin d)), by
      rw [mem_puncturedEuclideanOpens_iff]
      split_ifs with ht
      · exact smul_ne_zero (by linarith)
          ((mem_puncturedEuclideanOpens_iff d x.ofWithMetric).mp x.ofWithMetric.2)
      · exact (mem_puncturedEuclideanOpens_iff d x.ofWithMetric).mp x.ofWithMetric.2⟩

private theorem puncturedEuclideanRay_zero (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    puncturedEuclideanRay d x 0 = x := by
  apply (WithMetric.ofWithMetric_injective (g := puncturedEuclideanMetric d))
  apply Subtype.ext
  simp [puncturedEuclideanRay]

private theorem puncturedEuclideanRay_local (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (puncturedEuclideanRay d x t).ofWithMetric.1 =
        (1 + t) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) := by
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  have ht' : -1 < t := ht
  simp [puncturedEuclideanRay, ht']

private theorem contMDiffAt_puncturedEuclideanRay (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (puncturedEuclideanRay d x) 0 := by
  refine WithMetric.contMDiff_toWithMetric.contMDiffAt.comp 0 ?_
  rw [← ContMDiffAt.subtypeVal_comp_iff (puncturedEuclideanOpens d)]
  refine (((contDiff_const (c := (1 : ℝ)) (n := ∞)).add (contDiff_id (n := ∞))).smul
    (contDiff_const (c := (x.ofWithMetric : EuclideanSpace ℝ (Fin d)))
      (n := ∞))).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [puncturedEuclideanRay_local d x] with t ht
  exact ht

private theorem mfderiv_puncturedEuclideanRay_zero (d : ℕ)
    (x : WithMetric (puncturedEuclideanMetric d)) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (puncturedEuclideanRay d x) 0 tangentOneZero =
      puncturedEuclideanRadial d x := by
  let I_d := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let incl : WithMetric (puncturedEuclideanMetric d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d))
  have hinc_md : MDifferentiableAt I_d I_d incl (puncturedEuclideanRay d x 0) :=
    ((contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiable (by simp) _
  have hc := mfderiv_comp_apply (0 : ℝ) hinc_md
    ((contMDiffAt_puncturedEuclideanRay d x).mdifferentiableAt (by simp)) tangentOneZero
  have hγ0 : puncturedEuclideanRay d x 0 = x := puncturedEuclideanRay_zero d x
  generalize hy : puncturedEuclideanRay d x 0 = y at hc hγ0
  subst hy
  rw [hγ0] at hc
  rw [mfderiv_puncturedIncl_apply d x] at hc
  have hd : HasDerivAt (incl ∘ puncturedEuclideanRay d x)
      (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) 0 := by
    have hd0 : HasDerivAt (fun t : ℝ ↦ (1 + t) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d)))
        ((1 : ℝ) • (x.ofWithMetric : EuclideanSpace ℝ (Fin d))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const _
    refine (hd0.congr_of_eventuallyEq (puncturedEuclideanRay_local d x)).congr_deriv ?_
    simp
  have hval : ((mfderiv 𝓘(ℝ) I_d (puncturedEuclideanRay d x) 0 tangentOneZero :
      TangentSpace I_d x) : EuclideanSpace ℝ (Fin d)) =
      (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) := by
    have h1 := congrArg
      (fun v : TangentSpace I_d ((incl ∘ puncturedEuclideanRay d x) 0) ↦
        (v : EuclideanSpace ℝ (Fin d))) hc
    exact h1.symm.trans (mfderiv_eq_of_hasDerivAt_zero hd)
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (x.ofWithMetric : EuclideanSpace ℝ (Fin d))).injective
  change ((mfderiv 𝓘(ℝ) I_d (puncturedEuclideanRay d x) 0 tangentOneZero :
      TangentSpace I_d x) : EuclideanSpace ℝ (Fin d)) =
    ((puncturedEuclideanRadial d x : TangentSpace I_d x) : EuclideanSpace ℝ (Fin d))
  rw [hval, puncturedEuclideanRadial_apply]

end Helpers

local instance instT2SpaceWithMetricPuncturedWarped (d : ℕ) :
    T2Space (WithMetric (puncturedEuclideanMetric d)) where
  t2 x y hxy := by
    have hne : (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) ≠ y.ofWithMetric :=
      Subtype.coe_injective.ne (WithMetric.ofWithMetric_injective.ne hxy)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    let proj : WithMetric (puncturedEuclideanMetric d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ z.ofWithMetric.1
    have hproj_cont : Continuous proj :=
      continuous_subtype_val.comp WithMetric.continuous_ofWithMetric
    exact ⟨proj ⁻¹' U, proj ⁻¹' V, hU.preimage hproj_cont, hV.preimage hproj_cont,
      hxU, hyV, hUV.preimage proj⟩

/-! ### 1. Example 5.3 & Remark 5.4: Spherical warped surface in $\mathbb{E}^5 \setminus \{0\}$ -/

section Example53

/-- **Example 5.3 & Remark 5.4**: Explicit surface $\Psi : (0, \infty) \times \mathbb{R} \to
\mathbb{E}^5 \setminus \{0\}$ given by $\Psi(s, t) = \sqrt{1 + s^2}\,\Omega(s, t) =
(1, \frac{s}{\sqrt{2}}\cos t, \frac{s}{\sqrt{2}}\sin t, \frac{s}{\sqrt{2}}\cos(2t),
\frac{s}{\sqrt{2}}\sin(2t))$ ($1 < n = 2 < m - 1 = 3$). -/
def sphericalWarpedSurfaceMap (p : (⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) × ℝ) :
    WithMetric (puncturedEuclideanMetric 5) :=
  let c := (Real.sqrt 2)⁻¹
  let g : (⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) × ℝ → EuclideanSpace ℝ (Fin 5) := fun q ↦
    eucVec ![1, c * q.1.1 * Real.cos q.2, c * q.1.1 * Real.sin q.2,
      c * q.1.1 * Real.cos (2 * q.2), c * q.1.1 * Real.sin (2 * q.2)]
  WithMetric.toWithMetric (puncturedEuclideanMetric 5)
    ⟨g p, by
      rw [mem_puncturedEuclideanOpens_iff]
      exact eucVec_ne_zero_of_apply_ne_zero (i := 0) one_ne_zero⟩

private noncomputable abbrev swBaseOpens : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩

private abbrev swDomain : Type := swBaseOpens × ℝ

private abbrev swModel : ModelWithCorners ℝ (ℝ × ℝ) (ModelProd ℝ ℝ) :=
  𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)

private noncomputable def swAmbMap (q : swDomain) : EuclideanSpace ℝ (Fin 5) :=
  let c := (Real.sqrt 2)⁻¹
  eucVec ![1, c * q.1.1 * Real.cos q.2, c * q.1.1 * Real.sin q.2,
    c * q.1.1 * Real.cos (2 * q.2), c * q.1.1 * Real.sin (2 * q.2)]

private theorem swAmbMap_ne_zero (p : swDomain) : swAmbMap p ≠ 0 :=
  eucVec_ne_zero_of_apply_ne_zero (i := 0) one_ne_zero

private theorem contMDiff_swAmbMap :
    ContMDiff swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞ swAmbMap := by
  refine ((EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.contMDiff).comp
    (contMDiff_pi_module_iff.mpr fun i ↦ ?_)
  have hs_sm : ContMDiff swModel 𝓘(ℝ, ℝ) ∞ (fun q : swDomain ↦ (q.1 : ℝ)) :=
    (contMDiff_subtype_val (n := ∞)).comp contMDiff_fst
  have ht_sm : ContMDiff swModel 𝓘(ℝ, ℝ) ∞ (fun q : swDomain ↦ q.2) := contMDiff_snd
  have ht2_sm : ContMDiff swModel 𝓘(ℝ, ℝ) ∞ (fun q : swDomain ↦ 2 * q.2) :=
    contMDiff_const.mul ht_sm
  fin_cases i
  · exact contMDiff_const
  · exact (contMDiff_const.mul hs_sm).mul (Real.contDiff_cos.contMDiff.comp ht_sm)
  · exact (contMDiff_const.mul hs_sm).mul (Real.contDiff_sin.contMDiff.comp ht_sm)
  · exact (contMDiff_const.mul hs_sm).mul (Real.contDiff_cos.contMDiff.comp ht2_sm)
  · exact (contMDiff_const.mul hs_sm).mul (Real.contDiff_sin.contMDiff.comp ht2_sm)

private theorem contMDiff_sphericalWarpedSurfaceMap :
    ContMDiff swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞ sphericalWarpedSurfaceMap := by
  refine WithMetric.contMDiff_toWithMetric.comp ?_
  rw [← ContMDiff.subtypeVal_comp_iff (puncturedEuclideanOpens 5)]
  exact contMDiff_swAmbMap

private theorem sphericalWarpedSurface_norm_eq (p : swDomain) :
    ‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖ =
      Real.sqrt (1 + p.1.1 ^ 2) := by
  let c := (Real.sqrt 2)⁻¹
  have hrt2 : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hsq : ‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖ ^ 2 =
      1 + p.1.1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [sphericalWarpedSurfaceMap, eucVec_ofLp, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
      Function.comp_apply, Real.norm_eq_abs, sq_abs]
    have hc1 : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hc2 : Real.cos (2 * p.2) ^ 2 + Real.sin (2 * p.2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    calc _ = 1 + (c ^ 2 * p.1.1 ^ 2) * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) +
          (c ^ 2 * p.1.1 ^ 2) * (Real.cos (2 * p.2) ^ 2 + Real.sin (2 * p.2) ^ 2) := by
          dsimp only [c]; ring
      _ = 1 + p.1.1 ^ 2 := by rw [hrt2, hc1, hc2]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem sphericalWarpedSurface_mfderiv (p : swDomain) (v : TangentSpace swModel p) :
    (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p v :
      EuclideanSpace ℝ (Fin 5)) =
      let c := (Real.sqrt 2)⁻¹
      eucVec ![0,
        c * (v.1 * Real.cos p.2 - p.1.1 * v.2 * Real.sin p.2),
        c * (v.1 * Real.sin p.2 + p.1.1 * v.2 * Real.cos p.2),
        c * (v.1 * Real.cos (2 * p.2) - 2 * p.1.1 * v.2 * Real.sin (2 * p.2)),
        c * (v.1 * Real.sin (2 * p.2) + 2 * p.1.1 * v.2 * Real.cos (2 * p.2))] := by
  dsimp only
  let c := (Real.sqrt 2)⁻¹
  refine (mfderiv_toPunctured_apply (g := swAmbMap)
    contMDiff_swAmbMap swAmbMap_ne_zero p v).trans ?_
  let f₁ : swDomain → ℝ := fun q ↦ (q.1 : ℝ)
  let f₂ : swDomain → ℝ := fun q ↦ q.2
  have hsub_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : swBaseOpens → ℝ) p.1 :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) p.1
  have hf₁_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) f₁ p := hsub_md.comp p mdifferentiableAt_fst
  have hf₂_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) f₂ p := mdifferentiableAt_snd
  let v₁ : ℝ := (v.1 : ℝ)
  let v₂ : ℝ := (v.2 : ℝ)
  have hf₁_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (f₁ p)
      (mfderiv swModel 𝓘(ℝ, ℝ) f₁ p v) = v₁ := by
    change (mfderiv swModel 𝓘(ℝ, ℝ) (Subtype.val ∘ Prod.fst) p v : ℝ) = v₁
    rw [mfderiv_comp_apply p hsub_md mdifferentiableAt_fst v, mfderiv_fst,
      mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact tangentSpaceOpenEquiv_apply p.1 v.1
  have hf₂_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (f₂ p)
      (mfderiv swModel 𝓘(ℝ, ℝ) f₂ p v) = v₂ := by
    rw [mfderiv_snd]; rfl
  have h2f₂_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ 2 * q.2) p :=
    mdifferentiableAt_const.mul hf₂_md
  have hmul2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (2 : ℝ) * t) p.2 :=
    (contDiff_const.mul contDiff_id).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) p.2
  have hd2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) (2 : ℝ) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (2 : ℝ)
  have h2f₂_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (2 * p.2)
      (mfderiv swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ 2 * q.2) p v) = 2 * v₂ := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (2 * p.2)
      (mfderiv swModel 𝓘(ℝ, ℝ) ((fun t : ℝ ↦ (2 : ℝ) * t) ∘ f₂) p v) = 2 * v₂
    rw [mfderiv_comp_apply p hmul2 hf₂_md v, mfderiv_eq_fderiv, hd2.hasFDerivAt.fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f₂ p)
      (mfderiv swModel 𝓘(ℝ, ℝ) f₂ p v)) • (2 : ℝ) = 2 * v₂
    rw [hf₂_mf, smul_eq_mul, mul_comm]
  have hcos_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) (Real.cos ∘ f₂) p :=
    ((Real.contDiff_cos (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) _).comp p hf₂_md
  have hsin_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) (Real.sin ∘ f₂) p :=
    ((Real.contDiff_sin (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) _).comp p hf₂_md
  have hcos2_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ Real.cos (2 * q.2)) p :=
    ((Real.contDiff_cos (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) _).comp p h2f₂_md
  have hsin2_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ Real.sin (2 * q.2)) p :=
    ((Real.contDiff_sin (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) _).comp p h2f₂_md
  have hcos_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((Real.cos ∘ f₂) p)
      (mfderiv swModel 𝓘(ℝ, ℝ) (Real.cos ∘ f₂) p v) = -Real.sin p.2 * v₂ := by
    rw [mfderiv_comp_apply p ((Real.contDiff_cos (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) p.2) hf₂_md v,
      mfderiv_eq_fderiv, (Real.hasDerivAt_cos p.2).hasFDerivAt.fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f₂ p)
      (mfderiv swModel 𝓘(ℝ, ℝ) f₂ p v)) • (-Real.sin p.2) = -Real.sin p.2 * v₂
    rw [hf₂_mf, smul_eq_mul, mul_comm]
  have hsin_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((Real.sin ∘ f₂) p)
      (mfderiv swModel 𝓘(ℝ, ℝ) (Real.sin ∘ f₂) p v) = Real.cos p.2 * v₂ := by
    rw [mfderiv_comp_apply p ((Real.contDiff_sin (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) p.2) hf₂_md v,
      mfderiv_eq_fderiv, (Real.hasDerivAt_sin p.2).hasFDerivAt.fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f₂ p)
      (mfderiv swModel 𝓘(ℝ, ℝ) f₂ p v)) • Real.cos p.2 = Real.cos p.2 * v₂
    rw [hf₂_mf, smul_eq_mul, mul_comm]
  have hcos2_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (Real.cos (2 * p.2))
      (mfderiv swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ Real.cos (2 * q.2)) p v) =
      -Real.sin (2 * p.2) * (2 * v₂) := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (Real.cos (2 * p.2))
      (mfderiv swModel 𝓘(ℝ, ℝ) (Real.cos ∘ fun q : swDomain ↦ 2 * q.2) p v) = _
    rw [mfderiv_comp_apply p ((Real.contDiff_cos (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) (2 * p.2)) h2f₂_md v,
      mfderiv_eq_fderiv, (Real.hasDerivAt_cos (2 * p.2)).hasFDerivAt.fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (2 * p.2)
      (mfderiv swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ 2 * q.2) p v)) • (-Real.sin (2 * p.2)) = _
    rw [h2f₂_mf, smul_eq_mul, mul_comm]
  have hsin2_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (Real.sin (2 * p.2))
      (mfderiv swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ Real.sin (2 * q.2)) p v) =
      Real.cos (2 * p.2) * (2 * v₂) := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (Real.sin (2 * p.2))
      (mfderiv swModel 𝓘(ℝ, ℝ) (Real.sin ∘ fun q : swDomain ↦ 2 * q.2) p v) = _
    rw [mfderiv_comp_apply p ((Real.contDiff_sin (n := ∞)).contMDiff.mdifferentiable
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) (2 * p.2)) h2f₂_md v,
      mfderiv_eq_fderiv, (Real.hasDerivAt_sin (2 * p.2)).hasFDerivAt.fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (2 * p.2)
      (mfderiv swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ 2 * q.2) p v)) • Real.cos (2 * p.2) = _
    rw [h2f₂_mf, smul_eq_mul, mul_comm]
  have clm_add_apply : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A B : TangentSpace swModel p →L[ℝ] F) (w : TangentSpace swModel p),
      ((A + B) w : F) = (A w : F) + (B w : F) := fun _ _ _ ↦ rfl
  have diff_prod : ∀ {g₁ g₂ : swDomain → ℝ} (hg₁ : MDifferentiableAt swModel 𝓘(ℝ, ℝ) g₁ p)
      (hg₂ : MDifferentiableAt swModel 𝓘(ℝ, ℝ) g₂ p),
      NormedSpace.fromTangentSpace (𝕜 := ℝ) ((fun q ↦ c * g₁ q * g₂ q) p)
          (mfderiv swModel 𝓘(ℝ, ℝ) (fun q ↦ c * g₁ q * g₂ q) p v) =
        c * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₁ p) (mfderiv swModel 𝓘(ℝ, ℝ) g₁ p v) * g₂ p +
          g₁ p * NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₂ p)
            (mfderiv swModel 𝓘(ℝ, ℝ) g₂ p v)) := by
    intro g₁ g₂ hg₁ hg₂
    let mulC : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight c
    have h12 : MDifferentiableAt swModel 𝓘(ℝ, ℝ) (mulC ∘ g₁) p :=
      mulC.differentiableAt.mdifferentiableAt.comp p hg₁
    have h12_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((mulC ∘ g₁) p)
        (mfderiv swModel 𝓘(ℝ, ℝ) (mulC ∘ g₁) p v) =
        c * NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₁ p) (mfderiv swModel 𝓘(ℝ, ℝ) g₁ p v) := by
      rw [mfderiv_comp_apply p mulC.differentiableAt.mdifferentiableAt hg₁ v,
        mfderiv_eq_fderiv, mulC.hasFDerivAt.fderiv]
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₁ p) (mfderiv swModel 𝓘(ℝ, ℝ) g₁ p v)) • c =
        c * NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₁ p) (mfderiv swModel 𝓘(ℝ, ℝ) g₁ p v)
      rw [smul_eq_mul, mul_comm]
    have heq_fn : (fun q ↦ c * g₁ q * g₂ q) = (mulC ∘ g₁) * g₂ := by
      ext q; simp [mulC, mul_comm]
    rw [heq_fn, (h12.hasMFDerivAt.mul hg₂.hasMFDerivAt).mfderiv]
    refine (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (((mulC ∘ g₁) * g₂) p))
      (clm_add_apply (F := ℝ) _ _ v)).trans ?_
    change ((mulC ∘ g₁) p) •
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (g₂ p) (mfderiv swModel 𝓘(ℝ, ℝ) g₂ p v) +
        g₂ p • NormedSpace.fromTangentSpace (𝕜 := ℝ) ((mulC ∘ g₁) p)
          (mfderiv swModel 𝓘(ℝ, ℝ) (mulC ∘ g₁) p v) = _
    rw [h12_mf, smul_eq_mul, smul_eq_mul]
    dsimp only [mulC, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  let c1 : swDomain → ℝ := fun q ↦ c * f₁ q * (Real.cos ∘ f₂) q
  let c2 : swDomain → ℝ := fun q ↦ c * f₁ q * (Real.sin ∘ f₂) q
  let c3 : swDomain → ℝ := fun q ↦ c * f₁ q * Real.cos (2 * q.2)
  let c4 : swDomain → ℝ := fun q ↦ c * f₁ q * Real.sin (2 * q.2)
  have hc1_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) c1 p :=
    (mdifferentiableAt_const.mul hf₁_md).mul hcos_md
  have hc2_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) c2 p :=
    (mdifferentiableAt_const.mul hf₁_md).mul hsin_md
  have hc3_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) c3 p :=
    (mdifferentiableAt_const.mul hf₁_md).mul hcos2_md
  have hc4_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) c4 p :=
    (mdifferentiableAt_const.mul hf₁_md).mul hsin2_md
  have hc1_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (c1 p) (mfderiv swModel 𝓘(ℝ, ℝ) c1 p v) =
      c * (v₁ * Real.cos p.2 - p.1.1 * v₂ * Real.sin p.2) := by
    rw [diff_prod hf₁_md hcos_md, hf₁_mf, hcos_mf]
    dsimp only [f₁, f₂, Function.comp_apply]
    ring
  have hc2_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (c2 p) (mfderiv swModel 𝓘(ℝ, ℝ) c2 p v) =
      c * (v₁ * Real.sin p.2 + p.1.1 * v₂ * Real.cos p.2) := by
    rw [diff_prod hf₁_md hsin_md, hf₁_mf, hsin_mf]
    dsimp only [f₁, f₂, Function.comp_apply]
    ring
  have hc3_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (c3 p) (mfderiv swModel 𝓘(ℝ, ℝ) c3 p v) =
      c * (v₁ * Real.cos (2 * p.2) - 2 * p.1.1 * v₂ * Real.sin (2 * p.2)) := by
    rw [diff_prod hf₁_md hcos2_md, hf₁_mf, hcos2_mf]
    dsimp only [f₁]
    ring
  have hc4_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (c4 p) (mfderiv swModel 𝓘(ℝ, ℝ) c4 p v) =
      c * (v₁ * Real.sin (2 * p.2) + 2 * p.1.1 * v₂ * Real.cos (2 * p.2)) := by
    rw [diff_prod hf₁_md hsin2_md, hf₁_mf, hsin2_mf]
    dsimp only [f₁]
    ring
  let e₀ : EuclideanSpace ℝ (Fin 5) := eucVec ![1, 0, 0, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 5) := eucVec ![0, 1, 0, 0, 0]
  let e₂ : EuclideanSpace ℝ (Fin 5) := eucVec ![0, 0, 1, 0, 0]
  let e₃ : EuclideanSpace ℝ (Fin 5) := eucVec ![0, 0, 0, 1, 0]
  let e₄ : EuclideanSpace ℝ (Fin 5) := eucVec ![0, 0, 0, 0, 1]
  let sE₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 5) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
  let sE₂ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 5) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₂
  let sE₃ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 5) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₃
  let sE₄ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 5) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₄
  let g_lin : swDomain → EuclideanSpace ℝ (Fin 5) :=
    (fun _ ↦ e₀) + ((sE₁ ∘ c1) + ((sE₂ ∘ c2) + ((sE₃ ∘ c3) + (sE₄ ∘ c4))))
  have hg_eq : swAmbMap = g_lin := by
    ext q i; fin_cases i <;> simp [swAmbMap, g_lin, sE₁, sE₂, sE₃, sE₄, c1, c2, c3, c4,
      e₀, e₁, e₂, e₃, e₄, f₁, f₂, c]
  refine (congrArg (fun fn : swDomain → EuclideanSpace ℝ (Fin 5) ↦
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) fn p v : EuclideanSpace ℝ (Fin 5)))
    hg_eq).trans ?_
  have hd1 := sE₁.differentiableAt.mdifferentiableAt.comp p hc1_md
  have hd2 := sE₂.differentiableAt.mdifferentiableAt.comp p hc2_md
  have hd3 := sE₃.differentiableAt.mdifferentiableAt.comp p hc3_md
  have hd4 := sE₄.differentiableAt.mdifferentiableAt.comp p hc4_md
  dsimp only [g_lin]
  rw [mfderiv_add mdifferentiableAt_const (hd1.add (hd2.add (hd3.add hd4))),
    mfderiv_add hd1 (hd2.add (hd3.add hd4)),
    mfderiv_add hd2 (hd3.add hd4),
    mfderiv_add hd3 hd4]
  refine (clm_add_apply _ _ v).trans ?_
  rw [mfderiv_const]
  change (0 : EuclideanSpace ℝ (Fin 5)) + _ = _
  refine (congrArg ((0 : EuclideanSpace ℝ (Fin 5)) + ·)
    ((clm_add_apply _ _ v).trans (congrArg _ ((clm_add_apply _ _ v).trans
      (congrArg _ (clm_add_apply _ _ v)))))).trans ?_
  have term_eq : ∀ (sE : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 5)) (fn : swDomain → ℝ)
      (hfn : MDifferentiableAt swModel 𝓘(ℝ, ℝ) fn p) (e : EuclideanSpace ℝ (Fin 5)),
      sE = (ContinuousLinearMap.id ℝ ℝ).smulRight e →
      NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sE ∘ fn) p)
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (sE ∘ fn) p v) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (fn p) (mfderiv swModel 𝓘(ℝ, ℝ) fn p v) • e := by
    intro sE fn hfn e hsE
    rw [mfderiv_comp_apply p sE.differentiableAt.mdifferentiableAt hfn v,
      mfderiv_eq_fderiv, sE.hasFDerivAt.fderiv, hsE]
    rfl
  have ht1 := term_eq sE₁ c1 hc1_md e₁ rfl
  have ht2 := term_eq sE₂ c2 hc2_md e₂ rfl
  have ht3 := term_eq sE₃ c3 hc3_md e₃ rfl
  have ht4 := term_eq sE₄ c4 hc4_md e₄ rfl
  change (0 : EuclideanSpace ℝ (Fin 5)) +
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sE₁ ∘ c1) p)
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (sE₁ ∘ c1) p v) +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sE₂ ∘ c2) p)
          (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (sE₂ ∘ c2) p v) +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sE₃ ∘ c3) p)
            (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (sE₃ ∘ c3) p v) +
          NormedSpace.fromTangentSpace (𝕜 := ℝ) ((sE₄ ∘ c4) p)
            (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (sE₄ ∘ c4) p v)))) = _
  rw [ht1, ht2, ht3, ht4, hc1_mf, hc2_mf, hc3_mf, hc4_mf]
  ext i; fin_cases i <;> simp [e₁, e₂, e₃, e₄, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  all_goals rfl

private theorem sphericalWarpedSurface_inner_mfderiv (p : swDomain)
    (v w : TangentSpace swModel p) :
    inner ℝ (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p v)
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p w) =
      v.1 * w.1 + (5 / 2 : ℝ) * p.1.1 ^ 2 * (v.2 * w.2) := by
  let c := (Real.sqrt 2)⁻¹
  have hrt2 : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [puncturedEuclidean_inner_eq 5 (sphericalWarpedSurfaceMap p),
    sphericalWarpedSurface_mfderiv p v, sphericalWarpedSurface_mfderiv p w]
  dsimp only
  change inner ℝ (eucVec _) (eucVec _) = _
  rw [inner_eucVec]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
    Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply]
  have hc1 : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc2 : Real.cos (2 * p.2) ^ 2 + Real.sin (2 * p.2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  calc _ = c ^ 2 * (v.1 * w.1 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) +
          p.1.1 ^ 2 * v.2 * w.2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2)) +
        c ^ 2 * (v.1 * w.1 * (Real.cos (2 * p.2) ^ 2 + Real.sin (2 * p.2) ^ 2) +
          4 * p.1.1 ^ 2 * v.2 * w.2 * (Real.sin (2 * p.2) ^ 2 + Real.cos (2 * p.2) ^ 2)) := by
        dsimp only [c]; ring
    _ = v.1 * w.1 + (5 / 2 : ℝ) * p.1.1 ^ 2 * (v.2 * w.2) := by
        rw [add_comm (Real.sin p.2 ^ 2), hc1, add_comm (Real.sin (2 * p.2) ^ 2), hc2, hrt2]
        ring

private theorem sphericalWarpedSurface_mfderiv_injective (p : swDomain) :
    Function.Injective
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p) := by
  intro v₁ v₂ h_eq
  have h0 : inner ℝ
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p (v₁ - v₂))
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
        sphericalWarpedSurfaceMap p (v₁ - v₂)) = 0 := by
    rw [map_sub, h_eq, sub_self, inner_zero_left]
  rw [sphericalWarpedSurface_inner_mfderiv] at h0
  change (v₁.1 - v₂.1) * (v₁.1 - v₂.1) +
      (5 / 2 : ℝ) * p.1.1 ^ 2 * ((v₁.2 - v₂.2) * (v₁.2 - v₂.2)) = 0 at h0
  have hs_pos : 0 < p.1.1 := p.1.2
  have h1 : (v₁.1 - v₂.1) ^ 2 + (5 / 2 : ℝ) * p.1.1 ^ 2 * (v₁.2 - v₂.2) ^ 2 = 0 := by
    linarith [sq (v₁.1 - v₂.1), sq (v₁.2 - v₂.2)]
  have h2 : 0 ≤ (5 / 2 : ℝ) * p.1.1 ^ 2 * (v₁.2 - v₂.2) ^ 2 := by positivity
  have hv1_sq : (v₁.1 - v₂.1) ^ 2 = 0 := by nlinarith [sq_nonneg (v₁.1 - v₂.1)]
  have hv2_sq : (5 / 2 : ℝ) * p.1.1 ^ 2 * (v₁.2 - v₂.2) ^ 2 = 0 := by linarith
  have hv1 : v₁.1 = v₂.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hv1_sq)
  have hv2 : v₁.2 = v₂.2 := by
    have hfac : (5 / 2 : ℝ) * p.1.1 ^ 2 ≠ 0 := by positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hv2_sq).resolve_left hfac))
  exact Prod.ext hv1 hv2

private theorem sphericalWarpedSurface_pos_inner (p : swDomain) (v : TangentSpace swModel p) :
    inner ℝ
      ((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p v :
        EuclideanSpace ℝ (Fin 5)) = p.1.1 * v.1 := by
  let c := (Real.sqrt 2)⁻¹
  have hrt2 : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [sphericalWarpedSurface_mfderiv p v]
  dsimp only
  change inner ℝ (swAmbMap p) (eucVec _) = p.1.1 * v.1
  dsimp only [swAmbMap]
  rw [inner_eucVec]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
    Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply]
  have hc1 : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc2 : Real.cos (2 * p.2) ^ 2 + Real.sin (2 * p.2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  calc _ = c ^ 2 * p.1.1 * v.1 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) +
        c ^ 2 * p.1.1 * v.1 * (Real.cos (2 * p.2) ^ 2 + Real.sin (2 * p.2) ^ 2) := by
        dsimp only [c]; ring
    _ = p.1.1 * v.1 := by rw [hc1, hc2, hrt2]; ring

private theorem mdifferentiableAt_pullback_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (φ : C^∞⟮I, M; J, N⟯) {W : Π y : N, TangentSpace J y}
    (hW : CMDiff ∞ (T% W)) (p : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q ↦ TotalSpace.mk' F
        (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) q (W (φ q))) p :=
  ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
    ⟨contMDiffAt_id, (hW (φ p)).comp p φ.contMDiff.contMDiffAt⟩).mdifferentiableAt (by simp)

private theorem mdifferentiableAt_pullback_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (φ : C^∞⟮I, M; J, N⟯) {X : Π q : M, TangentSpace I q}
    (hX : CMDiff ∞ (T% X)) (p : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q ↦ TotalSpace.mk' F
        (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) q
        (mfderiv I J φ q (X q))) p := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have htan := (φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
  exact ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
    ⟨contMDiffAt_id, htan.contMDiffAt⟩).mdifferentiableAt (by simp)

private abbrev swBundle1
    (g_sw : ContMDiffRiemannianMetric swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x)) :
    let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
    IsContMDiffRiemannianBundle swModel 1 (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x) :=
  let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x) :=
    Bundle.instIsContMDiffRiemannianBundle g_sw
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private noncomputable def SwMetricProp
    (g_sw : ContMDiffRiemannianMetric swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x)) : Prop :=
  let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
  ∀ (q : swDomain) (v₁ v₂ : TangentSpace swModel q),
    inner ℝ v₁ v₂ = v₁.1 * v₂.1 + (5 / 2 : ℝ) * q.1.1 ^ 2 * (v₁.2 * v₂.2)

private abbrev SwTangent : swDomain → Type _ := fun x ↦ TangentSpace swModel x

private theorem sphericalWarpedSurface_tangential_and_covDeriv
    (g_sw : ContMDiffRiemannianMetric swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x)) :
    let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle swModel 1 (ℝ × ℝ) SwTangent := swBundle1 g_sw
    SwMetricProp g_sw →
    (∀ p : swDomain,
      tangentialVector swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p
        (puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p)) ≠ 0) ∧
    (∀ p : swDomain,
      immersionNormalPart swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p
        (puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p)) ≠ 0) ∧
    (∀ (p : swDomain) (v : TangentSpace swModel p),
      inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) v = v.1) ∧
    (∀ (p : swDomain) (u : TangentSpace swModel p),
      leviCivitaConnection swModel swDomain (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens) p u =
        (p.1.1)⁻¹ • (u - inner ℝ u (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) •
          warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)) ∧
    (∀ (p : swDomain) (v : TangentSpace swModel p),
      inner ℝ (puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p))
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p v) =
        ‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ *
          (p.1.1 * v.1)) := by
  intro _ _ hmet_eq
  have hsm := contMDiff_sphericalWarpedSurfaceMap
  have hφ_iso : IsIsometricImmersion swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞
      sphericalWarpedSurfaceMap := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hsm, fun p v w ↦ ?_⟩
    rw [sphericalWarpedSurface_inner_mfderiv]
    exact (hmet_eq p v w).symm
  have hV_inner : ∀ (p : swDomain) (v : TangentSpace swModel p),
      inner ℝ (puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p))
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p v) =
        ‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ *
          (p.1.1 * v.1) := by
    intro p v
    rw [puncturedEuclidean_inner_eq 5 (sphericalWarpedSurfaceMap p),
      puncturedEuclideanUnitRadial_apply]
    change inner ℝ
      (‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ •
        ((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5)))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (swAmbMap p)
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p v)) = _
    rw [real_inner_smul_left]
    exact congrArg _ (sphericalWarpedSurface_pos_inner p v)
  let E_s : Π p : swDomain, TangentSpace swModel p := warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens
  have hEs_val : ∀ p : swDomain,
      ((E_s p).1 : ℝ) = 1 ∧ (E_s p).2 = (0 : ℝ) := fun p ↦ by
    have h1 := tangentSpaceProdEquiv_warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p
    rw [tangentSpaceProdEquiv_apply] at h1
    have h1_fst : (E_s p).1 = openRealUnitField swBaseOpens p.1 := congrArg Prod.fst h1
    have h1_snd : (E_s p).2 = 0 := congrArg Prod.snd h1
    have h2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ)
        (openRealUnitField swBaseOpens p.1) : ℝ) = 1 := by
      have h2' := tangentSpaceOpenEquiv_openRealUnitField swBaseOpens p.1
      rw [tangentSpaceOpenEquiv_apply] at h2'
      exact (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ)) h2').trans
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ)).apply_symm_apply 1)
    have h1_fst' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ) (E_s p).1 : ℝ) = 1 :=
      (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ)) h1_fst).trans h2
    exact ⟨h1_fst', h1_snd⟩
  have hEs_inner : ∀ (p : swDomain) (v : TangentSpace swModel p), inner ℝ (E_s p) v = v.1 := by
    intro p v
    rw [hmet_eq, (hEs_val p).1, (hEs_val p).2]
    ring
  have htan_ne : ∀ p : swDomain,
      tangentialVector swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p
        (puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p)) ≠ 0 := by
    intro p h0
    have h1 := inner_tangentialVector_eq (I := swModel) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)))
      sphericalWarpedSurfaceMap p
      (puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p)) (E_s p)
    rw [h0, inner_zero_left, hV_inner, (hEs_val p).1, mul_one] at h1
    have hnr_ne :
        ‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (swAmbMap_ne_zero p))
    exact mul_ne_zero hnr_ne p.1.2.ne' h1.symm
  have hnorm_ne : ∀ p : swDomain,
      immersionNormalPart swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p
        (puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p)) ≠ 0 := by
    intro p h0
    rw [immersionNormalPart_eq_zero_iff_mem_range] at h0
    rcases h0 with ⟨v, hv⟩
    have hv' : mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) sphericalWarpedSurfaceMap p v =
        puncturedEuclideanUnitRadial 5 (sphericalWarpedSurfaceMap p) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (swAmbMap p)).injective hv
    let r := ‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖
    have hs_pos : 0 < p.1.1 := p.1.2
    have hr_eq : r = Real.sqrt (1 + p.1.1 ^ 2) := sphericalWarpedSurface_norm_eq p
    have hr_pos : 0 < r := by rw [hr_eq]; exact Real.sqrt_pos.mpr (by nlinarith)
    have hv_norm : inner ℝ v v = 1 := by
      have h1 := hφ_iso.inner_mfderiv p v v
      rw [hv', real_inner_self_eq_norm_sq, norm_puncturedEuclideanUnitRadial, one_pow] at h1
      exact h1.symm
    have h_v1 : v.1 = r⁻¹ * p.1.1 := by
      have h1 := hV_inner p (E_s p)
      rw [← hv', hφ_iso.inner_mfderiv, hmet_eq, (hEs_val p).1, (hEs_val p).2] at h1
      linarith
    have h_v2 : v.2 = 0 := by
      let e_t : TangentSpace swModel p := (0, (1 : ℝ))
      have h1 := hV_inner p e_t
      rw [← hv', hφ_iso.inner_mfderiv, hmet_eq] at h1
      dsimp only [e_t] at h1
      have hmul : (5 / 2 : ℝ) * p.1.1 ^ 2 * v.2 = 0 := by linarith
      have hfac : (5 / 2 : ℝ) * p.1.1 ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hmul).resolve_left hfac
    have hv_sq : v.1 * v.1 + (5 / 2 : ℝ) * p.1.1 ^ 2 * (v.2 * v.2) = 1 := by
      rwa [hmet_eq] at hv_norm
    rw [h_v1, h_v2] at hv_sq
    have hr_sq : r ^ 2 = 1 + p.1.1 ^ 2 := by rw [hr_eq, Real.sq_sqrt (by nlinarith)]
    have hcontra : p.1.1 ^ 2 = r ^ 2 := by
      have hne2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
      field_simp [hne2] at hv_sq
      linarith
    linarith
  let lam : swBaseOpens → ℝ := fun s ↦ Real.sqrt (5 / 2) * (s : ℝ)
  have hlam_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ lam :=
    contMDiff_const.mul (contMDiff_subtype_val (n := ∞))
  have hwarp : let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) swBaseOpens
      IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ lam := by
    let _ := instRiemannianBundleOpen (I := 𝓘(ℝ, ℝ)) swBaseOpens
    refine ⟨fun p v w ↦ ?_⟩
    rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply,
      inner_tangentSpace_open swBaseOpens p.1 v.1 w.1,
      tangentSpaceOpenEquiv_apply p.1 v.1, tangentSpaceOpenEquiv_apply p.1 w.1]
    change inner ℝ v w =
      inner ℝ (v.1 : ℝ) (w.1 : ℝ) + (lam p.1) ^ 2 * inner ℝ (v.2 : ℝ) (w.2 : ℝ)
    rw [RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, hmet_eq]
    have hlam_sq : (lam p.1) ^ 2 = (5 / 2 : ℝ) * p.1.1 ^ 2 := by
      dsimp only [lam]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hlam_sq]
    ring
  obtain ⟨_, hAT_Es⟩ := IsWarpedProduct.isAntiTorquedField_warpedHorizontalLift
    (fun s ↦ (hlam_sm s).mdifferentiableAt (by simp)) hwarp
  have hderiv_lam : ∀ p : swDomain,
      deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p.1).symm) (p.1 : ℝ) / lam p.1 = (p.1.1)⁻¹ := by
    intro p
    have hext_symm : ∀ y ∈ (chartAt ℝ p.1).source, (extChartAt 𝓘(ℝ, ℝ) p.1).symm (y : ℝ) = y := by
      intro y hy
      have hy' : y ∈ (extChartAt 𝓘(ℝ, ℝ) p.1).source := by simpa using hy
      exact (extChartAt 𝓘(ℝ, ℝ) p.1).left_inv hy'
    have hev : (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p.1).symm) =ᶠ[𝓝 (p.1 : ℝ)]
        fun t : ℝ ↦ Real.sqrt (5 / 2) * t := by
      rw [← swBaseOpens.2.isOpenEmbedding_subtypeVal.map_nhds_eq p.1, Filter.eventuallyEq_map]
      filter_upwards [chart_source_mem_nhds ℝ p.1] with y hy
      simp only [Function.comp_apply, hext_symm y hy, lam]
    have hd : HasDerivAt (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p.1).symm) (Real.sqrt (5 / 2)) (p.1 : ℝ) := by
      have hd0 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (5 / 2) * t) (Real.sqrt (5 / 2) * 1) (p.1 : ℝ) :=
        (hasDerivAt_id (p.1 : ℝ)).const_mul _
      rw [mul_one] at hd0
      exact hd0.congr_of_eventuallyEq hev
    rw [hd.deriv]
    dsimp only [lam]
    have hrt_ne : Real.sqrt (5 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hrt_ne, p.1.2.ne']
  have hEs_cov : ∀ (p : swDomain) (u : TangentSpace swModel p),
      leviCivitaConnection swModel swDomain E_s p u =
        (p.1.1)⁻¹ • (u - inner ℝ u (E_s p) • E_s p) := by
    intro p u
    have h1 := hAT_Es.leviCivitaConnection_apply p u
    dsimp only [E_s] at h1 ⊢
    rw [h1, hderiv_lam p]
  exact ⟨htan_ne, hnorm_ne, hEs_inner, hEs_cov, hV_inner⟩

private theorem exists_smooth_swVectorField_eq
    (p : swDomain) (w : TangentSpace swModel p) :
    ∃ X : Π q : swDomain, TangentSpace swModel q,
      ContMDiff swModel swModel.tangent ∞ (T% X) ∧ X p = w := by
  let c₁ : ℝ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ)) ((tangentSpaceOpenEquiv p.1) w.1)
  let c₂ : ℝ := (w.2 : ℝ)
  let X₁ : Π s : swBaseOpens, TangentSpace 𝓘(ℝ, ℝ) s :=
    fun s ↦ c₁ • openRealUnitField swBaseOpens s
  let X₂ : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y :=
    fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm c₂
  refine ⟨prodVectorField X₁ X₂, ?_, ?_⟩
  · have hX₂_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% X₂) := by
      intro y
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, ?_⟩
      have hfun : (fun z : ℝ ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) y
          ⟨z, X₂ z⟩).2) = fun _ : ℝ ↦ c₂ := by
        funext z
        dsimp only [X₂]
        rw [← (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) y).continuousLinearMapAt_apply_of_mem
          (R := ℝ) (mem_univ z),
          TangentBundle.continuousLinearMapAt_model_space, NormedSpace.fromTangentSpace_symm_apply]
        rfl
      rw [hfun]
      exact contMDiffAt_const
    exact contMDiff_prodVectorField
      (contMDiff_const.smul_section (contMDiff_openRealUnitField swBaseOpens)) hX₂_sm
  · have h1 := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) X₁ X₂ p
    rw [tangentSpaceProdEquiv_apply] at h1
    have h1_fst : (prodVectorField X₁ X₂ p).1 = X₁ p.1 :=
      congrArg (@Prod.fst (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)) h1
    have hw1 : (prodVectorField X₁ X₂ p).1 = w.1 := by
      have hstep1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ))
          ((tangentSpaceOpenEquiv p.1) (prodVectorField X₁ X₂ p).1) =
          c₁ • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ))
            ((tangentSpaceOpenEquiv p.1) (openRealUnitField swBaseOpens p.1)) := by
        rw [h1_fst]
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ))
            ((tangentSpaceOpenEquiv p.1) (c₁ • openRealUnitField swBaseOpens p.1)) = _
        rw [(tangentSpaceOpenEquiv p.1).map_smul,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ)).map_smul]
      have hunit1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ))
          ((tangentSpaceOpenEquiv p.1) (openRealUnitField swBaseOpens p.1)) = (1 : ℝ) := by
        rw [tangentSpaceOpenEquiv_openRealUnitField,
          ContinuousLinearEquiv.apply_symm_apply]
      have hval : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ))
          ((tangentSpaceOpenEquiv p.1) (prodVectorField X₁ X₂ p).1) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ))
            ((tangentSpaceOpenEquiv p.1) w.1) := by
        rw [hstep1, hunit1, smul_eq_mul, mul_one]
      exact (tangentSpaceOpenEquiv p.1).injective
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ)).injective hval)
    have hw2 : (prodVectorField X₁ X₂ p).2 = w.2 := by
      have h1_snd : ((prodVectorField X₁ X₂ p).2 : ℝ) = c₂ := by
        have hs := congrArg (@Prod.snd (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)) h1
        dsimp only [X₂] at hs
        exact (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2) hs).trans
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).apply_symm_apply c₂)
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).injective
        (h1_snd.trans ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).apply_symm_apply w.2).symm)
    exact Prod.ext hw1 hw2

private theorem sphericalWarpedSurface_pullback_rad_and_dψ
    (g_sw : ContMDiffRiemannianMetric swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x))
    (ψ : C^∞⟮swModel, swDomain; 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)),
      WithMetric (puncturedEuclideanMetric 5)⟯)
    (hψ_coe : (ψ : swDomain → WithMetric (puncturedEuclideanMetric 5)) =
      sphericalWarpedSurfaceMap)
    (X : Π q : swDomain, TangentSpace swModel q)
    (hX_sm : ContMDiff swModel swModel.tangent ∞ (T% X))
    (p : swDomain) (u : TangentSpace swModel p) :
    let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle swModel 1 (ℝ × ℝ) SwTangent := swBundle1 g_sw
    SwMetricProp g_sw →
    ((CovariantDerivative.pullback swModel
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
          (WithMetric (puncturedEuclideanMetric 5))) ψ)
        (fun q ↦ puncturedEuclideanRadial 5 (ψ q)) p u =
      mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u) ∧
    ((CovariantDerivative.pullback swModel
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
          (WithMetric (puncturedEuclideanMetric 5))) ψ)
        (fun q ↦ mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q (X q)) p u =
      mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p
        (leviCivitaConnection swModel swDomain X p u) +
      manifoldSecondFundamentalForm swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u (X p)) := by
  intro _ _ hmet_eq
  have hψ_iso : IsIsometricImmersion swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 2 ψ := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨ψ.contMDiff.of_le (by simp), fun q a b ↦ ?_⟩
    rw [hψ_coe, sphericalWarpedSurface_inner_mfderiv]
    exact (hmet_eq q a b).symm
  refine ⟨?_, ?_⟩
  · rw [← pullbackCovDeriv_def, pullbackCovDeriv_def, pullback_comp_apply
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) _) ψ
      (ψ.contMDiff.mdifferentiable (by simp) p)
      ((contMDiff_puncturedEuclideanRadial 5 (ψ p)).mdifferentiableAt (by simp)) u]
    have hcon := ((isConcircularField_iff _ _ _).mp
      (isConcircularField_puncturedEuclideanRadial 5)) (ψ p)
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u)
    change (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      (WithMetric (puncturedEuclideanMetric 5))) (puncturedEuclideanRadial 5) (ψ p)
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u) =
      mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u
    simpa using hcon
  · rw [← pullbackCovDeriv_def]
    exact pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      hψ_iso ((hX_sm p).mdifferentiableAt (by simp)) u

private theorem sphericalWarpedSurface_mvfderiv_rad_inner
    (g_sw : ContMDiffRiemannianMetric swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x))
    (ψ : C^∞⟮swModel, swDomain; 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)),
      WithMetric (puncturedEuclideanMetric 5)⟯)
    (hψ_coe : (ψ : swDomain → WithMetric (puncturedEuclideanMetric 5)) =
      sphericalWarpedSurfaceMap)
    (X : Π q : swDomain, TangentSpace swModel q)
    (hX_sm : ContMDiff swModel swModel.tangent ∞ (T% X))
    (p : swDomain) (u : TangentSpace swModel p) :
    let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle swModel 1 (ℝ × ℝ) SwTangent := swBundle1 g_sw
    SwMetricProp g_sw →
    (∀ v : TangentSpace swModel p,
      inner ℝ (puncturedEuclideanRadial 5 (ψ p))
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p v) =
        p.1.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) v) ∧
    (mvfderiv swModel
        (fun q : swDomain ↦
          inner ℝ (puncturedEuclideanRadial 5 (ψ q))
            (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q (X q))) p u =
      inner ℝ u (X p) +
        p.1.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)
          (leviCivitaConnection swModel swDomain X p u)) := by
  intro _ _ hmet_eq
  obtain ⟨_, _, hEs_inner, hEs_cov, hV_inner⟩ :=
    sphericalWarpedSurface_tangential_and_covDeriv g_sw hmet_eq
  have hEs_sm : ContMDiff swModel swModel.tangent ∞
      (T% (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens)) :=
    contMDiff_warpedHorizontalLift 𝓘(ℝ, ℝ) (N := ℝ) swBaseOpens
  have hrad_tan_all : ∀ (q : swDomain) (v : TangentSpace swModel q),
      inner ℝ (puncturedEuclideanRadial 5 (ψ q))
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q v) =
        q.1.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens q) v := by
    intro q v
    have hne : ((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5)) ≠ 0 := by
      rw [hψ_coe]; exact swAmbMap_ne_zero q
    have hunit : puncturedEuclideanUnitRadial 5 (ψ q) =
        ‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ •
          puncturedEuclideanRadial 5 (ψ q) := by
      rw [puncturedEuclideanUnitRadial_def, unitField_apply, norm_puncturedEuclideanRadial]
    have h1 : inner ℝ (puncturedEuclideanUnitRadial 5 (ψ q))
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q v) =
        ‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ * (q.1.1 * v.1) := by
      rw [hψ_coe]; exact hV_inner q v
    rw [hunit, inner_smul_left, RCLike.conj_to_real] at h1
    have hnr_ne : ‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr hne
    rw [hEs_inner q v]
    have h2 : ‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖ *
        (‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ *
          inner ℝ (puncturedEuclideanRadial 5 (ψ q))
            (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q v)) =
        ‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖ *
        (‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖⁻¹ *
          (q.1.1 * v.1)) :=
      congrArg (‖((ψ q).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖ * ·) h1
    rwa [← mul_assoc, mul_inv_cancel₀ hnr_ne, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hnr_ne, one_mul] at h2
  refine ⟨hrad_tan_all p, ?_⟩
  have hfn_eq : (fun q : swDomain ↦
      inner ℝ (puncturedEuclideanRadial 5 (ψ q))
        (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q (X q))) =
      fun q : swDomain ↦
        (q.1 : ℝ) * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens q) (X q) := by
    ext q
    exact hrad_tan_all q (X q)
  rw [hfn_eq]
  have hs_md : MDifferentiableAt swModel 𝓘(ℝ, ℝ) (fun q : swDomain ↦ (q.1 : ℝ)) p :=
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) p.1).comp p
      mdifferentiableAt_fst
  have hs_mf : mvfderiv swModel (fun q : swDomain ↦ (q.1 : ℝ)) p u = u.1 := by
    change mfderiv swModel 𝓘(ℝ, ℝ) (Subtype.val ∘ Prod.fst) p u = u.1
    rw [mfderiv_comp_apply p
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) p.1)
      mdifferentiableAt_fst u, mfderiv_fst, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact tangentSpaceOpenEquiv_apply p.1 u.1
  have hEs_md : MDifferentiableAt swModel swModel.tangent
      (T% (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens)) p :=
    (hEs_sm p).mdifferentiableAt (by simp)
  have hX_md : MDifferentiableAt swModel swModel.tangent (T% X) p :=
    (hX_sm p).mdifferentiableAt (by simp)
  have hu_Es : inner ℝ u (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) = u.1 :=
    (real_inner_comm (x := u) (y := warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)).symm.trans
      (hEs_inner p u)
  have hm_prod := congrArg (fun L : TangentSpace swModel p →L[ℝ] ℝ ↦ L u)
    (hs_md.hasMFDerivAt.mul (mdifferentiableAt_inner hEs_md hX_md).hasMFDerivAt).mfderiv
  erw [add_apply, smul_apply, smul_apply, hs_mf, smul_eq_mul, smul_eq_mul] at hm_prod
  change mvfderiv swModel
      (fun q : swDomain ↦
        (q.1 : ℝ) * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens q) (X q)) p u =
    p.1.1 * mvfderiv swModel
        (fun x : swDomain ↦ inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens x) (X x)) p u +
      inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) (X p) * u.1 at hm_prod
  have hm_in := (isMetricCompatible_leviCivitaConnection swModel).mvfderiv_inner_eq
    (FiberBundle.extend (ℝ × ℝ) u) hEs_md hX_md
  dsimp only at hm_in
  rw [FiberBundle.extend_apply_self] at hm_in
  rw [hm_in, hEs_cov p u, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real] at hm_prod
  have hs_ne : p.1.1 ≠ 0 := p.1.2.ne'
  have hc : p.1.1 * ((p.1.1)⁻¹ *
      (inner ℝ u (X p) - inner ℝ u (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) *
        inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) (X p))) =
      inner ℝ u (X p) - inner ℝ u (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) *
        inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) (X p) := by
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  calc mvfderiv swModel
        (fun q : swDomain ↦
          (q.1 : ℝ) * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens q) (X q)) p u
      = u.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) (X p) +
          p.1.1 * ((p.1.1)⁻¹ *
            (inner ℝ u (X p) - inner ℝ u (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) *
              inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p) (X p)) +
            inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)
              (leviCivitaConnection swModel swDomain X p u)) := by
          rw [hm_prod]; ring
    _ = inner ℝ u (X p) +
          p.1.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)
            (leviCivitaConnection swModel swDomain X p u) := by
          rw [mul_add, hc, hu_Es]; ring

private theorem sphericalWarpedSurface_secondFundamentalForm_orth
    (g_sw : ContMDiffRiemannianMetric swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x))
    (ψ : C^∞⟮swModel, swDomain; 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)),
      WithMetric (puncturedEuclideanMetric 5)⟯)
    (hψ_coe : (ψ : swDomain → WithMetric (puncturedEuclideanMetric 5)) =
      sphericalWarpedSurfaceMap)
    (p : swDomain) (u w : TangentSpace swModel p) :
    let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle swModel 1 (ℝ × ℝ) SwTangent := swBundle1 g_sw
    SwMetricProp g_sw →
    inner ℝ (puncturedEuclideanUnitRadial 5 (ψ p))
      (manifoldSecondFundamentalForm swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
        ψ p u w) = 0 := by
  intro _ _ hmet_eq
  obtain ⟨X, hX_sm, hXp⟩ := exists_smooth_swVectorField_eq p w
  obtain ⟨hrad_tan, h_rhs⟩ :=
    sphericalWarpedSurface_mvfderiv_rad_inner g_sw ψ hψ_coe X hX_sm p u hmet_eq
  obtain ⟨hpb_rad, hgauss⟩ :=
    sphericalWarpedSurface_pullback_rad_and_dψ g_sw ψ hψ_coe X hX_sm p u hmet_eq
  have hmetric_pb := (isMetricCompatible_leviCivitaConnection
    𝓘(ℝ, EuclideanSpace ℝ (Fin 5))).pullback ψ (ψ.contMDiff.mdifferentiable (by simp))
  have h_lhs := hmetric_pb.mvfderiv_inner_eq
    (V := ((ψ : swDomain → WithMetric (puncturedEuclideanMetric 5)) *ᵖ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) :
        WithMetric (puncturedEuclideanMetric 5) → Type _)))
    (σ := fun q ↦ puncturedEuclideanRadial 5 (ψ q))
    (τ := fun q ↦ mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q (X q))
    (fun _ ↦ u)
    (mdifferentiableAt_pullback_comp ψ (contMDiff_puncturedEuclideanRadial 5) p)
    (mdifferentiableAt_pullback_mfderiv ψ hX_sm p)
  dsimp only at h_lhs
  have h_term1 : inner ℝ (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u)
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p (X p)) =
      inner ℝ u (X p) := by
    rw [hψ_coe]
    exact (sphericalWarpedSurface_inner_mfderiv p u (X p)).trans (hmet_eq p u (X p)).symm
  have h1a : inner ℝ ((CovariantDerivative.pullback swModel
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
        (WithMetric (puncturedEuclideanMetric 5))) ψ)
      (fun q ↦ puncturedEuclideanRadial 5 (ψ q)) p u)
      (mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p (X p)) = inner ℝ u (X p) :=
    (congrArg (inner ℝ · _) hpb_rad).trans h_term1
  have h1b : inner ℝ (puncturedEuclideanRadial 5 (ψ p))
      ((CovariantDerivative.pullback swModel
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
          (WithMetric (puncturedEuclideanMetric 5))) ψ)
        (fun q ↦ mfderiv swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ q (X q)) p u) =
      p.1.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)
        (leviCivitaConnection swModel swDomain X p u) +
      inner ℝ (puncturedEuclideanRadial 5 (ψ p))
        (manifoldSecondFundamentalForm swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u (X p)) :=
    (congrArg (inner ℝ (puncturedEuclideanRadial 5 (ψ p))) hgauss).trans
      ((inner_add_right _ _ _).trans
        (congrArg (· + _) (hrad_tan (leviCivitaConnection swModel swDomain X p u))))
  have heq : inner ℝ u (X p) +
      p.1.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)
        (leviCivitaConnection swModel swDomain X p u) =
      (inner ℝ u (X p) +
        p.1.1 * inner ℝ (warpedHorizontalLift 𝓘(ℝ, ℝ) swBaseOpens p)
          (leviCivitaConnection swModel swDomain X p u)) +
      inner ℝ (puncturedEuclideanRadial 5 (ψ p))
        (manifoldSecondFundamentalForm swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u (X p)) :=
    h_rhs.symm.trans (h_lhs.trans ((congrArg₂ (· + ·) h1a h1b).trans (add_assoc _ _ _).symm))
  have hrad_orth : inner ℝ (puncturedEuclideanRadial 5 (ψ p))
      (manifoldSecondFundamentalForm swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ψ p u w) = 0 := by
    rw [← hXp]
    exact add_left_cancel (heq.symm.trans (add_zero _).symm)
  rw [puncturedEuclideanUnitRadial_def, unitField_apply, inner_smul_left,
    RCLike.conj_to_real, hrad_orth, mul_zero]

private theorem sphericalWarpedSurface_isProperRectifying
    (g_sw : ContMDiffRiemannianMetric swModel ∞ (ℝ × ℝ)
      (fun x : swDomain ↦ TangentSpace swModel x)) :
    let : RiemannianBundle (fun x : swDomain ↦ TangentSpace swModel x) := ⟨g_sw.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle swModel ∞ (ℝ × ℝ)
        (fun x : swDomain ↦ TangentSpace swModel x) :=
      Bundle.instIsContMDiffRiemannianBundle g_sw
    (∀ (p : swDomain) (v w : TangentSpace swModel p),
      inner ℝ v w = v.1 * w.1 + (5 / 2 : ℝ) * p.1.1 ^ 2 * (v.2 * w.2)) →
    IsProperRectifyingSubmanifold swModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      (puncturedEuclideanUnitRadial 5) sphericalWarpedSurfaceMap := by
  intro _ _ hmet_eq
  obtain ⟨htan_ne, hnorm_ne, _, _, _⟩ :=
    sphericalWarpedSurface_tangential_and_covDeriv g_sw hmet_eq
  let ψ : C^∞⟮swModel, swDomain; 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)),
      WithMetric (puncturedEuclideanMetric 5)⟯ :=
    ⟨sphericalWarpedSurfaceMap, contMDiff_sphericalWarpedSurfaceMap⟩
  rw [isProperRectifyingSubmanifold_iff, isRectifyingSubmanifold_iff]
  refine ⟨⟨fun y ↦ (isAntiTorquedField_puncturedEuclideanUnitRadial 5).ne_zero y,
    hnorm_ne, fun p ξ hξ ↦ ?_⟩, htan_ne⟩
  rw [firstNormalSpace_def] at hξ
  refine Submodule.span_induction
    (fun _ ⟨u, w, huw⟩ ↦ by
      rw [huw]
      exact sphericalWarpedSurface_secondFundamentalForm_orth g_sw ψ rfl p u w hmet_eq)
    (inner_zero_right _) (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
    (fun a _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hξ

/-- **Example 5.3 & Remark 5.4**: $\Psi(s, t) = (1, \frac{s}{\sqrt{2}}\cos t,
\frac{s}{\sqrt{2}}\sin t, \frac{s}{\sqrt{2}}\cos(2t), \frac{s}{\sqrt{2}}\sin(2t))$ is a smooth
isometric immersion $(0, \infty) \times \mathbb{R} \to \mathbb{E}^5 \setminus \{0\}$ satisfying
$\|\Psi(s, t)\| = \sqrt{1 + s^2}$, inducing the warped-product metric
$ds^2 + \frac{5}{2} s^2\,dt^2$, and defining a proper rectifying submanifold with radial
anti-torqued axis $V(x) = \|x\|^{-1} x$. -/
theorem sphericalWarpedSurface_norm_and_warpedMetric :
    let J_pos : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
    let M_sw := J_pos × ℝ
    let I_sw := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
    have : ContMDiff I_sw 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞ sphericalWarpedSurfaceMap := by
      refine WithMetric.contMDiff_toWithMetric.comp ?_
      rw [← ContMDiff.subtypeVal_comp_iff (puncturedEuclideanOpens 5)]
      exact contMDiff_swAmbMap
    (∀ p : M_sw,
      ‖((sphericalWarpedSurfaceMap p).ofWithMetric : EuclideanSpace ℝ (Fin 5))‖ =
        Real.sqrt (1 + p.1.1 ^ 2)) ∧
      ∃ (g_sw : ContMDiffRiemannianMetric I_sw ∞ (ℝ × ℝ)
          (fun x : M_sw ↦ TangentSpace I_sw x)),
        let : RiemannianBundle (fun x : M_sw ↦ TangentSpace I_sw x) := ⟨g_sw.toRiemannianMetric⟩
        let : IsContMDiffRiemannianBundle I_sw ∞ (ℝ × ℝ)
            (fun x : M_sw ↦ TangentSpace I_sw x) :=
          Bundle.instIsContMDiffRiemannianBundle g_sw
        IsIsometricImmersion I_sw 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞ sphericalWarpedSurfaceMap ∧
          (∀ (p : M_sw) (v w : TangentSpace I_sw p),
            (g_sw.inner p) v w = v.1 * w.1 + (5 / 2 : ℝ) * p.1.1 ^ 2 * (v.2 * w.2)) ∧
          IsProperRectifyingSubmanifold I_sw 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
            (puncturedEuclideanUnitRadial 5) sphericalWarpedSurfaceMap := by
  intro J_pos M_sw I_sw hsm
  let g_amb_met := (WithMetric.metric (g := puncturedEuclideanMetric 5) (n := ∞))
  let g_sw := g_amb_met.pullback sphericalWarpedSurfaceMap hsm
    sphericalWarpedSurface_mfderiv_injective
  refine ⟨sphericalWarpedSurface_norm_eq, g_sw, ?_⟩
  intro _ _
  have hmet_eq : ∀ (p : M_sw) (v w : TangentSpace I_sw p),
      (g_sw.inner p) v w = v.1 * w.1 + (5 / 2 : ℝ) * p.1.1 ^ 2 * (v.2 * w.2) := by
    intro p v w
    rw [g_amb_met.pullback_inner sphericalWarpedSurfaceMap hsm
      sphericalWarpedSurface_mfderiv_injective p v w]
    exact sphericalWarpedSurface_inner_mfderiv p v w
  have hφ_iso : IsIsometricImmersion I_sw 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ∞
      sphericalWarpedSurfaceMap := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hsm, fun p v w ↦ ?_⟩
    rw [sphericalWarpedSurface_inner_mfderiv]
    exact (hmet_eq p v w).symm
  exact ⟨hφ_iso, hmet_eq,
    sphericalWarpedSurface_isProperRectifying g_sw (fun p v w ↦ hmet_eq p v w)⟩

end Example53

end Papers.arxiv_2404_16788

end
