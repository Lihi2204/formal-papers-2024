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

/-!
# Explicit Submanifold Examples in Punctured Euclidean Spaces

Formalization of Examples 4.3, 4.5, and 4.6 of Aydin,
Mihai, and Özgür, *"Rectifying submanifolds of Riemannian manifolds with anti-torqued axis"*
(`arXiv:2404.16788v1`).

## Main declarations

- `Papers.arxiv_2404_16788.cliffordTorusImmersion`,
  `Papers.arxiv_2404_16788.cliffordTorus_tangential_eq_zero_and_umbilic`: Example 4.3, the
  Clifford torus $\mathbb{S}^1(r_1) \times \mathbb{S}^1(r_2) \hookrightarrow \mathbb{E}^4 \setminus
  \{0\}$ ($r_1^2 + r_2^2 = 1$), verifying $V^\top = 0$, normal-parallelism and umbilicity of
  $V^\perp$, and $A_{V^\perp} = -\mathrm{Id}$.
- `Papers.arxiv_2404_16788.tangentDevelopableMap`,
  `tangentDevelopable_normal_eq_zero_and_det_zero`: Example 4.5, the tangent developable $r(s,
  t) = c(s) + t c'(s)$ of a unit-speed
  geodesic circle in $\mathbb{E}^3 \setminus \{0\}$, verifying $V^\perp = 0$ and $\det(A_\xi) = 0$.
- `Papers.arxiv_2404_16788.quadraticConeMap`,
  `quadraticCone_normal_eq_zero_and_det_zero`: Example 4.6, the quadratic cone $x_1^2 + \dots +
  x_d^2 - x_{d+1}^2 = 0$ in
  $\mathbb{E}^{d+1} \setminus \{0\}$, verifying $V^\perp = 0$ and $\det(A_\xi) = 0$.

## Source correspondence (`main.tex`)

- Example 4.3 (lines 372–386): `cliffordTorusImmersion`,
  `cliffordTorus_tangential_eq_zero_and_umbilic`.
- Example 4.5 (`\label{tang-dev}`, lines 396–402): `tangentDevelopableMap`,
  `tangentDevelopable_normal_eq_zero_and_det_zero`.
- Example 4.6 (`\label{anti-cone}`, lines 404–410): `quadraticConeMap`,
  `quadraticCone_normal_eq_zero_and_det_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Metric Module Set TopologicalSpace
open PaperLib.Geometry.Riemannian
open VectorField Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2404_16788

/-! ### 1. Euclidean coordinate helpers for explicit immersions -/

section EuclideanHelpers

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

private theorem hasFDerivAt_eucVec_apply_ofLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (f' : Fin d → E →L[ℝ] ℝ) (w : E) (i : Fin d) :
    (((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi f')) w).ofLp i = f' i w := rfl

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

end EuclideanHelpers

local instance instT2SpaceWithMetricPunctured (d : ℕ) :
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

/-! ### 2. Example 4.3: Clifford torus in $\mathbb{E}^4 \setminus \{0\}$ ($V^\top = 0$) -/

section CliffordTorus

/-- **Example 4.3**: Parametrization of the Clifford torus
$\mathbb{S}^1(r_1) \times \mathbb{S}^1(r_2) \hookrightarrow \mathbb{E}^4 \setminus \{0\}$
($r_1^2 + r_2^2 = 1$), sending $(\theta_1, \theta_2) \in \mathbb{E}^2$ to
$(r_1 \cos(\theta_1/r_1), r_1 \sin(\theta_1/r_1),
r_2 \cos(\theta_2/r_2), r_2 \sin(\theta_2/r_2))$. -/
def cliffordTorusImmersion (r₁ r₂ : ℝ) (_ : r₁ ≠ 0) (_ : r₂ ≠ 0)
    (hr : r₁ ^ 2 + r₂ ^ 2 = 1) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2);
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
      WithMetric (puncturedEuclideanMetric 4)⟯ :=
  ⟨fun θ ↦
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun x ↦
      eucVec ![r₁ * Real.cos (x.ofLp 0 / r₁), r₁ * Real.sin (x.ofLp 0 / r₁),
        r₂ * Real.cos (x.ofLp 1 / r₂), r₂ * Real.sin (x.ofLp 1 / r₂)]
    WithMetric.toWithMetric (puncturedEuclideanMetric 4)
      ⟨g θ, by
        rw [mem_puncturedEuclideanOpens_iff]
        intro h0
        have h0' : ∑ i : Fin 4, (g θ).ofLp i ^ 2 = 0 := by simp [h0]
        have hsq : (r₁ * Real.cos (θ.ofLp 0 / r₁)) ^ 2 +
            (r₁ * Real.sin (θ.ofLp 0 / r₁)) ^ 2 +
            (r₂ * Real.cos (θ.ofLp 1 / r₂)) ^ 2 +
            (r₂ * Real.sin (θ.ofLp 1 / r₂)) ^ 2 = 0 := by
          simpa [g, Fin.sum_univ_four, add_assoc] using h0'
        have hid1 : (r₁ * Real.cos (θ.ofLp 0 / r₁)) ^ 2 +
            (r₁ * Real.sin (θ.ofLp 0 / r₁)) ^ 2 = r₁ ^ 2 := by
          calc _ = r₁ ^ 2 * (Real.cos (θ.ofLp 0 / r₁) ^ 2 + Real.sin (θ.ofLp 0 / r₁) ^ 2) := by ring
            _ = r₁ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
            _ = r₁ ^ 2 := mul_one _
        have hid2 : (r₂ * Real.cos (θ.ofLp 1 / r₂)) ^ 2 +
            (r₂ * Real.sin (θ.ofLp 1 / r₂)) ^ 2 = r₂ ^ 2 := by
          calc _ = r₂ ^ 2 * (Real.cos (θ.ofLp 1 / r₂) ^ 2 + Real.sin (θ.ofLp 1 / r₂) ^ 2) := by ring
            _ = r₂ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
            _ = r₂ ^ 2 := mul_one _
        linarith⟩, by
    refine WithMetric.contMDiff_toWithMetric.comp ?_
    rw [← ContMDiff.subtypeVal_comp_iff (puncturedEuclideanOpens 4)]
    refine (contDiff_eucVec fun i ↦ ?_).contMDiff
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cos.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const r₁))
    · exact contDiff_const.mul (Real.contDiff_sin.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const r₁))
    · exact contDiff_const.mul (Real.contDiff_cos.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const r₂))
    · exact contDiff_const.mul (Real.contDiff_sin.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const r₂))⟩

private theorem cliffordTorusImmersion_ofWithMetric_val (r₁ r₂ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hr : r₁ ^ 2 + r₂ ^ 2 = 1) (θ : EuclideanSpace ℝ (Fin 2)) :
    ((cliffordTorusImmersion r₁ r₂ hr₁ hr₂ hr θ).ofWithMetric : EuclideanSpace ℝ (Fin 4)) =
      eucVec ![r₁ * Real.cos (θ.ofLp 0 / r₁), r₁ * Real.sin (θ.ofLp 0 / r₁),
        r₂ * Real.cos (θ.ofLp 1 / r₂), r₂ * Real.sin (θ.ofLp 1 / r₂)] := rfl

/-- **Example 4.3**: On the Clifford torus
$\varphi : \mathbb{E}^2 \to \mathbb{E}^4 \setminus \{0\}$ ($r_1^2 + r_2^2 = 1$), the radial unit
anti-torqued field $V(x) = \|x\|^{-1} x$ satisfies $V^\top = 0$ identically, $V^\perp$ is
normal-parallel and umbilical with $A_{V^\perp} = -\mathrm{Id}$, and $\|\varphi(\theta)\| = 1$. -/
theorem cliffordTorus_tangential_eq_zero_and_umbilic (r₁ r₂ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hr : r₁ ^ 2 + r₂ ^ 2 = 1) :
    let φ := cliffordTorusImmersion r₁ r₂ hr₁ hr₂ hr
    let V := puncturedEuclideanUnitRadial 4
    let V_norm : Π θ : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (φ θ) :=
      fun θ ↦ immersionNormalPart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ (V (φ θ))
    IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ φ ∧
      (∀ θ, ‖(φ θ).ofWithMetric.1‖ = 1) ∧
      (∀ θ, tangentialVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ (V (φ θ)) = 0) ∧
      IsNormalParallel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ V_norm ∧
      IsUmbilicalDirection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ V_norm ∧
      ∀ θ, immersionShapeOperator 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ (V_norm θ) = (-1 : ℝ) • LinearMap.id := by
  intro φ V V_norm
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun x ↦
    eucVec ![r₁ * Real.cos (x.ofLp 0 / r₁), r₁ * Real.sin (x.ofLp 0 / r₁),
      r₂ * Real.cos (x.ofLp 1 / r₂), r₂ * Real.sin (x.ofLp 1 / r₂)]
  have hg_norm : ∀ θ, ‖g θ‖ = 1 := fun θ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp only [g, Fin.sum_univ_four, eucVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs, add_assoc]
    have hid1 : (r₁ * Real.cos (θ.ofLp 0 / r₁)) ^ 2 +
        (r₁ * Real.sin (θ.ofLp 0 / r₁)) ^ 2 = r₁ ^ 2 := by
      calc _ = r₁ ^ 2 * (Real.cos (θ.ofLp 0 / r₁) ^ 2 + Real.sin (θ.ofLp 0 / r₁) ^ 2) := by ring
        _ = r₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hid2 : (r₂ * Real.cos (θ.ofLp 1 / r₂)) ^ 2 +
        (r₂ * Real.sin (θ.ofLp 1 / r₂)) ^ 2 = r₂ ^ 2 := by
      calc _ = r₂ ^ 2 * (Real.cos (θ.ofLp 1 / r₂) ^ 2 + Real.sin (θ.ofLp 1 / r₂) ^ 2) := by ring
        _ = r₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith
  have hg_ne : ∀ θ, g θ ≠ 0 := fun θ h0 ↦ by
    have h1 := hg_norm θ; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hg_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ g := by
    refine (contDiff_eucVec fun i ↦ ?_).contMDiff
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cos.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const r₁))
    · exact contDiff_const.mul (Real.contDiff_sin.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const r₁))
    · exact contDiff_const.mul (Real.contDiff_cos.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const r₂))
    · exact contDiff_const.mul (Real.contDiff_sin.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const r₂))
  have hmf_g : ∀ (θ : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) g θ v =
        eucVec ![-(v.ofLp 0 * Real.sin (θ.ofLp 0 / r₁)), v.ofLp 0 * Real.cos (θ.ofLp 0 / r₁),
          -(v.ofLp 1 * Real.sin (θ.ofLp 1 / r₂)), v.ofLp 1 * Real.cos (θ.ofLp 1 / r₂)] := by
    intro θ v
    rw [mfderiv_eq_fderiv]
    let d0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (-Real.sin (θ.ofLp 0 / r₁)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    let d1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (Real.cos (θ.ofLp 0 / r₁)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    let d2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (-Real.sin (θ.ofLp 1 / r₂)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    let d3 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (Real.cos (θ.ofLp 1 / r₂)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    have hf : HasFDerivAt g
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![d0, d1, d2, d3])) θ := by
      refine hasFDerivAt_eucVec fun i ↦ ?_
      have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 / r₁)
          (r₁⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ := by
        simpa [div_eq_inv_mul] using
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul r₁⁻¹)
      have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 / r₂)
          (r₂⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ := by
        simpa [div_eq_inv_mul] using
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul r₂⁻¹)
      fin_cases i
      · have h := ((Real.hasDerivAt_cos (θ.ofLp 0 / r₁)).comp_hasFDerivAt θ hp0).const_mul r₁
        refine h.congr_fderiv ?_
        ext w; change _ = d0 w; simp only [d0, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
          smul_eq_mul]; field_simp [hr₁]
      · have h := ((Real.hasDerivAt_sin (θ.ofLp 0 / r₁)).comp_hasFDerivAt θ hp0).const_mul r₁
        refine h.congr_fderiv ?_
        ext w; change _ = d1 w; simp only [d1, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
          smul_eq_mul]; field_simp [hr₁]
      · have h := ((Real.hasDerivAt_cos (θ.ofLp 1 / r₂)).comp_hasFDerivAt θ hp1).const_mul r₂
        refine h.congr_fderiv ?_
        ext w; change _ = d2 w; simp only [d2, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
          smul_eq_mul]; field_simp [hr₂]
      · have h := ((Real.hasDerivAt_sin (θ.ofLp 1 / r₂)).comp_hasFDerivAt θ hp1).const_mul r₂
        refine h.congr_fderiv ?_
        ext w; change _ = d3 w; simp only [d3, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
          smul_eq_mul]; field_simp [hr₂]
    rw [hf.fderiv]
    change (((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![d0, d1, d2, d3])) v : EuclideanSpace ℝ (Fin 4)) =
      eucVec ![-(v.ofLp 0 * Real.sin (θ.ofLp 0 / r₁)), v.ofLp 0 * Real.cos (θ.ofLp 0 / r₁),
        -(v.ofLp 1 * Real.sin (θ.ofLp 1 / r₂)), v.ofLp 1 * Real.cos (θ.ofLp 1 / r₂)]
    ext i
    fin_cases i <;>
      simp [d0, d1, d2, d3, -neg_smul, EuclideanSpace.proj, PiLp.proj_apply] <;>
      ring
  have hmf_φ : ∀ (θ : EuclideanSpace ℝ (Fin 2))
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) θ),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ v :
        EuclideanSpace ℝ (Fin 4)) =
        eucVec ![-(v.ofLp 0 * Real.sin (θ.ofLp 0 / r₁)), v.ofLp 0 * Real.cos (θ.ofLp 0 / r₁),
          -(v.ofLp 1 * Real.sin (θ.ofLp 1 / r₂)), v.ofLp 1 * Real.cos (θ.ofLp 1 / r₂)] := by
    intro θ v
    have hφ_eq : (⇑φ : EuclideanSpace ℝ (Fin 2) →
        WithMetric (puncturedEuclideanMetric 4)) =
        fun y ↦ WithMetric.toWithMetric (puncturedEuclideanMetric 4)
          ⟨g y, (mem_puncturedEuclideanOpens_iff 4 (g y)).mpr (hg_ne y)⟩ := rfl
    rw [hφ_eq]
    exact (mfderiv_toPunctured_apply hg_sm hg_ne θ v).trans (hmf_g θ v)
  have hinner_φ : ∀ (θ : EuclideanSpace ℝ (Fin 2))
      (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) θ),
      inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ w) =
        inner ℝ v w := by
    intro θ v w
    rw [puncturedEuclidean_inner_eq 4 (φ θ)]
    have hv' : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((φ θ).ofWithMetric : EuclideanSpace ℝ (Fin 4))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ v) =
        eucVec ![-(v.ofLp 0 * Real.sin (θ.ofLp 0 / r₁)), v.ofLp 0 * Real.cos (θ.ofLp 0 / r₁),
          -(v.ofLp 1 * Real.sin (θ.ofLp 1 / r₂)), v.ofLp 1 * Real.cos (θ.ofLp 1 / r₂)] :=
      hmf_φ θ v
    have hw' : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((φ θ).ofWithMetric : EuclideanSpace ℝ (Fin 4))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ w) =
        eucVec ![-(w.ofLp 0 * Real.sin (θ.ofLp 0 / r₁)), w.ofLp 0 * Real.cos (θ.ofLp 0 / r₁),
          -(w.ofLp 1 * Real.sin (θ.ofLp 1 / r₂)), w.ofLp 1 * Real.cos (θ.ofLp 1 / r₂)] :=
      hmf_φ θ w
    rw [hv', hw', inner_eucVec]
    let v' : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace (𝕜 := ℝ) θ v
    let w' : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace (𝕜 := ℝ) θ w
    have hvw : inner ℝ v w = inner ℝ v' w' := rfl
    rw [hvw]
    dsimp only [v', w']
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
    have hc1 : Real.cos (θ.ofLp 0 / r₁) ^ 2 + Real.sin (θ.ofLp 0 / r₁) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hc2 : Real.cos (θ.ofLp 1 / r₂) ^ 2 + Real.sin (θ.ofLp 1 / r₂) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    calc _ = (w.ofLp 0 * v.ofLp 0) *
            (Real.sin (θ.ofLp 0 / r₁) ^ 2 + Real.cos (θ.ofLp 0 / r₁) ^ 2) +
          (w.ofLp 1 * v.ofLp 1) *
            (Real.sin (θ.ofLp 1 / r₂) ^ 2 + Real.cos (θ.ofLp 1 / r₂) ^ 2) := by ring
      _ = w.ofLp 0 * v.ofLp 0 + w.ofLp 1 * v.ofLp 1 := by
          rw [add_comm (Real.sin _ ^ 2), hc1, add_comm (Real.sin _ ^ 2), hc2]; ring
  have hφ_iso : IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ φ := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    exact ⟨φ.contMDiff, hinner_φ⟩
  have hφ_val : ∀ θ, ((φ θ).ofWithMetric : EuclideanSpace ℝ (Fin 4)) = g θ :=
    cliffordTorusImmersion_ofWithMetric_val r₁ r₂ hr₁ hr₂ hr
  have htan0 : ∀ θ, tangentialVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ (V (φ θ)) = 0 := by
    intro θ
    apply ext_inner_right ℝ; intro w
    rw [inner_tangentialVector_eq, inner_zero_left, puncturedEuclidean_inner_eq 4 (φ θ)]
    have hV_val : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((φ θ).ofWithMetric : EuclideanSpace ℝ (Fin 4)) (V (φ θ)) = g θ := by
      dsimp only [V]
      rw [puncturedEuclideanUnitRadial_apply, hφ_val θ, hg_norm θ, inv_one, one_smul]
      rfl
    have hw_val : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((φ θ).ofWithMetric : EuclideanSpace ℝ (Fin 4))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) φ θ w) =
        eucVec ![-(w.ofLp 0 * Real.sin (θ.ofLp 0 / r₁)), w.ofLp 0 * Real.cos (θ.ofLp 0 / r₁),
          -(w.ofLp 1 * Real.sin (θ.ofLp 1 / r₂)), w.ofLp 1 * Real.cos (θ.ofLp 1 / r₂)] :=
      hmf_φ θ w
    rw [hV_val, hw_val]
    dsimp only [g]
    rw [inner_eucVec]
    simp [Fin.sum_univ_four]
    ring
  obtain ⟨hpar, humb, hshape⟩ := antiTorqued_tangential_eq_zero_parallel_umbilic hφ_iso
    (contMDiff_puncturedEuclideanUnitRadial 4)
    (isAntiTorquedField_puncturedEuclideanUnitRadial 4) htan0
  refine ⟨hφ_iso, fun θ ↦ by rw [hφ_val θ, hg_norm θ], htan0, hpar, humb, fun θ ↦ ?_⟩
  rw [hshape θ]
  have hf_val : ‖((φ θ).ofWithMetric : EuclideanSpace ℝ (Fin 4))‖⁻¹ = 1 := by
    rw [hφ_val θ, hg_norm θ, inv_one]
  rw [hf_val]

end CliffordTorus

/-! ### 3. Example 4.5: Tangent developable -/

section TangentDevelopable

/-- **Example 4.5**: Parametrization $r(s, t) = c(s) + t c'(s) =
(\cos s - t\sin s, \sin s + t\cos s, 0)$ of the tangent developable of a unit-speed geodesic circle
in $\mathbb{E}^3 \setminus \{0\}$ for $(s, t) \in \mathbb{R} \times (0, \infty)$. -/
def tangentDevelopableMap (p : ℝ × (⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ)) :
    WithMetric (puncturedEuclideanMetric 3) :=
  let g : ℝ × (⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ) → EuclideanSpace ℝ (Fin 3) := fun q ↦
    eucVec ![Real.cos q.1 - q.2.1 * Real.sin q.1, Real.sin q.1 + q.2.1 * Real.cos q.1, 0]
  WithMetric.toWithMetric (puncturedEuclideanMetric 3)
    ⟨g p, by
      rw [mem_puncturedEuclideanOpens_iff]
      intro h0
      have hsq : ∑ i : Fin 3, (g p).ofLp i ^ 2 = 0 := by simp [h0]
      have hsq' : (Real.cos p.1 - p.2.1 * Real.sin p.1) ^ 2 +
          (Real.sin p.1 + p.2.1 * Real.cos p.1) ^ 2 = 0 := by
        simpa [g, Fin.sum_univ_three] using hsq
      have hid : (Real.cos p.1 - p.2.1 * Real.sin p.1) ^ 2 +
          (Real.sin p.1 + p.2.1 * Real.cos p.1) ^ 2 = 1 + p.2.1 ^ 2 := by
        calc _ = (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) +
              p.2.1 ^ 2 * (Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2) := by ring
          _ = 1 + p.2.1 ^ 2 * 1 := by
              rw [Real.cos_sq_add_sin_sq, add_comm (Real.sin p.1 ^ 2), Real.cos_sq_add_sin_sq]
          _ = 1 + p.2.1 ^ 2 := by ring
      have ht_pos : 0 < p.2.1 ^ 2 := sq_pos_of_pos p.2.2
      linarith⟩

/-- **Example 4.5**: On the tangent developable $r(s, t) = c(s) + t c'(s)$
($t > 0$) in $\mathbb{E}^3 \setminus \{0\}$, the radial anti-torqued axis $V(x) = \|x\|^{-1} x$
is everywhere tangent ($V^\perp = 0$), and every normal shape operator satisfies
$\det(A_\xi) = 0$. -/
theorem tangentDevelopable_normal_eq_zero_and_det_zero :
    let J_pos : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
    let M_td := ℝ × J_pos
    let I_td := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
    have : ContMDiff I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ tangentDevelopableMap := by
      refine WithMetric.contMDiff_toWithMetric.comp ?_
      rw [← ContMDiff.subtypeVal_comp_iff (puncturedEuclideanOpens 3)]
      refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff).comp
        (contMDiff_pi_module_iff.mpr fun i ↦ ?_)
      have ht_sm : ContMDiff I_td 𝓘(ℝ, ℝ) ∞ (fun q : M_td ↦ (q.2 : ℝ)) :=
        (contMDiff_subtype_val (n := ∞)).comp contMDiff_snd
      fin_cases i
      · exact (Real.contDiff_cos.contMDiff.comp contMDiff_fst).sub
          (ht_sm.mul (Real.contDiff_sin.contMDiff.comp contMDiff_fst))
      · exact (Real.contDiff_sin.contMDiff.comp contMDiff_fst).add
          (ht_sm.mul (Real.contDiff_cos.contMDiff.comp contMDiff_fst))
      · exact contMDiff_const
    ∃ (g_td : ContMDiffRiemannianMetric I_td ∞ (ℝ × ℝ)
        (fun x : M_td ↦ TangentSpace I_td x)),
      let : RiemannianBundle (fun x : M_td ↦ TangentSpace I_td x) := ⟨g_td.toRiemannianMetric⟩
      let : IsContMDiffRiemannianBundle I_td ∞ (ℝ × ℝ)
          (fun x : M_td ↦ TangentSpace I_td x) :=
        Bundle.instIsContMDiffRiemannianBundle g_td
      IsIsometricImmersion I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ tangentDevelopableMap ∧
        (∀ x : M_td, immersionNormalPart I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          tangentDevelopableMap x
          (puncturedEuclideanUnitRadial 3 (tangentDevelopableMap x)) = 0) ∧
        (∀ (x : M_td) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (tangentDevelopableMap x)),
          ξ ∈ (LinearMap.range (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            tangentDevelopableMap x).toLinearMap)ᗮ →
          LinearMap.det (immersionShapeOperator I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            tangentDevelopableMap x ξ) = 0) := by
  intro J_pos M_td I_td hsm
  let g_amb : M_td → EuclideanSpace ℝ (Fin 3) := fun q ↦
    eucVec ![Real.cos q.1 - q.2.1 * Real.sin q.1, Real.sin q.1 + q.2.1 * Real.cos q.1, 0]
  have hg_ne : ∀ x : M_td, g_amb x ≠ 0 := fun x h0 ↦
    (mem_puncturedEuclideanOpens_iff 3 (g_amb x)).mp (tangentDevelopableMap x).ofWithMetric.2 h0
  have hg_sm : ContMDiff I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g_amb := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff).comp
      (contMDiff_pi_module_iff.mpr fun i ↦ ?_)
    have ht_sm : ContMDiff I_td 𝓘(ℝ, ℝ) ∞ (fun q : M_td ↦ (q.2 : ℝ)) :=
      (contMDiff_subtype_val (n := ∞)).comp contMDiff_snd
    fin_cases i
    · exact (Real.contDiff_cos.contMDiff.comp contMDiff_fst).sub
        (ht_sm.mul (Real.contDiff_sin.contMDiff.comp contMDiff_fst))
    · exact (Real.contDiff_sin.contMDiff.comp contMDiff_fst).add
        (ht_sm.mul (Real.contDiff_cos.contMDiff.comp contMDiff_fst))
    · exact contMDiff_const
  have hmf_td : ∀ (x : M_td) (v : TangentSpace I_td x),
      (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) tangentDevelopableMap x v :
        EuclideanSpace ℝ (Fin 3)) =
        eucVec ![-(v.1 * x.2.1 * Real.cos x.1 + (v.1 + v.2) * Real.sin x.1),
          -v.1 * x.2.1 * Real.sin x.1 + (v.1 + v.2) * Real.cos x.1, 0] := by
    intro x v
    refine (mfderiv_toPunctured_apply (g := g_amb) hg_sm hg_ne x v).trans ?_
    let f₁ : M_td → ℝ := fun q ↦ q.1
    let f₂ : M_td → ℝ := fun q ↦ q.2.1
    have hf₁_md : MDifferentiableAt I_td 𝓘(ℝ, ℝ) f₁ x := mdifferentiableAt_fst
    have hsub_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J_pos → ℝ) x.2 :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x.2
    have hf₂_md : MDifferentiableAt I_td 𝓘(ℝ, ℝ) f₂ x := hsub_md.comp x mdifferentiableAt_snd
    have hf₁_mf : mfderiv I_td 𝓘(ℝ, ℝ) f₁ x v = v.1 := by
      rw [mfderiv_fst]; rfl
    have hf₂_mf : mfderiv I_td 𝓘(ℝ, ℝ) f₂ x v = v.2 := by
      change mfderiv I_td 𝓘(ℝ, ℝ) (Subtype.val ∘ Prod.snd) x v = v.2
      rw [mfderiv_comp_apply x hsub_md mdifferentiableAt_snd v, mfderiv_snd,
        mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      exact tangentSpaceOpenEquiv_apply x.2 v.2
    have hcos_md : MDifferentiableAt I_td 𝓘(ℝ, ℝ) (Real.cos ∘ f₁) x :=
      ((Real.contDiff_cos (n := ∞)).contMDiff.mdifferentiable
        (by decide : (∞ : WithTop ℕ∞) ≠ 0) _).comp x hf₁_md
    have hsin_md : MDifferentiableAt I_td 𝓘(ℝ, ℝ) (Real.sin ∘ f₁) x :=
      ((Real.contDiff_sin (n := ∞)).contMDiff.mdifferentiable
        (by decide : (∞ : WithTop ℕ∞) ≠ 0) _).comp x hf₁_md
    have hcos_mf : mfderiv I_td 𝓘(ℝ, ℝ) (Real.cos ∘ f₁) x v = -Real.sin x.1 * v.1 := by
      rw [mfderiv_comp_apply x ((Real.contDiff_cos (n := ∞)).contMDiff.mdifferentiable
        (by decide : (∞ : WithTop ℕ∞) ≠ 0) x.1) hf₁_md v,
        hf₁_mf, mfderiv_eq_fderiv, (Real.hasDerivAt_cos x.1).hasFDerivAt.fderiv]
      change (v.1 : ℝ) * (-Real.sin x.1) = -Real.sin x.1 * v.1
      exact mul_comm _ _
    have hsin_mf : mfderiv I_td 𝓘(ℝ, ℝ) (Real.sin ∘ f₁) x v = Real.cos x.1 * v.1 := by
      rw [mfderiv_comp_apply x ((Real.contDiff_sin (n := ∞)).contMDiff.mdifferentiable
        (by decide : (∞ : WithTop ℕ∞) ≠ 0) x.1) hf₁_md v,
        hf₁_mf, mfderiv_eq_fderiv, (Real.hasDerivAt_sin x.1).hasFDerivAt.fderiv]
      change (v.1 : ℝ) * Real.cos x.1 = Real.cos x.1 * v.1
      exact mul_comm _ _
    have clm_sub_apply : ∀ (A B : TangentSpace I_td x →L[ℝ] ℝ) (w : TangentSpace I_td x),
        ((A - B) w : ℝ) = (A w : ℝ) - (B w : ℝ) := fun _ _ _ ↦ rfl
    have clm_add_apply : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (A B : TangentSpace I_td x →L[ℝ] F) (w : TangentSpace I_td x),
        ((A + B) w : F) = (A w : F) + (B w : F) := fun _ _ _ ↦ rfl
    let c0 : M_td → ℝ := fun q ↦ Real.cos q.1 - q.2.1 * Real.sin q.1
    let c1 : M_td → ℝ := fun q ↦ Real.sin q.1 + q.2.1 * Real.cos q.1
    have hc0_md : MDifferentiableAt I_td 𝓘(ℝ, ℝ) c0 x :=
      hcos_md.sub (hf₂_md.mul hsin_md)
    have hc1_md : MDifferentiableAt I_td 𝓘(ℝ, ℝ) c1 x :=
      hsin_md.add (hf₂_md.mul hcos_md)
    have hc0_mf : mfderiv I_td 𝓘(ℝ, ℝ) c0 x v =
        -(v.1 * x.2.1 * Real.cos x.1 + (v.1 + v.2) * Real.sin x.1) := by
      change mfderiv I_td 𝓘(ℝ, ℝ) ((Real.cos ∘ f₁) - (f₂ * (Real.sin ∘ f₁))) x v = _
      rw [mfderiv_sub hcos_md (hf₂_md.mul hsin_md)]
      refine (clm_sub_apply _ _ v).trans ?_
      rw [(hf₂_md.hasMFDerivAt.mul hsin_md.hasMFDerivAt).mfderiv]
      refine (congrArg _ (clm_add_apply (F := ℝ) _ _ v)).trans ?_
      erw [smul_apply, smul_apply, hcos_mf, hsin_mf, hf₂_mf, smul_eq_mul, smul_eq_mul]
      dsimp only [Function.comp_apply, f₁, f₂]
      ring
    have hc1_mf : mfderiv I_td 𝓘(ℝ, ℝ) c1 x v =
        -v.1 * x.2.1 * Real.sin x.1 + (v.1 + v.2) * Real.cos x.1 := by
      change mfderiv I_td 𝓘(ℝ, ℝ) ((Real.sin ∘ f₁) + (f₂ * (Real.cos ∘ f₁))) x v = _
      rw [mfderiv_add hsin_md (hf₂_md.mul hcos_md)]
      refine (clm_add_apply (F := ℝ) _ _ v).trans ?_
      rw [(hf₂_md.hasMFDerivAt.mul hcos_md.hasMFDerivAt).mfderiv]
      refine (congrArg _ (clm_add_apply (F := ℝ) _ _ v)).trans ?_
      erw [smul_apply, smul_apply, hsin_mf, hcos_mf, hf₂_mf, smul_eq_mul, smul_eq_mul]
      dsimp only [Function.comp_apply, f₁, f₂]
      ring
    let e₀ : EuclideanSpace ℝ (Fin 3) := eucVec ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := eucVec ![0, 1, 0]
    let smulE₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    let smulE₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
    let g_lin : M_td → EuclideanSpace ℝ (Fin 3) := (smulE₀ ∘ c0) + (smulE₁ ∘ c1)
    have hg_eq : g_amb = g_lin := by
      ext q i; fin_cases i <;> simp [g_amb, g_lin, smulE₀, smulE₁, c0, c1, e₀, e₁]
    have hcongr := congrArg
      (fun fn : M_td → EuclideanSpace ℝ (Fin 3) ↦
        (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fn x v : EuclideanSpace ℝ (Fin 3)))
      hg_eq
    refine hcongr.trans ?_
    dsimp only [g_lin]
    rw [mfderiv_add (smulE₀.differentiableAt.mdifferentiableAt.comp x hc0_md)
      (smulE₁.differentiableAt.mdifferentiableAt.comp x hc1_md)]
    refine (clm_add_apply (F := EuclideanSpace ℝ (Fin 3)) _ _ v).trans ?_
    have h0' : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((smulE₀ ∘ c0) x)
        (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (smulE₀ ∘ c0) x v) =
        (-(v.1 * x.2.1 * Real.cos x.1 + (v.1 + v.2) * Real.sin x.1)) • e₀ := by
      rw [mfderiv_comp_apply x smulE₀.differentiableAt.mdifferentiableAt hc0_md v,
        mfderiv_eq_fderiv, smulE₀.hasFDerivAt.fderiv, hc0_mf]
      rfl
    have h1' : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((smulE₁ ∘ c1) x)
        (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (smulE₁ ∘ c1) x v) =
        (-v.1 * x.2.1 * Real.sin x.1 + (v.1 + v.2) * Real.cos x.1) • e₁ := by
      rw [mfderiv_comp_apply x smulE₁.differentiableAt.mdifferentiableAt hc1_md v,
        mfderiv_eq_fderiv, smulE₁.hasFDerivAt.fderiv, hc1_mf]
      rfl
    have hsum' : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((smulE₀ ∘ c0) x)
          (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (smulE₀ ∘ c0) x v) +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) ((smulE₁ ∘ c1) x)
          (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (smulE₁ ∘ c1) x v) =
        (-(v.1 * x.2.1 * Real.cos x.1 + (v.1 + v.2) * Real.sin x.1)) • e₀ +
        (-v.1 * x.2.1 * Real.sin x.1 + (v.1 + v.2) * Real.cos x.1) • e₁ := by
      rw [h0', h1']
    refine hsum'.trans ?_
    ext i
    fin_cases i <;>
      simp [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hinj : ∀ x : M_td,
      Function.Injective (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) tangentDevelopableMap x) := by
    intro x v₁ v₂ h_eq
    have hv : (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) tangentDevelopableMap x (v₁ - v₂) :
        EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [map_sub, h_eq, sub_self]
    rw [hmf_td] at hv
    have hc0 : -((v₁.1 - v₂.1) * x.2.1 * Real.cos x.1 +
        ((v₁.1 - v₂.1) + (v₁.2 - v₂.2)) * Real.sin x.1) = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) hv
    have hc1 : -(v₁.1 - v₂.1) * x.2.1 * Real.sin x.1 +
        ((v₁.1 - v₂.1) + (v₁.2 - v₂.2)) * Real.cos x.1 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) hv
    have ht_ne : x.2.1 ≠ 0 := x.2.2.ne'
    have htrig : Real.cos x.1 ^ 2 + Real.sin x.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hd1 : (v₁.1 - v₂.1) * x.2.1 = 0 := by
      linear_combination -Real.cos x.1 * hc0 - Real.sin x.1 * hc1 -
        (v₁.1 - v₂.1) * x.2.1 * htrig
    have hd_sum : (v₁.1 - v₂.1) + (v₁.2 - v₂.2) = 0 := by
      linear_combination -Real.sin x.1 * hc0 + Real.cos x.1 * hc1 -
        ((v₁.1 - v₂.1) + (v₁.2 - v₂.2)) * htrig
    have hv1 : v₁.1 = v₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right ht_ne)
    have hv2 : v₁.2 = v₂.2 := by linarith
    exact Prod.ext hv1 hv2
  let g_amb_met := (WithMetric.metric (g := puncturedEuclideanMetric 3) (n := ∞))
  let g_td := g_amb_met.pullback tangentDevelopableMap hsm hinj
  refine ⟨g_td, ?_⟩
  let : RiemannianBundle (fun x : M_td ↦ TangentSpace I_td x) := ⟨g_td.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I_td ∞ (ℝ × ℝ)
      (fun x : M_td ↦ TangentSpace I_td x) :=
    Bundle.instIsContMDiffRiemannianBundle g_td
  have hφ_iso : IsIsometricImmersion I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      tangentDevelopableMap := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hsm, fun x v w ↦ ?_⟩
    change (g_amb_met.inner (tangentDevelopableMap x))
        (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) tangentDevelopableMap x v)
        (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) tangentDevelopableMap x w) =
      (g_td.inner x) v w
    exact (g_amb_met.pullback_inner tangentDevelopableMap hsm hinj x v w).symm
  have hnorm0 : ∀ x : M_td, immersionNormalPart I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      tangentDevelopableMap x
      (puncturedEuclideanUnitRadial 3 (tangentDevelopableMap x)) = 0 := by
    intro x
    rw [immersionNormalPart_eq_zero_iff_mem_range]
    let v : TangentSpace I_td x :=
      (-(x.2.1)⁻¹ * ‖g_amb x‖⁻¹, ((x.2.1)⁻¹ + x.2.1) * ‖g_amb x‖⁻¹)
    refine ⟨v, ?_⟩
    let lhs : EuclideanSpace ℝ (Fin 3) :=
      mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) tangentDevelopableMap x v
    let rhs : EuclideanSpace ℝ (Fin 3) :=
      puncturedEuclideanUnitRadial 3 (tangentDevelopableMap x)
    suffices hlr : lhs = rhs from
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g_amb x)).injective hlr
    dsimp only [lhs, rhs]
    rw [hmf_td, puncturedEuclideanUnitRadial_apply]
    have htd_val : ((tangentDevelopableMap x).ofWithMetric : EuclideanSpace ℝ (Fin 3)) =
        g_amb x := rfl
    rw [htd_val]
    have ht_ne : x.2.1 ≠ 0 := x.2.2.ne'
    ext i
    fin_cases i
    · simp [v, g_amb]
      field_simp [ht_ne]
      ring
    · simp [v, g_amb]
      field_simp [ht_ne]
      ring
    · simp [v, g_amb]
  obtain ⟨_, _, _, _, hdet, _⟩ := antiTorqued_normal_eq_zero_det_shape_and_curvature
    (φ := ⟨tangentDevelopableMap, hsm⟩) hφ_iso
    (contMDiff_puncturedEuclideanUnitRadial 3) (norm_puncturedEuclideanUnitRadial 3)
    (isAntiTorquedField_puncturedEuclideanUnitRadial 3) hnorm0
  have hdet' := hdet (by simp [Module.finrank_prod])
  change ∀ (x : M_td) (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (tangentDevelopableMap x)),
    ξ ∈ (LinearMap.range (mfderiv I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      tangentDevelopableMap x).toLinearMap)ᗮ →
    LinearMap.det (immersionShapeOperator I_td 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      tangentDevelopableMap x ξ) = 0 at hdet'
  exact ⟨hφ_iso, hnorm0, hdet'⟩

end TangentDevelopable

/-! ### 4. Example 4.6: Quadratic cone in $\mathbb{E}^m \setminus \{0\}$ -/

section QuadraticCone

/-- **Example 4.6**: Parametrization $\psi(u) = (u_1, \dots, u_d, \|u\|)$
($u \in \mathbb{R}^d \setminus \{0\}$, $d \ge 1$) of the upper sheet of the quadratic cone
$x_1^2 + \dots + x_d^2 - x_{d+1}^2 = 0$ in $\mathbb{E}^{d+1} \setminus \{0\}$. -/
def quadraticConeMap (d : ℕ) (u : WithMetric (puncturedEuclideanMetric d)) :
    WithMetric (puncturedEuclideanMetric (d + 1)) :=
  let g : WithMetric (puncturedEuclideanMetric d) → EuclideanSpace ℝ (Fin (d + 1)) := fun x ↦
    eucVec (Fin.snoc (x.ofWithMetric : EuclideanSpace ℝ (Fin d)).ofLp
      ‖(x.ofWithMetric : EuclideanSpace ℝ (Fin d))‖)
  WithMetric.toWithMetric (puncturedEuclideanMetric (d + 1))
    ⟨g u, by
      rw [mem_puncturedEuclideanOpens_iff]
      intro h0
      have hlast : (g u).ofLp (Fin.last d) = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp (Fin.last d)) h0
      simp only [g, eucVec_ofLp, Fin.snoc_last, norm_eq_zero] at hlast
      exact (mem_puncturedEuclideanOpens_iff d u.ofWithMetric).mp u.ofWithMetric.2 hlast⟩

/-- **Example 4.6**: Every point of `quadraticConeMap d` satisfies the
quadratic cone equation $\sum_{i=1}^d x_i^2 - x_{d+1}^2 = 0$. -/
theorem quadraticCone_equation (d : ℕ) (u : WithMetric (puncturedEuclideanMetric d)) :
    let x := ((quadraticConeMap d u).ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))
    (∑ i : Fin d, x.ofLp i.castSucc ^ 2) - x.ofLp (Fin.last d) ^ 2 = 0 := by
  intro x
  have hcast : ∀ i : Fin d, x.ofLp i.castSucc =
      (u.ofWithMetric : EuclideanSpace ℝ (Fin d)).ofLp i := fun i ↦ by
    simp [x, quadraticConeMap, Fin.snoc_castSucc]
  have hlast : x.ofLp (Fin.last d) = ‖(u.ofWithMetric : EuclideanSpace ℝ (Fin d))‖ := by
    simp [x, quadraticConeMap]
  simp_rw [hcast, hlast]
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private theorem contMDiff_quadraticConeAmb (d : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (fun y : WithMetric (puncturedEuclideanMetric d) ↦
        eucVec (Fin.snoc (y.ofWithMetric : EuclideanSpace ℝ (Fin d)).ofLp
          ‖(y.ofWithMetric : EuclideanSpace ℝ (Fin d))‖)) := by
  have hinc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun y : WithMetric (puncturedEuclideanMetric d) ↦
        (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) :=
    contMDiff_subtype_val.comp WithMetric.contMDiff_ofWithMetric
  let h_euc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun y ↦
    eucVec (Fin.snoc y.ofLp ‖y‖)
  have h_euc_sm : ContDiffOn ℝ ∞ h_euc {y : EuclideanSpace ℝ (Fin d) | y ≠ 0} := by
    refine ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.contDiffOn).comp
      (contDiffOn_pi.mpr fun i ↦ ?_) (fun _ _ ↦ mem_univ _)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact contDiffOn_id.norm ℝ fun y hy ↦ hy
    · simp only [Fin.snoc_castSucc]
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
  exact (contMDiffOn_iff_contDiffOn.mpr h_euc_sm).comp_contMDiff hinc
    fun y ↦ (mem_puncturedEuclideanOpens_iff d y.ofWithMetric).mp y.ofWithMetric.2

private theorem quadraticCone_mfderiv_injective (d : ℕ)
    (_hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (quadraticConeMap d))
    (x : WithMetric (puncturedEuclideanMetric d)) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (quadraticConeMap d) x) := by
  let M_c := WithMetric (puncturedEuclideanMetric d)
  let I_c := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let J_c := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
  let g_amb : M_c → EuclideanSpace ℝ (Fin (d + 1)) := fun y ↦
    eucVec (Fin.snoc (y.ofWithMetric : EuclideanSpace ℝ (Fin d)).ofLp
      ‖(y.ofWithMetric : EuclideanSpace ℝ (Fin d))‖)
  have hg_ne : ∀ y : M_c, g_amb y ≠ 0 := fun y h0 ↦
    (mem_puncturedEuclideanOpens_iff (d + 1) (g_amb y)).mp
      (quadraticConeMap d y).ofWithMetric.2 h0
  have hinc : ContMDiff I_c I_c ∞
      (fun y : M_c ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) :=
    contMDiff_subtype_val.comp WithMetric.contMDiff_ofWithMetric
  have hg_sm : ContMDiff I_c J_c ∞ g_amb := contMDiff_quadraticConeAmb d
  have hmf_proj : ∀ (v : TangentSpace I_c x) (j : Fin d),
      ((mfderiv I_c J_c (quadraticConeMap d) x v : EuclideanSpace ℝ (Fin (d + 1)))).ofLp
        j.castSucc =
      ((mfderiv I_c I_c (fun y : M_c ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x v :
        EuclideanSpace ℝ (Fin d))).ofLp j := by
    intro v j
    have hq_eq : (quadraticConeMap d : M_c → WithMetric (puncturedEuclideanMetric (d + 1))) =
        fun y ↦ WithMetric.toWithMetric (puncturedEuclideanMetric (d + 1))
          ⟨g_amb y, (mem_puncturedEuclideanOpens_iff (d + 1) (g_amb y)).mpr (hg_ne y)⟩ := rfl
    have hproj1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g_amb x)
        (mfderiv I_c J_c (quadraticConeMap d) x v)).ofLp j.castSucc =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g_amb x)
          (mfderiv I_c J_c g_amb x v)).ofLp j.castSucc := by
      have h1 : (mfderiv I_c J_c (quadraticConeMap d) x v : EuclideanSpace ℝ (Fin (d + 1))) =
          mfderiv I_c J_c g_amb x v := by
        rw [hq_eq]
        exact mfderiv_toPunctured_apply (g := g_amb) hg_sm hg_ne x v
      exact congrArg (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ w.ofLp j.castSucc) h1
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g_amb x)
        (mfderiv I_c J_c (quadraticConeMap d) x v)).ofLp j.castSucc =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : EuclideanSpace ℝ (Fin d))
        (mfderiv I_c I_c (fun y : M_c ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x v)).ofLp j
    rw [hproj1]
    have hcomp : ((EuclideanSpace.proj (𝕜 := ℝ) j.castSucc) ∘ g_amb) =
        (EuclideanSpace.proj (𝕜 := ℝ) j) ∘
          (fun y : M_c ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) := by
      ext y; simp [g_amb, Fin.snoc_castSucc]
    have h1 := mfderiv_comp_apply x
      ((EuclideanSpace.proj (𝕜 := ℝ) j.castSucc).differentiableAt.mdifferentiableAt)
      (hg_sm.mdifferentiable (by simp) x) v
    have h2 := mfderiv_comp_apply x
      ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.mdifferentiableAt)
      (hinc.mdifferentiable (by simp) x) v
    rw [hcomp] at h1
    have h12 := congrArg
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (((EuclideanSpace.proj (𝕜 := ℝ) j) ∘
          (fun y : M_c ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d)))) x))
      (h1.symm.trans h2)
    have hpt : (EuclideanSpace.proj (𝕜 := ℝ) j.castSucc) (g_amb x) =
        (EuclideanSpace.proj (𝕜 := ℝ) j) (x.ofWithMetric : EuclideanSpace ℝ (Fin d)) :=
      congr_fun hcomp x
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv,
      (EuclideanSpace.proj (𝕜 := ℝ) j.castSucc).hasFDerivAt.fderiv,
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv, hpt] at h12
    simp only [EuclideanSpace.proj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.proj_apply] at h12
    exact h12
  intro v₁ v₂ h_eq
  have hinc_inj : Function.Injective
      (mfderiv I_c I_c (fun y : M_c ↦ (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x) := by
    intro w₁ w₂ hw
    have h1 : mfderiv (𝓡 d) (𝓡 d)
        (fun y : WithMetric (puncturedEuclideanMetric d) ↦
          (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x w₁ =
        mfderiv (𝓡 d) (𝓡 d)
        (fun y : WithMetric (puncturedEuclideanMetric d) ↦
          (y.ofWithMetric : EuclideanSpace ℝ (Fin d))) x w₂ := hw
    rwa [mfderiv_puncturedIncl_apply d x w₁, mfderiv_puncturedIncl_apply d x w₂] at h1
  apply hinc_inj
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (x.ofWithMetric : EuclideanSpace ℝ (Fin d))).injective
  ext j
  have hj := hmf_proj v₁ j
  rw [h_eq, hmf_proj v₂ j] at hj
  exact hj.symm

private theorem quadraticCone_mfderiv_radial (d : ℕ)
    (hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (quadraticConeMap d))
    (x : WithMetric (puncturedEuclideanMetric d)) :
    ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (quadraticConeMap d) x (puncturedEuclideanRadial d x)) : EuclideanSpace ℝ (Fin (d + 1))) =
      ((quadraticConeMap d x).ofWithMetric : EuclideanSpace ℝ (Fin (d + 1))) := by
  let M_c := WithMetric (puncturedEuclideanMetric d)
  let I_c := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let J_c := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
  let g_amb : M_c → EuclideanSpace ℝ (Fin (d + 1)) := fun y ↦
    eucVec (Fin.snoc (y.ofWithMetric : EuclideanSpace ℝ (Fin d)).ofLp
      ‖(y.ofWithMetric : EuclideanSpace ℝ (Fin d))‖)
  have hg_sm : ContMDiff I_c J_c ∞ g_amb := contMDiff_quadraticConeAmb d
  have hincl_amb : MDifferentiableAt J_c J_c
      (fun y : WithMetric (puncturedEuclideanMetric (d + 1)) ↦
        (y.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))) (quadraticConeMap d x) :=
    ((contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiable (by simp) _
  have hc1 := mfderiv_comp_apply x hincl_amb ((hsm x).mdifferentiableAt (by simp))
    (puncturedEuclideanRadial d x)
  have hcomp_g : ((fun y : WithMetric (puncturedEuclideanMetric (d + 1)) ↦
      (y.ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))) ∘ quadraticConeMap d) = g_amb := rfl
  rw [hcomp_g, mfderiv_puncturedIncl_apply (d + 1) (quadraticConeMap d x)] at hc1
  let γ_ray := puncturedEuclideanRay d x
  have hc2 := mfderiv_comp_apply (0 : ℝ) ((hg_sm (γ_ray 0)).mdifferentiableAt (by simp))
    ((contMDiffAt_puncturedEuclideanRay d x).mdifferentiableAt (by simp)) tangentOneZero
  dsimp only [γ_ray] at hc2
  rw [mfderiv_puncturedEuclideanRay_zero d x, puncturedEuclideanRay_zero d x] at hc2
  have hcone_ray : ∀ᶠ t in 𝓝 (0 : ℝ), (g_amb ∘ γ_ray) t = (1 + t) • g_amb x := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num),
      puncturedEuclideanRay_local d x] with t ht hγt
    have ht' : -1 < t := ht
    have hpos : 0 < 1 + t := by linarith
    dsimp only [Function.comp_apply, g_amb]
    rw [hγt, norm_smul, Real.norm_of_nonneg hpos.le]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  have h1d : HasDerivAt (g_amb ∘ γ_ray) (g_amb x) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) • g_amb x) ((1 : ℝ) • g_amb x) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (g_amb x)
    refine (hd.congr_of_eventuallyEq hcone_ray).congr_deriv ?_
    simp
  have hval2 : ((mfderiv I_c J_c g_amb x (puncturedEuclideanRadial d x) :
      TangentSpace J_c (g_amb x)) : EuclideanSpace ℝ (Fin (d + 1))) = g_amb x := by
    have h2' := congrArg
      (fun v : TangentSpace J_c ((g_amb ∘ puncturedEuclideanRay d x) 0) ↦
        (v : EuclideanSpace ℝ (Fin (d + 1)))) hc2
    exact h2'.symm.trans (mfderiv_eq_of_hasDerivAt_zero h1d)
  have h1' := congrArg
    (fun v : TangentSpace J_c (g_amb x) ↦ (v : EuclideanSpace ℝ (Fin (d + 1)))) hc1
  exact h1'.symm.trans hval2

/-- **Example 4.6**: On the quadratic cone $x_1^2 + \dots + x_d^2 -
x_{d+1}^2 = 0$ ($d \ge 1$) in $\mathbb{E}^{d+1} \setminus \{0\}$, the radial anti-torqued field
$V(x) = \|x\|^{-1} x$ satisfies $V^\perp = 0$ identically (by radial homogeneity $\psi(\lambda u) =
\lambda \psi(u)$), so $\det(A_\xi) = 0$ for every normal vector $\xi$. -/
theorem quadraticCone_normal_eq_zero_and_det_zero (d : ℕ) (hd : 1 ≤ d) :
    let M_c := WithMetric (puncturedEuclideanMetric d)
    let I_c := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    let J_c := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
    have : ContMDiff I_c J_c ∞ (quadraticConeMap d) := by
      refine WithMetric.contMDiff_toWithMetric.comp ?_
      rw [← ContMDiff.subtypeVal_comp_iff (puncturedEuclideanOpens (d + 1))]
      exact contMDiff_quadraticConeAmb d
    ∃ (g_c : ContMDiffRiemannianMetric I_c ∞ (EuclideanSpace ℝ (Fin d))
        (fun x : M_c ↦ TangentSpace I_c x)),
      let : RiemannianBundle (fun x : M_c ↦ TangentSpace I_c x) := ⟨g_c.toRiemannianMetric⟩
      let : IsContMDiffRiemannianBundle I_c ∞ (EuclideanSpace ℝ (Fin d))
          (fun x : M_c ↦ TangentSpace I_c x) :=
        Bundle.instIsContMDiffRiemannianBundle g_c
      IsIsometricImmersion I_c J_c ∞ (quadraticConeMap d) ∧
        (∀ x : M_c, immersionNormalPart I_c J_c (quadraticConeMap d) x
          (puncturedEuclideanUnitRadial (d + 1) (quadraticConeMap d x)) = 0) ∧
        (∀ (x : M_c) (ξ : TangentSpace J_c (quadraticConeMap d x)),
          ξ ∈ (LinearMap.range (mfderiv I_c J_c (quadraticConeMap d) x).toLinearMap)ᗮ →
          LinearMap.det (immersionShapeOperator I_c J_c (quadraticConeMap d) x ξ) = 0) := by
  intro M_c I_c J_c hsm
  have hinj := quadraticCone_mfderiv_injective d hsm
  let g_amb_met := (WithMetric.metric (g := puncturedEuclideanMetric (d + 1)) (n := ∞))
  let g_c := g_amb_met.pullback (quadraticConeMap d) hsm hinj
  refine ⟨g_c, ?_⟩
  let : RiemannianBundle (fun x : M_c ↦ TangentSpace I_c x) := ⟨g_c.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I_c ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M_c ↦ TangentSpace I_c x) :=
    Bundle.instIsContMDiffRiemannianBundle g_c
  have hφ_iso : IsIsometricImmersion I_c J_c ∞ (quadraticConeMap d) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hsm, fun x v w ↦ ?_⟩
    change (g_amb_met.inner (quadraticConeMap d x))
        (mfderiv I_c J_c (quadraticConeMap d) x v)
        (mfderiv I_c J_c (quadraticConeMap d) x w) =
      (g_c.inner x) v w
    exact (g_amb_met.pullback_inner (quadraticConeMap d) hsm hinj x v w).symm
  have hnorm0 : ∀ x : M_c, immersionNormalPart I_c J_c (quadraticConeMap d) x
      (puncturedEuclideanUnitRadial (d + 1) (quadraticConeMap d x)) = 0 := by
    intro x
    rw [immersionNormalPart_eq_zero_iff_mem_range]
    let y_amb : EuclideanSpace ℝ (Fin (d + 1)) :=
      ((quadraticConeMap d x).ofWithMetric : EuclideanSpace ℝ (Fin (d + 1)))
    refine ⟨‖y_amb‖⁻¹ • puncturedEuclideanRadial d x, ?_⟩
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y_amb).injective
    change ((mfderiv I_c J_c (quadraticConeMap d) x (‖y_amb‖⁻¹ • puncturedEuclideanRadial d x) :
        TangentSpace J_c (quadraticConeMap d x)) : EuclideanSpace ℝ (Fin (d + 1))) =
      ((puncturedEuclideanUnitRadial (d + 1) (quadraticConeMap d x) :
        TangentSpace J_c (quadraticConeMap d x)) : EuclideanSpace ℝ (Fin (d + 1)))
    rw [map_smul, puncturedEuclideanUnitRadial_apply]
    change ‖y_amb‖⁻¹ • ((mfderiv I_c J_c (quadraticConeMap d) x (puncturedEuclideanRadial d x)) :
      EuclideanSpace ℝ (Fin (d + 1))) = ‖y_amb‖⁻¹ • y_amb
    rw [quadraticCone_mfderiv_radial d hsm x]
    rfl
  obtain ⟨_, _, _, _, hdet, _⟩ := antiTorqued_normal_eq_zero_det_shape_and_curvature
    (φ := ⟨quadraticConeMap d, hsm⟩) hφ_iso
    (contMDiff_puncturedEuclideanUnitRadial (d + 1))
    (norm_puncturedEuclideanUnitRadial (d + 1))
    (isAntiTorquedField_puncturedEuclideanUnitRadial (d + 1)) hnorm0
  have hdet' := hdet (by simp [hd])
  change ∀ (x : M_c) (ξ : TangentSpace J_c (quadraticConeMap d x)),
    ξ ∈ (LinearMap.range (mfderiv I_c J_c (quadraticConeMap d) x).toLinearMap)ᗮ →
    LinearMap.det (immersionShapeOperator I_c J_c (quadraticConeMap d) x ξ) = 0 at hdet'
  exact ⟨hφ_iso, hnorm0, hdet'⟩

end QuadraticCone

end Papers.arxiv_2404_16788

end
