module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. De, U. C. De, "$\eta$-Ricci Solitons on
   Kenmotsu 3-Manifolds", arXiv:2411.14988, https://arxiv.org/abs/2411.14988. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Explicit Kenmotsu 3-Manifold Example: Manifold, Frame, and Structure

Formalization of the first half of Section 7 (lines 295–316 and Koszul setup lines 328–332) of
K. De and U. C. De, *$\eta$-Ricci Solitons on Kenmotsu 3-Manifolds* (`arXiv:2411.14988`).

We construct the 3-dimensional Riemannian manifold `M = {(x, y, z) ∈ ℝ³ : z ≠ 0}` equipped with the
hyperbolic conformal metric `g_p(u, v) = ⟪u, v⟫_Eucl / z²`, establish Koszul's formula on constant
coordinate fields, define the global orthonormal frame `e₁ = z ∂/∂x`, `e₂ = z ∂/∂y`,
`e₃ = -z ∂/∂z`, and equip `M` with the almost contact metric structure `(φ, ξ, η, g)` where
`ξ = e₃`, `η(Z) = ⟪Z, e₃⟫`, `φ e₁ = -e₂`, `φ e₂ = e₁`, and `φ e₃ = 0`. Curvature, Kenmotsu, and
soliton computations continue in `Papers.arxiv_2411_14988.KenmotsuExampleCurvature`.

## Main declarations

- `Papers.arxiv_2411_14988.kenmotsuExampleOpens` and
  `Papers.arxiv_2411_14988.KenmotsuExampleManifold`: the open submanifold
  `{(x, y, z) ∈ ℝ³ : z ≠ 0}` of `EuclideanSpace ℝ (Fin 3)` with its smooth hyperbolic Riemannian
  bundle structure.
- `Papers.arxiv_2411_14988.constantField`,
  `Papers.arxiv_2411_14988.leviCivitaConnection_const_apply`: constant coordinate vector fields
  and their Levi-Civita covariant derivatives via Koszul's formula.
- `Papers.arxiv_2411_14988.e1`, `e2`, `e3`, `exampleFrame`: the global smooth orthonormal frame
  `e₁ = z ∂/∂x`, `e₂ = z ∂/∂y`, `e₃ = -z ∂/∂z` and its API lemmas (`e1_def`..`e3_apply`).
- `Papers.arxiv_2411_14988.exampleStructure`: the almost contact metric structure `(φ, ξ, η, g)`
  and its action on the frame.

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Section 7, lines 295–316 and lines 328–332 (`\label{f1}`): `kenmotsuExampleOpens`,
    `KenmotsuExampleManifold`, `riemannianMetric`, `e1`, `e2`, `e3`, `exampleFrame`,
    `exampleStructure`, and `leviCivitaConnection_const_apply`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2411_14988

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-! ### 1. The open submanifold `M = {(x, y, z) ∈ ℝ³ : z ≠ 0}` and its metric -/

/-- The open subset `{(x, y, z) ∈ ℝ³ : z ≠ 0}` of `EuclideanSpace ℝ (Fin 3)`. -/
def kenmotsuExampleOpens : Opens R3 :=
  ⟨{p : R3 | p 2 ≠ 0},
    isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous continuous_const⟩

/-- Membership characterization for `kenmotsuExampleOpens`. -/
@[simp]
theorem mem_kenmotsuExampleOpens {p : R3} : p ∈ kenmotsuExampleOpens ↔ p 2 ≠ 0 :=
  Iff.rfl

/-- The explicit 3-manifold `M = {(x, y, z) ∈ ℝ³ : z ≠ 0}` carrying the Riemannian metric
`g_p(u, v) = ⟪u, v⟫_Eucl / z²`. -/
def KenmotsuExampleManifold : Type := kenmotsuExampleOpens

namespace KenmotsuExampleManifold

/-- Subspace topology on `KenmotsuExampleManifold` inherited from `EuclideanSpace ℝ (Fin 3)`. -/
instance : TopologicalSpace KenmotsuExampleManifold :=
  inferInstanceAs (TopologicalSpace kenmotsuExampleOpens)

/-- Open-submanifold charted space structure on `KenmotsuExampleManifold`. -/
instance : ChartedSpace R3 KenmotsuExampleManifold :=
  inferInstanceAs (ChartedSpace R3 kenmotsuExampleOpens)

/-- Hausdorff separation on `KenmotsuExampleManifold`. -/
instance : T2Space KenmotsuExampleManifold :=
  inferInstanceAs (T2Space kenmotsuExampleOpens)

/-- Analytic manifold structure on `KenmotsuExampleManifold`. -/
instance : IsManifold I3 ω KenmotsuExampleManifold :=
  inferInstanceAs (IsManifold I3 ω kenmotsuExampleOpens)

/-- `KenmotsuExampleManifold` is nonempty, witnessed by `(0, 0, 1)`. -/
instance : Nonempty KenmotsuExampleManifold :=
  ⟨(⟨WithLp.toLp 2 ![0, 0, 1], mem_kenmotsuExampleOpens.mpr (by simp)⟩ : kenmotsuExampleOpens)⟩

/-- The canonical inclusion `KenmotsuExampleManifold → EuclideanSpace ℝ (Fin 3)`. -/
@[coe]
def coe (p : KenmotsuExampleManifold) : R3 :=
  (show kenmotsuExampleOpens from p).1

/-- Coercion from `KenmotsuExampleManifold` to the ambient `EuclideanSpace ℝ (Fin 3)`. -/
instance : CoeOut KenmotsuExampleManifold R3 := ⟨coe⟩

/-- Constructor for points of `KenmotsuExampleManifold`. -/
def mk (p : R3) (hp : p 2 ≠ 0) : KenmotsuExampleManifold :=
  (⟨p, mem_kenmotsuExampleOpens.mpr hp⟩ : kenmotsuExampleOpens)

@[simp]
theorem coe_mk (p : R3) (hp : p 2 ≠ 0) : (mk p hp : R3) = p :=
  (rfl)

/-- `coe` is injective. -/
theorem coe_injective : Function.Injective (coe : KenmotsuExampleManifold → R3) :=
  Subtype.val_injective

/-- Extensionality for points of `KenmotsuExampleManifold` via the ambient inclusion. -/
@[ext]
theorem ext {p q : KenmotsuExampleManifold} (h : (p : R3) = q) : p = q :=
  coe_injective h

/-- The third coordinate `z` of a point `(x, y, z) ∈ KenmotsuExampleManifold`. -/
def zCoord (p : KenmotsuExampleManifold) : ℝ :=
  (p : R3) 2

@[simp]
theorem coe_apply_two (p : KenmotsuExampleManifold) : (p : R3) 2 = zCoord p :=
  (rfl)

/-- Every point of `KenmotsuExampleManifold` satisfies `z ≠ 0`. -/
theorem zCoord_ne_zero (p : KenmotsuExampleManifold) : zCoord p ≠ 0 :=
  mem_kenmotsuExampleOpens.mp (show kenmotsuExampleOpens from p).2

/-- The inclusion `coe : KenmotsuExampleManifold → R3` is analytic. -/
theorem contMDiff_coe : ContMDiff I3 I3 ω (coe : KenmotsuExampleManifold → R3) :=
  contMDiff_subtype_val (U := kenmotsuExampleOpens)

/-- The conformal factor `z⁻²` is analytic on `KenmotsuExampleManifold`. -/
theorem contMDiff_inv_zCoord_sq :
    ContMDiff I3 𝓘(ℝ) ω fun p : KenmotsuExampleManifold ↦ (zCoord p ^ 2)⁻¹ := by
  intro p
  have h : ContDiffAt ℝ ω (fun q : R3 ↦ (q 2 ^ 2)⁻¹) (coe p) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contDiffAt).pow 2).inv
      (pow_ne_zero 2 (zCoord_ne_zero p))
  exact h.contMDiffAt.comp p (contMDiff_coe p)

/-- A map into `KenmotsuExampleManifold` is `C^n` iff its composition with `coe` is `C^n`. -/
@[simp]
theorem contMDiff_coe_comp_iff
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
    {f : M → KenmotsuExampleManifold} :
    ContMDiff I I3 n (coe ∘ f) ↔ ContMDiff I I3 n f :=
  TauCeti.ContMDiff.subtypeVal_comp_iff kenmotsuExampleOpens
    (f : M → kenmotsuExampleOpens)

private def euclideanMetric :
    ContMDiffRiemannianMetric I3 ω R3
      (fun p : KenmotsuExampleManifold ↦ TangentSpace I3 p) :=
  (riemannianMetricVectorSpace R3).restrictOpenTangentSpace kenmotsuExampleOpens

private theorem euclideanMetric_inner (p : KenmotsuExampleManifold)
    (u v : TangentSpace I3 p) :
    euclideanMetric.inner p u v =
      inner ℝ (tangentSpaceCastModel I3 p u) (tangentSpaceCastModel I3 p v) := by
  let q : kenmotsuExampleOpens := p
  have h := Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner
    (riemannianMetricVectorSpace R3) kenmotsuExampleOpens q u v
  have eu := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I3) q u
  have ev := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I3) q v
  rw [eu, ev] at h
  exact h

/-- The analytic Riemannian metric `g_p(u, v) = ⟪u, v⟫_Eucl / z²` on `KenmotsuExampleManifold`.
-/
def riemannianMetric :
    ContMDiffRiemannianMetric I3 ω R3
      (fun p : KenmotsuExampleManifold ↦ TangentSpace I3 p) :=
  euclideanMetric.rescale (fun p : KenmotsuExampleManifold ↦ (zCoord p ^ 2)⁻¹)
    contMDiff_inv_zCoord_sq fun p ↦ inv_pos.mpr (sq_pos_of_ne_zero (zCoord_ne_zero p))

/-- Riemannian bundle structure on `KenmotsuExampleManifold` induced by `riemannianMetric`. -/
instance : RiemannianBundle (fun p : KenmotsuExampleManifold ↦ TangentSpace I3 p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- Analytic Riemannian bundle regularity on `KenmotsuExampleManifold`. -/
instance : IsContMDiffRiemannianBundle I3 ω R3
    (fun p : KenmotsuExampleManifold ↦ TangentSpace I3 p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- Continuous Riemannian bundle structure on `KenmotsuExampleManifold`. -/
instance : IsContinuousRiemannianBundle R3
    (fun p : KenmotsuExampleManifold ↦ TangentSpace I3 p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- Pointwise formula for the Riemannian metric `riemannianMetric.inner` on
`KenmotsuExampleManifold`: `g_p(u, v) = ⟪u, v⟫_Eucl / z²`. -/
theorem riemannianMetric_inner (p : KenmotsuExampleManifold) (u v : TangentSpace I3 p) :
    riemannianMetric.inner p u v =
      inner ℝ (tangentSpaceCastModel I3 p u) (tangentSpaceCastModel I3 p v) / zCoord p ^ 2 := by
  rw [riemannianMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner, euclideanMetric_inner,
    div_eq_inv_mul]

/-- The Riemannian inner product of tangent vectors at `p` is their Euclidean inner product
divided by `zCoord p ^ 2`. -/
theorem inner_def (p : KenmotsuExampleManifold) (u v : TangentSpace I3 p) :
    inner ℝ u v =
      inner ℝ (tangentSpaceCastModel I3 p u) (tangentSpaceCastModel I3 p v) / zCoord p ^ 2 :=
  riemannianMetric_inner p u v

end KenmotsuExampleManifold

open KenmotsuExampleManifold

/-! ### 2. Constant coordinate fields and Koszul formula on `KenmotsuExampleManifold` -/

/-- Constant coordinate vector field `v` in the inherited coordinates of `KenmotsuExampleManifold`.
-/
def constantField (v : R3) (p : KenmotsuExampleManifold) : TangentSpace I3 p :=
  (tangentSpaceCastModel I3 p).symm v

@[simp]
theorem constantField_apply (v : R3) (p : KenmotsuExampleManifold) :
    constantField v p = (tangentSpaceCastModel I3 p).symm v :=
  (rfl)

private theorem mfderiv_coe_eq (p : KenmotsuExampleManifold) :
    mfderiv I3 I3 (coe : KenmotsuExampleManifold → R3) p =
      ((tangentSpaceCastModel I3 p).trans
        (NormedSpace.fromTangentSpace (coe p)).symm).toContinuousLinearMap := by
  ext u
  have h1 := DFunLike.congr_fun
    (TauCeti.Manifold.mfderiv_subtype_val (I := I3) (show kenmotsuExampleOpens from p)) u
  have h2 := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I3)
    (show kenmotsuExampleOpens from p) u
  have h3 : ((NormedSpace.fromTangentSpace (coe p)).symm (tangentSpaceCastModel I3 p u) :
      TangentSpace I3 ((show kenmotsuExampleOpens from p) : R3)) = u :=
    NormedSpace.fromTangentSpace_symm_apply (coe p) u
  exact h1.trans (h2.trans h3.symm)

private theorem mpullback_const (v : R3) :
    mpullback I3 I3 coe (fun _ : R3 ↦ v : ∀ q : R3, TangentSpace I3 q) = constantField v := by
  let A : ∀ q : R3, TangentSpace I3 q := fun _ ↦ v
  change mpullback I3 I3 coe A = constantField v
  funext p
  rw [mpullback_apply, mfderiv_coe_eq, ContinuousLinearMap.inverse_equiv]
  rfl

/-- Constant coordinate fields are smooth sections of the tangent bundle. -/
theorem contMDiff_constantField (v : R3) :
    ContMDiff I3 (I3).tangent ∞
      (fun p ↦ (⟨p, constantField v p⟩ : TangentBundle I3 KenmotsuExampleManifold)) := by
  rw [← mpullback_const]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := v))).mpullback_vectorField
      (contMDiff_coe.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))
      (fun p ↦ by
        rw [mfderiv_coe_eq]
        exact ContinuousLinearMap.isInvertible_equiv) (by simp)

private theorem mdifferentiableAt_constantField (v : R3) (p : KenmotsuExampleManifold) :
    MDifferentiableAt I3 (I3).tangent
      (fun q ↦ (⟨q, constantField v q⟩ : TangentBundle I3 KenmotsuExampleManifold)) p :=
  (contMDiff_constantField v p).mdifferentiableAt (by simp)

@[simp]
theorem mlieBracket_constantField (u v : R3) (p : KenmotsuExampleManifold) :
    mlieBracket I3 (constantField u) (constantField v) p = 0 := by
  rw [← mpullback_const, ← mpullback_const]
  have h := mpullback_mlieBracket (I := I3) (I' := I3) (f := coe)
    (V := fun _ : R3 ↦ u) (W := fun _ : R3 ↦ v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_coe.of_le (show (2 : ℕ∞ω) ≤ ω from le_top) p) (by simp)
  rw [← h]
  simp only [mpullback, mlieBracket_const_model_space, map_zero]

/-- Directional derivative of `zCoord` on `KenmotsuExampleManifold`. -/
theorem mvfderiv_zCoord (p : KenmotsuExampleManifold) (w : TangentSpace I3 p) :
    mvfderiv I3 zCoord p w = (tangentSpaceCastModel I3 p w) 2 := by
  have heq : zCoord = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) ∘ coe := by
    funext q; rfl
  rw [heq]
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := coe p)
  rw [mvfderiv_comp_apply p hp.differentiableAt.mdifferentiableAt
    (contMDiff_coe.mdifferentiable (by simp) p), mfderiv_coe_eq, mvfderiv_eq_fderiv]
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) (coe p)
    (tangentSpaceCastModel I3 p w) = _
  rw [hp.fderiv]
  rfl

private theorem mvfderiv_inner_constantField (u v w : R3) (p : KenmotsuExampleManifold) :
    mvfderiv I3 (fun q ↦ inner ℝ (constantField u q) (constantField v q)) p (constantField w p) =
      -2 * inner ℝ u v * w 2 / zCoord p ^ 3 := by
  have heq : (fun q ↦ inner ℝ (constantField u q) (constantField v q)) =
      (fun q : R3 ↦ inner ℝ u v / q 2 ^ 2) ∘ coe := by
    funext q
    simp [inner_def, constantField]
  rw [heq]
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := coe p)
  have hs := HasDerivAt.fun_div (hasDerivAt_const (zCoord p) (inner ℝ u v))
    ((hasDerivAt_id (zCoord p)).pow 2) (pow_ne_zero 2 (zCoord_ne_zero p))
  have h := hs.comp_hasFDerivAt (coe p) hd
  simp only [Function.comp_def, Pi.pow_apply, id_eq, EuclideanSpace.coe_proj] at h
  rw [mvfderiv_comp_apply p h.differentiableAt.mdifferentiableAt
    (contMDiff_coe.mdifferentiable (by simp) p), mfderiv_coe_eq, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun q : R3 ↦ inner ℝ u v / q 2 ^ 2) (coe p) w = _
  rw [h.fderiv]
  simp
  field_simp [zCoord_ne_zero p]

private def ez : R3 := EuclideanSpace.single (2 : Fin 3) 1

private theorem inner_ez (w : R3) : inner ℝ ez w = w 2 := by
  simp [ez, EuclideanSpace.inner_single_left]

/-- Koszul formula for constant coordinate fields on `KenmotsuExampleManifold` (for all `z ≠ 0`).
-/
@[simp]
theorem leviCivitaConnection_const_apply (p : KenmotsuExampleManifold) (u v : R3) :
    tangentSpaceCastModel I3 p
      (leviCivitaConnection I3 KenmotsuExampleManifold (constantField v) p
        ((tangentSpaceCastModel I3 p).symm u)) =
      (zCoord p)⁻¹ •
        (inner ℝ u v • EuclideanSpace.single (2 : Fin 3) 1 - u 2 • v - v 2 • u) := by
  change tangentSpaceCastModel I3 p
      (leviCivitaConnection I3 KenmotsuExampleManifold (constantField v) p
        (constantField u p)) =
      (zCoord p)⁻¹ • (inner ℝ u v • ez - u 2 • v - v 2 • u)
  apply ext_inner_right ℝ
  intro w
  have h := two_inner_leviCivitaConnection_eq_koszul (I := I3) (M := KenmotsuExampleManifold)
    (mdifferentiableAt_constantField u p) (mdifferentiableAt_constantField v p)
    (mdifferentiableAt_constantField w p)
  rw [TauCeti.Manifold.koszul_apply] at h
  simp only [mlieBracket_constantField, inner_zero_left, mvfderiv_inner_constantField] at h
  rw [inner_def] at h
  simp only [constantField, ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [real_inner_smul_left, inner_sub_left, inner_ez]
  rw [real_inner_comm u w] at h
  simp only [constantField]
  field_simp [zCoord_ne_zero p] at h ⊢
  linarith

/-! ### 3. The global orthonormal frame `{e₁, e₂, e₃}` and almost contact metric structure -/

private def b1 : R3 := EuclideanSpace.single (0 : Fin 3) 1
private def b2 : R3 := EuclideanSpace.single (1 : Fin 3) 1
private def b3 : R3 := EuclideanSpace.single (2 : Fin 3) 1

/-- The basis vector field `e₁ = z ∂/∂x` on `KenmotsuExampleManifold`. -/
def e1 (p : KenmotsuExampleManifold) : TangentSpace I3 p :=
  zCoord p • constantField b1 p

/-- The basis vector field `e₂ = z ∂/∂y` on `KenmotsuExampleManifold`. -/
def e2 (p : KenmotsuExampleManifold) : TangentSpace I3 p :=
  zCoord p • constantField b2 p

/-- The basis vector field `e₃ = -z ∂/∂z` on `KenmotsuExampleManifold`. -/
def e3 (p : KenmotsuExampleManifold) : TangentSpace I3 p :=
  (-zCoord p) • constantField b3 p

/-- Unfolding identity for `e1`. -/
theorem e1_def :
    e1 = zCoord • constantField (EuclideanSpace.single (0 : Fin 3) 1) :=
  funext fun _ ↦ rfl

/-- Unfolding identity for `e2`. -/
theorem e2_def :
    e2 = zCoord • constantField (EuclideanSpace.single (1 : Fin 3) 1) :=
  funext fun _ ↦ rfl

/-- Unfolding identity for `e3`. -/
theorem e3_def :
    e3 = (-zCoord) • constantField (EuclideanSpace.single (2 : Fin 3) 1) :=
  funext fun _ ↦ rfl

/-- Pointwise formula for `e1`. -/
theorem e1_apply (p : KenmotsuExampleManifold) :
    e1 p = zCoord p • constantField (EuclideanSpace.single (0 : Fin 3) 1) p :=
  (rfl)

/-- Pointwise formula for `e2`. -/
theorem e2_apply (p : KenmotsuExampleManifold) :
    e2 p = zCoord p • constantField (EuclideanSpace.single (1 : Fin 3) 1) p :=
  (rfl)

/-- Pointwise formula for `e3`. -/
theorem e3_apply (p : KenmotsuExampleManifold) :
    e3 p = (-zCoord p) • constantField (EuclideanSpace.single (2 : Fin 3) 1) p :=
  (rfl)

/-- The third coordinate function `zCoord` is smooth on `KenmotsuExampleManifold`. -/
theorem contMDiff_zCoord : ContMDiff I3 𝓘(ℝ) ∞ zCoord := by
  intro p
  have h : ContDiffAt ℝ ∞ (fun q : R3 ↦ q 2) (coe p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contDiffAt
  exact h.contMDiffAt.comp p (contMDiff_coe.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top) p)

/-- The vector field `e₁` is a smooth section of the tangent bundle of `KenmotsuExampleManifold`.
-/
theorem contMDiff_e1 :
    ContMDiff I3 (I3).tangent ∞
      (fun p ↦ (⟨p, e1 p⟩ : TangentBundle I3 KenmotsuExampleManifold)) :=
  contMDiff_zCoord.smul_section (contMDiff_constantField b1)

/-- The vector field `e₂` is a smooth section of the tangent bundle of `KenmotsuExampleManifold`.
-/
theorem contMDiff_e2 :
    ContMDiff I3 (I3).tangent ∞
      (fun p ↦ (⟨p, e2 p⟩ : TangentBundle I3 KenmotsuExampleManifold)) :=
  contMDiff_zCoord.smul_section (contMDiff_constantField b2)

/-- The vector field `e₃` is a smooth section of the tangent bundle of `KenmotsuExampleManifold`.
-/
theorem contMDiff_e3 :
    ContMDiff I3 (I3).tangent ∞
      (fun p ↦ (⟨p, e3 p⟩ : TangentBundle I3 KenmotsuExampleManifold)) :=
  contMDiff_zCoord.neg.smul_section (contMDiff_constantField b3)

private theorem b1_inner_b1 : inner ℝ b1 b1 = 1 := by simp [b1]
private theorem b2_inner_b2 : inner ℝ b2 b2 = 1 := by simp [b2]
private theorem b3_inner_b3 : inner ℝ b3 b3 = 1 := by simp [b3]
private theorem b1_inner_b2 : inner ℝ b1 b2 = 0 := by
  simp [b1, b2, EuclideanSpace.inner_single_left]
private theorem b1_inner_b3 : inner ℝ b1 b3 = 0 := by
  simp [b1, b3, EuclideanSpace.inner_single_left]
private theorem b2_inner_b3 : inner ℝ b2 b3 = 0 := by
  simp [b2, b3, EuclideanSpace.inner_single_left]

/-- The basis vector `e₁ p` has unit squared norm `⟪e₁ p, e₁ p⟫ = 1`. -/
theorem inner_e1_e1 (p : KenmotsuExampleManifold) : inner ℝ (e1 p) (e1 p) = 1 := by
  simp only [e1, inner_smul_left, inner_smul_right, inner_def, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, b1_inner_b1, RCLike.conj_to_real]
  field_simp [zCoord_ne_zero p]

/-- The basis vector `e₂ p` has unit squared norm `⟪e₂ p, e₂ p⟫ = 1`. -/
theorem inner_e2_e2 (p : KenmotsuExampleManifold) : inner ℝ (e2 p) (e2 p) = 1 := by
  simp only [e2, inner_smul_left, inner_smul_right, inner_def, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, b2_inner_b2, RCLike.conj_to_real]
  field_simp [zCoord_ne_zero p]

/-- The basis vector `e₃ p` has unit squared norm `⟪e₃ p, e₃ p⟫ = 1`. -/
theorem inner_e3_e3 (p : KenmotsuExampleManifold) : inner ℝ (e3 p) (e3 p) = 1 := by
  simp only [e3, inner_smul_left, inner_smul_right, inner_def, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, b3_inner_b3, RCLike.conj_to_real]
  field_simp [zCoord_ne_zero p]

@[simp] theorem norm_e1 (p : KenmotsuExampleManifold) : ‖e1 p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e1_e1, Real.sqrt_one]

@[simp] theorem norm_e2 (p : KenmotsuExampleManifold) : ‖e2 p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e2_e2, Real.sqrt_one]

@[simp] theorem norm_e3 (p : KenmotsuExampleManifold) : ‖e3 p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e3_e3, Real.sqrt_one]

@[simp] theorem inner_e1_e2 (p : KenmotsuExampleManifold) : inner ℝ (e1 p) (e2 p) = 0 := by
  simp only [e1, e2, inner_smul_left, inner_smul_right, inner_def, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, b1_inner_b2, RCLike.conj_to_real]
  ring

@[simp] theorem inner_e2_e1 (p : KenmotsuExampleManifold) : inner ℝ (e2 p) (e1 p) = 0 := by
  rw [real_inner_comm, inner_e1_e2]

@[simp] theorem inner_e1_e3 (p : KenmotsuExampleManifold) : inner ℝ (e1 p) (e3 p) = 0 := by
  simp only [e1, e3, inner_smul_left, inner_smul_right, inner_def, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, b1_inner_b3, RCLike.conj_to_real]
  ring

@[simp] theorem inner_e3_e1 (p : KenmotsuExampleManifold) : inner ℝ (e3 p) (e1 p) = 0 := by
  rw [real_inner_comm, inner_e1_e3]

@[simp] theorem inner_e2_e3 (p : KenmotsuExampleManifold) : inner ℝ (e2 p) (e3 p) = 0 := by
  simp only [e2, e3, inner_smul_left, inner_smul_right, inner_def, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, b2_inner_b3, RCLike.conj_to_real]
  ring

@[simp] theorem inner_e3_e2 (p : KenmotsuExampleManifold) : inner ℝ (e3 p) (e2 p) = 0 := by
  rw [real_inner_comm, inner_e2_e3]

/-- Expansion of any tangent vector at `p` in the orthonormal frame `{e₁, e₂, e₃}`. -/
theorem tangent_decomp (p : KenmotsuExampleManifold) (u : TangentSpace I3 p) :
    u = inner ℝ u (e1 p) • e1 p + inner ℝ u (e2 p) • e2 p + inner ℝ u (e3 p) • e3 p := by
  apply (tangentSpaceCastModel I3 p).injective
  let w := tangentSpaceCastModel I3 p u
  have h1 : inner ℝ u (e1 p) = w 0 / zCoord p := by
    rw [inner_def, e1, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_smul_right, real_inner_comm, show inner ℝ b1 w = w 0 by
        simp [b1, EuclideanSpace.inner_single_left]]
    field_simp [zCoord_ne_zero p]
  have h2 : inner ℝ u (e2 p) = w 1 / zCoord p := by
    rw [inner_def, e2, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_smul_right, real_inner_comm, show inner ℝ b2 w = w 1 by
        simp [b2, EuclideanSpace.inner_single_left]]
    field_simp [zCoord_ne_zero p]
  have h3 : inner ℝ u (e3 p) = -w 2 / zCoord p := by
    rw [inner_def, e3, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_smul_right, real_inner_comm, show inner ℝ b3 w = w 2 by
        simp [b3, EuclideanSpace.inner_single_left]]
    field_simp [zCoord_ne_zero p]
  rw [h1, h2, h3]
  ext i
  simp only [map_add, map_smul, e1, e2, e3, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [b1, b2, b3, w] <;> field_simp [zCoord_ne_zero p]

/-- The orthonormal basis `{e₁ p, e₂ p, e₃ p}` of `TangentSpace I3 p`. -/
def exampleFrame (p : KenmotsuExampleManifold) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace I3 p) := by
  let v : Fin 3 → TangentSpace I3 p := ![e1 p, e2 p, e3 p]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v]
  have hdim : Module.finrank ℝ (TangentSpace I3 p) = 3 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let bas : Module.Basis (Fin 3) ℝ (TangentSpace I3 p) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hdim])
  have hbas : (bas : Fin 3 → TangentSpace I3 p) = v := by
    ext i; simp [bas]
  exact bas.toOrthonormalBasis (hbas.symm ▸ horth)

@[simp]
theorem exampleFrame_zero (p : KenmotsuExampleManifold) : exampleFrame p 0 = e1 p := by
  simp [exampleFrame]

@[simp]
theorem exampleFrame_one (p : KenmotsuExampleManifold) : exampleFrame p 1 = e2 p := by
  simp [exampleFrame]

@[simp]
theorem exampleFrame_two (p : KenmotsuExampleManifold) : exampleFrame p 2 = e3 p := by
  simp [exampleFrame]

private def examplePhi (p : KenmotsuExampleManifold) :
    TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p where
  toFun u := (-inner ℝ u (e1 p)) • e2 p + inner ℝ u (e2 p) • e1 p
  map_add' u v := by
    simp only [inner_add_left, neg_add_rev, add_smul]
    abel
  map_smul' c u := by
    simp only [inner_smul_left, RCLike.conj_to_real, smul_add, smul_smul, RingHom.id_apply]
    congr 1; ring_nf

private def exampleEta (p : KenmotsuExampleManifold) :
    Module.Dual ℝ (TangentSpace I3 p) where
  toFun u := inner ℝ u (e3 p)
  map_add' u v := inner_add_left _ _ _
  map_smul' c u := by simp [inner_smul_left]

/-- The almost contact metric structure `(φ, ξ, η, g)` on `KenmotsuExampleManifold`:
`ξ = e₃`, `η(Z) = ⟪Z, e₃⟫`, `φ e₁ = -e₂`, `φ e₂ = e₁`, `φ e₃ = 0`. -/
def exampleStructure : AlmostContactMetricStructure I3 KenmotsuExampleManifold where
  toAlmostContact p :=
    { φ := examplePhi p
      ξ := e3 p
      η := exampleEta p
      η_ξ := by simp [exampleEta]
      φ_apply_φ u := by
        have hdecomp := tangent_decomp p u
        simp only [examplePhi, exampleEta, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
          inner_smul_left, RCLike.conj_to_real, inner_e1_e1, inner_e1_e2, inner_e2_e1, inner_e2_e2,
          mul_one, mul_zero, add_zero, zero_add]
        conv_rhs => rw [hdecomp]
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_e1_e3, inner_e2_e3,
          inner_e3_e3]
        module }
  contMDiff_ξ := contMDiff_e3
  contMDiff_φ_apply X hX := by
    have h1 : ContMDiff I3 𝓘(ℝ) ∞ fun p ↦ -inner ℝ (X p) (e1 p) :=
      (ContMDiff.inner_bundle (IB := I3) (F := R3)
        (E := fun q : KenmotsuExampleManifold ↦ TangentSpace I3 q) hX contMDiff_e1).neg
    have h2 : ContMDiff I3 𝓘(ℝ) ∞ fun p ↦ inner ℝ (X p) (e2 p) :=
      ContMDiff.inner_bundle (IB := I3) (F := R3)
        (E := fun q : KenmotsuExampleManifold ↦ TangentSpace I3 q) hX contMDiff_e2
    exact (h1.smul_section contMDiff_e2).add_section (h2.smul_section contMDiff_e1)
  inner_φ_φ p u v := by
    have hu := tangent_decomp p u
    have hv := tangent_decomp p v
    simp only [examplePhi, exampleEta, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_e1_e1,
      inner_e1_e2, inner_e2_e1, inner_e2_e2, mul_one, mul_zero, add_zero, zero_add]
    conv_rhs => rw [hu, hv]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_e1_e1, inner_e1_e2, inner_e1_e3, inner_e2_e1, inner_e2_e2,
      inner_e2_e3, inner_e3_e1, inner_e3_e2, inner_e3_e3]
    ring

@[simp]
theorem exampleStructure_ξ : exampleStructure.ξ = e3 :=
  (rfl)

@[simp]
theorem exampleStructure_η_apply (p : KenmotsuExampleManifold) (u : TangentSpace I3 p) :
    exampleStructure.η p u = inner ℝ u (e3 p) :=
  (rfl)

@[simp]
theorem exampleStructure_φ_e1 (p : KenmotsuExampleManifold) :
    exampleStructure.φ p (e1 p) = -e2 p := by
  change examplePhi p (e1 p) = -e2 p
  simp [examplePhi]

@[simp]
theorem exampleStructure_φ_e2 (p : KenmotsuExampleManifold) :
    exampleStructure.φ p (e2 p) = e1 p := by
  change examplePhi p (e2 p) = e1 p
  simp [examplePhi]

@[simp]
theorem exampleStructure_φ_e3 (p : KenmotsuExampleManifold) :
    exampleStructure.φ p (e3 p) = 0 := by
  change examplePhi p (e3 p) = 0
  simp [examplePhi]

end Papers.arxiv_2411_14988
