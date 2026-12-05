module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Grabowska, Paweł Korzeb, Kuba
   Krawczyk, "Tulczyjew triple on the Atiyah algebroid with connection", arXiv:2401.01700 (v1),
   https://arxiv.org/abs/2401.01700. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Vertical Lift, Double Tangent Bundle Structure, and Canonical Flip

Formalizes the vertical lift `f^V_e` on smooth vector bundles and `TM`, the double vector bundle
structure of `T(TM)` (`τ_{TM}`, `Tτ_M`, core and fiber operations), the canonical flip
`κ_M : T(TM) → T(TM)` (coordinate formula, smoothness, naturality, core linearity `\eqref{eq:1}`),
and Proposition 4.1 relating `κ_M` to the Lie bracket of vector fields, from
Grabowska–Korzeb–Krawczyk (`arXiv:2401.01700v1`, §2 and §4.3).
-/

public section

open Bundle Filter Set
open scoped Manifold Topology ContDiff

noncomputable section

namespace Papers.arxiv_2401_01700

/-! ### Section 1: Vector bundle vertical lift -/

section BundleVerticalLift

variable
  {B : Type*} (F : Type*) {V : B → Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Vertical lift `f^V_e ∈ T_e V` of `f : V x` to `e : V x` in a vector bundle `V → B`. -/
@[expose] def bundleVerticalLift {x : B} (e f : V x) :
    TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V) :=
  ⟨TotalSpace.mk' F x e, ((0 : EB), (trivializationAt F V x).continuousLinearMapAt ℝ x f)⟩

@[simp] theorem bundleVerticalLift_proj {x : B} (e f : V x) :
    (bundleVerticalLift F IB e f).proj = TotalSpace.mk' F x e := by rfl
@[simp] theorem bundleVerticalLift_snd {x : B} (e f : V x) :
    (bundleVerticalLift F IB e f).2 =
      ((0 : EB), (trivializationAt F V x).continuousLinearMapAt ℝ x f) := by rfl
theorem bundleVerticalLift_zero {x : B} (e : V x) :
    (bundleVerticalLift F IB e (0 : V x)).2 = 0 := by
  change ((0 : EB), (trivializationAt F V x).continuousLinearMapAt ℝ x (0 : V x)) = (0, 0); simp

/-- Curve characterization of `bundleVerticalLift`: velocity at `t = 0` of `t ↦ e + t • f`. -/
theorem hasMFDerivAt_bundleVerticalLift {x : B} (e f : V x) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod 𝓘(ℝ, F)) (fun t : ℝ ↦ TotalSpace.mk' F x (e + t • f)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (bundleVerticalLift F IB e f).2) :=
  TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul (IB := IB) x e f

/-- Tangent-map form of the curve characterization of `bundleVerticalLift`. -/
theorem tangentMap_add_smul_zero_eq_bundleVerticalLift {x : B} (e f : V x) :
    tangentMap 𝓘(ℝ, ℝ) (IB.prod 𝓘(ℝ, F)) (fun t : ℝ ↦ TotalSpace.mk' F x (e + t • f))
      ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ = bundleVerticalLift F IB e f := by
  refine TotalSpace.ext (by simp [tangentMap]) (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, ℝ) (IB.prod 𝓘(ℝ, F)) (fun t : ℝ ↦ TotalSpace.mk' F x (e + t • f)) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) = (bundleVerticalLift F IB e f).2
  rw [(hasMFDerivAt_bundleVerticalLift F IB e f).mfderiv]
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (bundleVerticalLift F IB e f).2) 1 = _
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]

/-- Every vertical lift lies in `ker(dπ)`. -/
theorem mfderiv_proj_bundleVerticalLift {x : B} (e f : V x) :
    mfderiv (IB.prod 𝓘(ℝ, F)) IB (Bundle.TotalSpace.proj : TotalSpace F V → B)
      (bundleVerticalLift F IB e f).proj (bundleVerticalLift F IB e f).2 = 0 := by
  have hcomp := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (I' := IB.prod 𝓘(ℝ, F)) (I'' := IB)
    (g := Bundle.TotalSpace.proj) (f := fun t : ℝ ↦ TotalSpace.mk' F x (e + t • f))
    ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩
    (Bundle.mdifferentiableAt_proj (IB := IB) V)
    (hasMFDerivAt_bundleVerticalLift F IB e f).mdifferentiableAt
  rw [tangentMap_add_smul_zero_eq_bundleVerticalLift] at hcomp
  have hconst : tangentMap 𝓘(ℝ, ℝ) IB
      (Bundle.TotalSpace.proj ∘ fun t : ℝ ↦ TotalSpace.mk' F x (e + t • f))
      ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ = ⟨x, (0 : TangentSpace IB x)⟩ :=
    TotalSpace.ext rfl (heq_of_eq (by
      change mfderiv 𝓘(ℝ, ℝ) IB (fun _ : ℝ ↦ x) 0 _ = 0
      rw [(hasMFDerivAt_const x 0).mfderiv]; rfl))
  exact congrArg (fun p : TangentBundle IB B ↦ tangentSpaceCastModel IB p.1 p.2)
    (hcomp.symm.trans hconst)

end BundleVerticalLift

section ManifoldCommon

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section LevelOne

variable [IsManifold I 1 M]

/-- Vertical lift vector `f^V_e` in the primary fiber `TangentSpace I.tangent ⟨x, e⟩`. -/
@[expose] def verticalLiftVec {x : M} (e f : TangentSpace I x) :
    TangentSpace I.tangent (⟨x, e⟩ : TangentBundle I M) :=
  (tangentSpaceCastModel I.tangent (⟨x, e⟩ : TangentBundle I M)).symm
    ((0 : E), tangentSpaceCastModel I x f)

@[simp] theorem verticalLiftVec_fst {x : M} (e f : TangentSpace I x) :
    (verticalLiftVec I e f).1 = 0 := by rfl
@[simp] theorem verticalLiftVec_snd {x : M} (e f : TangentSpace I x) :
    (verticalLiftVec I e f).2 = tangentSpaceCastModel I x f := by rfl
@[simp] theorem verticalLiftVec_zero {x : M} (e : TangentSpace I x) :
    verticalLiftVec I e (0 : TangentSpace I x) = 0 :=
  (tangentSpaceCastModel I.tangent (⟨x, e⟩ : TangentBundle I M)).injective
    (by rw [map_zero]; exact Prod.ext rfl (map_zero _))
theorem verticalLiftVec_add {x : M} (e f₁ f₂ : TangentSpace I x) :
    verticalLiftVec I e (f₁ + f₂) = verticalLiftVec I e f₁ + verticalLiftVec I e f₂ :=
  (tangentSpaceCastModel I.tangent (⟨x, e⟩ : TangentBundle I M)).injective
    (by rw [map_add]; exact Prod.ext (by simp [verticalLiftVec]) (by simp [verticalLiftVec]))
theorem verticalLiftVec_smul {x : M} (e : TangentSpace I x) (c : ℝ) (f : TangentSpace I x) :
    verticalLiftVec I e (c • f) = c • verticalLiftVec I e f :=
  (tangentSpaceCastModel I.tangent (⟨x, e⟩ : TangentBundle I M)).injective
    (by rw [map_smul]; exact Prod.ext (by simp [verticalLiftVec]) (by simp [verticalLiftVec]))

/-- Vertical lift `f^V_e ∈ T_e(TM)` of `f : T_x M` to `e : T_x M` (`main.tex`, §4.3). -/
@[expose] def verticalLift {x : M} (e f : TangentSpace I x) :
    TangentBundle I.tangent (TangentBundle I M) :=
  ⟨⟨x, e⟩, verticalLiftVec I e f⟩

@[simp] theorem verticalLift_proj {x : M} (e f : TangentSpace I x) :
    (verticalLift I e f).proj = ⟨x, e⟩ := by rfl
@[simp] theorem verticalLift_snd {x : M} (e f : TangentSpace I x) :
    (verticalLift I e f).2 = ((0 : E), tangentSpaceCastModel I x f) := by rfl
theorem verticalLift_zero {x : M} (e : TangentSpace I x) :
    (verticalLift I e (0 : TangentSpace I x)).2 = 0 := verticalLiftVec_zero I e
theorem verticalLift_injective {x : M} (e : TangentSpace I x) :
    Function.Injective (verticalLift I e) := fun _ _ h ↦
  (tangentSpaceCastModel I x).injective <| by
    simpa only [verticalLift_snd] using
      congrArg (fun w : TangentBundle I.tangent (TangentBundle I M) ↦ w.2.2) h

/-- `bundleVerticalLift` specializes to `verticalLift` on `TM`. -/
theorem bundleVerticalLift_eq_verticalLift {x : M} (e f : TangentSpace I x) :
    bundleVerticalLift E (V := TangentSpace I) I e f = verticalLift I e f := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change ((0 : E), (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x f) =
    ((0 : E), tangentSpaceCastModel I x f)
  rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl

/-- Curve characterization of `verticalLift` on `TM`. -/
theorem hasMFDerivAt_verticalLift {x : M} (e f : TangentSpace I x) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E x (e + t • f)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift I e f).2) := by
  rw [← bundleVerticalLift_eq_verticalLift I e f]; exact hasMFDerivAt_bundleVerticalLift E I e f

/-- Tangent-map form of the curve characterization of `verticalLift` on `TM`. -/
theorem tangentMap_add_smul_zero_eq_verticalLift {x : M} (e f : TangentSpace I x) :
    tangentMap 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ TotalSpace.mk' E x (e + t • f))
      ⟨(0 : ℝ), (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ = verticalLift I e f := by
  rw [← bundleVerticalLift_eq_verticalLift I e f]
  exact tangentMap_add_smul_zero_eq_bundleVerticalLift E I e f

theorem mfderiv_proj_verticalLift {x : M} (e f : TangentSpace I x) :
    mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M)
      (verticalLift I e f).proj (verticalLift I e f).2 = 0 := by
  rw [← bundleVerticalLift_eq_verticalLift I e f]; exact mfderiv_proj_bundleVerticalLift E I e f

/-! ### Section 2: Double vector bundle projections and operations on `T(TM)` -/

variable (w w₁ w₂ : TangentBundle I.tangent (TangentBundle I M))

/-- Primary bundle projection `τ_{TM} : T(TM) → TM`. -/
def tauTM : TangentBundle I M := w.1
@[simp] theorem tauTM_apply : tauTM I w = w.1 := by rfl

/-- Secondary bundle projection `Tτ_M : T(TM) → TM`. -/
def tangentTauM : TangentBundle I M := tangentMap I.tangent I Bundle.TotalSpace.proj w

private theorem mfderiv_tangentBundle_proj (z : TangentBundle I M) :
    mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) z =
      ContinuousLinearMap.fst ℝ E E := by
  have : IsManifold I 0 M := IsManifold.of_le (n := 1) zero_le_one
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 0)
  have : IsManifold I.tangent 0 (TangentBundle I M) := inferInstance
  exact Bundle.mfderiv_proj (IB := I) (F := E) (V := TangentSpace I) z

@[simp] theorem tangentTauM_proj : (tangentTauM I w).1 = w.1.1 := by rfl
@[simp] theorem tangentTauM_snd :
    tangentSpaceCastModel I w.1.1 (tangentTauM I w).2 = w.2.1 := by
  change (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) w.1 w.2 : E) = w.2.1
  rw [mfderiv_tangentBundle_proj]; rfl
theorem tangentTauM_apply :
    tangentTauM I w = ⟨w.1.1, (tangentSpaceCastModel I w.1.1).symm w.2.1⟩ :=
  TotalSpace.ext rfl (heq_of_eq <| (tangentSpaceCastModel I w.1.1).injective (by simp))
theorem tauTM_proj_eq_tangentTauM_proj : (tauTM I w).1 = (tangentTauM I w).1 := by rfl
theorem tauTM_verticalLift {x : M} (e f : TangentSpace I x) :
    tauTM I (verticalLift I e f) = ⟨x, e⟩ := by rfl
@[simp] theorem tangentTauM_verticalLift {x : M} (e f : TangentSpace I x) :
    tangentTauM I (verticalLift I e f) = ⟨x, 0⟩ := by
  rw [tangentTauM_apply]
  exact TotalSpace.ext rfl (heq_of_eq (by change (tangentSpaceCastModel I x).symm 0 = 0; simp))

/-- Core element `(x, 0, 0, c) ∈ T(TM)` associated to `c : T_x M`. -/
def coreElement (x : M) (c : TangentSpace I x) : TangentBundle I.tangent (TangentBundle I M) :=
  verticalLift I (0 : TangentSpace I x) c

@[simp] theorem coreElement_eq_verticalLift (x : M) (c : TangentSpace I x) :
    coreElement I x c = verticalLift I (0 : TangentSpace I x) c := by rfl
theorem coreElement_proj (x : M) (c : TangentSpace I x) :
    (coreElement I x c).1 = ⟨x, 0⟩ := by rfl
@[simp] theorem coreElement_snd (x : M) (c : TangentSpace I x) :
    (coreElement I x c).2 = ((0 : E), tangentSpaceCastModel I x c) := by rfl
theorem tauTM_coreElement (x : M) (c : TangentSpace I x) :
    tauTM I (coreElement I x c) = ⟨x, 0⟩ := by rfl
theorem tangentTauM_coreElement (x : M) (c : TangentSpace I x) :
    tangentTauM I (coreElement I x c) = ⟨x, 0⟩ := by
  rw [coreElement_eq_verticalLift, tangentTauM_verticalLift]

/-- Double vector bundle core addition `w + c` for `w ∈ T(TM)` and `c ∈ T_{π(τ_{TM}(w))} M`. -/
@[expose] def coreAdd (c : TangentSpace I w.1.1) : TangentBundle I.tangent (TangentBundle I M) :=
  ⟨w.1, (w.2.1, w.2.2 + tangentSpaceCastModel I w.1.1 c)⟩

@[simp] theorem coreAdd_proj (c : TangentSpace I w.1.1) : (coreAdd I w c).1 = w.1 := by rfl
@[simp] theorem coreAdd_snd (c : TangentSpace I w.1.1) :
    (coreAdd I w c).2 = (w.2.1, w.2.2 + tangentSpaceCastModel I w.1.1 c) := by rfl
@[simp] theorem coreAdd_zero : coreAdd I w 0 = w := by
  rcases w with ⟨z, ⟨v, a⟩⟩; exact TotalSpace.ext rfl (heq_of_eq <| Prod.ext rfl (by simp))
theorem tauTM_coreAdd (c : TangentSpace I w.1.1) :
    tauTM I (coreAdd I w c) = tauTM I w := by rfl
@[simp] theorem tangentTauM_coreAdd (c : TangentSpace I w.1.1) :
    tangentTauM I (coreAdd I w c) = tangentTauM I w := by
  rw [tangentTauM_apply, tangentTauM_apply]; rfl
theorem coreAdd_add (c₁ c₂ : TangentSpace I w.1.1) :
    coreAdd I (coreAdd I w c₁) c₂ = coreAdd I w (c₁ + c₂) := by
  rcases w with ⟨⟨x, u⟩, ⟨v, a⟩⟩
  refine TotalSpace.ext rfl (heq_of_eq <| Prod.ext rfl ?_)
  change (a + tangentSpaceCastModel I x c₁) + tangentSpaceCastModel I x c₂ =
    a + tangentSpaceCastModel I x (c₁ + c₂)
  rw [map_add, add_assoc]

/-- Core addition agrees with adding the vertical lift in the primary fiber `T_{τ_{TM}(w)}(TM)`. -/
theorem coreAdd_eq_add_verticalLift (c : TangentSpace I w.1.1) :
    coreAdd I w c = ⟨w.1, w.2 + verticalLiftVec I w.1.2 c⟩ := by
  rcases w with ⟨⟨x, u⟩, ⟨v, a⟩⟩
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  apply (tangentSpaceCastModel I.tangent (⟨x, u⟩ : TangentBundle I M)).injective
  rw [map_add]
  change (v, a + tangentSpaceCastModel I x c) = (v, a) + (0, tangentSpaceCastModel I x c)
  apply Prod.ext <;> simp

/-- Primary fiber addition on `T(TM)` for elements with the same `τ_{TM}` projection. -/
def primAdd (h : tauTM I w₁ = tauTM I w₂) : TangentBundle I.tangent (TangentBundle I M) :=
  have h' : w₁.1 = w₂.1 := h; ⟨w₁.1, w₁.2 + (h' ▸ w₂.2)⟩
@[simp] theorem primAdd_proj (h : tauTM I w₁ = tauTM I w₂) : (primAdd I w₁ w₂ h).1 = w₁.1 := by rfl
@[simp] theorem primAdd_snd (h : tauTM I w₁ = tauTM I w₂) :
    (primAdd I w₁ w₂ h).2 = ((w₁.2.1 + w₂.2.1, w₁.2.2 + w₂.2.2) : E × E) := by
  rcases w₁ with ⟨z₁, v₁⟩; rcases w₂ with ⟨z₂, v₂⟩
  have h' : z₁ = z₂ := h; subst h'; simp [primAdd]; rfl
theorem primAdd_verticalLift {x : M} (e f₁ f₂ : TangentSpace I x) :
    primAdd I (verticalLift I e f₁) (verticalLift I e f₂) (by simp) = verticalLift I e (f₁ + f₂) :=
  TotalSpace.ext rfl (heq_of_eq <| Prod.ext (by simp) (by simp))

/-- Primary fiber subtraction on `T(TM)` for elements with the same `τ_{TM}` projection. -/
def primSub (h : tauTM I w₁ = tauTM I w₂) : TangentBundle I.tangent (TangentBundle I M) :=
  have h' : w₁.1 = w₂.1 := h; ⟨w₁.1, w₁.2 - (h' ▸ w₂.2)⟩
@[simp] theorem primSub_proj (h : tauTM I w₁ = tauTM I w₂) : (primSub I w₁ w₂ h).1 = w₁.1 := by rfl
@[simp] theorem primSub_snd (h : tauTM I w₁ = tauTM I w₂) :
    (primSub I w₁ w₂ h).2 = ((w₁.2.1 - w₂.2.1, w₁.2.2 - w₂.2.2) : E × E) := by
  rcases w₁ with ⟨z₁, v₁⟩; rcases w₂ with ⟨z₂, v₂⟩
  have h' : z₁ = z₂ := h; subst h'; simp [primSub]; rfl

/-- Secondary fiber addition on `T(TM)` for elements with the same `Tτ_M` projection. -/
def secAdd (h : tangentTauM I w₁ = tangentTauM I w₂) :
    TangentBundle I.tangent (TangentBundle I M) :=
  have hb : w₁.1.1 = w₂.1.1 := by simpa [tangentTauM_proj] using congrArg Bundle.TotalSpace.proj h
  ⟨⟨w₁.1.1, w₁.1.2 + (hb ▸ w₂.1.2)⟩, (w₁.2.1, w₁.2.2 + w₂.2.2)⟩
@[simp] theorem secAdd_proj_proj (h : tangentTauM I w₁ = tangentTauM I w₂) :
    (secAdd I w₁ w₂ h).1.1 = w₁.1.1 := by rfl
@[simp] theorem secAdd_proj_snd (h : tangentTauM I w₁ = tangentTauM I w₂) :
    tangentSpaceCastModel I w₁.1.1 (secAdd I w₁ w₂ h).1.2 =
      tangentSpaceCastModel I w₁.1.1 w₁.1.2 + tangentSpaceCastModel I w₂.1.1 w₂.1.2 := by
  rcases w₁ with ⟨⟨x₁, u₁⟩, ⟨v₁, a₁⟩⟩; rcases w₂ with ⟨⟨x₂, u₂⟩, ⟨v₂, a₂⟩⟩
  have hb : x₁ = x₂ := by simpa [tangentTauM_proj] using congrArg Bundle.TotalSpace.proj h
  subst hb; simp [secAdd]
@[simp] theorem secAdd_snd (h : tangentTauM I w₁ = tangentTauM I w₂) :
    (secAdd I w₁ w₂ h).2 = (w₁.2.1, w₁.2.2 + w₂.2.2) := by rfl
@[simp] theorem tangentTauM_secAdd (h : tangentTauM I w₁ = tangentTauM I w₂) :
    tangentTauM I (secAdd I w₁ w₂ h) = tangentTauM I w₁ := by
  rw [tangentTauM_apply, tangentTauM_apply]; rfl
theorem coreAdd_eq_primAdd_verticalLift (c : TangentSpace I w.1.1) :
    coreAdd I w c = primAdd I w (verticalLift I w.1.2 c) (by simp) :=
  TotalSpace.ext rfl (heq_of_eq <| Prod.ext (by simp) (by simp))

/-! ### Section 3: The Canonical Flip `κ_M : T(TM) → T(TM)` -/

/-- Canonical flip involution `κ_M : T(TM) → T(TM)`, acting in preferred charts by
`(q, q̇, δq, δq̇) ↦ (q, δq, q̇, δq̇)`. -/
def canonicalFlip : TangentBundle I.tangent (TangentBundle I M) :=
  ⟨⟨w.1.1, (tangentSpaceCastModel I w.1.1).symm w.2.1⟩,
    (tangentSpaceCastModel I w.1.1 w.1.2, w.2.2)⟩

@[simp] theorem canonicalFlip_proj_proj : (canonicalFlip I w).1.1 = w.1.1 := by rfl
@[simp] theorem canonicalFlip_proj_snd :
    (canonicalFlip I w).1.2 = (tangentSpaceCastModel I w.1.1).symm w.2.1 := by rfl
@[simp] theorem canonicalFlip_snd_fst :
    (canonicalFlip I w).2.1 = tangentSpaceCastModel I w.1.1 w.1.2 := by rfl
@[simp] theorem canonicalFlip_snd_snd : (canonicalFlip I w).2.2 = w.2.2 := by rfl
@[simp] theorem canonicalFlip_involutive : canonicalFlip I (canonicalFlip I w) = w := by
  rcases w with ⟨⟨x, u⟩, ⟨v, a⟩⟩; rfl
theorem tauTM_canonicalFlip : tauTM I (canonicalFlip I w) = tangentTauM I w := by
  rw [tauTM_apply, tangentTauM_apply]; rfl
@[simp] theorem tangentTauM_canonicalFlip : tangentTauM I (canonicalFlip I w) = tauTM I w := by
  rw [tangentTauM_apply, tauTM_apply]; exact TotalSpace.ext rfl (heq_of_eq rfl)
/-- Core linearity of `κ_M` (`main.tex`, `\eqref{eq:1}`): `κ_M(w + c) = κ_M(w) + c`. -/
@[simp] theorem canonicalFlip_coreAdd (c : TangentSpace I w.1.1) :
    canonicalFlip I (coreAdd I w c) = coreAdd I (canonicalFlip I w) c := by rfl
/-- `κ_M` fixes every core element. -/
theorem canonicalFlip_coreElement (x : M) (c : TangentSpace I x) :
    canonicalFlip I (coreElement I x c) = coreElement I x c := by rfl
theorem canonicalFlip_verticalLift {x : M} (e f : TangentSpace I x) :
    canonicalFlip I (verticalLift I e f) =
      ⟨⟨x, 0⟩, (tangentSpaceCastModel I x e, tangentSpaceCastModel I x f)⟩ := by rfl

/-- `κ_M` intertwines primary fiber addition with secondary fiber addition. -/
theorem canonicalFlip_primAdd (h : tauTM I w₁ = tauTM I w₂) :
    canonicalFlip I (primAdd I w₁ w₂ h) =
      secAdd I (canonicalFlip I w₁) (canonicalFlip I w₂)
        (by simpa [tangentTauM_canonicalFlip] using h) := by
  rcases w₁ with ⟨⟨x₁, u₁⟩, ⟨v₁, a₁⟩⟩; rcases w₂ with ⟨⟨x₂, u₂⟩, ⟨v₂, a₂⟩⟩
  have h' : (⟨x₁, u₁⟩ : TangentBundle I M) = ⟨x₂, u₂⟩ := h; cases h'; rfl

/-- `κ_M` intertwines secondary fiber addition with primary fiber addition. -/
theorem canonicalFlip_secAdd (h : tangentTauM I w₁ = tangentTauM I w₂) :
    canonicalFlip I (secAdd I w₁ w₂ h) =
      primAdd I (canonicalFlip I w₁) (canonicalFlip I w₂)
        (by rw [tauTM_canonicalFlip, tauTM_canonicalFlip]; exact h) := by
  rcases w₁ with ⟨⟨x₁, u₁⟩, ⟨v₁, a₁⟩⟩; rcases w₂ with ⟨⟨x₂, u₂⟩, ⟨v₂, a₂⟩⟩
  have hx : x₁ = x₂ := by simpa [tangentTauM_proj] using congrArg Bundle.TotalSpace.proj h
  subst hx
  have hv : v₁ = v₂ := by
    have h2 := congrArg (fun z : TangentBundle I M ↦ tangentSpaceCastModel I z.1 z.2) h
    rw [tangentTauM_apply, tangentTauM_apply] at h2; simpa using h2
  subst hv; rfl

end LevelOne

theorem contMDiff_tauTM [IsManifold I ∞ M] :
    ContMDiff I.tangent.tangent I.tangent ∞ (tauTM I (M := M)) :=
  contMDiff_proj (TangentSpace I.tangent)

theorem contMDiff_tangentTauM [IsManifold I ∞ M] :
    ContMDiff I.tangent.tangent I.tangent ∞ (tangentTauM I (M := M)) :=
  (contMDiff_proj (TangentSpace I)).contMDiff_tangentMap le_rfl

private def swapModelCLM : (E × E) × (E × E) →L[ℝ] (E × E) × (E × E) :=
  (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) (E × E))).prod
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E)))).prod
  (((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) (E × E))).prod
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E))))

section SmoothnessAndProp4_1

variable {I}

private theorem mem_extChartAt_source_proj_proj [IsManifold I 2 M]
    {w w₀ : TangentBundle I.tangent (TangentBundle I M)}
    (hw : w ∈ (extChartAt I.tangent.tangent w₀).source) :
    w.1.1 ∈ (extChartAt I w₀.1.1).source := by
  rw [extChartAt_source] at hw ⊢
  exact (TangentBundle.mem_chart_source_iff w.1 w₀.1).1
    ((TangentBundle.mem_chart_source_iff w w₀).1 hw)

private theorem extChartAt_tangent_symm_trans_eq_local [IsManifold I 1 M]
    (z q : TangentBundle I M) {a : E × E}
    (ha : a ∈ ((extChartAt I.tangent z).symm ≫ extChartAt I.tangent q).source) :
    extChartAt I.tangent q ((extChartAt I.tangent z).symm a) =
      (extChartAt I q.proj ((extChartAt I z.proj).symm a.1),
        tangentCoordChange I z.proj q.proj ((extChartAt I z.proj).symm a.1) a.2) := by
  let b := (extChartAt I.tangent z).symm a
  have hbz : b.proj ∈ (extChartAt I z.proj).source := by
    have h := (extChartAt I.tangent z).map_target ha.1
    rw [extChartAt_source] at h ⊢; exact (TangentBundle.mem_chart_source_iff b z).1 h
  have hbq : b.proj ∈ (extChartAt I q.proj).source := by
    have h : b ∈ (extChartAt I.tangent q).source := ha.2
    rw [extChartAt_source] at h ⊢; exact (TangentBundle.mem_chart_source_iff b q).1 h
  have hright := (extChartAt I.tangent z).right_inv ha.1
  have hy : (extChartAt I z.proj).symm a.1 = b.proj := by
    rw [← congrArg Prod.fst hright]; exact (extChartAt I z.proj).left_inv hbz
  refine Prod.ext (by change extChartAt I q.proj b.proj = _; rw [hy]) ?_
  change (extChartAt I.tangent q b).2 = _
  rw [hy, ← congrArg Prod.snd hright]
  exact (tangentCoordChange_comp (I := I) (w := b.proj) (x := z.proj) (y := q.proj) (z := b.proj)
    (v := b.2) ⟨⟨mem_extChartAt_source b.proj, hbz⟩, hbq⟩).symm

/-- General tangent coordinate change formula on `T(TM)` at `⟨x, u⟩` in direction `(v, a)` on a
boundaryless `C²` manifold. -/
theorem tangentCoordChange_tangent_apply_general [IsManifold I 2 M] [I.Boundaryless]
    {x x₀ : M} (hx₀ : x ∈ (extChartAt I x₀).source)
    (u : TangentSpace I x) (u₀ : TangentSpace I x₀) (v a : E) :
    tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ u₀)
        (TotalSpace.mk' E x u) (v, a) =
      (tangentCoordChange I x x₀ x v,
        fderiv ℝ (fderiv ℝ (extChartAt I x₀ ∘ (extChartAt I x).symm))
          (extChartAt I x x) v (tangentSpaceCastModel I x u) +
        tangentCoordChange I x x₀ x a) := by
  let z : TangentBundle I M := TotalSpace.mk' E x u
  let q : TangentBundle I M := TotalSpace.mk' E x₀ u₀
  let a₀ : E := extChartAt I x x; let p : E × E := extChartAt I.tangent z z
  let F : E → E := extChartAt I x₀ ∘ (extChartAt I x).symm
  let C : E → E →L[ℝ] E := fun b ↦ tangentCoordChange I x x₀ ((extChartAt I x).symm b)
  have hGT : ((extChartAt I.tangent q : TangentBundle I M → E × E) ∘
      (extChartAt I.tangent z).symm) =ᶠ[nhdsWithin p (range I.tangent)]
      fun b ↦ (F b.1, C b.1 b.2) :=
    Filter.eventually_of_mem (I.tangent.extendCoordChange_source_mem_nhdsWithin'
      (e := chartAt (ModelProd H E) z) (e' := chartAt (ModelProd H E) q) (mem_chart_source _ _)
      (by rwa [TangentBundle.mem_chart_source_iff, ← extChartAt_source I]))
      fun _ hb ↦ extChartAt_tangent_symm_trans_eq_local z q hb
  have hpcoord : p = (a₀, tangentSpaceCastModel I x u) :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x))
  have hF_c2 : ContDiffAt ℝ 2 F a₀ := by
    have h := contDiffWithinAt_ext_coord_change (I := I) (n := 2) x₀ x
      ⟨(extChartAt I x).map_source (mem_extChartAt_source x), by
        change (extChartAt I x).symm a₀ ∈ (extChartAt I x₀).source
        simpa only [a₀, extChartAt_to_inv] using hx₀⟩
    rwa [ModelWithCorners.range_eq_univ I, contDiffWithinAt_univ] at h
  have hC_eq : C =ᶠ[𝓝 a₀] fderiv ℝ F :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhds (I := I) x) fun b hb ↦ by
      simp only [C, tangentCoordChange_def, (extChartAt I x).right_inv hb,
        ModelWithCorners.range_eq_univ I, fderivWithin_univ, F]
  rw [tangentCoordChange_def]
  change fderivWithin ℝ ((extChartAt I.tangent q : TangentBundle I M → E × E) ∘
    (extChartAt I.tangent z).symm) (range I.tangent) p (v, a) = _
  rw [hGT.fderivWithin_eq (hGT.self_of_nhdsWithin
      ((extChartAt_target_subset_range z) ((extChartAt I.tangent z).map_source
        (mem_extChartAt_source z)))), hpcoord,
    ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ 𝓘(ℝ, E),
    TauCeti.fderivWithin_prodMk_fst_clm_apply_snd
      (hF_c2.differentiableAt (by norm_num)).differentiableWithinAt
      (((hF_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).congr_of_eventuallyEq
        hC_eq).differentiableWithinAt I.uniqueDiffWithinAt_image]
  have hCderiv : fderivWithin ℝ C (range I) a₀ = fderiv ℝ (fderiv ℝ F) a₀ := by
    rw [ModelWithCorners.range_eq_univ I, fderivWithin_univ]; exact hC_eq.fderiv_eq
  have hCa : C a₀ a = tangentCoordChange I x x₀ x a := by simp [C, a₀]
  rw [hCderiv, hCa]; rfl

/-- In any preferred chart of `T(TM)` centred at `w₀` (with `w.1.1 ∈ (extChartAt I w₀.1.1).source`),
`κ_M` acts literally by swapping the two middle coordinates
`((q, q̇), (δq, δq̇)) ↦ ((q, δq), (q̇, δq̇))`. -/
theorem extChartAt_tangent_tangent_canonicalFlip [IsManifold I 2 M] [I.Boundaryless]
    (w₀ w : TangentBundle I.tangent (TangentBundle I M))
    (hw : w.1.1 ∈ (extChartAt I w₀.1.1).source) :
    extChartAt I.tangent.tangent w₀ (canonicalFlip I w) =
      (((extChartAt I.tangent.tangent w₀ w).1.1, (extChartAt I.tangent.tangent w₀ w).2.1),
       ((extChartAt I.tangent.tangent w₀ w).1.2, (extChartAt I.tangent.tangent w₀ w).2.2)) := by
  rcases w with ⟨⟨x, u⟩, ⟨v, a⟩⟩; rcases w₀ with ⟨⟨x₀, u₀⟩, ⟨v₀, a₀⟩⟩
  dsimp only [canonicalFlip] at hw ⊢
  let F : E → E := extChartAt I x₀ ∘ (extChartAt I x).symm
  have hF_c2 : ContDiffAt ℝ 2 F (extChartAt I x x) := by
    have h := contDiffWithinAt_ext_coord_change (I := I) (n := 2) x₀ x
      ⟨(extChartAt I x).map_source (mem_extChartAt_source x), by
        change (extChartAt I x).symm (extChartAt I x x) ∈ (extChartAt I x₀).source
        simpa only [extChartAt_to_inv] using hw⟩
    rwa [ModelWithCorners.range_eq_univ I, contDiffWithinAt_univ] at h
  have hsymm := hF_c2.isSymmSndFDerivAt (by simp) (tangentSpaceCastModel I x u) v
  have h1 := tangentCoordChange_tangent_apply_general (I := I) hw u u₀ v a
  have h2 := tangentCoordChange_tangent_apply_general (I := I) hw
    ((tangentSpaceCastModel I x).symm v) u₀ (tangentSpaceCastModel I x u) a
  change ((extChartAt I x₀ x, tangentCoordChange I x x₀ x v),
      tangentCoordChange I.tangent (TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v))
        (TotalSpace.mk' E x₀ u₀) (TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm v))
        (tangentSpaceCastModel I x u, a)) =
    (((extChartAt I x₀ x, (tangentCoordChange I.tangent (TotalSpace.mk' E x u)
          (TotalSpace.mk' E x₀ u₀) (TotalSpace.mk' E x u) (v, a)).1)),
     ((tangentCoordChange I x x₀ x (tangentSpaceCastModel I x u),
        (tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ u₀)
          (TotalSpace.mk' E x u) (v, a)).2)))
  rw [h1, h2]; simp only [ContinuousLinearEquiv.apply_symm_apply, hsymm, F]

private theorem extChartAt_tangent_tangent_canonicalFlip_eq_self [IsManifold I 2 M]
    (w₀ : TangentBundle I.tangent (TangentBundle I M)) :
    extChartAt I.tangent.tangent (canonicalFlip I w₀) = extChartAt I.tangent.tangent w₀ := by rfl

/-- The canonical flip `κ_M` is continuous on `T(TM)`. -/
theorem continuous_canonicalFlip [IsManifold I 2 M] [I.Boundaryless] :
    Continuous (canonicalFlip I (M := M)) := by
  rw [continuous_iff_continuousAt]; intro w₀
  let e := extChartAt I.tangent.tangent w₀
  have hev : canonicalFlip I =ᶠ[𝓝 w₀] fun w ↦ e.symm (swapModelCLM (E := E) (e w)) := by
    filter_upwards [extChartAt_source_mem_nhds (I := I.tangent.tangent) w₀] with w hw
    have hwx := mem_extChartAt_source_proj_proj hw
    have hflip_src : canonicalFlip I w ∈ e.source := by
      rw [extChartAt_source I.tangent.tangent, TangentBundle.mem_chart_source_iff,
        TangentBundle.mem_chart_source_iff, ← extChartAt_source I]; exact hwx
    have hswap : e (canonicalFlip I w) = swapModelCLM (E := E) (e w) :=
      extChartAt_tangent_tangent_canonicalFlip w₀ w hwx
    rw [← hswap, e.left_inv hflip_src]
  refine ContinuousAt.congr ?_ hev.symm
  have hmem_t : swapModelCLM (E := E) (e w₀) ∈ e.target := by
    have h0 : e (canonicalFlip I w₀) = swapModelCLM (E := E) (e w₀) :=
      extChartAt_tangent_tangent_canonicalFlip w₀ w₀ (mem_extChartAt_source w₀.1.1)
    rw [← h0]; exact e.map_source (by
      rw [extChartAt_source I.tangent.tangent, TangentBundle.mem_chart_source_iff,
        TangentBundle.mem_chart_source_iff]; exact mem_chart_source H w₀.1.1)
  exact ContinuousAt.comp (g := e.symm) (f := fun w ↦ swapModelCLM (E := E) (e w))
    ((continuousOn_extChartAt_symm (I := I.tangent.tangent) w₀).continuousAt
      (extChartAt_target_mem_nhds' hmem_t))
    ((swapModelCLM (E := E)).continuous.continuousAt.comp (continuousAt_extChartAt w₀))

/-- `κ_M` is `C^n` for every `n : ℕ∞ω` on any boundaryless `C²` manifold `M`. -/
theorem contMDiff_canonicalFlip_of_isManifold_two [IsManifold I 2 M] [I.Boundaryless] (n : ℕ∞ω) :
    ContMDiff I.tangent.tangent I.tangent.tangent n (canonicalFlip I (M := M)) := by
  intro w₀; rw [contMDiffAt_iff]
  refine ⟨(continuous_canonicalFlip (I := I)).continuousAt, ?_⟩
  let e := extChartAt I.tangent.tangent w₀
  have hwritten : writtenInExtChartAt I.tangent.tangent I.tangent.tangent w₀ (canonicalFlip I) =ᶠ[
      𝓝[range I.tangent.tangent] (e w₀)] swapModelCLM (E := E) := by
    rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ]
    filter_upwards [extChartAt_target_mem_nhds w₀] with p hp
    simp only [writtenInExtChartAt, Function.comp_apply,
      extChartAt_tangent_tangent_canonicalFlip_eq_self]
    change e (canonicalFlip I (e.symm p)) = swapModelCLM (E := E) p
    rw [extChartAt_tangent_tangent_canonicalFlip w₀ (e.symm p)
      (mem_extChartAt_source_proj_proj (e.map_target hp)), e.right_inv hp]; rfl
  exact (swapModelCLM (E := E)).contDiff.contDiffWithinAt.congr_of_eventuallyEq hwritten
    (hwritten.self_of_nhdsWithin (by rw [ModelWithCorners.range_eq_univ]; exact mem_univ _))

/-- Smoothness (`C^∞`) of the canonical flip `κ_M : T(TM) → T(TM)`. -/
theorem contMDiff_canonicalFlip (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless] :
    ContMDiff I.tangent.tangent I.tangent.tangent ∞ (canonicalFlip I (M := M)) :=
  contMDiff_canonicalFlip_of_isManifold_two ∞

/-- The canonical flip `κ_M` packaged as an involutive smooth diffeomorphism of `T(TM)`. -/
def canonicalFlipDiffeomorph (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless] :
    Diffeomorph I.tangent.tangent I.tangent.tangent
      (TangentBundle I.tangent (TangentBundle I M))
      (TangentBundle I.tangent (TangentBundle I M)) ∞ where
  toFun := canonicalFlip I; invFun := canonicalFlip I
  left_inv := canonicalFlip_involutive I; right_inv := canonicalFlip_involutive I
  contMDiff_toFun := contMDiff_canonicalFlip I; contMDiff_invFun := contMDiff_canonicalFlip I

@[simp] theorem canonicalFlipDiffeomorph_apply (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [I.Boundaryless] (w : TangentBundle I.tangent (TangentBundle I M)) :
    canonicalFlipDiffeomorph I w = canonicalFlip I w := by rfl
@[simp] theorem canonicalFlipDiffeomorph_symm (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [I.Boundaryless] :
    (canonicalFlipDiffeomorph I (M := M)).symm = canonicalFlipDiffeomorph I := by rfl
theorem canonicalFlipDiffeomorph_symm_apply (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [I.Boundaryless] (w : TangentBundle I.tangent (TangentBundle I M)) :
    (canonicalFlipDiffeomorph I).symm w = canonicalFlip I w := by rfl

section TwoManifolds

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Naturality of `verticalLift` under `T(Tf)` whenever `T f` is differentiable at `⟨x, e⟩`. -/
theorem tangentMap_tangentMap_verticalLift_of_mdifferentiableAt (I : ModelWithCorners ℝ E H)
    [IsManifold I 1 M] [IsManifold J 1 N] {f : M → N} {x : M} (e v : TangentSpace I x)
    (hTf : MDifferentiableAt I.tangent J.tangent (tangentMap I J f) ⟨x, e⟩) :
    tangentMap I.tangent J.tangent (tangentMap I J f) (verticalLift I e v) =
      verticalLift J (mfderiv I J f x e) (mfderiv I J f x v) := by
  rw [← tangentMap_add_smul_zero_eq_verticalLift I e v,
    ← tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (I' := I.tangent) (I'' := J.tangent)
      (g := tangentMap I J f) (f := fun t : ℝ ↦ TotalSpace.mk' E x (e + t • v)) _
      (by simpa using hTf) (hasMFDerivAt_verticalLift I e v).mdifferentiableAt]
  have hcurve : (tangentMap I J f ∘ fun t : ℝ ↦ TotalSpace.mk' E x (e + t • v)) =
      fun t : ℝ ↦ TotalSpace.mk' E' (f x) (mfderiv I J f x e + t • mfderiv I J f x v) := by
    funext t; simp [tangentMap, TotalSpace.mk', map_add, map_smul]
  rw [hcurve, tangentMap_add_smul_zero_eq_verticalLift]

/-- Naturality of `verticalLift` under `T(Tf)` for a `C²` map `f : M → N`. -/
theorem tangentMap_tangentMap_verticalLift (I : ModelWithCorners ℝ E H)
    [IsManifold I 1 M] [IsManifold J 1 N] {f : M → N} {x : M} (e v : TangentSpace I x)
    (hf : ContMDiffAt I J 2 f x) :
    tangentMap I.tangent J.tangent (tangentMap I J f) (verticalLift I e v) =
      verticalLift J (mfderiv I J f x e) (mfderiv I J f x v) :=
  tangentMap_tangentMap_verticalLift_of_mdifferentiableAt I e v
    ((hf.contMDiffAt_tangentMap (m := 1) (X := ⟨x, e⟩) le_rfl).mdifferentiableAt one_ne_zero)

private theorem extChartAt_tangent_symm_apply [IsManifold I 1 M]
    (z : TangentBundle I M) {p : E × E} (hp : p.1 ∈ (extChartAt I z.1).target) :
    (extChartAt I.tangent z).symm p =
      ⟨(extChartAt I z.1).symm p.1,
        (trivializationAt E (TangentSpace I) z.1).symmL ℝ ((extChartAt I z.1).symm p.1) p.2⟩ := by
  let y := (extChartAt I z.1).symm p.1
  have hy_c : y ∈ (chartAt H z.1).source := by
    rw [← extChartAt_source I]; exact (extChartAt I z.1).map_target hp
  let w : TangentBundle I M := ⟨y, (trivializationAt E (TangentSpace I) z.1).symmL ℝ y p.2⟩
  have hew : extChartAt I.tangent z w = p := by
    refine Prod.ext ((extChartAt I z.1).right_inv hp) ?_
    rw [TauCeti.Manifold.extChartAt_totalSpace_apply_snd,
      ← (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt_apply_of_mem (R := ℝ) hy_c]
    exact (trivializationAt E (TangentSpace I) z.1).continuousLinearMapAt_symmL hy_c p.2
  exact (congrArg (extChartAt I.tangent z).symm hew.symm).trans ((extChartAt I.tangent z).left_inv
    (by rw [extChartAt_source I.tangent, TangentBundle.mem_chart_source_iff]; exact hy_c))

/-- Explicit preferred-chart formula for `T(Tf)(w)` of a `C²` map `f : M → N` on a boundaryless
domain manifold `M`. -/
theorem tangentMap_tangentMap_apply [IsManifold I 2 M] [IsManifold J 2 N] [I.Boundaryless]
    {f : M → N} (w : TangentBundle I.tangent (TangentBundle I M))
    (hf : ContMDiffAt I J 2 f w.1.1) :
    tangentMap I.tangent J.tangent (tangentMap I J f) w =
      ⟨⟨f w.1.1, mfderiv I J f w.1.1 w.1.2⟩,
        (tangentSpaceCastModel J (f w.1.1)
            (mfderiv I J f w.1.1 ((tangentSpaceCastModel I w.1.1).symm w.2.1)),
          fderiv ℝ (fderiv ℝ (writtenInExtChartAt I J w.1.1 f))
            (extChartAt I w.1.1 w.1.1) w.2.1 (tangentSpaceCastModel I w.1.1 w.1.2) +
          tangentSpaceCastModel J (f w.1.1)
            (mfderiv I J f w.1.1 ((tangentSpaceCastModel I w.1.1).symm w.2.2)))⟩ := by
  rcases w with ⟨⟨x, u⟩, ⟨v, a⟩⟩
  let z : TangentBundle I M := ⟨x, u⟩
  let F : E → E' := writtenInExtChartAt I J x f; let q₀ : E := extChartAt I x x
  have hF_c2 : ContDiffAt ℝ 2 F q₀ := by
    have h := (contMDiffAt_iff.mp hf).2
    rwa [ModelWithCorners.range_eq_univ I, contDiffWithinAt_univ] at h
  have hTf_mdiff := (hf.contMDiffAt_tangentMap (m := 1) (X := z) le_rfl).mdifferentiableAt
    one_ne_zero
  have hf_mdiff : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  have hopen_q : {q : E | q ∈ (extChartAt I x).target ∧
      f ((extChartAt I x).symm q) ∈ (extChartAt J (f x)).source ∧
      MDifferentiableAt I J f ((extChartAt I x).symm q)} ∈ 𝓝 q₀ := by
    have h1 := extChartAt_target_mem_nhds (I := I) x
    have hsc := (continuousOn_extChartAt_symm (I := I) x).continuousAt h1
    have hq0 : (extChartAt I x).symm q₀ = x := extChartAt_to_inv x
    exact Filter.inter_mem h1 (Filter.inter_mem
      (hsc.preimage_mem_nhds (by
        rw [hq0]; exact hf.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := J) (f x))))
      (hsc.preimage_mem_nhds (by
        rw [hq0]; exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf).mono
          fun y hy ↦ hy.mdifferentiableAt (by norm_num))))
  have hp0 : extChartAt I.tangent z z = (q₀, tangentSpaceCastModel I x u) :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x))
  have hwritten : writtenInExtChartAt I.tangent J.tangent z (tangentMap I J f) =ᶠ[
      𝓝 (extChartAt I.tangent z z)] fun p : E × E ↦ (F p.1, fderiv ℝ F p.1 p.2) := by
    rw [hp0]
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hopen_q] with p hp
    rcases hp with ⟨hq_t, hfy_s, hfy_d⟩
    let y := (extChartAt I x).symm p.1
    have hy_c : y ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]; exact (extChartAt I x).map_target hq_t
    have hfy_c : f y ∈ (chartAt H' (f x)).source := by rwa [← extChartAt_source J]
    have hsymm_eq := extChartAt_tangent_symm_apply z hq_t
    have hF_deriv : fderiv ℝ F p.1 p.2 =
        (trivializationAt E' (TangentSpace J) (f x)).continuousLinearMapAt ℝ (f y)
          (mfderiv I J f y ((trivializationAt E (TangentSpace I) x).symmL ℝ y p.2)) := by
      have h2 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm p.1 := by
        have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hq_t
        rwa [ModelWithCorners.range_eq_univ I, mdifferentiableWithinAt_univ] at h
      have hcomp := (((mdifferentiableAt_extChartAt hfy_c).hasMFDerivAt.comp y
        hfy_d.hasMFDerivAt).comp p.1 h2.hasMFDerivAt).mfderiv
      have hs := TangentBundle.symmL_trivializationAt (I := I) hy_c
      rw [(extChartAt I x).right_inv hq_t, ModelWithCorners.range_eq_univ I,
        mfderivWithin_univ] at hs
      have hmf := congrArg (fun L : TangentSpace 𝓘(ℝ, E) p.1 →L[ℝ] TangentSpace 𝓘(ℝ, E') (F p.1) ↦
          L ((NormedSpace.fromTangentSpace p.1).symm p.2))
        ((mfderiv_eq_fderiv (𝕜 := ℝ) (f := F) (x := p.1)).symm.trans hcomp)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] at hmf
      have hsymm_app : (trivializationAt E (TangentSpace I) x).symmL ℝ y p.2 =
          mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm p.1 p.2 :=
        congrArg (fun L : E →L[ℝ] TangentSpace I y ↦ L p.2) hs
      have htriv_app := congrArg (fun L : TangentSpace J (f y) →L[ℝ] E' ↦
        L (mfderiv I J f y ((trivializationAt E (TangentSpace I) x).symmL ℝ y p.2)))
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := J) hfy_c)
      exact hmf.trans (by
        change mfderiv J 𝓘(ℝ, E') (extChartAt J (f x)) (f y)
          (mfderiv I J f y (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm p.1 p.2)) = _
        rw [← hsymm_app]; exact htriv_app.symm)
    refine Prod.ext (by simp only [writtenInExtChartAt, Function.comp_apply]; rw [hsymm_eq]; rfl) ?_
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [hsymm_eq, TauCeti.Manifold.extChartAt_totalSpace_apply_snd]
    change (trivializationAt E' (TangentSpace J) (f x)
      ⟨f y, mfderiv I J f y ((trivializationAt E (TangentSpace I) x).symmL ℝ y p.2)⟩).2 = _
    rw [← (trivializationAt E' (TangentSpace J) (f x)).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hfy_c, hF_deriv]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  apply (tangentSpaceCastModel J.tangent (tangentMap I J f z)).injective
  have hcast : tangentSpaceCastModel J.tangent (tangentMap I J f z)
      (mfderiv I.tangent J.tangent (tangentMap I J f) z
        ((tangentSpaceCastModel I.tangent z).symm (v, a))) =
      fderivWithin ℝ (writtenInExtChartAt I.tangent J.tangent z (tangentMap I J f))
        (range I.tangent) (extChartAt I.tangent z z) (v, a) := by
    rw [hTf_mdiff.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  change tangentSpaceCastModel J.tangent (tangentMap I J f z)
      (mfderiv I.tangent J.tangent (tangentMap I J f) z
        ((tangentSpaceCastModel I.tangent z).symm (v, a))) = _
  rw [hcast, ModelWithCorners.range_eq_univ I.tangent, fderivWithin_univ,
    hwritten.fderiv_eq, hp0, ← fderivWithin_univ, ← univ_prod_univ,
    TauCeti.fderivWithin_prodMk_fst_clm_apply_snd
      (hF_c2.differentiableAt (by norm_num)).differentiableWithinAt
      ((hF_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).differentiableWithinAt
      uniqueDiffWithinAt_univ, fderivWithin_univ, fderivWithin_univ]
  have hmf : ∀ w' : E, fderiv ℝ F q₀ w' =
      tangentSpaceCastModel J (f x) (mfderiv I J f x ((tangentSpaceCastModel I x).symm w')) := by
    intro w'; rw [hf_mdiff.mfderiv, ModelWithCorners.range_eq_univ I, fderivWithin_univ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [hmf v, hmf a]; rfl

/-- Naturality of the canonical flip: `T(Tf) ∘ κ_M = κ_N ∘ T(Tf)` at any `C²` point of `f`. -/
theorem tangentMap_tangentMap_comp_canonicalFlip [IsManifold I 2 M] [IsManifold J 2 N]
    [I.Boundaryless] {f : M → N} (w : TangentBundle I.tangent (TangentBundle I M))
    (hf : ContMDiffAt I J 2 f w.1.1) :
    tangentMap I.tangent J.tangent (tangentMap I J f) (canonicalFlip I w) =
      canonicalFlip J (tangentMap I.tangent J.tangent (tangentMap I J f) w) := by
  rcases w with ⟨⟨x, u⟩, ⟨v, a⟩⟩
  have hF_c2 : ContDiffAt ℝ 2 (writtenInExtChartAt I J x f) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.mp hf).2
    rwa [ModelWithCorners.range_eq_univ I, contDiffWithinAt_univ] at h
  have hsymm := hF_c2.isSymmSndFDerivAt (by simp) (tangentSpaceCastModel I x u) v
  rw [tangentMap_tangentMap_apply (canonicalFlip I ⟨⟨x, u⟩, (v, a)⟩) hf,
    tangentMap_tangentMap_apply ⟨⟨x, u⟩, (v, a)⟩ hf]
  dsimp only [canonicalFlip_proj_proj, canonicalFlip_proj_snd,
    canonicalFlip_snd_fst, canonicalFlip_snd_snd]
  refine TotalSpace.ext (TotalSpace.ext rfl (heq_of_eq (by
    change mfderiv I J f x ((tangentSpaceCastModel I x).symm v) =
      (tangentSpaceCastModel J (f x)).symm (tangentSpaceCastModel J (f x) _)
    simp))) (heq_of_eq <| Prod.ext (by
    change tangentSpaceCastModel J (f x) (mfderiv I J f x
      ((tangentSpaceCastModel I x).symm (tangentSpaceCastModel I x u))) = _
    simp) ?_)
  change fderiv ℝ (fderiv ℝ (writtenInExtChartAt I J x f)) (extChartAt I x x)
      (tangentSpaceCastModel I x u)
      (tangentSpaceCastModel I x ((tangentSpaceCastModel I x).symm v)) +
    tangentSpaceCastModel J (f x) (mfderiv I J f x ((tangentSpaceCastModel I x).symm a)) =
    fderiv ℝ (fderiv ℝ (writtenInExtChartAt I J x f)) (extChartAt I x x)
      v (tangentSpaceCastModel I x u) +
    tangentSpaceCastModel J (f x) (mfderiv I J f x ((tangentSpaceCastModel I x).symm a))
  rw [ContinuousLinearEquiv.apply_symm_apply, hsymm]

/-- Global naturality of `κ_M` for a smooth map `f : M → N`. -/
theorem tangentMap_tangentMap_comp_canonicalFlip_of_contMDiff
    [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless]
    {f : M → N} (hf : ContMDiff I J ∞ f) (w : TangentBundle I.tangent (TangentBundle I M)) :
    tangentMap I.tangent J.tangent (tangentMap I J f) (canonicalFlip I w) =
      canonicalFlip J (tangentMap I.tangent J.tangent (tangentMap I J f) w) :=
  tangentMap_tangentMap_comp_canonicalFlip w ((hf w.1.1).of_le (by simp))

end TwoManifolds

/-! ### Section 4: Proposition 4.1 (`\label{prop:1}`, `main.tex` L400–416) -/

variable [IsManifold I 1 M]

/-- Preferred-chart formula for the tangent map `T X` of a differentiable vector field `X`
evaluated on a tangent vector `v ∈ T_x M`. -/
theorem tangentMap_vectorField_apply (X : (y : M) → TangentSpace I y) {x : M}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    tangentMap I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) ⟨x, v⟩ =
      ⟨⟨x, X x⟩,
        (tangentSpaceCastModel I x v,
          fderivWithin ℝ (fun z ↦ (trivializationAt E (TangentSpace I) x
              ⟨(extChartAt I x).symm z, X ((extChartAt I x).symm z)⟩).2)
            (range I) (extChartAt I x x) (tangentSpaceCastModel I x v))⟩ := by
  let s : M → TangentBundle I M := fun y ↦ ⟨y, X y⟩
  let Xloc : E → E := fun z ↦ (trivializationAt E (TangentSpace I) x
    ⟨(extChartAt I x).symm z, X ((extChartAt I x).symm z)⟩).2
  have hwritten : writtenInExtChartAt I I.tangent x s =ᶠ[𝓝[range I] (extChartAt I x x)]
      fun z ↦ (z, Xloc z) :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin (I := I) x) fun _ hz ↦
      Prod.ext ((extChartAt I x).right_inv hz)
        (TauCeti.Manifold.extChartAt_totalSpace_apply_snd ⟨x, X x⟩ _)
  have hXloc_diff : DifferentiableWithinAt ℝ Xloc (range I) (extChartAt I x x) :=
    ((mdifferentiableAt_iff _ x).mp ((mdifferentiableAt_section (IB := I) X (b₀ := x)).mp hX)).2
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  apply (tangentSpaceCastModel I.tangent (s x)).injective
  have hcast : tangentSpaceCastModel I.tangent (s x) (mfderiv I I.tangent s x v) =
      fderivWithin ℝ (writtenInExtChartAt I I.tangent x s) (range I) (extChartAt I x x)
        (tangentSpaceCastModel I x v) := by
    rw [hX.mfderiv]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]; rfl
  have huniq : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hprod := differentiableWithinAt_id.fderivWithin_prodMk hXloc_diff huniq
  change fderivWithin ℝ (fun z ↦ (z, Xloc z)) (range I) (extChartAt I x x) = _ at hprod
  change tangentSpaceCastModel I.tangent (s x) (mfderiv I I.tangent s x v) =
    (tangentSpaceCastModel I x v,
      fderivWithin ℝ Xloc (range I) (extChartAt I x x) (tangentSpaceCastModel I x v))
  rw [hcast, hwritten.fderivWithin_eq (hwritten.self_of_nhdsWithin (mem_range_self _)), hprod,
    ContinuousLinearMap.prod_apply, fderivWithin_id huniq, ContinuousLinearMap.id_apply]

/-- Local trivialization formula for `VectorField.mlieBracket I Y X x`. -/
theorem mlieBracket_eq_fderivWithin_trivializationAt
    (Y X : (y : M) → TangentSpace I y) (x : M) :
    tangentSpaceCastModel I x (VectorField.mlieBracket I Y X x) =
      fderivWithin ℝ (fun z ↦ (trivializationAt E (TangentSpace I) x
          ⟨(extChartAt I x).symm z, X ((extChartAt I x).symm z)⟩).2)
        (range I) (extChartAt I x x) (tangentSpaceCastModel I x (Y x)) -
      fderivWithin ℝ (fun z ↦ (trivializationAt E (TangentSpace I) x
          ⟨(extChartAt I x).symm z, Y ((extChartAt I x).symm z)⟩).2)
        (range I) (extChartAt I x x) (tangentSpaceCastModel I x (X x)) := by
  let X' : E → E := fun z ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) z
    (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm X (range I) z)
  let Y' : E → E := fun z ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) z
    (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Y (range I) z)
  let Xloc : E → E := fun z ↦ (trivializationAt E (TangentSpace I) x
    ⟨(extChartAt I x).symm z, X ((extChartAt I x).symm z)⟩).2
  let Yloc : E → E := fun z ↦ (trivializationAt E (TangentSpace I) x
    ⟨(extChartAt I x).symm z, Y ((extChartAt I x).symm z)⟩).2
  have hpull : ∀ (W : (y : M) → TangentSpace I y) {z : E}, z ∈ (extChartAt I x).target →
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm W (range I) z) =
        (trivializationAt E (TangentSpace I) x
          ⟨(extChartAt I x).symm z, W ((extChartAt I x).symm z)⟩).2 := by
    intro W z hz
    let y := (extChartAt I x).symm z
    have hy_s : y ∈ (extChartAt I x).source := (extChartAt I x).map_target hz
    have hy_c : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
    have hinv : (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) z).inverse =
        mfderiv I 𝓘(ℝ, E) (extChartAt I x) y := by
      have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) hy_s
      have h2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hy_s
      rw [(extChartAt I x).right_inv hz] at h1 h2; exact ContinuousLinearMap.inverse_eq h2 h1
    rw [VectorField.mpullbackWithin_apply, hinv]
    exact ((congrArg (fun L : TangentSpace I y →L[ℝ] E ↦ L (W y))
      (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I) hy_c)).symm).trans
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hy_c (W y))
  have hXeq : X' =ᶠ[𝓝[range I] (extChartAt I x x)] Xloc :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin (I := I) x) fun _ hz ↦ hpull X hz
  have hYeq : Y' =ᶠ[𝓝[range I] (extChartAt I x x)] Yloc :=
    Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin (I := I) x) fun _ hz ↦ hpull Y hz
  have hval0 : ∀ W : (y : M) → TangentSpace I y,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I x x)
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm W (range I)
          (extChartAt I x x)) = tangentSpaceCastModel I x (W x) := by
    intro W; rw [hpull W (mem_extChartAt_target x)]
    have h1 : (trivializationAt E (TangentSpace I) x
        ⟨(extChartAt I x).symm (extChartAt I x x),
          W ((extChartAt I x).symm (extChartAt I x x))⟩).2 =
        (trivializationAt E (TangentSpace I) x ⟨x, W x⟩).2 := by rw [extChartAt_to_inv x]
    rw [h1, ← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x),
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
  have hX0 : X' (extChartAt I x x) = tangentSpaceCastModel I x (X x) := hval0 X
  have hY0 : Y' (extChartAt I x x) = tangentSpaceCastModel I x (Y x) := hval0 Y
  have hbra : tangentSpaceCastModel I x (VectorField.mlieBracket I Y X x) =
      fderivWithin ℝ X' (range I) (extChartAt I x x) (Y' (extChartAt I x x)) -
        fderivWithin ℝ Y' (range I) (extChartAt I x x) (X' (extChartAt I x x)) := by
    have h1 : VectorField.mlieBracket I Y X x =
        (trivializationAt E (TangentSpace I) x).symmL ℝ x
          (VectorField.lieBracketWithin ℝ Y' X' (range I) (extChartAt I x x)) := by
      rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply,
        TauCeti.Manifold.inverse_mfderiv_extChartAt x (mem_extChartAt_source x)]
      simp only [preimage_univ, univ_inter]; rfl
    rw [h1]; exact congrArg (tangentSpaceCastModel I x)
      (TauCeti.Manifold.symmL_trivializationAt_self x _)
  rw [hbra, hX0, hY0,
    hXeq.fderivWithin_eq (hXeq.self_of_nhdsWithin (mem_range_self _)),
    hYeq.fderivWithin_eq (hYeq.self_of_nhdsWithin (mem_range_self _))]

/-- The base point in `TM` of `κ_M(T Y(X x))` is `⟨x, X x⟩`, matching `T X(Y x)`. -/
theorem tauTM_canonicalFlip_tangentMap_vectorField
    (X Y : (y : M) → TangentSpace I y) {x : M}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) x) :
    tauTM I (canonicalFlip I
      (tangentMap I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) ⟨x, X x⟩)) =
      ⟨x, X x⟩ := by
  rw [tangentMap_vectorField_apply Y hY (X x)]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change (tangentSpaceCastModel I x).symm (tangentSpaceCastModel I x (X x)) = X x; simp

/-- **Proposition 4.1 (`\label{prop:1}`, `main.tex` L400–416)**:
`T X(Y x) - κ_M(T Y(X x)) = [Y, X]^V_{X x}` in the primary fiber over `⟨x, X x⟩`. -/
theorem prop_canonicalFlip_mlieBracket
    (X Y : (y : M) → TangentSpace I y) {x : M}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) x) :
    primSub I
        (tangentMap I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) ⟨x, Y x⟩)
        (canonicalFlip I (tangentMap I I.tangent
          (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) ⟨x, X x⟩))
        (by rw [tauTM_canonicalFlip_tangentMap_vectorField X Y hY]; rfl) =
      verticalLift I (X x) (VectorField.mlieBracket I Y X x) := by
  refine TotalSpace.ext rfl (heq_of_eq <| Prod.ext ?_ ?_)
  · rw [primSub_snd, tangentMap_vectorField_apply X hX (Y x),
      tangentMap_vectorField_apply Y hY (X x)]; simp
  · rw [primSub_snd, tangentMap_vectorField_apply X hX (Y x),
      tangentMap_vectorField_apply Y hY (X x),
      verticalLift_snd, mlieBracket_eq_fderivWithin_trivializationAt Y X x]; simp

/-- Fiber-coordinate version of Proposition 4.1 in `E × E`. -/
theorem prop_canonicalFlip_mlieBracket_snd
    (X Y : (y : M) → TangentSpace I y) {x : M}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) x) :
    tangentSpaceCastModel I.tangent _
        (tangentMap I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) ⟨x, Y x⟩).2 -
      tangentSpaceCastModel I.tangent _
        (canonicalFlip I (tangentMap I I.tangent
          (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) ⟨x, X x⟩)).2 =
      tangentSpaceCastModel I.tangent _
        (verticalLift I (X x) (VectorField.mlieBracket I Y X x)).2 := by
  rw [tangentMap_vectorField_apply X hX (Y x), tangentMap_vectorField_apply Y hY (X x)]
  refine Prod.ext (by
    change tangentSpaceCastModel I x (Y x) - tangentSpaceCastModel I x (Y x) = 0; simp) ?_
  exact (mlieBracket_eq_fderivWithin_trivializationAt Y X x).symm

/-- **Proposition 4.1, rearranged `coreAdd` form (`main.tex` L444)**:
`κ_M(T Y(X x)) = T X(Y x) + [X, Y]^V_{X x}`. -/
theorem canonicalFlip_tangentMap_vectorField_eq_coreAdd
    (X Y : (y : M) → TangentSpace I y) {x : M}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) x) :
    canonicalFlip I (tangentMap I I.tangent
        (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) ⟨x, X x⟩) =
      coreAdd I (tangentMap I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) ⟨x, Y x⟩)
        (VectorField.mlieBracket I X Y x) := by
  rw [tangentMap_vectorField_apply X hX (Y x), tangentMap_vectorField_apply Y hY (X x)]
  refine TotalSpace.ext (TotalSpace.ext rfl (heq_of_eq (by
    change (tangentSpaceCastModel I x).symm (tangentSpaceCastModel I x (X x)) = X x; simp)))
    (heq_of_eq <| Prod.ext rfl ?_)
  dsimp only [canonicalFlip, coreAdd]
  rw [mlieBracket_eq_fderivWithin_trivializationAt X Y x]; abel

end SmoothnessAndProp4_1

end ManifoldCommon

end Papers.arxiv_2401_01700

end
