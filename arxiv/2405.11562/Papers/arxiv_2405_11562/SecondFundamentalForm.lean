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

public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import Papers.arxiv_2405_11562.StructureEquations

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Second Fundamental Form, Gauss/Weingarten Formulas, and Gauss Curvature Equation

Formalization (in Lean under standard Lean axioms) of the scalar second fundamental form `S`, shape
operator, Gauss and Weingarten formulas (`\label{toinen-perus}`, `\label{wein}`), adapted frame
coefficients `t_{ij}`, `α_j`, `γ_j` (`\label{merk}`), adjugate tensor `S_adj`, Lie bracket
`[b_z^1, b_z^2]`, bridge to `CodimOneGauss` outward-normal conventions, pullback of tangential
connection forms, and the curved-ambient Gauss curvature equation (`\label{kaarevuudet}`), from
Sections 2.1 and 5 of Jukka Tuomela, *"On the restriction of various Laplace operators on
submanifolds"* (`arXiv:2405.11562`).

## Main declarations

- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.secondFundForm`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.shapeOp`: scalar second fundamental form
  `S(u, v) = ⟪II_f(u, v), b^3⟫` and shape operator.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.ambientCov_eq_mfderiv_add_secondFundForm`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.weingarten_eq_neg_mfderiv_shapeOp`: Gauss
  (`\label{toinen-perus}`) and Weingarten (`\label{wein}`) equations.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.t₁₁`, `t₁₂`, `t₂₁`, `t₂₂`, `alpha`,
  `gamma`, `meanCurvature`, `extrinsicGaussianCurvature`, `secondFundFormAdj`: frame coefficients
  and curvature invariants.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.mlieBracket_bz0_bz1`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.mpullback_omega_castSucc`: bracket of the
  intrinsic frame and pullback of tangential connection `1`-forms.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.`
  `gaussianCurvature_eq_curvatureForm_add_extrinsic`, `gaussianCurvature_eq_extrinsic_of_flat`:
  curved-ambient and flat-ambient Gauss equations (`\label{kaarevuudet}`).

## Source correspondence

- `laplace.tex`, Section 2.1 (`\label{toinen-perus}`,
  `\label{wein}`, `\label{merk}`, `\label{kaarevuudet}`) and Section 5 (`w = [b_z^1, b_z^2]`).

## Formalization notes

- Section 2.1 (`laplace.tex`, line 201, `\label{kaarevuudet}`): writes `κ = t₁₁ t₂₂ - t₁₂²` for
  the Gaussian curvature `κ` defined earlier as `Ω^z_{12}(b_z^1, b_z^2) = κ`. When the ambient
  `3`-manifold `M₀` is curved, the Gauss equation gives `κ = Ω₁₂(b^1, b^2) + (t₁₁ t₂₂ - t₁₂²)`
  (witnessed by `S² ↪ S² × ℝ` in `NormalAndCodazzi`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn

section SecondFundFormCore

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- The scalar second fundamental form `S(u, v) = ⟪II_f(u, v), b^3(f x)⟫` along `f`. -/
def secondFundForm (x : M) (u v : TangentSpace I x) : ℝ :=
  inner ℝ (manifoldSecondFundamentalForm I I₀ f x u v) (F.b 2 (f x))

theorem secondFundForm_def (x : M) (u v : TangentSpace I x) :
    F.secondFundForm x u v =
      inner ℝ (manifoldSecondFundamentalForm I I₀ f x u v) (F.b 2 (f x)) := (rfl)

/-- Bridge to `CodimOneGauss`: Tuomela's inward-style sign is minus the outward-normal scalar
second fundamental form `A_{b^3}` from `PaperLib.Geometry.Riemannian.CodimOneGauss`. -/
theorem secondFundForm_eq_neg_scalarSecondFundamentalForm (x : M) (u v : TangentSpace I x) :
    F.secondFundForm x u v =
      -scalarSecondFundamentalForm I I₀ f x (F.b 2 (f x)) u v := by
  rw [secondFundForm_def, scalarSecondFundamentalForm_def, neg_neg]

/-- Bridge to `CodimOneGauss` with `-b^3`: `S(u, v) = A_{-b^3}(u, v)`. -/
theorem secondFundForm_eq_scalarSecondFundamentalForm_neg (x : M) (u v : TangentSpace I x) :
    F.secondFundForm x u v =
      scalarSecondFundamentalForm I I₀ f x (-F.b 2 (f x)) u v := by
  rw [scalarSecondFundamentalForm_neg_normal, F.secondFundForm_eq_neg_scalarSecondFundamentalForm]

/-- The vector-valued second fundamental form is `S(u, v) b^3` on `U`. -/
theorem manifoldSecondFundamentalForm_eq_secondFundForm_smul_b2 {x : M} (hx : x ∈ U)
    (u v : TangentSpace I x) :
    manifoldSecondFundamentalForm I I₀ f x u v = F.secondFundForm x u v • F.b 2 (f x) := by
  have hmem := manifoldSecondFundamentalForm_mem_orthogonal (I_M := I) (I_N := I₀) f x u v
  have hproj := Submodule.starProjection_eq_self_iff.mpr hmem
  rw [← hproj, F.starProjection_normal_eq hx, real_inner_comm]
  rfl

section SymmetryAndBilinear

variable [I.Boundaryless] [T2Space M]

theorem secondFundForm_symm {x : M} (hf : ContMDiffAt I I₀ 2 f x) (u v : TangentSpace I x) :
    F.secondFundForm x u v = F.secondFundForm x v u := by
  simp only [secondFundForm, manifoldSecondFundamentalForm_symm hf u v]

/-- The scalar second fundamental form packaged as a bilinear map on `T_x M`. -/
def secondFundFormBilin {x : M} (hf : ContMDiffAt I I₀ 2 f x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ F.secondFundForm x u v
      map_add' := fun v₁ v₂ ↦ by
        simp [secondFundForm, manifoldSecondFundamentalForm_add_right hf, inner_add_left]
      map_smul' := fun c v ↦ by
        simp [secondFundForm, manifoldSecondFundamentalForm_smul_right hf, real_inner_smul_left] }
  map_add' u₁ u₂ := by
    ext v
    simp [secondFundForm, manifoldSecondFundamentalForm_add_left hf, inner_add_left]
  map_smul' c u := by
    ext v
    simp [secondFundForm, manifoldSecondFundamentalForm_smul_left hf, real_inner_smul_left]

@[simp]
theorem secondFundFormBilin_apply {x : M} (hf : ContMDiffAt I I₀ 2 f x)
    (u v : TangentSpace I x) :
    F.secondFundFormBilin hf u v = F.secondFundForm x u v := (rfl)

/-- **Gauss formula along an intrinsic vector field** (`\label{toinen-perus}`):
`D^f_u(df(V)) = df(∇_u V) + S(u, V_x) b^3(f x)`. -/
theorem ambientCovDerivAlong_eq_mfderiv_add_secondFundForm {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {V : Π y : M, TangentSpace I y}
    (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    ambientCovDerivAlong I I₀ f V x u =
      mfderiv I I₀ f x (leviCivitaConnection I M V x u) +
        F.secondFundForm x u (V x) • F.b 2 (f x) := by
  rw [ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm (hf.of_le (by simp)) hV u,
    F.manifoldSecondFundamentalForm_eq_secondFundForm_smul_b2 hx]

/-- The shape operator `S : T_x M →ₗ[ℝ] T_x M` defined by
`S(u) = S(u, b_z^1) b_z^1 + S(u, b_z^2) b_z^2`. -/
def shapeOp {x : M} (hf : ContMDiffAt I I₀ 2 f x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := F.secondFundForm x u (F.bz 0 x) • F.bz 0 x +
    F.secondFundForm x u (F.bz 1 x) • F.bz 1 x
  map_add' u₁ u₂ := by
    have h0 := (F.secondFundFormBilin hf).map_add u₁ u₂
    have h00 := congrArg (fun φ ↦ φ (F.bz 0 x)) h0
    have h01 := congrArg (fun φ ↦ φ (F.bz 1 x)) h0
    simp only [secondFundFormBilin_apply, LinearMap.add_apply] at h00 h01
    rw [h00, h01]
    module
  map_smul' c u := by
    have h0 := (F.secondFundFormBilin hf).map_smul c u
    have h00 := congrArg (fun φ ↦ φ (F.bz 0 x)) h0
    have h01 := congrArg (fun φ ↦ φ (F.bz 1 x)) h0
    simp only [secondFundFormBilin_apply, LinearMap.smul_apply, smul_eq_mul] at h00 h01
    rw [h00, h01]
    simp only [RingHom.id_apply]
    module

@[simp]
theorem shapeOp_apply {x : M} (hf : ContMDiffAt I I₀ 2 f x) (u : TangentSpace I x) :
    F.shapeOp hf u = F.secondFundForm x u (F.bz 0 x) • F.bz 0 x +
      F.secondFundForm x u (F.bz 1 x) • F.bz 1 x := (rfl)

theorem inner_shapeOp {x : M} (hx : x ∈ U) (hf : ContMDiffAt I I₀ 2 f x)
    (u v : TangentSpace I x) :
    inner ℝ (F.shapeOp hf u) v = F.secondFundForm x u v := by
  have hv := F.bz_repr hx v
  rw [Fin.sum_univ_two] at hv
  rw [F.shapeOp_apply]
  conv_rhs => rw [hv]
  have h00 : F.secondFundForm x u (inner ℝ (F.bz 0 x) v • F.bz 0 x +
      inner ℝ (F.bz 1 x) v • F.bz 1 x) =
      inner ℝ (F.bz 0 x) v * F.secondFundForm x u (F.bz 0 x) +
        inner ℝ (F.bz 1 x) v * F.secondFundForm x u (F.bz 1 x) := by
    change F.secondFundFormBilin hf u _ = _
    simp [map_add, map_smul, smul_eq_mul]
  rw [h00]
  simp only [inner_add_left, real_inner_smul_left]
  ring

theorem shapeOp_selfAdjoint {x : M} (hx : x ∈ U) (hf : ContMDiffAt I I₀ 2 f x)
    (u v : TangentSpace I x) :
    inner ℝ (F.shapeOp hf u) v = inner ℝ u (F.shapeOp hf v) := by
  rw [F.inner_shapeOp hx hf u v, F.secondFundForm_symm hf u v, real_inner_comm,
    F.inner_shapeOp hx hf v u]

/-- **Gauss formula for ambient vector fields tangent along `M`** (`\label{toinen-perus}`): if
`V₀` agrees with `df(V)` along `f` near `x`, then
`\overline{\nabla}_{df(u)} V₀ = df(\nabla_u V) + S(u, V_x) b^3(f x)`. -/
theorem ambientCov_eq_mfderiv_add_secondFundForm {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {V₀ : Π y : M₀, TangentSpace I₀ y}
    (hV₀ : MDiffAt (T% V₀) (f x)) {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (hrel : ∀ᶠ y in 𝓝 x, V₀ (f y) = mfderiv I I₀ f y (V y)) (u : TangentSpace I x) :
    leviCivitaConnection I₀ M₀ V₀ (f x) (mfderiv I I₀ f x u) =
      mfderiv I I₀ f x (leviCivitaConnection I M V x u) +
        F.secondFundForm x u (V x) • F.b 2 (f x) := by
  set γ := maximalGeodesic I M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hfγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₀ (f ∘ γ) 0 :=
    (hf.mdifferentiableAt (by simp) (γ 0)).comp 0 hγ_md
  have hvel : curveVelocity I₀ (f ∘ γ) 0 = mfderiv I I₀ f (γ 0) (curveVelocity I γ 0) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply 0 (hf.mdifferentiableAt (by simp) (γ 0)) hγ_md 1
  have hV₀' : MDiffAt (T% V₀) ((f ∘ γ) 0) := by
    dsimp only [Function.comp_def]
    rwa [hγ0]
  have hpull := alongCurve_pullback (leviCivitaConnection I₀ M₀) (f ∘ γ) V₀
    (hasMFDerivAt_curveVelocity hfγ_md) hV₀'
  have hrel' : ∀ᶠ y in 𝓝 (γ 0), V₀ (f y) = mfderiv I I₀ f y (V y) := by rwa [hγ0]
  have heq : (fun t ↦ V₀ ((f ∘ γ) t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ mfderiv I I₀ f (γ t) (V (γ t)) :=
    hγ_md.continuousAt.tendsto.eventually hrel'
  have hcongr := alongCurve_congr (leviCivitaConnection I₀ M₀) (f ∘ γ) _ heq
  rw [hpull, hvel] at hcongr
  dsimp only [Function.comp_def] at hcongr
  have hamb := alongCurve_mfderiv_comp_eq_ambientCovDerivAlong
    ((hf.contMDiff.of_le (by simp)) (γ 0)) (by rwa [hγ0]) hγ_md
  have hcomp_eq : (leviCivitaConnection I₀ M₀).alongCurve (fun t ↦ f (γ t))
      (fun t ↦ mfderiv I I₀ f (γ t) (V (γ t))) 0 =
      ambientCovDerivAlong I I₀ f V (γ 0) (curveVelocity I γ 0) := hamb
  have hfinal := hcongr.trans hcomp_eq
  have hu_heq : HEq (curveVelocity I γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
    exact hgeo.velocity_heq
  have hcast : ∀ (y : M) (hy : y = x) (u' : TangentSpace I y), HEq u' u →
      leviCivitaConnection I₀ M₀ V₀ (f y) (mfderiv I I₀ f y u') =
        ambientCovDerivAlong I I₀ f V y u' →
      leviCivitaConnection I₀ M₀ V₀ (f x) (mfderiv I I₀ f x u) =
        ambientCovDerivAlong I I₀ f V x u := by
    rintro y rfl u' hu' h
    rcases heq_iff_eq.mp hu' with rfl
    exact h
  rw [hcast (γ 0) hγ0 (curveVelocity I γ 0) hu_heq hfinal]
  exact F.ambientCovDerivAlong_eq_mfderiv_add_secondFundForm hx hf hV u

/-- Gauss formula specialized to the adapted frame members `b^j` (`j = 0, 1`):
`\overline{\nabla}_{df(u)} b^j = df(\nabla_u b_z^j) + S(u, b_z^j) b^3`. -/
theorem ambientCov_b_castSucc_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (j : Fin 2) (u : TangentSpace I x) :
    leviCivitaConnection I₀ M₀ (F.b j.castSucc) (f x) (mfderiv I I₀ f x u) =
      mfderiv I I₀ f x (leviCivitaConnection I M (F.bz j) x u) +
        F.secondFundForm x u (F.bz j x) • F.b 2 (f x) := by
  refine F.ambientCov_eq_mfderiv_add_secondFundForm hx hf
    (F.b_mdifferentiableAt (F.mapsTo hx) j.castSucc) (F.bz_mdifferentiableAt hx j) ?_ u
  filter_upwards [F.isOpen_dom.mem_nhds hx] with y hy
  exact (F.tangent_adapted y hy j).symm

/-- **Weingarten equation** (`\label{wein}`):
`\overline{\nabla}_{df(u)} b^3 = -df(S u)`. -/
theorem weingarten_eq_neg_mfderiv_shapeOp {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (u : TangentSpace I x) :
    leviCivitaConnection I₀ M₀ (F.b 2) (f x) (mfderiv I I₀ f x u) =
      -mfderiv I I₀ f x (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) u) := by
  have hy := F.mapsTo hx
  rw [F.ambientCov_b_eq_sum hy 2 (mfderiv I I₀ f x u), Fin.sum_univ_three]
  have h22 : F.omega 2 2 (f x) ![mfderiv I I₀ f x u] = 0 := by
    rw [F.omega_diag hy 2]; rfl
  have hb2 : inner ℝ (F.b 2 (f x)) (F.b 2 (f x)) = 1 := by
    simpa using F.b_inner hy 2 2
  have hcomp (i : Fin 2) :
      F.omega i.castSucc 2 (f x) ![mfderiv I I₀ f x u] = -F.secondFundForm x u (F.bz i x) := by
    rw [F.omega_skew hy i.castSucc 2, ContinuousAlternatingMap.neg_apply, F.omega_apply hy,
      Matrix.cons_val_zero]
    have hg := F.ambientCov_b_castSucc_eq hx hf i u
    have hinner := congrArg (inner ℝ (F.b 2 (f x))) hg
    rw [inner_add_right, F.b2_inner_mfderiv hx, zero_add, real_inner_smul_right,
      hb2, mul_one] at hinner
    rw [hinner]
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := (rfl)
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := (rfl)
  have hc0 := hcomp 0
  have hc1 := hcomp 1
  rw [h0] at hc0
  rw [h1] at hc1
  rw [h22, zero_smul, add_zero, hc0, hc1, shapeOp_apply, map_add, map_smul, map_smul,
    F.tangent_adapted x hx 0, F.tangent_adapted x hx 1]
  change -F.secondFundForm x u (F.bz 0 x) • F.b 0 (f x) +
      -F.secondFundForm x u (F.bz 1 x) • F.b 1 (f x) =
    -(F.secondFundForm x u (F.bz 0 x) • F.b 0 (f x) +
      F.secondFundForm x u (F.bz 1 x) • F.b 1 (f x))
  simp only [neg_smul]
  module

end SymmetryAndBilinear

end SecondFundFormCore

section FrameCoefficients

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- Weingarten connection expansion (`\label{wein}`):
`\overline{\nabla}_{df(u)} b^3 = ω_{13}(df(u)) b^1 + ω_{23}(df(u)) b^2`. -/
theorem weingarten_eq_omega_sum {x : M} (hx : x ∈ U) (u : TangentSpace I x) :
    leviCivitaConnection I₀ M₀ (F.b 2) (f x) (mfderiv I I₀ f x u) =
      F.omega 0 2 (f x) ![mfderiv I I₀ f x u] • F.b 0 (f x) +
        F.omega 1 2 (f x) ![mfderiv I I₀ f x u] • F.b 1 (f x) := by
  have hy := F.mapsTo hx
  rw [F.ambientCov_b_eq_sum hy 2 (mfderiv I I₀ f x u), Fin.sum_univ_three]
  have h22 : F.omega 2 2 (f x) ![mfderiv I I₀ f x u] = 0 := by
    rw [F.omega_diag hy 2]; rfl
  rw [h22, zero_smul, add_zero]

/-- Ambient-neighborhood function `t₁₁ = -ω_{13}(b^1)` (`-ω_{02}(b^0)` in `0`-based indices). -/
def t₁₁ (y : M₀) : ℝ := -F.omega 0 2 y ![F.b 0 y]

/-- Ambient-neighborhood function `t₁₂ = -ω_{13}(b^2)` (`-ω_{02}(b^1)` in `0`-based indices). -/
def t₁₂ (y : M₀) : ℝ := -F.omega 0 2 y ![F.b 1 y]

/-- Ambient-neighborhood function `t₂₁ = -ω_{23}(b^1)` (`-ω_{12}(b^0)` in `0`-based indices). -/
def t₂₁ (y : M₀) : ℝ := -F.omega 1 2 y ![F.b 0 y]

/-- Ambient-neighborhood function `t₂₂ = -ω_{23}(b^2)` (`-ω_{12}(b^1)` in `0`-based indices). -/
def t₂₂ (y : M₀) : ℝ := -F.omega 1 2 y ![F.b 1 y]

/-- Ambient-neighborhood auxiliary functions `α_j = ω_{j3}(b^3)` (`\label{merk}`). -/
def alpha (j : Fin 2) (y : M₀) : ℝ := F.omega j.castSucc 2 y ![F.b 2 y]

/-- Ambient-neighborhood auxiliary functions `γ_j = ω_{12}(b^j)` (`\label{merk}`). -/
def gamma (j : Fin 3) (y : M₀) : ℝ := F.omega 0 1 y ![F.b j y]

/-- Ambient mean curvature `(1 / 2) * (t₁₁ + t₂₂)` on `M₀`. -/
def meanCurvatureAmb (y : M₀) : ℝ := (1 / 2 : ℝ) * (F.t₁₁ y + F.t₂₂ y)

/-- Mean curvature `\mathcal{H} = (1 / 2) * (t₁₁ + t₂₂)` along `M`. -/
def meanCurvature (x : M) : ℝ := F.meanCurvatureAmb (f x)

/-- Extrinsic Gauss-Kronecker curvature `det S = t₁₁ t₂₂ - t₁₂²` along `M`. -/
def extrinsicGaussianCurvature (x : M) : ℝ := F.t₁₁ (f x) * F.t₂₂ (f x) - F.t₁₂ (f x) ^ 2

theorem t₁₁_def (y : M₀) : F.t₁₁ y = -F.omega 0 2 y ![F.b 0 y] := (rfl)
theorem t₁₂_def (y : M₀) : F.t₁₂ y = -F.omega 0 2 y ![F.b 1 y] := (rfl)
theorem t₂₁_def (y : M₀) : F.t₂₁ y = -F.omega 1 2 y ![F.b 0 y] := (rfl)
theorem t₂₂_def (y : M₀) : F.t₂₂ y = -F.omega 1 2 y ![F.b 1 y] := (rfl)
theorem alpha_def (j : Fin 2) (y : M₀) : F.alpha j y = F.omega j.castSucc 2 y ![F.b 2 y] := (rfl)
theorem gamma_def (j : Fin 3) (y : M₀) : F.gamma j y = F.omega 0 1 y ![F.b j y] := (rfl)
theorem meanCurvatureAmb_def (y : M₀) :
    F.meanCurvatureAmb y = (1 / 2 : ℝ) * (F.t₁₁ y + F.t₂₂ y) := (rfl)
theorem meanCurvature_def (x : M) :
    F.meanCurvature x = (1 / 2 : ℝ) * (F.t₁₁ (f x) + F.t₂₂ (f x)) := (rfl)
theorem extrinsicGaussianCurvature_def (x : M) :
    F.extrinsicGaussianCurvature x = F.t₁₁ (f x) * F.t₂₂ (f x) - F.t₁₂ (f x) ^ 2 := (rfl)

/-- Adjugate of the second fundamental form:
`S_adj = t₂₂ θ_z^1 ⊗ θ_z^1 - t₁₂ θ_z^1 ⊗ θ_z^2 - t₁₂ θ_z^2 ⊗ θ_z^1 + t₁₁ θ_z^2 ⊗ θ_z^2`. -/
def secondFundFormAdj (x : M) (u v : TangentSpace I x) : ℝ :=
  F.t₂₂ (f x) * inner ℝ u (F.bz 0 x) * inner ℝ v (F.bz 0 x) -
    F.t₁₂ (f x) * inner ℝ u (F.bz 0 x) * inner ℝ v (F.bz 1 x) -
    F.t₁₂ (f x) * inner ℝ u (F.bz 1 x) * inner ℝ v (F.bz 0 x) +
    F.t₁₁ (f x) * inner ℝ u (F.bz 1 x) * inner ℝ v (F.bz 1 x)

theorem secondFundFormAdj_def (x : M) (u v : TangentSpace I x) :
    F.secondFundFormAdj x u v =
      F.t₂₂ (f x) * inner ℝ u (F.bz 0 x) * inner ℝ v (F.bz 0 x) -
        F.t₁₂ (f x) * inner ℝ u (F.bz 0 x) * inner ℝ v (F.bz 1 x) -
        F.t₁₂ (f x) * inner ℝ u (F.bz 1 x) * inner ℝ v (F.bz 0 x) +
        F.t₁₁ (f x) * inner ℝ u (F.bz 1 x) * inner ℝ v (F.bz 1 x) := (rfl)

private theorem contMDiffOn_omega_b (i j k : Fin 3) :
    ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ F.omega i j y ![F.b k y]) U₀ := by
  have hcov : ContMDiffOn I₀ (I₀.prod 𝓘(ℝ, E₀ →L[ℝ] E₀)) ∞
      (fun y ↦ TotalSpace.mk' (E₀ →L[ℝ] E₀)
        (E := fun y : M₀ ↦ (TangentSpace I₀ y →L[ℝ] TangentSpace I₀ y)) y
        (leviCivitaConnection I₀ M₀ (F.b j) y)) U₀ :=
    CovariantDerivative.contMDiffOn_leviCivitaConnection (m := ∞) (k := ∞) F.isOpen_cod
      (by norm_num) (by norm_num) (by simpa using F.isLocalFrameOn_b.contMDiffOn j)
  have hclm : ContMDiffOn I₀ (I₀.prod 𝓘(ℝ, E₀)) ∞
      (fun y ↦ TotalSpace.mk' E₀
        (E := fun y : M₀ ↦ TangentSpace I₀ y) y
        (leviCivitaConnection I₀ M₀ (F.b j) y (F.b k y))) U₀ :=
    hcov.clm_bundle_apply (F.isLocalFrameOn_b.contMDiffOn k)
  exact ContMDiffOn.congr
    (fun y hy ↦ ContMDiffWithinAt.inner_bundle (IB := I₀) (F := E₀)
      (E := fun z : M₀ ↦ TangentSpace I₀ z)
      ((F.isLocalFrameOn_b.contMDiffOn i) y hy) (hclm y hy))
    fun y hy ↦ by rw [F.omega_apply hy, Matrix.cons_val_zero]

theorem contMDiffOn_t₁₁ : ContMDiffOn I₀ 𝓘(ℝ) ∞ F.t₁₁ U₀ :=
  (F.contMDiffOn_omega_b 0 2 0).neg

theorem contMDiffOn_t₁₂ : ContMDiffOn I₀ 𝓘(ℝ) ∞ F.t₁₂ U₀ :=
  (F.contMDiffOn_omega_b 0 2 1).neg

theorem contMDiffOn_t₂₁ : ContMDiffOn I₀ 𝓘(ℝ) ∞ F.t₂₁ U₀ :=
  (F.contMDiffOn_omega_b 1 2 0).neg

theorem contMDiffOn_t₂₂ : ContMDiffOn I₀ 𝓘(ℝ) ∞ F.t₂₂ U₀ :=
  (F.contMDiffOn_omega_b 1 2 1).neg

theorem contMDiffOn_alpha (j : Fin 2) : ContMDiffOn I₀ 𝓘(ℝ) ∞ (F.alpha j) U₀ :=
  F.contMDiffOn_omega_b j.castSucc 2 2

theorem contMDiffOn_gamma (j : Fin 3) : ContMDiffOn I₀ 𝓘(ℝ) ∞ (F.gamma j) U₀ :=
  F.contMDiffOn_omega_b 0 1 j

theorem contMDiffOn_meanCurvatureAmb : ContMDiffOn I₀ 𝓘(ℝ) ∞ F.meanCurvatureAmb U₀ :=
  contMDiffOn_const.mul (F.contMDiffOn_t₁₁.add F.contMDiffOn_t₂₂)

theorem contMDiffOn_meanCurvature (hf : ContMDiff I I₀ ∞ f) :
    ContMDiffOn I 𝓘(ℝ) ∞ F.meanCurvature U :=
  F.contMDiffOn_meanCurvatureAmb.comp hf.contMDiffOn F.mapsTo

section PullbackAndFrameIdentities

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]

private lemma secondFundForm_bz_eq_neg_omega {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (i j : Fin 2) :
    F.secondFundForm x (F.bz j x) (F.bz i x) =
      -F.omega i.castSucc 2 (f x) ![F.b j.castSucc (f x)] := by
  have hy := F.mapsTo hx
  have hg := F.ambientCov_b_castSucc_eq hx hf i (F.bz j x)
  have hinner := congrArg (inner ℝ (F.b 2 (f x))) hg
  have hb2 : inner ℝ (F.b 2 (f x)) (F.b 2 (f x)) = 1 := by
    simpa using F.b_inner hy 2 2
  rw [inner_add_right, F.b2_inner_mfderiv hx, zero_add, real_inner_smul_right,
    hb2, mul_one] at hinner
  rw [F.omega_skew hy i.castSucc 2, ContinuousAlternatingMap.neg_apply,
    F.omega_apply hy, Matrix.cons_val_zero, ← F.tangent_adapted x hx j, neg_neg, hinner,
    F.secondFundForm_symm ((hf.contMDiff.of_le (by simp)) x)]

theorem t₁₁_apply_f {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.t₁₁ (f x) = F.secondFundForm x (F.bz 0 x) (F.bz 0 x) :=
  (F.secondFundForm_bz_eq_neg_omega hx hf 0 0).symm

theorem t₁₂_apply_f {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.t₁₂ (f x) = F.secondFundForm x (F.bz 0 x) (F.bz 1 x) := by
  rw [F.secondFundForm_symm ((hf.contMDiff.of_le (by simp)) x)]
  exact (F.secondFundForm_bz_eq_neg_omega hx hf 0 1).symm

theorem t₂₁_apply_f {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.t₂₁ (f x) = F.secondFundForm x (F.bz 1 x) (F.bz 0 x) := by
  rw [F.secondFundForm_symm ((hf.contMDiff.of_le (by simp)) x)]
  exact (F.secondFundForm_bz_eq_neg_omega hx hf 1 0).symm

theorem t₂₂_apply_f {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.t₂₂ (f x) = F.secondFundForm x (F.bz 1 x) (F.bz 1 x) :=
  (F.secondFundForm_bz_eq_neg_omega hx hf 1 1).symm

/-- Symmetry of the second fundamental form along `M`: `t₁₂ = t₂₁`, i.e.,
`ω₁₃(b²) = ω₂₃(b¹)` on `f(U)`. -/
theorem t₁₂_eq_t₂₁ {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.t₁₂ (f x) = F.t₂₁ (f x) := by
  rw [F.t₁₂_apply_f hx hf, F.t₂₁_apply_f hx hf,
    F.secondFundForm_symm ((hf.contMDiff.of_le (by simp)) x)]

theorem omega_zero_two_b1_eq_omega_one_two_b0 {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.omega 0 2 (f x) ![F.b 1 (f x)] = F.omega 1 2 (f x) ![F.b 0 (f x)] := by
  have h := F.t₁₂_eq_t₂₁ hx hf
  simpa only [t₁₂, t₂₁, neg_inj] using h

/-- Bridge to `CodimOneGauss`: with normal `b^3`, `H_{b^3} = -(t₁₁ + t₂₂) = -2 H`. -/
theorem scalarMeanCurvature_b2_eq_neg_two_mul_meanCurvature {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    scalarMeanCurvature I I₀ f x (F.b 2 (f x)) = -(2 * F.meanCurvature x) := by
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (F.isLocalFrameOn_bz.toBasisAt hx).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      simpa using F.bz_inner hx i j)
  have he (i : Fin 2) : e i = F.bz i x := by simp [e]
  rw [scalarMeanCurvature_eq_sum ((hf.contMDiff.of_le (by norm_num)).contMDiffAt) _ e,
    Fin.sum_univ_two, he 0, he 1, scalarSecondFundamentalForm_def, scalarSecondFundamentalForm_def,
    ← F.secondFundForm_def, ← F.secondFundForm_def, ← F.t₁₁_apply_f hx hf, ← F.t₂₂_apply_f hx hf,
    F.meanCurvature_def]
  ring

/-- Bridge to `CodimOneGauss` with `-b^3`: `H = (1 / 2) * H_{-b^3}`. -/
theorem meanCurvature_eq_half_scalarMeanCurvature_neg_b2 {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.meanCurvature x = (1 / 2 : ℝ) * scalarMeanCurvature I I₀ f x (-F.b 2 (f x)) := by
  rw [scalarMeanCurvature_neg, F.scalarMeanCurvature_b2_eq_neg_two_mul_meanCurvature hx hf]
  ring

/-- Bridge to `CodimOneGauss`: `|A_{b^3}|² = t₁₁² + 2 t₁₂² + t₂₂²`. -/
theorem scalarSecondFundamentalFormNormSq_b2_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    scalarSecondFundamentalFormNormSq I I₀ f x (F.b 2 (f x)) =
      F.t₁₁ (f x) ^ 2 + 2 * F.t₁₂ (f x) ^ 2 + F.t₂₂ (f x) ^ 2 := by
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (F.isLocalFrameOn_bz.toBasisAt hx).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      simpa using F.bz_inner hx i j)
  have he (i : Fin 2) : e i = F.bz i x := by simp [e]
  have hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by norm_num)).contMDiffAt
  rw [scalarSecondFundamentalFormNormSq_eq_sum hf2 _ e, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [he, scalarSecondFundamentalForm_def, ← F.secondFundForm_def,
    ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf, ← F.t₂₂_apply_f hx hf,
    F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x)]
  ring

/-- Pullback of the tangential ambient connection `1`-forms `ω_{ij}` (`i, j : Fin 2`) along `f`
agrees with the intrinsic connection `1`-forms `ω^z_{ij}` on `U`: `f^* ω_{ij} = ω^z_{ij}`. -/
theorem mpullback_omega_castSucc {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (i j : Fin 2) :
    mpullback I I₀ f (F.omega i.castSucc j.castSucc) x = F.omegaz i j x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hy := F.mapsTo hx
  simp only [TauCeti.mpullback_apply, F.omega_apply hy, F.omegaz_apply hx,
    ← F.tangent_adapted x hx i, F.ambientCov_b_castSucc_eq hx hf j (v 0),
    inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (F.b 2 (f x)) (mfderiv I I₀ f x (F.bz i x)),
    F.b2_inner_mfderiv hx, mul_zero, add_zero, hf.inner_mfderiv]

/-- Compatibility of `γ_j` (`j = 0, 1`) with the intrinsic connection `1`-form `ω^z_{12}`:
`γ_j(f x) = ω^z_{12}(b_z^j)` on `U`. -/
theorem gamma_castSucc_eq_omegaz {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (j : Fin 2) :
    F.gamma j.castSucc (f x) = F.omegaz 0 1 x ![F.bz j x] := by
  have h := congrArg (fun α ↦ α ![F.bz j x]) (F.mpullback_omega_castSucc hx hf 0 1)
  rw [TauCeti.mpullback_apply] at h
  have hvec : (fun i : Fin 1 ↦ mfderiv I I₀ f x (![F.bz j x] i)) = ![F.b j.castSucc (f x)] := by
    ext i
    fin_cases i
    simp [F.tangent_adapted x hx j]
  rw [hvec] at h
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := (rfl)
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := (rfl)
  rw [h0, h1] at h
  rw [gamma_def, ← h]

/-- Lie bracket of `[b^1, b^2]` along `M` (`w = [b_z^1, b_z^2]` in Section 5):
`[b_z^1, b_z^2] x = γ₁(f x) b_z^1 + γ₂(f x) b_z^2`. -/
theorem mlieBracket_bz0_bz1 {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    mlieBracket I (F.bz 0) (F.bz 1) x =
      F.gamma 0 (f x) • F.bz 0 x + F.gamma 1 (f x) • F.bz 1 x := by
  have htor := (leviCivitaConnection I M).torsion_apply
    (F.bz_mdifferentiableAt hx 0) (F.bz_mdifferentiableAt hx 1)
  rw [torsion_leviCivitaConnection_eq_zero I] at htor
  simp only [Pi.zero_apply, zero_apply] at htor
  have hbr : mlieBracket I (F.bz 0) (F.bz 1) x =
      leviCivitaConnection I M (F.bz 1) x (F.bz 0 x) -
        leviCivitaConnection I M (F.bz 0) x (F.bz 1 x) :=
    (sub_eq_zero.mp htor.symm).symm
  rw [hbr, F.intrinsicCov_bz_eq_sum hx 1 (F.bz 0 x), F.intrinsicCov_bz_eq_sum hx 0 (F.bz 1 x),
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : F.omegaz 0 0 x ![F.bz 1 x] = 0 := by rw [F.omegaz_diag hx 0]; rfl
  have h11 : F.omegaz 1 1 x ![F.bz 0 x] = 0 := by rw [F.omegaz_diag hx 1]; rfl
  have h10 : F.omegaz 1 0 x ![F.bz 1 x] = -F.omegaz 0 1 x ![F.bz 1 x] := by
    rw [F.omegaz_skew hx 1 0]; rfl
  have hg0 : F.gamma 0 (f x) = F.omegaz 0 1 x ![F.bz 0 x] :=
    F.gamma_castSucc_eq_omegaz hx hf 0
  have hg1 : F.gamma 1 (f x) = F.omegaz 0 1 x ![F.bz 1 x] :=
    F.gamma_castSucc_eq_omegaz hx hf 1
  rw [h00, h11, h10, ← hg0, ← hg1]
  module

/-- Coordinate-free identity: `S_adj(u, v) = 2 H ⟪u, v⟫ - S(u, v)` on `U`. -/
theorem secondFundFormAdj_eq_two_mul_meanCurvature_sub {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (u v : TangentSpace I x) :
    F.secondFundFormAdj x u v =
      2 * F.meanCurvature x * inner ℝ u v - F.secondFundForm x u v := by
  have hu := F.bz_repr hx u
  have hv := F.bz_repr hx v
  rw [Fin.sum_univ_two] at hu hv
  have hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hS : F.secondFundForm x u v =
      inner ℝ (F.bz 0 x) u * inner ℝ (F.bz 0 x) v * F.t₁₁ (f x) +
        inner ℝ (F.bz 0 x) u * inner ℝ (F.bz 1 x) v * F.t₁₂ (f x) +
        inner ℝ (F.bz 1 x) u * inner ℝ (F.bz 0 x) v * F.t₁₂ (f x) +
        inner ℝ (F.bz 1 x) u * inner ℝ (F.bz 1 x) v * F.t₂₂ (f x) := by
    conv_lhs => rw [hu, hv]
    change F.secondFundFormBilin hf2 _ _ = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      secondFundFormBilin_apply, ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf,
      ← F.t₂₂_apply_f hx hf, F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x)]
    ring
  have hb00 : inner ℝ (F.bz 0 x) (F.bz 0 x) = 1 := by simpa using F.bz_inner hx 0 0
  have hb01 : inner ℝ (F.bz 0 x) (F.bz 1 x) = 0 := by simpa using F.bz_inner hx 0 1
  have hb10 : inner ℝ (F.bz 1 x) (F.bz 0 x) = 0 := by simpa using F.bz_inner hx 1 0
  have hb11 : inner ℝ (F.bz 1 x) (F.bz 1 x) = 1 := by simpa using F.bz_inner hx 1 1
  have hg : inner ℝ u v =
      inner ℝ (F.bz 0 x) u * inner ℝ (F.bz 0 x) v +
        inner ℝ (F.bz 1 x) u * inner ℝ (F.bz 1 x) v := by
    conv_lhs => rw [hu, hv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb00, hb01, hb10, hb11]
    ring
  rw [secondFundFormAdj_def, meanCurvature_def, hS, hg, real_inner_comm u (F.bz 0 x),
    real_inner_comm v (F.bz 0 x), real_inner_comm u (F.bz 1 x), real_inner_comm v (F.bz 1 x)]
  ring

/-- **Curved-ambient Gauss equation** (`\label{kaarevuudet}` generalized):
`κ_int(x) = Ω₁₂(b^1, b^2)(f x) + (t₁₁ t₂₂ - t₁₂²)`. -/
theorem gaussianCurvature_eq_curvatureForm_add_extrinsic [T2Space M₀] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    gaussianCurvature I M x =
      F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] +
        F.extrinsicGaussianCurvature x := by
  have huv : Orthonormal ℝ ![F.bz 0 x, F.bz 1 x] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact F.bz_inner hx 0 0
    · exact F.bz_inner hx 0 1
    · exact F.bz_inner hx 1 0
    · exact F.bz_inner hx 1 1
  have hgauss := sectionalCurvature_sub_ambient_eq_of_orthonormal (hf.of_le (by norm_num)) x huv
  have hKM : (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x (F.bz 0 x) (F.bz 1 x) =
      gaussianCurvature I M x := by
    rw [(leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
        (isMetricCompatible_leviCivitaConnection I) x (F.bz 0 x) (F.bz 1 x) huv,
      ← F.curvatureFormz_apply_bz hx, F.curvatureFormz_apply, real_inner_comm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hKN : (leviCivitaConnection I₀ M₀).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I₀) (f x)
      (mfderiv I I₀ f x (F.bz 0 x)) (mfderiv I I₀ f x (F.bz 1 x)) =
      F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] := by
    have horth : Orthonormal ℝ ![mfderiv I I₀ f x (F.bz 0 x), mfderiv I I₀ f x (F.bz 1 x)] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [F.tangent_adapted x hx 0, F.tangent_adapted x hx 1]
      · exact F.b_inner (F.mapsTo hx) 0 0
      · exact F.b_inner (F.mapsTo hx) 0 1
      · exact F.b_inner (F.mapsTo hx) 1 0
      · exact F.b_inner (F.mapsTo hx) 1 1
    rw [(leviCivitaConnection I₀ M₀).sectionalCurvature_eq_of_orthonormal
        (isMetricCompatible_leviCivitaConnection I₀) (f x) _ _ horth,
      F.tangent_adapted x hx 0, F.tangent_adapted x hx 1, F.curvatureForm_apply,
      real_inner_comm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  have hb2inner : inner ℝ (F.b 2 (f x)) (F.b 2 (f x)) = 1 := by
    simpa using F.b_inner (F.mapsTo hx) 2 2
  have hb2norm : ‖F.b 2 (f x)‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hb2inner, Real.sqrt_one]
  rw [hKM, hKN, F.manifoldSecondFundamentalForm_eq_secondFundForm_smul_b2 hx,
    F.manifoldSecondFundamentalForm_eq_secondFundForm_smul_b2 hx,
    F.manifoldSecondFundamentalForm_eq_secondFundForm_smul_b2 hx,
    inner_smul_left, inner_smul_right, hb2inner, mul_one,
    norm_smul, Real.norm_eq_abs, hb2norm, mul_one, sq_abs,
    ← F.t₁₁_apply_f hx hf, ← F.t₂₂_apply_f hx hf, ← F.t₁₂_apply_f hx hf] at hgauss
  simp only [starRingEnd_apply, star_trivial] at hgauss
  rw [← F.extrinsicGaussianCurvature_def] at hgauss
  linarith

/-- When the ambient curvature tensor vanishes at `f x`, eq. `\label{kaarevuudet}` holds:
`κ = t₁₁ t₂₂ - t₁₂²`. -/
theorem gaussianCurvature_eq_extrinsic_of_flat [T2Space M₀] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hflat : (leviCivitaConnection I₀ M₀).curvatureTensor (f x) = 0) :
    gaussianCurvature I M x = F.extrinsicGaussianCurvature x := by
  rw [F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf, F.curvatureForm_apply, hflat]
  simp

end PullbackAndFrameIdentities

end FrameCoefficients

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
