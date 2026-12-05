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

public import Papers.arxiv_2405_11562.DiffusionOperators.NavierStokes
public import Papers.arxiv_2405_11562.VorticityAndDivergence
public import TauCeti.Geometry.Manifold.IsManifold.Basic

import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Surface and Ambient Vorticity, Pullback Compatibility, and Normal Curl

Formalization (in Lean under standard Lean axioms) of the surface scalar vorticity `rot2D` and
ambient vector curl `curl3D`, pullback compatibility of vorticity along isometric immersions,
closed/compactly-supported/compact harmonic vanishing, adapted-frame volume-form orientation
compatibility, the normal component of `curl3D` along a surface, Beltrami flow vanishing, and
global harmonicity of irrotational divergence-free fields on `2`-manifolds, from Section 4 of
Jukka Tuomela, *"On the restriction of various Laplace operators on submanifolds"*
(`arXiv:2405.11562v1`).

## Main declarations

- `Papers.«arxiv-2405.11562».rot2D`, `Papers.«arxiv-2405.11562».curl3D`,
  `Papers.«arxiv-2405.11562».rot2D_smul_riemannianVolumeForm`,
  `Papers.«arxiv-2405.11562».hodgeStar_flatForm_curl3D`: surface scalar vorticity
  `\mathrm{rot}(v) = \star d(v^♭)` and ambient vector curl `\mathrm{curl}(u) = ♯ \star d(u^♭)`.
- `Papers.«arxiv-2405.11562».mpullback_flatForm_of_related`,
  `Papers.«arxiv-2405.11562».rot2D_smul_riemannianVolumeForm_eq_mpullback_mextDeriv`,
  `rot2D_smul_riemannianVolumeForm_eq_mpullback_hodgeStar_flatForm_curl3D`,
  `Papers.«arxiv-2405.11562».rot2D_eq_zero_of_mextDeriv_flatForm_eq_zero`,
  `Papers.«arxiv-2405.11562».rot2D_eq_zero_of_isHarmonicField_hasCompactSupport`,
  `Papers.«arxiv-2405.11562».rot2D_eq_zero_of_isHarmonicField_compactSpace`: Lemma 4.3
  (`\label{rot-curl}`) and closed/compactly-supported/compact vanishing corollaries.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.rot2D_eq_mextDeriv_flatForm_bz`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.inner_curl3D_b_eq_wedge`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.inner_curl3D_b2_eq_rot2D`: adapted-frame
  volume-form compatibility and Corollary 4.4 (`\label{rot-curl-koro}`).
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.rot2D_eq_zero_of_beltrami`,
  `Papers.«arxiv-2405.11562».rot2D_eq_zero_of_beltrami`,
  `Papers.«arxiv-2405.11562».hodgeLaplacianVec_eq_zero_of_rot2D_eq_zero_and_divFree`: Beltrami
  flow remark and `2`-manifold harmonicity of irrotational divergence-free fields.

## Source correspondence

- `laplace.tex`, Section 4 (lines 432–479): `\mathrm{rot}` and
  `\mathrm{curl}`, Lemma 4.3 (`\label{rot-curl}`), Corollary 4.4 (`\label{rot-curl-koro}`), and
  Beltrami flow remark (line 466).

## Formalization notes

- Section 4, Lemma 4.3 (`laplace.tex`, line 443, `arXiv:2405.11562v1`): states without compactness
  or closedness assumptions that if `u` is harmonic and divergence-free on `M₀`, then
  `\mathrm{rot}(v) = 0`. The conclusion holds when `d(u^♭) = 0` or when `u` has compact support (in
  particular on compact boundaryless `M₀`); the noncompact `ℝ³` solid-body rotation counterexample
  is formalized in `Papers.«arxiv-2405.11562».SurfaceVorticity`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

/-! ### 1. Surface and Ambient Vorticity Operators -/

section VorticityDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Scalar vorticity `\mathrm{rot}(v) = (\star d(v^♭))` of a vector field `v` on an oriented
`2`-dimensional Riemannian manifold `M`. -/
def rot2D (o : Manifold.Orientation I M (Fin 2)) (v : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  RoughForm.hodgeStar o (by decide : 2 + 0 = 2) (mextDeriv (flatForm I v)) x ![]

theorem rot2D_def (o : Manifold.Orientation I M (Fin 2)) (v : Π x : M, TangentSpace I x) :
    rot2D o v =
      fun x ↦ RoughForm.hodgeStar o (by decide : 2 + 0 = 2) (mextDeriv (flatForm I v)) x ![] :=
  (rfl)

@[simp]
theorem rot2D_apply (o : Manifold.Orientation I M (Fin 2)) (v : Π x : M, TangentSpace I x)
    (x : M) :
    rot2D o v x =
      RoughForm.hodgeStar o (by decide : 2 + 0 = 2) (mextDeriv (flatForm I v)) x ![] :=
  (rfl)

theorem rot2D_neg_orientation (o : Manifold.Orientation I M (Fin 2))
    (v : Π x : M, TangentSpace I x) (x : M) :
    rot2D (-o) v x = -rot2D o v x := by
  simp [rot2D_apply]

/-- Multiplying `rot2D o v` by the Riemannian volume `2`-form recovers `d(v^♭)`:
`\mathrm{rot}(v) Ξ = d(v^♭)`. -/
theorem rot2D_smul_riemannianVolumeForm (o : Manifold.Orientation I M (Fin 2))
    (v : Π x : M, TangentSpace I x) :
    (fun x ↦ rot2D o v x • riemannianVolumeForm o x) = mextDeriv (flatForm I v) := by
  have hof : RoughForm.ofFunction I (rot2D o v) =
      RoughForm.hodgeStar o (by decide : 2 + 0 = 2) (mextDeriv (flatForm I v)) := by
    funext x
    ext w
    have hw : w = ![] := Subsingleton.elim w ![]
    rw [hw, RoughForm.ofFunction_apply, rot2D_apply]
  rw [← RoughForm.hodgeStar_ofFunction o (by decide : 0 + 2 = 2) (rot2D o v), hof,
    RoughForm.hodgeStar_hodgeStar o (by decide : 2 + 0 = 2) (by decide : 0 + 2 = 2)]
  simp

theorem rot2D_smul_riemannianVolumeForm_apply (o : Manifold.Orientation I M (Fin 2))
    (v : Π x : M, TangentSpace I x) (x : M) :
    rot2D o v x • riemannianVolumeForm o x = mextDeriv (flatForm I v) x :=
  congrFun (rot2D_smul_riemannianVolumeForm o v) x

/-- Vector vorticity `\mathrm{curl}(u) = ♯(\star d(u^♭))` of a vector field `u` on an oriented
`3`-dimensional Riemannian manifold. -/
def curl3D (o₀ : Manifold.Orientation I M (Fin 3)) (u : Π y : M, TangentSpace I y) :
    Π y : M, TangentSpace I y :=
  sharpField I (RoughForm.hodgeStar o₀ (by decide : 2 + 1 = 3) (mextDeriv (flatForm I u)))

theorem curl3D_def (o₀ : Manifold.Orientation I M (Fin 3)) (u : Π y : M, TangentSpace I y) :
    curl3D o₀ u =
      sharpField I (RoughForm.hodgeStar o₀ (by decide : 2 + 1 = 3) (mextDeriv (flatForm I u))) :=
  (rfl)

@[simp]
theorem curl3D_apply (o₀ : Manifold.Orientation I M (Fin 3)) (u : Π y : M, TangentSpace I y)
    (y : M) :
    curl3D o₀ u y =
      sharpField I (RoughForm.hodgeStar o₀ (by decide : 2 + 1 = 3) (mextDeriv (flatForm I u))) y :=
  (rfl)

theorem curl3D_neg_orientation (o₀ : Manifold.Orientation I M (Fin 3))
    (u : Π y : M, TangentSpace I y) (y : M) :
    curl3D (-o₀) u y = -curl3D o₀ u y := by
  simp [curl3D_apply]

/-- The Hodge star of `(\mathrm{curl}(u))^♭` equals the exterior derivative `d(u^♭)`:
`\star ♭ \mathrm{curl}(u) = d(u^♭)`. -/
theorem hodgeStar_flatForm_curl3D (o₀ : Manifold.Orientation I M (Fin 3))
    (u : Π y : M, TangentSpace I y) :
    RoughForm.hodgeStar o₀ (by decide : 1 + 2 = 3) (flatForm I (curl3D o₀ u)) =
      mextDeriv (flatForm I u) := by
  rw [curl3D_def, flatForm_sharpField,
    RoughForm.hodgeStar_hodgeStar o₀ (by decide : 2 + 1 = 3) (by decide : 1 + 2 = 3)]
  norm_num

end VorticityDefs

/-! ### 2. Pullback Compatibility of Vorticity and Harmonic Vanishing -/

section PullbackRotCurl

private theorem riemannianVolumeForm_apply_ne_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (x : M) :
    riemannianVolumeForm o x ≠ 0 := by
  intro h0
  have hb := abs_riemannianVolumeForm_apply_orthonormal o x
    ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (o.fact_finrank_tangentSpace x).out))
  rw [h0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, abs_zero] at hb
  norm_num at hb

/-- Pointwise smoothness of the musical flat `1`-form bundle section associated to a vector field
smooth at `x₀`. -/
theorem contMDiffAt_flatForm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {u : Π x : M, TangentSpace I x} {x₀ : M} (hu : CMDiffAt ∞ (T% u) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (flatForm I u z)) x₀ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  simp only [contMDiffAt_section_iff,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    TauCeti.contMDiffAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  intro v
  let e := trivializationAt E (TangentSpace I) x₀
  have he : e.baseSet ∈ 𝓝 x₀ :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x₀)
  let s : Π z : M, TangentSpace I z := fun z ↦
    ∑ j, (Module.finBasis ℝ E).repr (v 0) j • e.localFrame (Module.finBasis ℝ E) j z
  have hs : CMDiffAt ∞ (T% s) x₀ := ContMDiffAt.sum_section fun j _ ↦
    contMDiffAt_const.smul_section
      ((e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) j).contMDiffAt he)
  have hinner : ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ ⟪u z, s z⟫_ℝ) x₀ :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z)
      (b := id) hu hs
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  have heq : e.symmL ℝ z (v 0) = s z := by
    conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr (v 0), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame _ hz j]
  rw [flatForm_apply, Function.comp_apply, heq]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀] in
/-- Along an isometric immersion `f : M → M₀`, if `df_z(v z) = u(f z)` on `U`, then the pullback
of `u^♭` agrees with `v^♭` at every `x ∈ U`. -/
theorem mpullback_flatForm_of_related {f : M → M₀} {U : Set M} {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} {v : Π z : M, TangentSpace I z}
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    mpullback I I₀ f (flatForm I₀ u) x = flatForm I v x := by
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [TauCeti.mpullback_apply, flatForm_apply, flatForm_apply, ← hrel x hx, hf.inner_mfderiv]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀] in
/-- On an open set `U ⊆ M` where `df_z(v z) = u(f z)`, `f^*(u^♭)` agrees eventually near `x ∈ U`
with `v^♭`. -/
theorem mpullback_flatForm_eventuallyEq_of_related {f : M → M₀} {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} {v : Π z : M, TangentSpace I z}
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    ∀ᶠ z in 𝓝 x, mpullback I I₀ f (flatForm I₀ u) z = flatForm I v z := by
  filter_upwards [hU.mem_nhds hx] with z hz
  exact mpullback_flatForm_of_related hz hf hrel

section SmoothAmbientMetric

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

/-- Pullback identity `\mathrm{rot}(v) Ξ = f^*(d(u^♭))` at `x ∈ U` for an ambient vector field
`u` smooth at `f x` that is `f`-related to `v` on an open neighborhood `U`. -/
theorem rot2D_smul_riemannianVolumeForm_eq_mpullback_mextDeriv
    (o : Manifold.Orientation I M (Fin 2)) {f : M → M₀} {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    rot2D o v x • riemannianVolumeForm o x =
      mpullback I I₀ f (mextDeriv (flatForm I₀ u)) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  let _ : IsManifold I₀ 2 M₀ := IsManifold.of_le (n := ∞) (by norm_num)
  rw [rot2D_smul_riemannianVolumeForm_apply,
    TauCeti.mpullback_mextDeriv_at ((hf.contMDiff.of_le (by norm_num)).contMDiffAt)
      ((contMDiffAt_flatForm hu).of_le (by norm_num))]
  exact (TauCeti.mextDeriv_congr_of_eventuallyEq
    (mpullback_flatForm_eventuallyEq_of_related hU hx hf hrel)).symm

/-- Pullback identity `\mathrm{rot}(v) Ξ = f^*(\star ♭ \mathrm{curl}(u))` at `x ∈ U`. -/
theorem rot2D_smul_riemannianVolumeForm_eq_mpullback_hodgeStar_flatForm_curl3D
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {f : M → M₀} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    rot2D o v x • riemannianVolumeForm o x =
      mpullback I I₀ f
        (RoughForm.hodgeStar o₀ (by decide : 1 + 2 = 3) (flatForm I₀ (curl3D o₀ u))) x := by
  rw [hodgeStar_flatForm_curl3D,
    rot2D_smul_riemannianVolumeForm_eq_mpullback_mextDeriv o hU hx hf hu hrel]

/-- If `d(u^♭)` vanishes at `f x` and `u` is `f`-related to `v` on an open neighborhood `U` of
`x`, then `\mathrm{rot}(v)(x) = 0`. -/
theorem rot2D_eq_zero_of_mextDeriv_flatForm_eq_zero
    (o : Manifold.Orientation I M (Fin 2)) {f : M → M₀} {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z))
    (hclosed : mextDeriv (flatForm I₀ u) (f x) = 0) :
    rot2D o v x = 0 := by
  have h := rot2D_smul_riemannianVolumeForm_eq_mpullback_mextDeriv o hU hx hf hu hrel
  have hp : mpullback I I₀ f (mextDeriv (flatForm I₀ u)) x = 0 := by
    ext w
    simp [TauCeti.mpullback_apply, hclosed]
  rw [hp] at h
  exact (smul_eq_zero.mp h).resolve_right (riemannianVolumeForm_apply_ne_zero o x)

/-- On a boundaryless `σ`-compact oriented `3`-manifold `M₀`, if `u` is a compactly supported
harmonic vector field that is `f`-related to `v` on an open neighborhood `U` of `x`, then
`\mathrm{rot}(v)(x) = 0` (and `d(u^♭) = 0`, `div(u) = 0` globally). -/
theorem rot2D_eq_zero_of_isHarmonicField_hasCompactSupport
    [T2Space M₀] [BoundarylessManifold I₀ M₀] [SigmaCompactSpace M₀]
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {f : M → M₀} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : IsHarmonicField o₀ (by decide : 1 + 2 = 3) u)
    (hc : HasCompactSupport (β := E₀) u)
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    rot2D o v x = 0 := by
  obtain ⟨hd, _⟩ := hu.mextDeriv_flatForm_eq_zero_of_hasCompactSupport o₀ (by decide : 1 + 2 = 3) hc
  exact rot2D_eq_zero_of_mextDeriv_flatForm_eq_zero o hU hx hf (hu.smooth (f x)) hrel (hd (f x))

/-- On a compact boundaryless oriented `3`-manifold `M₀`, if `u` is a harmonic vector field that
is `f`-related to `v` on an open neighborhood `U` of `x`, then `\mathrm{rot}(v)(x) = 0`. -/
theorem rot2D_eq_zero_of_isHarmonicField_compactSpace
    [T2Space M₀] [BoundarylessManifold I₀ M₀] [CompactSpace M₀]
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {f : M → M₀} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : IsHarmonicField o₀ (by decide : 1 + 2 = 3) u)
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    rot2D o v x = 0 :=
  rot2D_eq_zero_of_isHarmonicField_hasCompactSupport o o₀ hU hx hf hu
    (HasCompactSupport.of_compactSpace u) hrel

end SmoothAmbientMetric

end PullbackRotCurl

/-! ### 3. Adapted Frame Orientation Compatibility and Normal Curl Component -/

/-- Explicit evaluation of the wedge product `φ ∧ ψ` of a `1`-form `φ` and a `2`-form `ψ` on three
vectors `(v₀, v₁, v₂)`. -/
theorem wedge_one_two_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V [⋀^Fin 2]→L[ℝ] ℝ) (v₀ v₁ v₂ : V) :
    (φ.wedge ψ) ![v₀, v₁, v₂] =
      φ ![v₀] * ψ ![v₁, v₂] - φ ![v₁] * ψ ![v₀, v₂] + φ ![v₂] * ψ ![v₀, v₁] := by
  have hcur : (φ.wedge ψ) ![v₀, v₁, v₂] = (φ.wedge ψ).curryLeft v₀ ![v₁, v₂] := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [hcur, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.curryLeft_pairedWedge (k := 0) (l := 1)
      (ContinuousLinearMap.mul ℝ ℝ) φ ψ v₀ ![v₁, v₂],
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  have hcast : ((![v₁, v₂] ∘ Fin.cast (show 0 + (1 + 1) = 0 + 1 + 1 by omega)) ∘
      Fin.cast (Nat.zero_add 2).symm : Fin 2 → V) = ![v₁, v₂] := by
    ext i; fin_cases i <;> rfl
  have h0 : φ.curryLeft v₀ 0 = φ ![v₀] := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    congr 1; ext i; fin_cases i; rfl
  have h1 : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ (ψ.curryLeft v₀) ![v₁, v₂] =
      (φ.wedge (ψ.curryLeft v₀)) ![v₁, v₂] := by
    rw [← ContinuousAlternatingMap.wedge_def]
  rw [hcast, h0, h1, ContinuousAlternatingMap.wedge_apply_one_one, zero_add, pow_one,
    neg_one_smul, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  have hv2 : Matrix.vecCons v₀ ![v₂] = ![v₀, v₂] := by ext i; fin_cases i <;> rfl
  have hv1 : Matrix.vecCons v₀ ![v₁] = ![v₀, v₁] := by ext i; fin_cases i <;> rfl
  rw [hv2, hv1]
  ring

namespace AdaptedOrthonormalFrameOn

section OrientationAndNormalCurl

private theorem alternatingFormInner_theta_eq_apply
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) (k : Fin 3) (y : M₀)
    (γ : TangentSpace I₀ y [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner (TangentSpace I₀ y) 1 (F.theta k y) γ = γ ![F.b k y] := by
  have hθ : F.theta k y = flatForm I₀ (F.b k) y := ContinuousAlternatingMap.ext fun v ↦ by simp
  rw [hθ, flatForm_eq_alternatingFormEquiv, alternatingFormInner_apply,
    LinearEquiv.symm_apply_apply, real_inner_comm, inner_alternatingFormEquiv_symm_ιMulti]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- If the intrinsic frame `{b_z^1, b_z^2}` is positively oriented for `o` at `x ∈ U`, then
`riemannianVolumeForm o x = F.surfVol x`. -/
theorem riemannianVolumeForm_eq_surfVol_of_orientation
    (o : Manifold.Orientation I M (Fin 2)) {x : M} (hx : x ∈ U)
    (hor : (F.isLocalFrameOn_bz.toBasisAt hx).orientation = o.orientationAt x) :
    riemannianVolumeForm o x = F.surfVol x := by
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (F.isLocalFrameOn_bz.toBasisAt hx).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]; intro i j; simpa using F.bz_inner hx i j)
  have hb_coe : (⇑b : Fin 2 → TangentSpace I x) = fun i ↦ F.bz i x :=
    funext fun i ↦ by simp [b]
  have hb_eq : b.toBasis = F.isLocalFrameOn_bz.toBasisAt hx := by ext i; simp [b]
  have hb_or : b.toBasis.orientation = o.orientationAt x := by rw [hb_eq]; exact hor
  exact (eq_riemannianVolumeForm_of_apply_orthonormal o x (F.surfVol x) b hb_or
    (by rw [hb_coe, F.surfVol_apply_bz hx])).symm

/-- At every `x ∈ U`, the Riemannian volume `2`-form of `o` equals `F.surfVol x` or
`-F.surfVol x`. -/
theorem riemannianVolumeForm_eq_surfVol_or_neg
    (o : Manifold.Orientation I M (Fin 2)) {x : M} (hx : x ∈ U) :
    riemannianVolumeForm o x = F.surfVol x ∨ riemannianVolumeForm o x = -F.surfVol x := by
  by_cases hor : (F.isLocalFrameOn_bz.toBasisAt hx).orientation = o.orientationAt x
  · exact .inl (F.riemannianVolumeForm_eq_surfVol_of_orientation o hx hor)
  · right
    have hor' : (F.isLocalFrameOn_bz.toBasisAt hx).orientation = (-o).orientationAt x := by
      rw [Manifold.Orientation.orientationAt_neg]
      exact ((F.isLocalFrameOn_bz.toBasisAt hx).orientation.eq_or_eq_neg (o.orientationAt x)
        (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, F.dim_eq])).resolve_left hor
    have hneg := F.riemannianVolumeForm_eq_surfVol_of_orientation (-o) hx hor'
    have hvol : riemannianVolumeForm (-o) x = -riemannianVolumeForm o x := by
      let _ := o.fact_finrank_tangentSpace x
      ext v
      simp [riemannianVolumeForm_apply]
    rw [hvol] at hneg
    exact neg_eq_iff_eq_neg.mp hneg

/-- If the ambient frame `{b^1, b^2, b^3}` is positively oriented for `o₀` at `y ∈ U₀`, then
`riemannianVolumeForm o₀ y = F.ambientVol y`. -/
theorem riemannianVolumeForm_eq_ambientVol_of_orientation
    (o₀ : Manifold.Orientation I₀ M₀ (Fin 3)) {y : M₀} (hy : y ∈ U₀)
    (hor : (F.isLocalFrameOn_b.toBasisAt hy).orientation = o₀.orientationAt y) :
    riemannianVolumeForm o₀ y = F.ambientVol y := by
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I₀ y) :=
    (F.isLocalFrameOn_b.toBasisAt hy).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]; intro i j; simpa using F.b_inner hy i j)
  have hb_coe : (⇑b : Fin 3 → TangentSpace I₀ y) = fun i ↦ F.b i y :=
    funext fun i ↦ by simp [b]
  have hb_eq : b.toBasis = F.isLocalFrameOn_b.toBasisAt hy := by ext i; simp [b]
  have hb_or : b.toBasis.orientation = o₀.orientationAt y := by rw [hb_eq]; exact hor
  exact (eq_riemannianVolumeForm_of_apply_orthonormal o₀ y (F.ambientVol y) b hb_or
    (by rw [hb_coe, F.ambientVol_apply_b hy])).symm

/-- At every `y ∈ U₀`, the Riemannian volume `3`-form of `o₀` equals `F.ambientVol y` or
`-F.ambientVol y`. -/
theorem riemannianVolumeForm_eq_ambientVol_or_neg
    (o₀ : Manifold.Orientation I₀ M₀ (Fin 3)) {y : M₀} (hy : y ∈ U₀) :
    riemannianVolumeForm o₀ y = F.ambientVol y ∨
      riemannianVolumeForm o₀ y = -F.ambientVol y := by
  by_cases hor : (F.isLocalFrameOn_b.toBasisAt hy).orientation = o₀.orientationAt y
  · exact .inl (F.riemannianVolumeForm_eq_ambientVol_of_orientation o₀ hy hor)
  · right
    have hor' : (F.isLocalFrameOn_b.toBasisAt hy).orientation = (-o₀).orientationAt y := by
      rw [Manifold.Orientation.orientationAt_neg]
      exact ((F.isLocalFrameOn_b.toBasisAt hy).orientation.eq_or_eq_neg (o₀.orientationAt y)
        (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, F.dim₀_eq])).resolve_left hor
    have hneg := F.riemannianVolumeForm_eq_ambientVol_of_orientation (-o₀) hy hor'
    have hvol : riemannianVolumeForm (-o₀) y = -riemannianVolumeForm o₀ y := by
      let _ := o₀.fact_finrank_tangentSpace y
      ext v
      simp [riemannianVolumeForm_apply]
    rw [hvol] at hneg
    exact neg_eq_iff_eq_neg.mp hneg

/-- In a positively oriented adapted surface frame (`riemannianVolumeForm o x = F.surfVol x`),
`\mathrm{rot}(v)(x) = d(v^♭)_x(b_z^1(x), b_z^2(x))`. -/
theorem rot2D_eq_mextDeriv_flatForm_bz
    (o : Manifold.Orientation I M (Fin 2)) {x : M} (hx : x ∈ U)
    (ho : riemannianVolumeForm o x = F.surfVol x) (v : Π z : M, TangentSpace I z) :
    rot2D o v x = mextDeriv (flatForm I v) x ![F.bz 0 x, F.bz 1 x] := by
  have h := congrArg (fun α ↦ α ![F.bz 0 x, F.bz 1 x])
    (rot2D_smul_riemannianVolumeForm_apply o v x)
  have hbz : (![F.bz 0 x, F.bz 1 x] : Fin 2 → TangentSpace I x) = fun i ↦ F.bz i x := by
    ext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.smul_apply, ho, hbz, F.surfVol_apply_bz hx, smul_eq_mul,
    mul_one, ← hbz] at h
  exact h

/-- Top-degree wedge identity `θ^k ∧ d(u^♭) = ⟪\mathrm{curl}(u), b^k⟫ Ξ₀` at `y` when
`riemannianVolumeForm o₀ y = F.ambientVol y`. -/
theorem theta_wedge_mextDeriv_flatForm_eq
    (o₀ : Manifold.Orientation I₀ M₀ (Fin 3)) {y : M₀}
    (ho₀ : riemannianVolumeForm o₀ y = F.ambientVol y)
    (u : Π z : M₀, TangentSpace I₀ z) (k : Fin 3) :
    (F.theta k y).wedge (mextDeriv (flatForm I₀ u) y) =
      inner ℝ (curl3D o₀ u y) (F.b k y) • F.ambientVol y := by
  let β : RoughForm I₀ M₀ ℝ 1 :=
    RoughForm.hodgeStar o₀ (by decide : 2 + 1 = 3) (mextDeriv (flatForm I₀ u))
  have hstar : RoughForm.hodgeStar o₀ (rfl : 1 + 2 = 3) β y = mextDeriv (flatForm I₀ u) y := by
    have hh := congrFun (RoughForm.hodgeStar_hodgeStar o₀ (by decide : 2 + 1 = 3)
      (rfl : 1 + 2 = 3) (mextDeriv (flatForm I₀ u))) y
    simpa [β] using hh
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [← hstar, RoughForm.wedge_hodgeStar_apply o₀ (rfl : 1 + 2 = 3) (F.theta k) β y v,
    F.alternatingFormInner_theta_eq_apply k y (β y), ho₀, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  have hcurl : inner ℝ (curl3D o₀ u y) (F.b k y) = β y ![F.b k y] := by
    rw [curl3D_apply, inner_sharpField]
  rw [hcurl, finCongr_refl, Equiv.coe_refl, Function.comp_id]

/-- Frame evaluation `(θ^k ∧ d(u^♭))(b^1, b^2, b^3) = ⟪\mathrm{curl}(u), b^k⟫` at `y ∈ U₀` when
`riemannianVolumeForm o₀ y = F.ambientVol y`. -/
theorem inner_curl3D_b_eq_wedge
    (o₀ : Manifold.Orientation I₀ M₀ (Fin 3)) {y : M₀} (hy : y ∈ U₀)
    (ho₀ : riemannianVolumeForm o₀ y = F.ambientVol y)
    (u : Π z : M₀, TangentSpace I₀ z) (k : Fin 3) :
    ((F.theta k y).wedge (mextDeriv (flatForm I₀ u) y)) ![F.b 0 y, F.b 1 y, F.b 2 y] =
      inner ℝ (curl3D o₀ u y) (F.b k y) := by
  have hb : (![F.b 0 y, F.b 1 y, F.b 2 y] : Fin 3 → TangentSpace I₀ y) = fun i ↦ F.b i y := by
    ext i; fin_cases i <;> rfl
  rw [F.theta_wedge_mextDeriv_flatForm_eq o₀ ho₀ u k, ContinuousAlternatingMap.smul_apply,
    hb, F.ambientVol_apply_b hy, smul_eq_mul, mul_one]

/-- Normal component of `\mathrm{curl}(u)` along `M`: for `u` smooth at `f x` and `f`-related to
`v` on `U`, `⟪\mathrm{curl}(u)(f x), b^3(f x)⟫ = \mathrm{rot}(v)(x)` at `x ∈ U`. -/
theorem inner_curl3D_b2_eq_rot2D
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho : riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    inner ℝ (curl3D o₀ u (f x)) (F.b 2 (f x)) = rot2D o v x := by
  have hy := F.mapsTo hx
  rw [← F.inner_curl3D_b_eq_wedge o₀ hy ho₀ u 2, wedge_one_two_apply,
    F.theta_apply_b hy 2 0, F.theta_apply_b hy 2 1, F.theta_apply_b hy 2 2]
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
    zero_mul, one_mul, sub_self, zero_add]
  have hpull := congrArg (fun α ↦ α ![F.bz 0 x, F.bz 1 x])
    (rot2D_smul_riemannianVolumeForm_eq_mpullback_mextDeriv o F.isOpen_dom hx hf hu hrel)
  have hbz_vec : (fun i ↦ mfderiv I I₀ f x (![F.bz 0 x, F.bz 1 x] i)) =
      ![F.b 0 (f x), F.b 1 (f x)] := by
    ext i; fin_cases i <;> simp [F.tangent_adapted x hx]
  have hbz_fn : (![F.bz 0 x, F.bz 1 x] : Fin 2 → TangentSpace I x) = fun i ↦ F.bz i x := by
    ext i; fin_cases i <;> rfl
  rw [TauCeti.mpullback_apply, hbz_vec, ContinuousAlternatingMap.smul_apply, ho, hbz_fn,
    F.surfVol_apply_bz hx, smul_eq_mul, mul_one] at hpull
  exact hpull.symm

/-- Beltrami flow vanishing in an adapted frame: if `\mathrm{curl}(u)(f x) = μ(f x) • u(f x)` and
`u` is `f`-related to `v` on `U`, then `\mathrm{rot}(v)(x) = 0`. -/
theorem rot2D_eq_zero_of_beltrami
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho : riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z))
    {μ : M₀ → ℝ} (hbel : curl3D o₀ u (f x) = μ (f x) • u (f x)) :
    rot2D o v x = 0 := by
  rw [← F.inner_curl3D_b2_eq_rot2D o o₀ hx hf ho ho₀ hu hrel, hbel, real_inner_smul_left,
    ← hrel x hx, real_inner_comm, F.b2_inner_mfderiv hx, mul_zero]

end OrientationAndNormalCurl

end AdaptedOrthonormalFrameOn

/-! ### 4. Frame-Free Beltrami Vanishing and Global `2`-Manifold Harmonicity -/

section BeltramiAndHarmonicity

/-- Frame-free Beltrami flow vanishing: if `\mathrm{curl}(u)(f x) = μ(f x) • u(f x)` for an
ambient vector field `u` smooth at `f x` and `f`-related to `v` on an open set `U` (`x ∈ U`), then
`\mathrm{rot}(v)(x) = 0` for arbitrary orientations `o` and `o₀`. -/
theorem rot2D_eq_zero_of_beltrami
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {f : M → M₀} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z))
    {μ : M₀ → ℝ} (hbel : curl3D o₀ u (f x) = μ (f x) • u (f x)) :
    rot2D o v x = 0 := by
  have h := rot2D_smul_riemannianVolumeForm_eq_mpullback_hodgeStar_flatForm_curl3D o o₀ hU hx
    hf hu hrel
  have hp : mpullback I I₀ f
      (RoughForm.hodgeStar o₀ (by decide : 1 + 2 = 3) (flatForm I₀ (curl3D o₀ u))) x = 0 := by
    let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
      (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr (o.fact_finrank_tangentSpace x).out)
    refine ContinuousAlternatingMap.ext fun w ↦ ?_
    rw [ContinuousAlternatingMap.apply_eq_det_mul _ b.toBasis w,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    suffices h0 : mpullback I I₀ f
        (RoughForm.hodgeStar o₀ (by decide : 1 + 2 = 3) (flatForm I₀ (curl3D o₀ u))) x
        (⇑b.toBasis) = 0 by
      rw [h0, mul_zero]
    rw [TauCeti.mpullback_apply, hodgeStar_flatForm_eq_interior_riemannianVolumeForm,
      RoughForm.interior_apply, OrthonormalBasis.coe_toBasis]
    have hv_repr : v x = inner ℝ (b 0) (v x) • b 0 + inner ℝ (b 1) (v x) • b 1 := by
      have hr := (b.sum_repr' (v x)).symm
      rw [Fin.sum_univ_two] at hr
      simpa [b.repr_apply_apply, real_inner_comm] using hr
    have h0_lin : μ (f x) • u (f x) =
        (μ (f x) * inner ℝ (b 0) (v x)) • mfderiv I I₀ f x (b 0) +
          (μ (f x) * inner ℝ (b 1) (v x)) • mfderiv I I₀ f x (b 1) := by
      conv_lhs => rw [← hrel x hx, hv_repr]
      rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
    have hvec : Matrix.vecCons (curl3D o₀ u (f x)) (fun i ↦ mfderiv I I₀ f x (b i)) =
        ![μ (f x) • u (f x), mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1)] := by
      rw [hbel]; ext i; fin_cases i <;> rfl
    let vol := riemannianVolumeForm o₀ (f x)
    change vol (Matrix.vecCons (curl3D o₀ u (f x)) (fun i ↦ mfderiv I I₀ f x (b i))) = 0
    rw [hvec, h0_lin]
    have hlin := vol.map_update_add ![0, mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1)] 0
      ((μ (f x) * inner ℝ (b 0) (v x)) • mfderiv I I₀ f x (b 0))
      ((μ (f x) * inner ℝ (b 1) (v x)) • mfderiv I I₀ f x (b 1))
    have hu1 : Function.update ![0, mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1)] 0
        ((μ (f x) * inner ℝ (b 0) (v x)) • mfderiv I I₀ f x (b 0) +
          (μ (f x) * inner ℝ (b 1) (v x)) • mfderiv I I₀ f x (b 1)) =
        ![(μ (f x) * inner ℝ (b 0) (v x)) • mfderiv I I₀ f x (b 0) +
          (μ (f x) * inner ℝ (b 1) (v x)) • mfderiv I I₀ f x (b 1),
          mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hu1] at hlin
    rw [hlin, vol.map_update_smul, vol.map_update_smul]
    have hz1 : vol (Function.update ![0, mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1)] 0
        (mfderiv I I₀ f x (b 0))) = 0 :=
      vol.map_eq_zero_of_eq _ (by rfl) (show (0 : Fin 3) ≠ 1 by decide)
    have hz2 : vol (Function.update ![0, mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1)] 0
        (mfderiv I I₀ f x (b 1))) = 0 :=
      vol.map_eq_zero_of_eq _ (by rfl) (show (0 : Fin 3) ≠ 2 by decide)
    rw [hz1, hz2, smul_zero, smul_zero, add_zero]
  rw [hp] at h
  exact (smul_eq_zero.mp h).resolve_right (riemannianVolumeForm_apply_ne_zero o x)

/-- On an oriented smooth `2`-manifold `M`, every smooth vector field `v` satisfying
`\mathrm{rot}(v) = 0` and `\mathrm{div}(v) = 0` everywhere is Hodge-harmonic
(`hodgeLaplacianVec o (1 + 1 = 2) v = 0`). -/
theorem hodgeLaplacianVec_eq_zero_of_rot2D_eq_zero_and_divFree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 2))
    {v : Π x : M, TangentSpace I x} (hv : CMDiff ∞ (T% v))
    (hrot : ∀ x, rot2D o v x = 0)
    (hdiv : ∀ x, divergence I v x = 0) (x : M) :
    hodgeLaplacianVec o (by decide : 1 + 1 = 2) v x = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hd : mextDerivₗ I 1 (flatSmooth I hv) = 0 := by
    ext y w
    have hy := rot2D_smul_riemannianVolumeForm_apply o v y
    rw [hrot y, zero_smul] at hy
    simp [mextDerivₗ_apply, coe_flatSmooth, ← hy]
  have hδ : SmoothForm.codifferential o (by decide : 0 + 1 + 1 = 2) (flatSmooth I hv) = 0 := by
    ext y w
    have hw : w = ![] := Subsingleton.elim w ![]
    rw [hw, codifferential_flatSmooth_apply, hdiv y, neg_zero, ZeroMemClass.coe_zero,
      Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have hΔ : SmoothForm.hodgeLaplacian o (by decide : 1 + 1 = 2) (flatSmooth I hv) = 0 := by
    rw [SmoothForm.hodgeLaplacian_add_one_add_one (k := 0) (l := 0) o
      (by decide : 0 + 1 + (0 + 1) = 2) (by decide : 0 + 1 + 1 + 0 = 2) (flatSmooth I hv),
      hd, hδ, map_zero, map_zero, add_zero]
  rw [hodgeLaplacianVec_apply o (by decide : 1 + 1 = 2) hv x, hΔ, ZeroMemClass.coe_zero,
    sharpField_zero, Pi.zero_apply, neg_zero]

end BeltramiAndHarmonicity

end Papers.arxiv_2405_11562
