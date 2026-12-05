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

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Family
public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Orthonormal

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Adapted Orthonormal Moving Frames, Dual Coframes, and Volume Forms

Formalization (in Lean under standard Lean axioms) of the adapted local orthonormal moving frame
`{b^1, b^2, b^3}` and `{b_z^1, b_z^2}`, dual coframe `{θ^1, θ^2, θ^3}` and `{θ_z^1, θ_z^2}`,
and volume forms `Ξ₀ = θ^1 ∧ θ^2 ∧ θ^3` and `Ξ = θ_z^1 ∧ θ_z^2` along any smooth isometric
immersion `M² → M₀³`, from Section 2.1 of Jukka Tuomela, *"On the restriction of various Laplace
operators on submanifolds"* (`arXiv:2405.11562`).

## Main declarations

- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn`: local adapted orthonormal frame
  `{b^1, b^2, b^3}` on an open neighborhood `U₀ ⊆ M₀` and `{b_z^1, b_z^2}` on `U ⊆ M`.
- `AdaptedOrthonormalFrameOn.mkOfOrthonormal`: constructor from smoothness and orthonormality.
- `AdaptedOrthonormalFrameOn.theta`, `AdaptedOrthonormalFrameOn.thetaz`,
  `AdaptedOrthonormalFrameOn.ambientVol`, `AdaptedOrthonormalFrameOn.surfVol`: dual coframes and
  volume forms, together with pullback identities along isometric immersions.

## Source correspondence

- `laplace.tex`, Section 2.1: adapted orthonormal frames
  `{b^1, b^2, b^3}`, `{b_z^1, b_z^2}`, dual coframes `θ^j = ♭ b^j`, `θ_z^j = ♭ b_z^j`, and
  volume forms `Ξ₀` and `Ξ`.
-/

public section

open Bundle FiberBundle Filter Function Manifold Metric Module Set TauCeti
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

/-! ### 1. Adapted Orthonormal Moving Frames -/

/-- A local adapted orthonormal moving frame for a `2`-manifold `M` mapped into a `3`-manifold
`M₀`: `{b 0, b 1, b 2}` is a smooth orthonormal frame on an open set `U₀ ⊆ M₀`, `{bz 0, bz 1}` is
a smooth orthonormal frame on an open set `U ⊆ M` with `f '' U ⊆ U₀`, and `df(bz i) = b i` on `U`
for `i = 0, 1`. -/
structure AdaptedOrthonormalFrameOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    (f : M → M₀) (U : Set M) (U₀ : Set M₀) where
  dim_eq : Module.finrank ℝ E = 2
  dim₀_eq : Module.finrank ℝ E₀ = 3
  isOpen_dom : IsOpen U
  isOpen_cod : IsOpen U₀
  mapsTo : Set.MapsTo f U U₀
  /-- Ambient orthonormal moving frame `{b^1, b^2, b^3}` on `M₀` (tangential for `i = 0, 1`,
  unit normal for `i = 2`). -/
  b : Fin 3 → Π y : M₀, TangentSpace I₀ y
  isLocalFrameOn_b : IsLocalFrameOn I₀ E₀ ∞ b U₀
  orthonormal_b : ∀ y ∈ U₀, Orthonormal ℝ (fun i ↦ b i y)
  /-- Intrinsic tangential orthonormal frame `{b_z^1, b_z^2}` on `M`. -/
  bz : Fin 2 → Π x : M, TangentSpace I x
  isLocalFrameOn_bz : IsLocalFrameOn I E ∞ bz U
  orthonormal_bz : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ bz i x)
  tangent_adapted : ∀ x ∈ U, ∀ i : Fin 2, mfderiv I I₀ f x (bz i x) = b i.castSucc (f x)

namespace AdaptedOrthonormalFrameOn

/-- Construct an `AdaptedOrthonormalFrameOn` from smoothness and orthonormality data, deriving
`IsLocalFrameOn` linear independence and spanning automatically from dimension and
orthonormality. -/
def mkOfOrthonormal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (hdim : Module.finrank ℝ E = 2) (hdim₀ : Module.finrank ℝ E₀ = 3)
    (hU : IsOpen U) (hU₀ : IsOpen U₀) (hfU : Set.MapsTo f U U₀)
    (b : Fin 3 → Π y : M₀, TangentSpace I₀ y)
    (hb_cmd : ∀ i : Fin 3, CMDiff[U₀] ∞ (T% (b i)))
    (hb_orth : ∀ y ∈ U₀, Orthonormal ℝ (fun i ↦ b i y))
    (bz : Fin 2 → Π x : M, TangentSpace I x)
    (hbz_cmd : ∀ i : Fin 2, CMDiff[U] ∞ (T% (bz i)))
    (hbz_orth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ bz i x))
    (hadapt : ∀ x ∈ U, ∀ i : Fin 2, mfderiv I I₀ f x (bz i x) = b i.castSucc (f x)) :
    AdaptedOrthonormalFrameOn I I₀ f U U₀ where
  dim_eq := hdim
  dim₀_eq := hdim₀
  isOpen_dom := hU
  isOpen_cod := hU₀
  mapsTo := hfU
  b := b
  isLocalFrameOn_b :=
    { linearIndependent := fun {y} hy ↦ (hb_orth y hy).linearIndependent
      generating := fun {y} hy ↦ by
        have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace I₀ y) := by
          rw [Fintype.card_fin]
          change 3 = Module.finrank ℝ E₀
          exact hdim₀.symm
        have hspan := (basisOfOrthonormalOfCardEqFinrank (hb_orth y hy) hcard).span_eq
        rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
        exact hspan.ge
      contMDiffOn := hb_cmd }
  orthonormal_b := hb_orth
  bz := bz
  isLocalFrameOn_bz :=
    { linearIndependent := fun {x} hx ↦ (hbz_orth x hx).linearIndependent
      generating := fun {x} hx ↦ by
        have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I x) := by
          rw [Fintype.card_fin]
          change 2 = Module.finrank ℝ E
          exact hdim.symm
        have hspan := (basisOfOrthonormalOfCardEqFinrank (hbz_orth x hx) hcard).span_eq
        rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
        exact hspan.ge
      contMDiffOn := hbz_cmd }
  orthonormal_bz := hbz_orth
  tangent_adapted := hadapt

section FrameBasic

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

theorem isLocalFrameOn_b_two : IsLocalFrameOn I₀ E₀ 2 F.b U₀ where
  linearIndependent := F.isLocalFrameOn_b.linearIndependent
  generating := F.isLocalFrameOn_b.generating
  contMDiffOn i := (F.isLocalFrameOn_b.contMDiffOn i).of_le (by simp)

theorem isLocalFrameOn_bz_two : IsLocalFrameOn I E 2 F.bz U where
  linearIndependent := F.isLocalFrameOn_bz.linearIndependent
  generating := F.isLocalFrameOn_bz.generating
  contMDiffOn i := (F.isLocalFrameOn_bz.contMDiffOn i).of_le (by simp)

theorem b_contMDiffAt {y : M₀} (hy : y ∈ U₀) (i : Fin 3) :
    CMDiffAt ∞ (T% (F.b i)) y :=
  F.isLocalFrameOn_b.contMDiffAt F.isOpen_cod hy i

theorem bz_contMDiffAt {x : M} (hx : x ∈ U) (i : Fin 2) :
    CMDiffAt ∞ (T% (F.bz i)) x :=
  F.isLocalFrameOn_bz.contMDiffAt F.isOpen_dom hx i

theorem b_contMDiffOn_one (i : Fin 3) : CMDiff[U₀] 1 (T% (F.b i)) :=
  (F.isLocalFrameOn_b.contMDiffOn i).of_le (by simp)

theorem bz_contMDiffOn_one (i : Fin 2) : CMDiff[U] 1 (T% (F.bz i)) :=
  (F.isLocalFrameOn_bz.contMDiffOn i).of_le (by simp)

theorem b_mdifferentiableAt {y : M₀} (hy : y ∈ U₀) (i : Fin 3) :
    MDiffAt (T% (F.b i)) y :=
  (F.b_contMDiffAt hy i).mdifferentiableAt (by simp)

theorem bz_mdifferentiableAt {x : M} (hx : x ∈ U) (i : Fin 2) :
    MDiffAt (T% (F.bz i)) x :=
  (F.bz_contMDiffAt hx i).mdifferentiableAt (by simp)

theorem b_inner {y : M₀} (hy : y ∈ U₀) (i j : Fin 3) :
    inner ℝ (F.b i y) (F.b j y) = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp (F.orthonormal_b y hy)) i j

theorem bz_inner {x : M} (hx : x ∈ U) (i j : Fin 2) :
    inner ℝ (F.bz i x) (F.bz j x) = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp (F.orthonormal_bz x hx)) i j

theorem b_coeff_eq_inner {y : M₀} (hy : y ∈ U₀) (i : Fin 3) (v : TangentSpace I₀ y) :
    F.isLocalFrameOn_b.coeff i y v = inner ℝ (F.b i y) v :=
  F.isLocalFrameOn_b.coeff_eq_inner hy (F.orthonormal_b y hy) i v

theorem bz_coeff_eq_inner {x : M} (hx : x ∈ U) (i : Fin 2) (v : TangentSpace I x) :
    F.isLocalFrameOn_bz.coeff i x v = inner ℝ (F.bz i x) v :=
  F.isLocalFrameOn_bz.coeff_eq_inner hx (F.orthonormal_bz x hx) i v

theorem b_repr {y : M₀} (hy : y ∈ U₀) (v : TangentSpace I₀ y) :
    v = ∑ i : Fin 3, inner ℝ (F.b i y) v • F.b i y := by
  classical
  let s : Π z : M₀, TangentSpace I₀ z := fun z ↦ if hz : z = y then hz ▸ v else 0
  have h := F.isLocalFrameOn_b.coeff_sum_eq s hy
  simp only [s, ↓reduceDIte] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [F.b_coeff_eq_inner hy i v]

theorem bz_repr {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    v = ∑ i : Fin 2, inner ℝ (F.bz i x) v • F.bz i x := by
  classical
  let s : Π z : M, TangentSpace I z := fun z ↦ if hz : z = x then hz ▸ v else 0
  have h := F.isLocalFrameOn_bz.coeff_sum_eq s hx
  simp only [s, ↓reduceDIte] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [F.bz_coeff_eq_inner hx i v]

theorem b2_inner_mfderiv {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    inner ℝ (F.b 2 (f x)) (mfderiv I I₀ f x v) = 0 := by
  have hv := F.bz_repr hx v
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, F.tangent_adapted x hx]
  rw [Fin.sum_univ_two]
  have hy := F.mapsTo hx
  rw [F.b_inner hy 2 (0 : Fin 2).castSucc, F.b_inner hy 2 (1 : Fin 2).castSucc]
  simp

theorem b2_mem_orthogonal_range {x : M} (hx : x ∈ U) :
    F.b 2 (f x) ∈ (LinearMap.range (mfderiv I I₀ f x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  rw [real_inner_comm]
  exact F.b2_inner_mfderiv hx v

theorem starProjection_normal_eq {x : M} (hx : x ∈ U) (w : TangentSpace I₀ (f x)) :
    (LinearMap.range (mfderiv I I₀ f x).toLinearMap)ᗮ.starProjection w =
      inner ℝ (F.b 2 (f x)) w • F.b 2 (f x) := by
  let K := LinearMap.range (mfderiv I I₀ f x).toLinearMap
  have hy := F.mapsTo hx
  let w_tan : TangentSpace I₀ (f x) :=
    mfderiv I I₀ f x (inner ℝ (F.b 0 (f x)) w • F.bz 0 x + inner ℝ (F.b 1 (f x)) w • F.bz 1 x)
  have hw_tan_mem : w_tan ∈ K := LinearMap.mem_range_self _ _
  have hw_decomp : w = w_tan + inner ℝ (F.b 2 (f x)) w • F.b 2 (f x) := by
    have h := F.b_repr hy w
    rw [Fin.sum_univ_three] at h
    convert h using 1
    simp only [w_tan, map_add, map_smul, F.tangent_adapted x hx]
    rfl
  conv_lhs => rw [hw_decomp]
  rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hw_tan_mem, zero_add,
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.smul_mem _ _ (F.b2_mem_orthogonal_range hx))]

theorem starProjection_tangent_eq {x : M} (hx : x ∈ U) (w : TangentSpace I₀ (f x)) :
    (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection w =
      mfderiv I I₀ f x (inner ℝ (F.b 0 (f x)) w • F.bz 0 x +
        inner ℝ (F.b 1 (f x)) w • F.bz 1 x) := by
  let K := LinearMap.range (mfderiv I I₀ f x).toLinearMap
  have hsum := K.starProjection_add_starProjection_orthogonal w
  have hnorm := F.starProjection_normal_eq hx w
  have hy := F.mapsTo hx
  have hw := F.b_repr hy w
  rw [Fin.sum_univ_three] at hw
  have htan : K.starProjection w = w - Kᗮ.starProjection w := eq_sub_of_add_eq hsum
  rw [htan, hnorm]
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, F.tangent_adapted x hx,
    show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, F.b_inner hy 2 0, F.b_inner hy 2 1, F.b_inner hy 2 2]
  simp

/-! ### 2. Dual Coframes and Volume Forms -/

/-- The dual `1`-form `θ^i = ♭ b^i` on `M₀`, defined via the Riemannian metric. -/
def theta (i : Fin 3) : RoughForm I₀ M₀ ℝ 1 := fun y ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I₀ y) ℝ (0 : Fin 1)
    (innerSL ℝ (F.b i y) : TangentSpace I₀ y →L[ℝ] ℝ)

theorem theta_def (i : Fin 3) (y : M₀) :
    F.theta i y = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I₀ y) ℝ (0 : Fin 1)
      (innerSL ℝ (F.b i y) : TangentSpace I₀ y →L[ℝ] ℝ) := by rfl

@[simp]
theorem theta_apply (i : Fin 3) (y : M₀) (v : Fin 1 → TangentSpace I₀ y) :
    F.theta i y v = inner ℝ (F.b i y) (v 0) := by rfl

/-- The intrinsic dual `1`-form `θ_z^i = ♭ b_z^i` on `M`. -/
def thetaz (i : Fin 2) : RoughForm I M ℝ 1 := fun x ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (innerSL ℝ (F.bz i x) : TangentSpace I x →L[ℝ] ℝ)

theorem thetaz_def (i : Fin 2) (x : M) :
    F.thetaz i x = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (innerSL ℝ (F.bz i x) : TangentSpace I x →L[ℝ] ℝ) := by rfl

@[simp]
theorem thetaz_apply (i : Fin 2) (x : M) (v : Fin 1 → TangentSpace I x) :
    F.thetaz i x v = inner ℝ (F.bz i x) (v 0) := by rfl

theorem theta_apply_b {y : M₀} (hy : y ∈ U₀) (i j : Fin 3) :
    F.theta i y ![F.b j y] = if i = j then 1 else 0 := by
  simp [F.b_inner hy i j]

theorem thetaz_apply_bz {x : M} (hx : x ∈ U) (i j : Fin 2) :
    F.thetaz i x ![F.bz j x] = if i = j then 1 else 0 := by
  simp [F.bz_inner hx i j]

private theorem contMDiffAt_dualOneForm {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [RiemannianBundle (fun z : M' ↦ TangentSpace I' z)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun z : M' ↦ TangentSpace I' z)]
    {V : Π z : M', TangentSpace I' z} {z₀ : M'} (hV : CMDiffAt ∞ (T% V) z₀) :
    ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E' [⋀^Fin 1]→L[ℝ] ℝ) z
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I' z) ℝ (0 : Fin 1)
          (innerSL ℝ (V z) : TangentSpace I' z →L[ℝ] ℝ))) z₀ := by
  let _ : IsManifold I' (∞ + 1) M' := by simpa using (inferInstance : IsManifold I' ∞ M')
  simp only [contMDiffAt_section_iff,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    TauCeti.contMDiffAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  intro v
  let e := trivializationAt E' (TangentSpace I') z₀
  have he : e.baseSet ∈ 𝓝 z₀ :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E' (TangentSpace I') z₀)
  let s : Π z : M', TangentSpace I' z := fun z ↦
    ∑ j, (Module.finBasis ℝ E').repr (v 0) j • e.localFrame (Module.finBasis ℝ E') j z
  have hs : CMDiffAt ∞ (T% s) z₀ := ContMDiffAt.sum_section fun j _ ↦
    contMDiffAt_const.smul_section
      ((e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E') j).contMDiffAt he)
  have hinner : ContMDiffAt I' 𝓘(ℝ) ∞ (fun z ↦ inner ℝ (V z) (s z)) z₀ :=
    ContMDiffAt.inner_bundle (IB := I') hV hs
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  have heq : e.symmL ℝ z (v 0) = s z := by
    conv_lhs => rw [← (Module.finBasis ℝ E').sum_repr (v 0), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame _ hz j]
  change inner ℝ (V z) ((e.symmL ℝ z) (v 0)) = inner ℝ (V z) (s z)
  rw [heq]

theorem contMDiffAt_theta
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
    {y : M₀} (hy : y ∈ U₀) (i : Fin 3) :
    ContMDiffAt I₀ (I₀.prod 𝓘(ℝ, E₀ [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E₀ [⋀^Fin 1]→L[ℝ] ℝ) z (F.theta i z)) y :=
  contMDiffAt_dualOneForm (F.b_contMDiffAt hy i)

theorem contMDiffAt_thetaz
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : M} (hx : x ∈ U) (i : Fin 2) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (F.thetaz i z)) x :=
  contMDiffAt_dualOneForm (F.bz_contMDiffAt hx i)

/-- Pullback of `θ^i` (`i = 0, 1`) along `f` agrees with `θ_z^i` on `U` when `f` is an
isometric immersion. -/
theorem mpullback_theta_castSucc {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (i : Fin 2) :
    mpullback I I₀ f (F.theta i.castSucc) x = F.thetaz i x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [TauCeti.mpullback_apply, theta_apply, thetaz_apply, ← F.tangent_adapted x hx i,
    hf.inner_mfderiv]

/-- Pullback of `θ^2` along `f` vanishes on `U`. -/
theorem mpullback_theta_two {x : M} (hx : x ∈ U) :
    mpullback I I₀ f (F.theta 2) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [TauCeti.mpullback_apply, theta_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  exact F.b2_inner_mfderiv hx (v 0)

/-- The ambient volume `3`-form `Ξ₀ = θ^1 ∧ θ^2 ∧ θ^3` on `M₀`. -/
def ambientVol : RoughForm I₀ M₀ ℝ 3 :=
  RoughForm.wedgeFamily F.theta

theorem ambientVol_def : F.ambientVol = RoughForm.wedgeFamily F.theta := by rfl

theorem ambientVol_apply_b {y : M₀} (hy : y ∈ U₀) :
    F.ambientVol y (fun i ↦ F.b i y) = 1 := by
  rw [ambientVol, RoughForm.wedgeFamily_apply]
  have hmat : (Matrix.of fun i j : Fin 3 ↦ F.theta i y ![F.b j y]) = 1 := by
    ext i j
    simp [Matrix.one_apply, F.b_inner hy i j]
  rw [hmat, Matrix.det_one]

/-- The surface volume `2`-form `Ξ = θ_z^1 ∧ θ_z^2` on `M`. -/
def surfVol : RoughForm I M ℝ 2 :=
  RoughForm.wedgeFamily F.thetaz

theorem surfVol_def : F.surfVol = RoughForm.wedgeFamily F.thetaz := by rfl

theorem surfVol_eq_wedge : F.surfVol = (F.thetaz 0).wedge (F.thetaz 1) :=
  RoughForm.wedgeFamily_two F.thetaz

theorem surfVol_apply_bz {x : M} (hx : x ∈ U) :
    F.surfVol x (fun i ↦ F.bz i x) = 1 := by
  rw [surfVol, RoughForm.wedgeFamily_apply]
  have hmat : (Matrix.of fun i j : Fin 2 ↦ F.thetaz i x ![F.bz j x]) = 1 := by
    ext i j
    simp [Matrix.one_apply, F.bz_inner hx i j]
  rw [hmat, Matrix.det_one]

end FrameBasic

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
