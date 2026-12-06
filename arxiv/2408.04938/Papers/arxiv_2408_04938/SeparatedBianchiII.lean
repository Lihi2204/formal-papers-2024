module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert W. Scholtens, Marcello Seri, Holger
   Waalkens, Rien van de Weygaert, "Fundamental Cosmic Anisotropy and its Ramifications I:
   Killing vector fields and constructing their metric", arXiv:2408.04938 (v4),
   https://arxiv.org/abs/2408.04938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Bianchi.Defs
public import Papers.arxiv_2408_04938.Characteristics
public import Papers.arxiv_2408_04938.InvariantFrame

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Twice Bianchi II Examples and Diffeomorphism Analysis (Section 3.2)

Formalization of Subsection 3.2 (*Example II --- twice Bianchi II*) of Scholtens, Seri, Waalkens,
and van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields
and constructing their metric* (`arXiv:2408.04938v4`).

Coordinates `(x¹, x², x³)` on `ℝ³` are 0-indexed as `(x 0, x 1, x 2)` on `Fin 3 → ℝ`.

## Main definitions

* **Ryan--Shepley (RS) realization** (`rsPreKLA`, `invariantFrameRS`, `dualFrameRS`,
  `spatialMetricRS`): Bianchi II pre-KLA `ξ^RS` with `C_{12}^0 = 1`, its invariant frame
  normalized at `0`, dual coframe, and invariant spatial metric (`eq:stb2-1`).
* **Heisenberg (H) realization** (`hPreKLA`, `invariantFrameH`, `dualFrameH`, `spatialMetricH`):
  Bianchi II pre-KLA `ξ^H` with `C_{12}^0 = 1`, its invariant frame normalized at `0`, dual
  coframe, and invariant spatial metric (`eq:stb2-2`).
* **Pointwise transition matrix `φ(x)`** (`phiMatrix`): pointwise linear equivalence mapping
  `ξ^RS_a(x)` to `ξ^H_a(x)` with determinant `1`.
* **Global diffeomorphism `Φ_RSH`** (`phiRSH`): explicit `C^∞` diffeomorphism
  `Φ_RSH(x) = (x 1 - x 0 * x 2 / 2, x 2, x 0)` pushing forward both `ξ^RS ↦ ξ^H` and
  `X^RS ↦ X^H`.

## Main results

* `phiMatrix_mulVec_rsXi`, `phiMatrix_det`, `phiMatrix_not_jacobian`,
  `phiMatrix_not_map_invariantFrame`: verification that `φ(x)` maps `ξ^RS` to `ξ^H` with
  determinant `1`, is not the Jacobian matrix of any `C²` map (via mixed-partial symmetry), and
  fails to map `X^RS` to `X^H`.
* `rs_no_gl3Transform_to_h`, `rs_no_invertible_gl3Transform_to_h`: proof that no constant `GL(3)`
  matrix maps `ξ^RS` to `ξ^H`.
* `phiRSH_pushforward_rsXi`, `phiRSH_pushforward_invariantFrame`,
  `bianchiII_diffeomorphism_disproof`: verification that `Φ_RSH` pushes forward `ξ^RS ↦ ξ^H` and
  `X^RS ↦ X^H`, disproving the non-diffeomorphism claim at `corollaries.tex:94`.
* `spatialMetricRS_apply_coords`, `spatialMetricRS_isKilling`, `spatialMetricH_apply_coords`,
  `spatialMetricH_isKilling`: coordinate expansions and Killing vector field verifications for
  `eq:stb2-1` and `eq:stb2-2`.

## Source correspondence

* `corollaries.tex`:
  * Section 3.2 (`85-121`): RS and Heisenberg Bianchi II
    pre-KLAs, pointwise transition matrix `φ`, invariant frames, dual coframes, and spatial metrics.

## Formalization Notes

* **Non-diffeomorphism claim (`corollaries.tex:94`)**: the source text verifies that the pointwise
  linear map `φ(x)` (`corollaries.tex:92`) is not a Jacobian matrix (`phiMatrix_not_jacobian`) and
  does not map `X^RS` to `X^H` (`phiMatrix_not_map_invariantFrame`), and no constant `GL(3)`
  matrix transforms `ξ^RS` to `ξ^H` (`rs_no_invertible_gl3Transform_to_h`). However, the inference
  at `corollaries.tex:94` that *"there does not exist a diffeomorphism that connects the Lie
  algebras"* does not follow, because `φ(x)` only compares generators at identical coordinates; the
  global `C^∞` diffeomorphism `phiRSH` pushes forward `ξ^RS` identically to `ξ^H`
  (`phiRSH_pushforward_rsXi`) and `X^RS` to `X^H` (`phiRSH_pushforward_invariantFrame`).
* **Coefficient ordering in `eq:stb2-1` (`corollaries.tex:105-111`)**: `corollaries.tex:105` chooses
  `γ_{ij} = diag(a², b², c²)` in the dual coframes `{e^i}` (`e¹ = dx² - x¹ dx³`, `e² = dx³`,
  `e³ = dx¹`), whereas `eq:stb2-1` (`corollaries.tex:110`) writes
  `a² (dx¹)² + b² (dx³)² + c² (dx² - x¹ dx³)²` (interchanging `a` and `c`). Here `spatialMetricRS`
  matches `eq:stb2-1` verbatim via `Matrix.diagonal ![c ^ 2, b ^ 2, a ^ 2]`, and
  `spatialMetricRS_isKilling` holds for all nonzero `(a, b, c)`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter LieAlgebra Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

private def coordProjCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj i)

@[simp] private lemma coordProjCLM_apply (i : Fin 3) (v : Fin 3 → ℝ) :
    coordProjCLM i v = v i := rfl

@[simp] private lemma tangentSpaceCastModel_r3_apply (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x v = v := rfl

private lemma mlieBracket_r3_eq (x : Fin 3 → ℝ) (U V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {U' V' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hU : HasFDerivAt U U' x) (hV : HasFDerivAt V V' x) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y : Fin 3 → ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (U y))
      (fun y : Fin 3 → ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (V y)) x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (V' (U x) - U' (V x)) := by
  have h1 := congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := Fin 3 → ℝ)
    (V := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (U y))
    (W := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (V y))) x
  have h2 : VectorField.lieBracket ℝ U V x = V' (U x) - U' (V x) := by
    rw [VectorField.lieBracket, hU.fderiv, hV.fderiv]
  exact h1.trans h2

private def mkSmoothVecR3 (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hV : ContDiff ℝ ∞ V) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  ⟨fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (V x),
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := V)).2 hV⟩

private def smoothFormR3 (α : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ))
    (hα : ContDiff ℝ ∞ α) :
    SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ (α x).comp (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).toContinuousLinearMap,
      fun x₀ ↦ by
        rw [contMDiffAt_hom_bundle]
        refine ⟨contMDiffAt_id, hα.contDiffAt.contMDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ ?_)⟩
        ext v
        simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_apply]
        have hsymm := TangentBundle.symmL_model_space (𝕜 := ℝ) (F := Fin 3 → ℝ) x₀ y
        change α y (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y
          ((trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀).symmL ℝ y v)) =
          α y v
        rw [hsymm]; rfl⟩

@[simp] private lemma smoothFormR3_apply (α : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ))
    (hα : ContDiff ℝ ∞ α) (x : Fin 3 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (smoothFormR3 α hα).1 x ![v] = α x v := by
  rw [smoothFormR3, SmoothForm.degreeOneEquiv_symm_apply_apply]; rfl

private lemma isUnit_diag3_sq_det {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsUnit (Matrix.diagonal ![a ^ 2, b ^ 2, c ^ 2]).det := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
    (pow_ne_zero 2 hc)).isUnit

private lemma isSymm_diag3 (d : Fin 3 → ℝ) : (Matrix.diagonal d).IsSymm :=
  Matrix.isSymm_diagonal d

private lemma bianchiII_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.II.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-! ### 1. Ryan--Shepley (RS) Bianchi II Realization -/

section RyanShepley

/-- Coordinate functions of the Ryan--Shepley Bianchi II pre-KLA generators (`corollaries.tex:88`):
`ξ^RS_1 = ∂_2`, `ξ^RS_2 = ∂_3`, `ξ^RS_3 = ∂_1 + x^3 ∂_2`. -/
def rsXiFun (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 0, 1], ![1, x 2, 0]] a

@[simp, grind =] theorem rsXiFun_zero (x : Fin 3 → ℝ) : rsXiFun 0 x = ![0, 1, 0] := by rfl
@[simp, grind =] theorem rsXiFun_one (x : Fin 3 → ℝ) : rsXiFun 1 x = ![0, 0, 1] := by rfl
@[simp, grind =] theorem rsXiFun_two (x : Fin 3 → ℝ) : rsXiFun 2 x = ![1, x 2, 0] := by rfl

private def rsXiDeriv : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0, 0, (coordProjCLM 2).smulRight ![0, 1, 0]]

private lemma rsXiFun_hasFDerivAt (x : Fin 3 → ℝ) (a : Fin 3) :
    HasFDerivAt (rsXiFun a) (rsXiDeriv a) x := by
  fin_cases a
  · exact hasFDerivAt_const _ x
  · exact hasFDerivAt_const _ x
  · have h2 : rsXiFun 2 = fun y : Fin 3 → ℝ ↦
        ![1, 0, 0] + y 2 • (![0, 1, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp
    change HasFDerivAt (rsXiFun 2) (rsXiDeriv 2) x
    rw [h2]
    refine (((hasFDerivAt_const (![1, 0, 0] : Fin 3 → ℝ) x).add
      ((coordProjCLM 2).hasFDerivAt.smul_const (![0, 1, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [rsXiDeriv]

/-- Smooth sections of the RS Bianchi II pre-KLA generators on `Fin 3 → ℝ`. -/
def rsXi (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  mkSmoothVecR3 (rsXiFun a) (by
    fin_cases a
    · exact contDiff_const
    · exact contDiff_const
    · have h2 : rsXiFun 2 = fun y : Fin 3 → ℝ ↦
          ![1, 0, 0] + y 2 • (![0, 1, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp
      change ContDiff ℝ ∞ (rsXiFun 2)
      rw [h2]
      exact contDiff_const.add ((coordProjCLM 2).contDiff.smul contDiff_const))

@[simp, grind =] theorem rsXi_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    (rsXi a x : Fin 3 → ℝ) = rsXiFun a x := by rfl

private def rsFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 2, v 0 + v 2 * x 2, v 1]
  invFun w := ![w 1 - x 2 * w 0, w 2, w 0]
  left_inv v := by ext k; fin_cases k <;> simp; ring
  right_inv w := by ext k; fin_cases k <;> simp; ring
  map_add' u v := by ext k; fin_cases k <;> simp; ring
  map_smul' r v := by ext k; fin_cases k <;> simp; ring

/-- **Ryan--Shepley (RS) Bianchi II pre-KLA** (`corollaries.tex:88-90`) with Table 2 Bianchi II
structure constants `C_{12}^0 = 1`. -/
def rsPreKLA : PreKLA 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) where
  ξ := rsXi
  frameAt x := ((Pi.basisFun ℝ (Fin 3)).map (rsFrameEquiv x)).map
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [rsFrameEquiv]
  structConst := BianchiTable2Type.II.structConst
  bracket_eq a b x := by
    have hbr := mlieBracket_r3_eq x (rsXiFun a) (rsXiFun b)
      (rsXiFun_hasFDerivAt x a) (rsXiFun_hasFDerivAt x b)
    have hsum : (∑ c : Fin 3, BianchiTable2Type.II.structConst a b c •
          (rsXi c x : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)) =
        (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm
          (∑ c : Fin 3, BianchiTable2Type.II.structConst a b c • rsXiFun c x) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [map_smul]; rfl
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (rsXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (rsXiFun b y)) x = _
    rw [hbr, hsum]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [Fin.sum_univ_three, bianchiII_structConst_val, rsXiDeriv]

@[simp, grind =] theorem rsPreKLA_ξ (a : Fin 3) : rsPreKLA.ξ a = rsXi a := by rfl

@[simp, grind =] theorem rsPreKLA_structConst :
    rsPreKLA.structConst = BianchiTable2Type.II.structConst := by rfl

/-- Coordinate functions of the RS invariant frame (`corollaries.tex:98`):
`X^RS_1 = ∂_2`, `X^RS_2 = x^1 ∂_2 + ∂_3`, `X^RS_3 = ∂_1`. -/
def rsXFun (i : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, x 0, 1], ![1, 0, 0]] i

@[simp, grind =] theorem rsXFun_zero (x : Fin 3 → ℝ) : rsXFun 0 x = ![0, 1, 0] := by rfl
@[simp, grind =] theorem rsXFun_one (x : Fin 3 → ℝ) : rsXFun 1 x = ![0, x 0, 1] := by rfl
@[simp, grind =] theorem rsXFun_two (x : Fin 3 → ℝ) : rsXFun 2 x = ![1, 0, 0] := by rfl

private def rsXDeriv : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0, (coordProjCLM 0).smulRight ![0, 1, 0], 0]

private lemma rsXFun_hasFDerivAt (x : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (rsXFun i) (rsXDeriv i) x := by
  fin_cases i
  · exact hasFDerivAt_const _ x
  · have h1 : rsXFun 1 = fun y : Fin 3 → ℝ ↦
        ![0, 0, 1] + y 0 • (![0, 1, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp
    change HasFDerivAt (rsXFun 1) (rsXDeriv 1) x
    rw [h1]
    refine (((hasFDerivAt_const (![0, 0, 1] : Fin 3 → ℝ) x).add
      ((coordProjCLM 0).hasFDerivAt.smul_const (![0, 1, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [rsXDeriv]
  · exact hasFDerivAt_const _ x

/-- Smooth sections of the RS invariant frame. -/
def rsX (i : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  mkSmoothVecR3 (rsXFun i) (by
    fin_cases i
    · exact contDiff_const
    · have h1 : rsXFun 1 = fun y : Fin 3 → ℝ ↦
          ![0, 0, 1] + y 0 • (![0, 1, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp
      change ContDiff ℝ ∞ (rsXFun 1)
      rw [h1]
      exact contDiff_const.add ((coordProjCLM 0).contDiff.smul contDiff_const)
    · exact contDiff_const)

@[simp, grind =] theorem rsX_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    (rsX i x : Fin 3 → ℝ) = rsXFun i x := by rfl

private def rsIFFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 2, v 0 + v 1 * x 0, v 1]
  invFun w := ![w 1 - x 0 * w 2, w 2, w 0]
  left_inv v := by ext k; fin_cases k <;> simp; ring
  right_inv w := by ext k; fin_cases k <;> simp; ring
  map_add' u v := by ext k; fin_cases k <;> simp; ring
  map_smul' r v := by ext k; fin_cases k <;> simp; ring

/-- **RS invariant frame** (`corollaries.tex:98`) normalized at `0`. -/
def invariantFrameRS : InvariantFrame rsPreKLA where
  X := rsX
  commute a i x := by
    have hbr := mlieBracket_r3_eq x (rsXiFun a) (rsXFun i)
      (rsXiFun_hasFDerivAt x a) (rsXFun_hasFDerivAt x i)
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (rsXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (rsXFun i y)) x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm 0
    rw [hbr]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun k ↦ ?_)
    fin_cases a <;> fin_cases i <;> fin_cases k <;> simp [rsXiDeriv, rsXDeriv]
  frameAt x := ((Pi.basisFun ℝ (Fin 3)).map (rsIFFrameEquiv x)).map
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [rsIFFrameEquiv]

@[simp] theorem invariantFrameRS_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    (invariantFrameRS.X i x : Fin 3 → ℝ) = rsXFun i x := by rfl

/-- Normalization `X^RS_i(0) = ξ^RS_i(0)` at `0`. -/
theorem invariantFrameRS_normalized (i : Fin 3) :
    invariantFrameRS.X i 0 = rsPreKLA.ξ i 0 := by
  refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) 0).injective ?_
  fin_cases i <;> ext k <;> fin_cases k <;> simp

private lemma dualFrameRS_smooth0 :
    ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ coordProjCLM 1 + (-x 0) • coordProjCLM 2) :=
  contDiff_const.add ((-coordProjCLM 0).contDiff.smul contDiff_const)

/-- **RS dual coframe** (`corollaries.tex:102`):
`e^1 = dx^2 - x^1 dx^3`, `e^2 = dx^3`, `e^3 = dx^1`. -/
def dualFrameRS : DualFrame rsPreKLA invariantFrameRS where
  e :=
    ![smoothFormR3 (fun x ↦ coordProjCLM 1 + (-x 0) • coordProjCLM 2) dualFrameRS_smooth0,
      smoothFormR3 (fun _ ↦ coordProjCLM 2) contDiff_const,
      smoothFormR3 (fun _ ↦ coordProjCLM 0) contDiff_const]
  pair_eq i j x := by
    fin_cases i <;> fin_cases j <;> (dsimp; rw [smoothFormR3_apply])
    · change 1 + -x 0 * 0 = 1; ring
    · change x 0 + -x 0 * 1 = 0; ring
    · change 0 + -x 0 * 0 = 0; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

@[simp, grind =] theorem dualFrameRS_apply_zero (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (dualFrameRS.e 0).1 x ![v] = v 1 + (-x 0) * v 2 := by
  rw [dualFrameRS]; dsimp; rw [smoothFormR3_apply]; rfl
@[simp, grind =] theorem dualFrameRS_apply_one (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (dualFrameRS.e 1).1 x ![v] = v 2 := by
  rw [dualFrameRS]; dsimp; rw [smoothFormR3_apply]; rfl
@[simp, grind =] theorem dualFrameRS_apply_two (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (dualFrameRS.e 2).1 x ![v] = v 0 := by
  rw [dualFrameRS]; dsimp; rw [smoothFormR3_apply]; rfl

/-- **RS spatial metric** (`eq:stb2-1`, `corollaries.tex:107-112`):
`dℓ_RS² = a_RS² (dx¹)² + b_RS² (dx³)² + c_RS² (dx² - x¹ dx³)²`. -/
def spatialMetricRS {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := Fin 3 → ℝ) :=
  spatialMetric dualFrameRS (Matrix.diagonal ![c ^ 2, b ^ 2, a ^ 2])
    (isSymm_diag3 _) (isUnit_diag3_sq_det hc hb ha)

theorem spatialMetricRS_apply_coords {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (x : Fin 3 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    spatialMetricRS ha hb hc x u v =
      a ^ 2 * (u 0 * v 0) + b ^ 2 * (u 2 * v 2) +
        c ^ 2 * ((u 1 - x 0 * u 2) * (v 1 - x 0 * v 2)) := by
  rw [spatialMetricRS, spatialMetric_apply]
  simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
    Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dualFrameRS_apply_zero, dualFrameRS_apply_one, dualFrameRS_apply_two, zero_mul, add_zero,
    zero_add]
  ring

theorem spatialMetricRS_isKilling {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (k : Fin 3) :
    (spatialMetricRS ha hb hc).IsKillingField
      (spatialMetricRS ha hb hc).leviCivitaConnection (rsPreKLA.ξ k) :=
  isKillingField_spatialMetric rsPreKLA dualFrameRS _ _ _
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection _) k

end RyanShepley

/-! ### 2. Heisenberg (H) Bianchi II Realization -/

section Heisenberg

/-- Coordinate functions of the Heisenberg Bianchi II pre-KLA generators (`corollaries.tex:88`):
`ξ^H_1 = ∂_1`, `ξ^H_2 = ∂_2 - (1/2) x^3 ∂_1`, `ξ^H_3 = ∂_3 + (1/2) x^2 ∂_1`. -/
def hXiFun (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![1, 0, 0], ![-x 2 / 2, 1, 0], ![x 1 / 2, 0, 1]] a

@[simp, grind =] theorem hXiFun_zero (x : Fin 3 → ℝ) : hXiFun 0 x = ![1, 0, 0] := by rfl
@[simp, grind =] theorem hXiFun_one (x : Fin 3 → ℝ) : hXiFun 1 x = ![-x 2 / 2, 1, 0] := by rfl
@[simp, grind =] theorem hXiFun_two (x : Fin 3 → ℝ) : hXiFun 2 x = ![x 1 / 2, 0, 1] := by rfl

private def hXiDeriv : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0,
    ((-(1 / 2 : ℝ)) • coordProjCLM 2).smulRight ![1, 0, 0],
    ((1 / 2 : ℝ) • coordProjCLM 1).smulRight ![1, 0, 0]]

private lemma hXiFun_hasFDerivAt (x : Fin 3 → ℝ) (a : Fin 3) :
    HasFDerivAt (hXiFun a) (hXiDeriv a) x := by
  fin_cases a
  · exact hasFDerivAt_const _ x
  · have h1 : hXiFun 1 = fun y : Fin 3 → ℝ ↦
        ![0, 1, 0] + ((-(1 / 2 : ℝ)) * y 2) • (![1, 0, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp; ring
    change HasFDerivAt (hXiFun 1) (hXiDeriv 1) x
    rw [h1]
    refine (((hasFDerivAt_const (![0, 1, 0] : Fin 3 → ℝ) x).add
      (((-(1 / 2 : ℝ)) • coordProjCLM 2).hasFDerivAt.smul_const
        (![1, 0, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [hXiDeriv]
  · have h2 : hXiFun 2 = fun y : Fin 3 → ℝ ↦
        ![0, 0, 1] + ((1 / 2 : ℝ) * y 1) • (![1, 0, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp; ring
    change HasFDerivAt (hXiFun 2) (hXiDeriv 2) x
    rw [h2]
    refine (((hasFDerivAt_const (![0, 0, 1] : Fin 3 → ℝ) x).add
      (((1 / 2 : ℝ) • coordProjCLM 1).hasFDerivAt.smul_const
        (![1, 0, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [hXiDeriv]

/-- Smooth sections of the Heisenberg Bianchi II pre-KLA generators on `Fin 3 → ℝ`. -/
def hXi (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  mkSmoothVecR3 (hXiFun a) (by
    fin_cases a
    · exact contDiff_const
    · have h1 : hXiFun 1 = fun y : Fin 3 → ℝ ↦
          ![0, 1, 0] + ((-(1 / 2 : ℝ)) * y 2) • (![1, 0, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp; ring
      change ContDiff ℝ ∞ (hXiFun 1)
      rw [h1]
      exact contDiff_const.add (((-(1 / 2 : ℝ)) • coordProjCLM 2).contDiff.smul contDiff_const)
    · have h2 : hXiFun 2 = fun y : Fin 3 → ℝ ↦
          ![0, 0, 1] + ((1 / 2 : ℝ) * y 1) • (![1, 0, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp; ring
      change ContDiff ℝ ∞ (hXiFun 2)
      rw [h2]
      exact contDiff_const.add (((1 / 2 : ℝ) • coordProjCLM 1).contDiff.smul contDiff_const))

@[simp, grind =] theorem hXi_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    (hXi a x : Fin 3 → ℝ) = hXiFun a x := by rfl

private def hFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0 - (x 2 / 2) * v 1 + (x 1 / 2) * v 2, v 1, v 2]
  invFun w := ![w 0 + (x 2 / 2) * w 1 - (x 1 / 2) * w 2, w 1, w 2]
  left_inv v := by ext k; fin_cases k <;> simp; ring
  right_inv w := by ext k; fin_cases k <;> simp; ring
  map_add' u v := by ext k; fin_cases k <;> simp; ring
  map_smul' r v := by ext k; fin_cases k <;> simp; ring

/-- **Heisenberg (H) Bianchi II pre-KLA** (`corollaries.tex:88-90`) with Table 2 Bianchi II
structure constants `C_{12}^0 = 1`. -/
def hPreKLA : PreKLA 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) where
  ξ := hXi
  frameAt x := ((Pi.basisFun ℝ (Fin 3)).map (hFrameEquiv x)).map
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [hFrameEquiv]; ring
  structConst := BianchiTable2Type.II.structConst
  bracket_eq a b x := by
    have hbr := mlieBracket_r3_eq x (hXiFun a) (hXiFun b)
      (hXiFun_hasFDerivAt x a) (hXiFun_hasFDerivAt x b)
    have hsum : (∑ c : Fin 3, BianchiTable2Type.II.structConst a b c •
          (hXi c x : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)) =
        (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm
          (∑ c : Fin 3, BianchiTable2Type.II.structConst a b c • hXiFun c x) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [map_smul]; rfl
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (hXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (hXiFun b y)) x = _
    rw [hbr, hsum]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [Fin.sum_univ_three, bianchiII_structConst_val, hXiDeriv] <;> ring

@[simp, grind =] theorem hPreKLA_ξ (a : Fin 3) : hPreKLA.ξ a = hXi a := by rfl

@[simp, grind =] theorem hPreKLA_structConst :
    hPreKLA.structConst = BianchiTable2Type.II.structConst := by rfl

/-- Coordinate functions of the Heisenberg invariant frame (`corollaries.tex:98`):
`X^H_1 = ∂_1`, `X^H_2 = ∂_2 + (1/2) x^3 ∂_1`, `X^H_3 = ∂_3 - (1/2) x^2 ∂_1`. -/
def hXFun (i : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![1, 0, 0], ![x 2 / 2, 1, 0], ![-x 1 / 2, 0, 1]] i

@[simp, grind =] theorem hXFun_zero (x : Fin 3 → ℝ) : hXFun 0 x = ![1, 0, 0] := by rfl
@[simp, grind =] theorem hXFun_one (x : Fin 3 → ℝ) : hXFun 1 x = ![x 2 / 2, 1, 0] := by rfl
@[simp, grind =] theorem hXFun_two (x : Fin 3 → ℝ) : hXFun 2 x = ![-x 1 / 2, 0, 1] := by rfl

private def hXDeriv : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0,
    ((1 / 2 : ℝ) • coordProjCLM 2).smulRight ![1, 0, 0],
    ((-(1 / 2 : ℝ)) • coordProjCLM 1).smulRight ![1, 0, 0]]

private lemma hXFun_hasFDerivAt (x : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (hXFun i) (hXDeriv i) x := by
  fin_cases i
  · exact hasFDerivAt_const _ x
  · have h1 : hXFun 1 = fun y : Fin 3 → ℝ ↦
        ![0, 1, 0] + ((1 / 2 : ℝ) * y 2) • (![1, 0, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp; ring
    change HasFDerivAt (hXFun 1) (hXDeriv 1) x
    rw [h1]
    refine (((hasFDerivAt_const (![0, 1, 0] : Fin 3 → ℝ) x).add
      (((1 / 2 : ℝ) • coordProjCLM 2).hasFDerivAt.smul_const
        (![1, 0, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [hXDeriv]
  · have h2 : hXFun 2 = fun y : Fin 3 → ℝ ↦
        ![0, 0, 1] + ((-(1 / 2 : ℝ)) * y 1) • (![1, 0, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp; ring
    change HasFDerivAt (hXFun 2) (hXDeriv 2) x
    rw [h2]
    refine (((hasFDerivAt_const (![0, 0, 1] : Fin 3 → ℝ) x).add
      (((-(1 / 2 : ℝ)) • coordProjCLM 1).hasFDerivAt.smul_const
        (![1, 0, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [hXDeriv]

/-- Smooth sections of the Heisenberg invariant frame. -/
def hX (i : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  mkSmoothVecR3 (hXFun i) (by
    fin_cases i
    · exact contDiff_const
    · have h1 : hXFun 1 = fun y : Fin 3 → ℝ ↦
          ![0, 1, 0] + ((1 / 2 : ℝ) * y 2) • (![1, 0, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp; ring
      change ContDiff ℝ ∞ (hXFun 1)
      rw [h1]
      exact contDiff_const.add (((1 / 2 : ℝ) • coordProjCLM 2).contDiff.smul contDiff_const)
    · have h2 : hXFun 2 = fun y : Fin 3 → ℝ ↦
          ![0, 0, 1] + ((-(1 / 2 : ℝ)) * y 1) • (![1, 0, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp; ring
      change ContDiff ℝ ∞ (hXFun 2)
      rw [h2]
      exact contDiff_const.add (((-(1 / 2 : ℝ)) • coordProjCLM 1).contDiff.smul contDiff_const))

@[simp, grind =] theorem hX_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    (hX i x : Fin 3 → ℝ) = hXFun i x := by rfl

private def hIFFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0 + (x 2 / 2) * v 1 - (x 1 / 2) * v 2, v 1, v 2]
  invFun w := ![w 0 - (x 2 / 2) * w 1 + (x 1 / 2) * w 2, w 1, w 2]
  left_inv v := by ext k; fin_cases k <;> simp; ring
  right_inv w := by ext k; fin_cases k <;> simp; ring
  map_add' u v := by ext k; fin_cases k <;> simp; ring
  map_smul' r v := by ext k; fin_cases k <;> simp; ring

/-- **Heisenberg invariant frame** (`corollaries.tex:98`) normalized at `0`. -/
def invariantFrameH : InvariantFrame hPreKLA where
  X := hX
  commute a i x := by
    have hbr := mlieBracket_r3_eq x (hXiFun a) (hXFun i)
      (hXiFun_hasFDerivAt x a) (hXFun_hasFDerivAt x i)
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (hXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (hXFun i y)) x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm 0
    rw [hbr]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun k ↦ ?_)
    fin_cases a <;> fin_cases i <;> fin_cases k <;> simp [hXiDeriv, hXDeriv]
  frameAt x := ((Pi.basisFun ℝ (Fin 3)).map (hIFFrameEquiv x)).map
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [hIFFrameEquiv]; ring

@[simp] theorem invariantFrameH_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    (invariantFrameH.X i x : Fin 3 → ℝ) = hXFun i x := by rfl

/-- Normalization `X^H_i(0) = ξ^H_i(0)` at `0`. -/
theorem invariantFrameH_normalized (i : Fin 3) :
    invariantFrameH.X i 0 = hPreKLA.ξ i 0 := by
  refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) 0).injective ?_
  fin_cases i <;> ext k <;> fin_cases k <;> simp

private lemma dualFrameH_smooth0 :
    ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦
      coordProjCLM 0 + (x 1 / 2) • coordProjCLM 2 + (-x 2 / 2) • coordProjCLM 1) :=
  (contDiff_const.add (((coordProjCLM 1).contDiff.div_const 2).smul contDiff_const)).add
    (((coordProjCLM 2).contDiff.neg.div_const 2).smul contDiff_const)

/-- **Heisenberg dual coframe** (`corollaries.tex:102`):
`e^1 = dx^1 + (1/2)(x^2 dx^3 - x^3 dx^2)`, `e^2 = dx^2`, `e^3 = dx^3`. -/
def dualFrameH : DualFrame hPreKLA invariantFrameH where
  e :=
    ![smoothFormR3 (fun x ↦
          coordProjCLM 0 + (x 1 / 2) • coordProjCLM 2 + (-x 2 / 2) • coordProjCLM 1)
        dualFrameH_smooth0,
      smoothFormR3 (fun _ ↦ coordProjCLM 1) contDiff_const,
      smoothFormR3 (fun _ ↦ coordProjCLM 2) contDiff_const]
  pair_eq i j x := by
    fin_cases i <;> fin_cases j <;> (dsimp; rw [smoothFormR3_apply])
    · change 1 + (x 1 / 2) * 0 + (-x 2 / 2) * 0 = 1; ring
    · change x 2 / 2 + (x 1 / 2) * 0 + (-x 2 / 2) * 1 = 0; ring
    · change -x 1 / 2 + (x 1 / 2) * 1 + (-x 2 / 2) * 0 = 0; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

@[simp, grind =] theorem dualFrameH_apply_zero (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (dualFrameH.e 0).1 x ![v] = v 0 + (x 1 / 2) * v 2 + (-x 2 / 2) * v 1 := by
  rw [dualFrameH]; dsimp; rw [smoothFormR3_apply]; rfl
@[simp, grind =] theorem dualFrameH_apply_one (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (dualFrameH.e 1).1 x ![v] = v 1 := by
  rw [dualFrameH]; dsimp; rw [smoothFormR3_apply]; rfl
@[simp, grind =] theorem dualFrameH_apply_two (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (dualFrameH.e 2).1 x ![v] = v 2 := by
  rw [dualFrameH]; dsimp; rw [smoothFormR3_apply]; rfl

/-- **Heisenberg spatial metric** (`eq:stb2-2`, `corollaries.tex:114-119`):
`dℓ_H² = a_H² (dx¹ + (1/2)(x² dx³ - x³ dx²))² + b_H² (dx²)² + c_H² (dx³)²`. -/
def spatialMetricH {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := Fin 3 → ℝ) :=
  spatialMetric dualFrameH (Matrix.diagonal ![a ^ 2, b ^ 2, c ^ 2])
    (isSymm_diag3 _) (isUnit_diag3_sq_det ha hb hc)

theorem spatialMetricH_apply_coords {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (x : Fin 3 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    spatialMetricH ha hb hc x u v =
      a ^ 2 * ((u 0 + (1 / 2) * (x 1 * u 2 - x 2 * u 1)) *
          (v 0 + (1 / 2) * (x 1 * v 2 - x 2 * v 1))) +
        b ^ 2 * (u 1 * v 1) + c ^ 2 * (u 2 * v 2) := by
  rw [spatialMetricH, spatialMetric_apply]
  simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
    Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dualFrameH_apply_zero, dualFrameH_apply_one, dualFrameH_apply_two, zero_mul, add_zero,
    zero_add]
  ring

theorem spatialMetricH_isKilling {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (k : Fin 3) :
    (spatialMetricH ha hb hc).IsKillingField
      (spatialMetricH ha hb hc).leviCivitaConnection (hPreKLA.ξ k) :=
  isKillingField_spatialMetric hPreKLA dualFrameH _ _ _
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection _) k

end Heisenberg

/-! ### 3. Pointwise Transition Matrix `φ(x)` and Diffeomorphism Analysis -/

section PointwiseMapAndDiffeomorphism

/-- Pointwise linear transition matrix `φ(x)` (`corollaries.tex:92`) mapping `ξ^RS_a(x)` to
`ξ^H_a(x)`. -/
def phiMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 1 / 2 - x 2, 1, -x 2 / 2; 0, 0, 1; 1, 0, 0]

theorem phiMatrix_det (x : Fin 3 → ℝ) : (phiMatrix x).det = 1 := by
  simp [phiMatrix, Matrix.det_fin_three]

theorem phiMatrix_mulVec_rsXi (a : Fin 3) (x : Fin 3 → ℝ) :
    phiMatrix x *ᵥ rsXiFun a x = hXiFun a x := by
  fin_cases a <;> ext k <;> fin_cases k <;>
    simp [phiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private def phiConstPart : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' !![(0 : ℝ), 1, 0; 0, 0, 1; 1, 0, 0]).toContinuousLinearMap

private def phiLinPart : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ![(x 1 / 2 - x 2) * v 0 + (-x 2 / 2) * v 2, 0, 0]
          map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring
          map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp; ring }
      map_add' := fun x y ↦ by
        ext v k; fin_cases k <;> simp; ring
      map_smul' := fun r x ↦ by
        ext v k; fin_cases k <;> simp; ring }

private lemma phiMatrix_toLin_eq (x : Fin 3 → ℝ) :
    (Matrix.toLin' (phiMatrix x)).toContinuousLinearMap = phiConstPart + phiLinPart x := by
  ext v k
  simp only [phiConstPart, phiLinPart, add_apply]
  fin_cases k <;> simp [phiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **Non-Jacobian obstruction (`corollaries.tex:94`)**: `φ(x)` is not the Jacobian matrix of any
`C²` map `Φ : ℝ³ → ℝ³`, since mixed second partial derivatives `∂²Φ⁰/∂x¹∂x⁰ = 1/2` and
`∂²Φ⁰/∂x⁰∂x¹ = 0` fail to commute. -/
theorem phiMatrix_not_jacobian :
    ¬ ∃ Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ 2 Φ ∧
      ∀ x, fderiv ℝ Φ x = (Matrix.toLin' (phiMatrix x)).toContinuousLinearMap := by
  rintro ⟨Φ, hΦ, hf⟩
  have hsymm : IsSymmSndFDerivAt ℝ Φ 0 :=
    (hΦ.contDiffAt (x := 0)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have heq : fderiv ℝ Φ = (fun _ ↦ phiConstPart) + ⇑phiLinPart :=
    funext fun x ↦ (hf x).trans (phiMatrix_toLin_eq x)
  have hderiv : fderiv ℝ (fderiv ℝ Φ) 0 = 0 + phiLinPart := by
    rw [heq]
    exact ((hasFDerivAt_const phiConstPart 0).add phiLinPart.hasFDerivAt).fderiv
  have hcomm := hsymm.eq (Pi.single 1 (1 : ℝ)) (Pi.single 0 (1 : ℝ))
  rw [hderiv, zero_add] at hcomm
  have h0 := congrFun hcomm 0
  simp [phiLinPart] at h0

/-- Direct calculation (`corollaries.tex:100`, footnote): `φ(x)` does NOT map the RS invariant
frame to the Heisenberg invariant frame. -/
theorem phiMatrix_not_map_invariantFrame :
    ∃ i x, Matrix.toLin' (phiMatrix x) (invariantFrameRS.X i x) ≠ invariantFrameH.X i x := by
  refine ⟨1, ![1, 0, 0], fun h ↦ ?_⟩
  change (Matrix.toLin' (phiMatrix ![1, 0, 0])) (rsXFun 1 ![1, 0, 0]) = hXFun 1 ![1, 0, 0] at h
  rw [Matrix.toLin'_apply] at h
  have h0 := congrFun h 0
  simp [phiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0

/-- **Non-existence of constant `GL(3)` map (`corollaries.tex:90-94`)**: there is no constant
matrix `M : Matrix (Fin 3) (Fin 3) ℝ` mapping `rsPreKLA.ξ` to `hPreKLA.ξ`. -/
theorem rs_no_gl3Transform_to_h :
    ¬ ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      ∀ a x, ∑ b : Fin 3, M a b • (rsPreKLA.ξ b x) = hPreKLA.ξ a x := by
  rintro ⟨M, hM⟩
  have h0 : ∑ b : Fin 3, M 1 b • rsXiFun b 0 = hXiFun 1 0 := hM 1 0
  have hm10 : M 1 0 = 1 := by
    have := congrFun h0 1
    simpa [Fin.sum_univ_three] using this
  have hm11 : M 1 1 = 0 := by
    have := congrFun h0 2
    simpa [Fin.sum_univ_three] using this
  have hm12 : M 1 2 = 0 := by
    have := congrFun h0 0
    simpa [Fin.sum_univ_three] using this
  have h2 : ∑ b : Fin 3, M 1 b • rsXiFun b ![0, 0, 2] = hXiFun 1 ![0, 0, 2] :=
    hM 1 ![0, 0, 2]
  have hcoord0 := congrFun h2 0
  simp [Fin.sum_univ_three, hm10, hm11, hm12] at hcoord0

/-- Invertible `GL(3)` corollary of `rs_no_gl3Transform_to_h`. -/
theorem rs_no_invertible_gl3Transform_to_h :
    ¬ ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (_ : IsUnit M.det),
      ∀ a x, ∑ b : Fin 3, M a b • (rsPreKLA.ξ b x) = hPreKLA.ξ a x :=
  fun ⟨M, _, hM⟩ ↦ rs_no_gl3Transform_to_h ⟨M, hM⟩

private def phiRSHEquiv : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) where
  toFun x := ![x 1 - (1 / 2 : ℝ) * x 0 * x 2, x 2, x 0]
  invFun y := ![y 2, y 0 + (1 / 2 : ℝ) * y 1 * y 2, y 1]
  left_inv x := by ext k; fin_cases k <;> simp; ring
  right_inv y := by ext k; fin_cases k <;> simp; ring

private lemma phiRSHEquiv_contDiff : ContDiff ℝ ∞ phiRSHEquiv := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact (coordProjCLM 1).contDiff.sub
      ((contDiff_const.mul (coordProjCLM 0).contDiff).mul (coordProjCLM 2).contDiff)
  · exact (coordProjCLM 2).contDiff
  · exact (coordProjCLM 0).contDiff

private lemma phiRSHEquiv_symm_contDiff : ContDiff ℝ ∞ phiRSHEquiv.symm := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact (coordProjCLM 2).contDiff
  · exact (coordProjCLM 0).contDiff.add
      ((contDiff_const.mul (coordProjCLM 1).contDiff).mul (coordProjCLM 2).contDiff)
  · exact (coordProjCLM 1).contDiff

/-- **Global `C^∞` diffeomorphism `Φ_RSH` (`corollaries.tex:94`)**:
`Φ_RSH(x¹, x², x³) = (x² - (1/2) x¹ x³, x³, x¹)` with inverse
`Φ_RSH⁻¹(y¹, y², y³) = (y³, y¹ + (1/2) y² y³, y²)`. -/
def phiRSH : (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ) where
  toEquiv := phiRSHEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.2 phiRSHEquiv_contDiff
  contMDiff_invFun := contMDiff_iff_contDiff.2 phiRSHEquiv_symm_contDiff

@[simp, grind =] theorem phiRSH_apply (x : Fin 3 → ℝ) :
    phiRSH x = ![x 1 - (1 / 2 : ℝ) * x 0 * x 2, x 2, x 0] := by rfl

@[simp, grind =] theorem phiRSH_symm_apply (y : Fin 3 → ℝ) :
    phiRSH.symm y = ![y 2, y 0 + (1 / 2 : ℝ) * y 1 * y 2, y 1] := by rfl

private def phiRSHDeriv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 1 - (1 / 2 : ℝ) * (v 0 * x 2 + x 0 * v 2), v 2, v 0]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp; ring }

private lemma phiRSH_hasFDerivAt (x : Fin 3 → ℝ) :
    HasFDerivAt (phiRSH : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (phiRSHDeriv x) x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 - (1 / 2 : ℝ) * y 0 * y 2)
      (coordProjCLM 1 - (1 / 2 : ℝ) •
        (x 2 • coordProjCLM 0 + x 0 • coordProjCLM 2)) x := by
    have hmul : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ((1 / 2 : ℝ) * y 0) * y 2)
        (((1 / 2 : ℝ) * x 0) • coordProjCLM 2 +
          x 2 • ((1 / 2 : ℝ) • coordProjCLM 0)) x :=
      ((coordProjCLM 0).hasFDerivAt.const_mul (1 / 2 : ℝ)).mul (coordProjCLM 2).hasFDerivAt
    refine ((coordProjCLM 1).hasFDerivAt.sub hmul).congr_fderiv ?_
    ext v; simp; ring
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) (coordProjCLM 2) x :=
    (coordProjCLM 2).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) (coordProjCLM 0) x :=
    (coordProjCLM 0).hasFDerivAt
  have hpi : HasFDerivAt (phiRSH : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (ContinuousLinearMap.pi
        ![coordProjCLM 1 - (1 / 2 : ℝ) • (x 2 • coordProjCLM 0 + x 0 • coordProjCLM 2),
          coordProjCLM 2, coordProjCLM 0]) x := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine hpi.congr_fderiv ?_
  ext v k; fin_cases k <;> simp [phiRSHDeriv]; ring

private lemma phiRSH_mfderiv_apply (x v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) phiRSH x v = phiRSHDeriv x v := by
  have hmf : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) phiRSH x
      (phiRSHDeriv x : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (phiRSH x)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (phiRSH_hasFDerivAt x)
  rw [hmf.mfderiv]; rfl

/-- `Φ_RSH` pushes forward every RS generator `ξ^RS_a` identically to `ξ^H_a`. -/
theorem phiRSH_pushforward_rsXi (a : Fin 3) :
    pushforwardSection phiRSH (rsPreKLA.ξ a) = hPreKLA.ξ a := by
  ext y
  obtain ⟨x, hx⟩ := phiRSH.surjective y
  rw [← hx, coe_pushforwardSection]
  change pushforwardVectorField phiRSH (rsPreKLA.ξ a) (phiRSH x) = hPreKLA.ξ a (phiRSH x)
  rw [pushforwardVectorField_apply]
  refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) (phiRSH x)).injective ?_
  ext k
  change (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) phiRSH x (rsXiFun a x)) k =
    hXiFun a (phiRSH x) k
  rw [phiRSH_mfderiv_apply]
  fin_cases a <;> fin_cases k <;> simp [phiRSHDeriv]
  all_goals ring

/-- `Φ_RSH` pushes forward every RS invariant frame vector `X^RS_i` identically to `X^H_i`. -/
theorem phiRSH_pushforward_invariantFrame (i : Fin 3) :
    pushforwardSection phiRSH (invariantFrameRS.X i) = invariantFrameH.X i := by
  ext y
  obtain ⟨x, hx⟩ := phiRSH.surjective y
  rw [← hx, coe_pushforwardSection]
  change pushforwardVectorField phiRSH (invariantFrameRS.X i) (phiRSH x) =
    invariantFrameH.X i (phiRSH x)
  rw [pushforwardVectorField_apply]
  refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) (phiRSH x)).injective ?_
  ext k
  change (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) phiRSH x (rsXFun i x)) k =
    hXFun i (phiRSH x) k
  rw [phiRSH_mfderiv_apply]
  fin_cases i <;> fin_cases k <;> simp [phiRSHDeriv]
  all_goals ring

/-- **Refutation of the non-diffeomorphism inference (`corollaries.tex:94`)**:
(1) no constant `GL(3)` matrix transforms `rsPreKLA` to `hPreKLA`; yet
(2) contrary to the claim at `corollaries.tex:94` that *"there does not exist a diffeomorphism
that connects the Lie algebras"*, `phiRSH` is a global `C^∞` diffeomorphism pushing forward both
`rsPreKLA.ξ` to `hPreKLA.ξ` and `invariantFrameRS.X` to `invariantFrameH.X`. -/
theorem bianchiII_diffeomorphism_disproof :
    (¬ ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (_ : IsUnit M.det),
      ∀ a x, ∑ b : Fin 3, M a b • (rsPreKLA.ξ b x) = hPreKLA.ξ a x) ∧
    (∃ Φ : (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ),
      (∀ a, pushforwardSection Φ (rsPreKLA.ξ a) = hPreKLA.ξ a) ∧
      (∀ i, pushforwardSection Φ (invariantFrameRS.X i) = invariantFrameH.X i)) :=
  ⟨rs_no_invertible_gl3Transform_to_h,
    ⟨phiRSH, phiRSH_pushforward_rsXi, phiRSH_pushforward_invariantFrame⟩⟩

end PointwiseMapAndDiffeomorphism

end Papers.arxiv_2408_04938

end
