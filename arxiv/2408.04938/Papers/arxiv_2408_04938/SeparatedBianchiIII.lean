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

import PaperLib.Algebra.Lie.Bianchi.Equivalences
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_04938.BianchiFramesPart1
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Separated Bianchi III Example (Section 3.1)

Formalization of Subsection 3.1 (*Example I --- Bianchi III*) of Scholtens, Seri, Waalkens, and
van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields and
constructing their metric* (`arXiv:2408.04938v4`).

Coordinates `(x¹, x², x³)` on `ℝ³` are 0-indexed as `(x 0, x 1, x 2)` on `Fin 3 → ℝ`.

## Main definitions

* `bianchiIIIExXiFun`, `bianchiIIIExXi`, `bianchiIIIExPreKLA`: Bianchi III pre-KLA generators
  `ξ₁ = ∂₂`, `ξ₂ = ∂₁ + ∂₃ + x² ∂₂`, `ξ₃ = ∂₃ + x² ∂₂` with structure constants
  `C_{12}^1 = C_{13}^1 = 1` (0-indexed `C_{01}^0 = C_{02}^0 = 1`).
* `bianchiIIIExR`, `bianchiIIIExPrimeXiFun`, `bianchiIIIExPrimeXi`, `bianchiIIIExPrimePreKLA`:
  `GL(3)` change of basis `R` reducing the structure constants to canonical Table 2 Bianchi III
  form (`C'_{02}^0 = 1`).
* `bianchiIIIExP`, `bianchiIIIExRCoord`, `bianchiIIIExPrimeIF`: determining functions
  `p(x) = x²`, `r(x) = x³` and the Table 2 primed invariant frame `X'₁ = e^{x³} ∂₂`, `X'₂ = ∂₁`,
  `X'₃ = ∂₃`.
* `bianchiIIIExXFun`, `bianchiIIIExX`, `bianchiIIIExInvariantFrame`, `bianchiIIIExDualFrame`:
  unprimed invariant frame `X₁ = e^{x³} ∂₂`, `X₂ = ∂₁ + ∂₃`, `X₃ = ∂₃` normalized at `0`, and
  its dual coframe `e¹ = e^{-x³} dx²`, `e² = dx¹`, `e³ = dx³ - dx¹`.
* `bianchiIIIExSpacetimeMetric`, `bianchiIIIExGeneralMetric`, `bianchiIIIExDiagMetric`:
  synchronous, general `4 × 4` time-dependent `g_{μν}(t) e^μ e^ν`, and diagonal
  `diag(-1, a(t)², b(t)², c(t)²)` Bianchi III spacetime metrics.

## Main results

* `bianchiIIIExPreKLA_brackets`, `bianchiIIIExModelBasis_brackets`,
  `bianchiIIIEx_typeIII_invariants`: bracket relations, basis change to `BianchiTable2Algebra .III`,
  and identification with the non-nilpotent Bianchi III algebra having 1-dimensional derived ideal.
* `bianchiIIIExPrimePreKLA_ξ_coords`, `bianchiIIIExPrimePreKLA_ξ_eq_R`,
  `bianchiIIIExPrimePreKLA_structConst`, `bianchiIIIExPrimePreKLA_structConst_eq_gl3`,
  `bianchiIIIExPreKLA_gl3Transform_subalgebra_eq`: coordinate formulas, `R`-basis relation, Table 2
  structure constants, and Lie subalgebra invariance for the `R`-transformed generators.
* `bianchiIIIEx_p_pde`, `bianchiIIIEx_r_pde`, `bianchiIIIExPrimeIF_coords`,
  `bianchiIIIExPrimeIF_eq_transform`, `bianchiIIIExInvariantFrame_gl3Transform_coords`,
  `bianchiIIIExInvariantFrame_eq_untransform`, `bianchiIIIExInvariantFrame_brackets`: Table 2 PDE
  verification, `GL(3)` equivariance and coordinate transformation consistency, and invariant-frame
  brackets.
* `bianchiIIIExSpacetimeMetric_isKilling`, `bianchiIIIExGeneralMetric_isKilling`,
  `bianchiIIIExDiagMetric_apply_coords`, `bianchiIIIExDiagMetric_isKilling`: Killing vector field
  verification for `ξ₁, ξ₂, ξ₃` and explicit coordinate expansion of the diagonal Bianchi III
  metric.

## Source correspondence

* `corollaries.tex`:
  * Section 3.1 (`3-33`): Bianchi III pre-KLA, `GL(3)` reduction `R`, Table 2 characteristics
    `(p, r)`, primed and unprimed invariant frames, dual coframe, general separated metric
    `g_{μν}(t) e^μ e^ν`, and diagonal metric `diag(-1, a(t)², b(t)², c(t)²)`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter LieAlgebra Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

section Helpers

private def coordProjCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj i)

@[simp] private lemma coordProjCLM_apply (i : Fin 3) (v : Fin 3 → ℝ) :
    coordProjCLM i v = v i := rfl

@[simp] private lemma tangentSpaceCastModel_r3_apply (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x v = v := rfl

private lemma mvfderiv_r3_apply (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) f x v = fderiv ℝ f x v := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply]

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

end Helpers

/-! ### 1. Original Bianchi III Pre-KLA and Lie Algebraic Classification -/

section OriginalPreKLA

/-- Coordinate functions of the Bianchi III pre-KLA generators (`corollaries.tex:6`):
`ξ₁ = ∂₂`, `ξ₂ = ∂₁ + ∂₃ + x² ∂₂`, `ξ₃ = ∂₃ + x² ∂₂`. -/
def bianchiIIIExXiFun (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![0, 1, 0], ![1, x 1, 1], ![0, x 1, 1]] a

theorem bianchiIIIExXiFun_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    bianchiIIIExXiFun a x = ![![0, 1, 0], ![1, x 1, 1], ![0, x 1, 1]] a := by rfl

@[simp, grind =] theorem bianchiIIIExXiFun_zero (x : Fin 3 → ℝ) :
    bianchiIIIExXiFun 0 x = ![0, 1, 0] := by rfl
@[simp, grind =] theorem bianchiIIIExXiFun_one (x : Fin 3 → ℝ) :
    bianchiIIIExXiFun 1 x = ![1, x 1, 1] := by rfl
@[simp, grind =] theorem bianchiIIIExXiFun_two (x : Fin 3 → ℝ) :
    bianchiIIIExXiFun 2 x = ![0, x 1, 1] := by rfl

private def bianchiIIIExXiDeriv : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0, (coordProjCLM 1).smulRight ![0, 1, 0], (coordProjCLM 1).smulRight ![0, 1, 0]]

private lemma bianchiIIIExXiFun_hasFDerivAt (x : Fin 3 → ℝ) (a : Fin 3) :
    HasFDerivAt (bianchiIIIExXiFun a) (bianchiIIIExXiDeriv a) x := by
  fin_cases a
  · exact hasFDerivAt_const _ x
  · have h1 : bianchiIIIExXiFun 1 = fun y : Fin 3 → ℝ ↦
        ![1, 0, 1] + y 1 • (![0, 1, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp
    change HasFDerivAt (bianchiIIIExXiFun 1) (bianchiIIIExXiDeriv 1) x
    rw [h1]
    refine (((hasFDerivAt_const (![1, 0, 1] : Fin 3 → ℝ) x).add
      ((coordProjCLM 1).hasFDerivAt.smul_const (![0, 1, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [bianchiIIIExXiDeriv]
  · have h2 : bianchiIIIExXiFun 2 = fun y : Fin 3 → ℝ ↦
        ![0, 0, 1] + y 1 • (![0, 1, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp
    change HasFDerivAt (bianchiIIIExXiFun 2) (bianchiIIIExXiDeriv 2) x
    rw [h2]
    refine (((hasFDerivAt_const (![0, 0, 1] : Fin 3 → ℝ) x).add
      ((coordProjCLM 1).hasFDerivAt.smul_const (![0, 1, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [bianchiIIIExXiDeriv]

/-- Smooth sections of the Bianchi III pre-KLA generators on `Fin 3 → ℝ`. -/
def bianchiIIIExXi (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  mkSmoothVecR3 (bianchiIIIExXiFun a) (by
    fin_cases a
    · exact contDiff_const
    · have h1 : bianchiIIIExXiFun 1 = fun y : Fin 3 → ℝ ↦
          ![1, 0, 1] + y 1 • (![0, 1, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp
      change ContDiff ℝ ∞ (bianchiIIIExXiFun 1)
      rw [h1]
      exact contDiff_const.add ((coordProjCLM 1).contDiff.smul contDiff_const)
    · have h2 : bianchiIIIExXiFun 2 = fun y : Fin 3 → ℝ ↦
          ![0, 0, 1] + y 1 • (![0, 1, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp
      change ContDiff ℝ ∞ (bianchiIIIExXiFun 2)
      rw [h2]
      exact contDiff_const.add ((coordProjCLM 1).contDiff.smul contDiff_const))

@[simp, grind =] theorem bianchiIIIExXi_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    (bianchiIIIExXi a x : Fin 3 → ℝ) = bianchiIIIExXiFun a x := by rfl

private def bianchiIIIExFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 1, v 0 + (v 1 + v 2) * x 1, v 1 + v 2]
  invFun w := ![w 1 - x 1 * w 2, w 0, w 2 - w 0]
  left_inv v := by ext k; fin_cases k <;> simp; ring
  right_inv w := by ext k; fin_cases k <;> simp; ring
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r v := by ext k; fin_cases k <;> simp <;> ring

/-- Structure constants of `bianchiIIIExPreKLA` (`corollaries.tex:8`):
`C_{01}^0 = C_{02}^0 = 1` (1-indexed `C_{12}^1 = C_{13}^1 = 1`), remainder zero. -/
def bianchiIIIExStructConst (a b c : Fin 3) : ℝ :=
  ![![![0, 0, 0], ![1, 0, 0], ![1, 0, 0]],
    ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]]] a b c

@[simp, grind =] theorem bianchiIIIExStructConst_apply (a b c : Fin 3) :
    bianchiIIIExStructConst a b c =
      ![![![0, 0, 0], ![1, 0, 0], ![1, 0, 0]],
        ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
        ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]]] a b c := by rfl

/-- **Bianchi III pre-KLA** (`corollaries.tex:6-8`) on `ℝ³`. -/
def bianchiIIIExPreKLA : PreKLA 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) where
  ξ := bianchiIIIExXi
  frameAt x := ((Pi.basisFun ℝ (Fin 3)).map (bianchiIIIExFrameEquiv x)).map
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    ext k
    fin_cases i <;> fin_cases k <;> simp [bianchiIIIExFrameEquiv]
  structConst := bianchiIIIExStructConst
  bracket_eq a b x := by
    have hbr := mlieBracket_r3_eq x (bianchiIIIExXiFun a) (bianchiIIIExXiFun b)
      (bianchiIIIExXiFun_hasFDerivAt x a) (bianchiIIIExXiFun_hasFDerivAt x b)
    have hsum : (∑ c : Fin 3, bianchiIIIExStructConst a b c •
          (bianchiIIIExXi c x : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)) =
        (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm
          (∑ c : Fin 3, bianchiIIIExStructConst a b c • bianchiIIIExXiFun c x) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [map_smul]; rfl
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIIIExXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIIIExXiFun b y)) x = _
    rw [hbr, hsum]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [Fin.sum_univ_three, bianchiIIIExStructConst, bianchiIIIExXiDeriv]

@[simp, grind =] theorem bianchiIIIExPreKLA_ξ (a : Fin 3) :
    bianchiIIIExPreKLA.ξ a = bianchiIIIExXi a := by rfl

@[simp, grind =] theorem bianchiIIIExPreKLA_structConst :
    bianchiIIIExPreKLA.structConst = bianchiIIIExStructConst := by rfl

/-- Explicit commutators (`corollaries.tex:8`): `[ξ₁, ξ₂] = ξ₁`, `[ξ₁, ξ₃] = ξ₁`,
`[ξ₂, ξ₃] = 0`, and `[ξ₃, ξ₁] = -ξ₁`. -/
theorem bianchiIIIExPreKLA_brackets (x : Fin 3 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIIIExPreKLA.ξ 0) (bianchiIIIExPreKLA.ξ 1) x =
      bianchiIIIExPreKLA.ξ 0 x ∧
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIIIExPreKLA.ξ 0) (bianchiIIIExPreKLA.ξ 2) x =
      bianchiIIIExPreKLA.ξ 0 x ∧
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIIIExPreKLA.ξ 1) (bianchiIIIExPreKLA.ξ 2) x = 0 ∧
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIIIExPreKLA.ξ 2) (bianchiIIIExPreKLA.ξ 0) x =
      -bianchiIIIExPreKLA.ξ 0 x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [bianchiIIIExPreKLA.bracket_eq]
      refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
      rw [map_sum]
      simp_rw [map_smul]
      try rw [map_zero]
      try rw [map_neg]
      simp_rw [tangentSpaceCastModel_r3_apply]
      ext k
      fin_cases k <;> dsimp only <;> simp [Fin.sum_univ_three, bianchiIIIExStructConst]

end OriginalPreKLA

/-! ### 2. `GL(3)` Transformation `R` and Table 2 Bianchi III Reduction -/

section GL3Reduction

/-- `GL(3)` matrix `R` (`corollaries.tex:12`) sending `(ξ₁, ξ₂, ξ₃)` to
`(ξ₁, ξ₂ - ξ₃, ξ₃)` with canonical Table 2 Bianchi III structure constants `C'_{02}^0 = 1`. -/
def bianchiIIIExR : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, -1; 0, 0, 1]

theorem bianchiIIIExR_apply (i j : Fin 3) :
    bianchiIIIExR i j = ![![1, 0, 0], ![0, 1, -1], ![0, 0, 1]] i j := by rfl

theorem bianchiIIIExR_det : bianchiIIIExR.det = 1 := by
  simp [bianchiIIIExR, Matrix.det_fin_three]

theorem isUnit_bianchiIIIExR_det : IsUnit bianchiIIIExR.det := by
  rw [bianchiIIIExR_det]; exact isUnit_one

theorem bianchiIIIExR_inv : bianchiIIIExR⁻¹ = !![1, 0, 0; 0, 1, 1; 0, 0, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bianchiIIIExR, Matrix.mul_apply, Fin.sum_univ_three]

theorem isUnit_bianchiIIIExR_inv_det : IsUnit (bianchiIIIExR⁻¹).det := by
  rw [bianchiIIIExR_inv, Matrix.det_fin_three]; simp

private lemma bianchiIII_table2_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.III.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
        ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Coordinate functions of the `R`-transformed Bianchi III generators (`corollaries.tex:12`):
`ξ'₁ = ∂₂`, `ξ'₂ = ∂₁`, `ξ'₃ = ∂₃ + x² ∂₂`. -/
def bianchiIIIExPrimeXiFun (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![0, 1, 0], ![1, 0, 0], ![0, x 1, 1]] a

@[simp, grind =] theorem bianchiIIIExPrimeXiFun_zero (x : Fin 3 → ℝ) :
    bianchiIIIExPrimeXiFun 0 x = ![0, 1, 0] := by rfl
@[simp, grind =] theorem bianchiIIIExPrimeXiFun_one (x : Fin 3 → ℝ) :
    bianchiIIIExPrimeXiFun 1 x = ![1, 0, 0] := by rfl
@[simp, grind =] theorem bianchiIIIExPrimeXiFun_two (x : Fin 3 → ℝ) :
    bianchiIIIExPrimeXiFun 2 x = ![0, x 1, 1] := by rfl

private def bianchiIIIExPrimeXiDeriv : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0, 0, (coordProjCLM 1).smulRight ![0, 1, 0]]

private lemma bianchiIIIExPrimeXiFun_hasFDerivAt (x : Fin 3 → ℝ) (a : Fin 3) :
    HasFDerivAt (bianchiIIIExPrimeXiFun a) (bianchiIIIExPrimeXiDeriv a) x := by
  fin_cases a
  · exact hasFDerivAt_const _ x
  · exact hasFDerivAt_const _ x
  · have h2 : bianchiIIIExPrimeXiFun 2 = fun y : Fin 3 → ℝ ↦
        ![0, 0, 1] + y 1 • (![0, 1, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp
    change HasFDerivAt (bianchiIIIExPrimeXiFun 2) (bianchiIIIExPrimeXiDeriv 2) x
    rw [h2]
    refine (((hasFDerivAt_const (![0, 0, 1] : Fin 3 → ℝ) x).add
      ((coordProjCLM 1).hasFDerivAt.smul_const (![0, 1, 0] : Fin 3 → ℝ))).congr_fderiv ?_)
    ext v k; fin_cases k <;> simp [bianchiIIIExPrimeXiDeriv]

/-- Smooth sections of the `R`-transformed Bianchi III generators on `Fin 3 → ℝ`. -/
def bianchiIIIExPrimeXi (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  mkSmoothVecR3 (bianchiIIIExPrimeXiFun a) (by
    fin_cases a
    · exact contDiff_const
    · exact contDiff_const
    · have h2 : bianchiIIIExPrimeXiFun 2 = fun y : Fin 3 → ℝ ↦
          ![0, 0, 1] + y 1 • (![0, 1, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp
      change ContDiff ℝ ∞ (bianchiIIIExPrimeXiFun 2)
      rw [h2]
      exact contDiff_const.add ((coordProjCLM 1).contDiff.smul contDiff_const))

@[simp, grind =] theorem bianchiIIIExPrimeXi_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    (bianchiIIIExPrimeXi a x : Fin 3 → ℝ) = bianchiIIIExPrimeXiFun a x := by rfl

private def bianchiIIIExPrimeFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 1, v 0 + v 2 * x 1, v 2]
  invFun w := ![w 1 - x 1 * w 2, w 0, w 2]
  left_inv v := by ext k; fin_cases k <;> simp; ring
  right_inv w := by ext k; fin_cases k <;> simp; ring
  map_add' u v := by ext k; fin_cases k <;> simp; ring
  map_smul' r v := by ext k; fin_cases k <;> simp; ring

/-- Primed pre-KLA `ξ' = R ξ` (`corollaries.tex:12`) with canonical Table 2 Bianchi III
structure constants `C'_{02}^0 = 1`. -/
def bianchiIIIExPrimePreKLA : PreKLA 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) where
  ξ := bianchiIIIExPrimeXi
  frameAt x := ((Pi.basisFun ℝ (Fin 3)).map (bianchiIIIExPrimeFrameEquiv x)).map
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    ext k
    fin_cases i <;> fin_cases k <;> simp [bianchiIIIExPrimeFrameEquiv]
  structConst := BianchiTable2Type.III.structConst
  bracket_eq a b x := by
    have hbr := mlieBracket_r3_eq x (bianchiIIIExPrimeXiFun a) (bianchiIIIExPrimeXiFun b)
      (bianchiIIIExPrimeXiFun_hasFDerivAt x a) (bianchiIIIExPrimeXiFun_hasFDerivAt x b)
    have hsum : (∑ c : Fin 3, BianchiTable2Type.III.structConst a b c •
          (bianchiIIIExPrimeXi c x : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)) =
        (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm
          (∑ c : Fin 3, BianchiTable2Type.III.structConst a b c •
            bianchiIIIExPrimeXiFun c x) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [map_smul]; rfl
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIIIExPrimeXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIIIExPrimeXiFun b y)) x = _
    rw [hbr, hsum]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [Fin.sum_univ_three, bianchiIII_table2_structConst_val, bianchiIIIExPrimeXiDeriv]

@[simp, grind =] theorem bianchiIIIExPrimePreKLA_ξ (a : Fin 3) :
    bianchiIIIExPrimePreKLA.ξ a = bianchiIIIExPrimeXi a := by rfl

/-- Coordinate expressions of the primed Killing fields (`corollaries.tex:12`):
`ξ'₁ = ∂₂`, `ξ'₂ = ∂₁`, `ξ'₃ = ∂₃ + x² ∂₂`. -/
@[grind =] theorem bianchiIIIExPrimePreKLA_ξ_coords (a : Fin 3) (x : Fin 3 → ℝ) :
    (bianchiIIIExPrimePreKLA.ξ a x : Fin 3 → ℝ) =
      ![![0, 1, 0], ![1, 0, 0], ![0, x 1, 1]] a := by rfl

/-- `bianchiIIIExPrimePreKLA.ξ` equals the `R`-transformed basis `∑ b, R_{ab} ξ_b`. -/
theorem bianchiIIIExPrimePreKLA_ξ_eq_R (a : Fin 3) (x : Fin 3 → ℝ) :
    bianchiIIIExPrimePreKLA.ξ a x = ∑ b : Fin 3, bianchiIIIExR a b • bianchiIIIExPreKLA.ξ b x := by
  refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
  rw [map_sum]
  simp_rw [map_smul, tangentSpaceCastModel_r3_apply]
  ext k
  fin_cases a <;> fin_cases k <;> simp [Fin.sum_univ_three, bianchiIIIExR]

/-- Primed structure constants match Table 2 Bianchi III (`C'_{02}^0 = 1`). -/
@[simp, grind =] theorem bianchiIIIExPrimePreKLA_structConst :
    bianchiIIIExPrimePreKLA.structConst = BianchiTable2Type.III.structConst := by rfl

/-- The `GL(3)` change-of-basis formula on `bianchiIIIExPreKLA.structConst` yields
`bianchiIIIExPrimePreKLA.structConst`. -/
theorem bianchiIIIExPrimePreKLA_structConst_eq_gl3 (s t u : Fin 3) :
    bianchiIIIExPrimePreKLA.structConst s t u =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        bianchiIIIExR s a * bianchiIIIExR t b * bianchiIIIExPreKLA.structConst a b c *
          bianchiIIIExR⁻¹ c u := by
  rw [bianchiIIIExR_inv]
  fin_cases s <;> fin_cases t <;> fin_cases u <;>
    simp [Fin.sum_univ_three, bianchiIIIExR,
      bianchiIII_table2_structConst_val, bianchiIIIExStructConst]

/-- `R` preserves the Lie algebra spanned by `{ξ_a}` (`Characteristics.lean` API). -/
theorem bianchiIIIExPreKLA_gl3Transform_subalgebra_eq :
    preKLASubalgebra (bianchiIIIExPreKLA.gl3Transform bianchiIIIExR isUnit_bianchiIIIExR_det) =
      preKLASubalgebra bianchiIIIExPreKLA :=
  preKLASubalgebra_gl3Transform_eq bianchiIIIExPreKLA bianchiIIIExR isUnit_bianchiIIIExR_det

/-- Basis `{u₀, u₁, u₂}` of `BianchiTable2Algebra .III` induced by `R⁻¹` (`u₀ = e₁`, `u₁ = e₂ + e₃`,
`u₂ = e₃`), realizing the structure constants `bianchiIIIExStructConst` (`corollaries.tex:8`). -/
def bianchiIIIExModelBasis : Module.Basis (Fin 3) ℝ (BianchiTable2Algebra .III) :=
  (BianchiTable2Algebra.basis .III).map
    { toFun := fun v ↦ ⟨v.x₁, v.x₂, v.x₂ + v.x₃⟩
      invFun := fun w ↦ ⟨w.x₁, w.x₂, w.x₃ - w.x₂⟩
      left_inv := fun v ↦ by ext <;> simp
      right_inv := fun w ↦ by ext <;> simp
      map_add' := fun u v ↦ by ext <;> simp; ring
      map_smul' := fun r v ↦ by ext <;> simp; ring }

theorem bianchiIIIExModelBasis_brackets (i j : Fin 3) :
    ⁅bianchiIIIExModelBasis i, bianchiIIIExModelBasis j⁆ =
      ∑ k : Fin 3, bianchiIIIExPreKLA.structConst i j k • bianchiIIIExModelBasis k := by
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [bianchiIIIExModelBasis, bianchiIIIExStructConst, Fin.sum_univ_three,
      BianchiTable2Algebra.e₁_def, BianchiTable2Algebra.e₂_def, BianchiTable2Algebra.e₃_def,
      Bracket.bracket]

/-- `BianchiTable2Algebra .III` is isomorphic as a real Lie algebra to `BianchiAlgebra .III`,
which is not nilpotent and has 1-dimensional derived ideal (`corollaries.tex:8`). -/
theorem bianchiIIIEx_typeIII_invariants :
    Nonempty (BianchiTable2Algebra .III ≃ₗ⁅ℝ⁆ BianchiAlgebra .III) ∧
      ¬ LieRing.IsNilpotent (BianchiAlgebra .III) ∧
      Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (BianchiAlgebra .III) 1) = 1 :=
  ⟨⟨(bianchiAlgebraEquivTable2 .III).symm⟩,
    fun h ↦ ((BianchiAlgebra.isNilpotent_iff .III).mp h).elim
      (fun hc ↦ by cases hc) (fun hc ↦ by cases hc),
    by rw [BianchiAlgebra.finrank_derivedSeries_one .III, BianchiAlgebra.derivedDim_III]⟩

end GL3Reduction

/-! ### 3. Characteristics `(p, r)` and Primed / Unprimed Invariant Frames -/

section InvariantFrames

/-- Characteristic function `p(x) = x²` (`x 1`) (`corollaries.tex:14`). -/
def bianchiIIIExP (x : Fin 3 → ℝ) : ℝ := x 1

/-- Characteristic function `r(x) = x³` (`x 2`) (`corollaries.tex:14`). -/
def bianchiIIIExRCoord (x : Fin 3 → ℝ) : ℝ := x 2

@[simp] theorem bianchiIIIExP_apply (x : Fin 3 → ℝ) : bianchiIIIExP x = x 1 := by rfl
@[simp] theorem bianchiIIIExRCoord_apply (x : Fin 3 → ℝ) : bianchiIIIExRCoord x = x 2 := by rfl

theorem contMDiff_bianchiIIIExP :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIIIExP :=
  (coordProjCLM 1).contDiff.contMDiff

theorem contMDiff_bianchiIIIExRCoord :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIIIExRCoord :=
  (coordProjCLM 2).contDiff.contMDiff

/-- Table 2 Bianchi III PDE verification along `bianchiIIIExPrimePreKLA.ξ` (`corollaries.tex:14`):
`ξ'₁(p) = 1, ξ'₂(p) = 0, ξ'₃(p) = p` and `ξ'₁(r) = 0, ξ'₂(r) = 0, ξ'₃(r) = 1`. -/
theorem bianchiIIIEx_p_pde (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIIIExP x (bianchiIIIExPrimePreKLA.ξ a x) =
      ![1, 0, bianchiIIIExP x] a := by
  have hp : fderiv ℝ bianchiIIIExP x = coordProjCLM 1 := (coordProjCLM 1).hasFDerivAt.fderiv
  rw [mvfderiv_r3_apply, hp]
  fin_cases a <;> simp

theorem bianchiIIIEx_r_pde (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIIIExRCoord x (bianchiIIIExPrimePreKLA.ξ a x) =
      ![0, 0, 1] a := by
  have hr : fderiv ℝ bianchiIIIExRCoord x = coordProjCLM 2 := (coordProjCLM 2).hasFDerivAt.fderiv
  rw [mvfderiv_r3_apply, hr]
  fin_cases a <;> simp

/-- Primed invariant frame `X'` for `bianchiIIIExPrimePreKLA` obtained from Table 2
(`corollaries.tex:16`). -/
def bianchiIIIExPrimeIF : InvariantFrame bianchiIIIExPrimePreKLA :=
  table2BianchiIIIInvariantFrame bianchiIIIExPrimePreKLA bianchiIIIExPrimePreKLA_structConst
    bianchiIIIExP bianchiIIIExRCoord contMDiff_bianchiIIIExP contMDiff_bianchiIIIExRCoord
    bianchiIIIEx_p_pde bianchiIIIEx_r_pde

/-- Coordinate expressions of the primed invariant frame (`corollaries.tex:16`):
`X'₁ = exp(x³) ∂₂`, `X'₂ = ∂₁`, `X'₃ = ∂₃`. -/
@[simp, grind =] theorem bianchiIIIExPrimeIF_coords (i : Fin 3) (x : Fin 3 → ℝ) :
    (bianchiIIIExPrimeIF.X i x : Fin 3 → ℝ) =
      ![![0, Real.exp (x 2), 0], ![1, 0, 0], ![0, 0, 1]] i := by
  rw [bianchiIIIExPrimeIF, table2BianchiIIIInvariantFrame_X, table2Section_apply]
  have hsum : tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x
      (∑ b : Fin 3, bianchiIIIMatrix (bianchiIIIExP x) 0 (bianchiIIIExRCoord x) i b •
        bianchiIIIExPrimePreKLA.ξ b x) =
      ![![0, Real.exp (x 2), 0], ![1, 0, 0], ![0, 0, 1]] i := by
    rw [map_sum]
    simp_rw [map_smul, tangentSpaceCastModel_r3_apply]
    rw [Fin.sum_univ_three]
    ext k
    fin_cases i <;> fin_cases k <;> simp [bianchiIIIMatrix_apply]
  exact hsum

/-- Table 2 substitution formulas (`corollaries.tex:16`):
`X'₁ = exp(x³) ξ'₁`, `X'₂ = ξ'₂`, `X'₃ = ξ'₃ - x² ξ'₁`. -/
theorem bianchiIIIExPrimeIF_from_table2 (x : Fin 3 → ℝ) :
    bianchiIIIExPrimeIF.X 0 x = Real.exp (x 2) • bianchiIIIExPrimePreKLA.ξ 0 x ∧
    bianchiIIIExPrimeIF.X 1 x = bianchiIIIExPrimePreKLA.ξ 1 x ∧
    bianchiIIIExPrimeIF.X 2 x =
      bianchiIIIExPrimePreKLA.ξ 2 x - x 1 • bianchiIIIExPrimePreKLA.ξ 0 x := by
  refine ⟨?_, ?_, ?_⟩
  · refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
    rw [map_smul, tangentSpaceCastModel_r3_apply, tangentSpaceCastModel_r3_apply]
    ext k; fin_cases k <;> simp [bianchiIIIExPrimeIF_coords]
  · refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
    ext k; fin_cases k <;> simp [bianchiIIIExPrimeIF_coords]
  · refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
    rw [map_sub, map_smul, tangentSpaceCastModel_r3_apply, tangentSpaceCastModel_r3_apply,
      tangentSpaceCastModel_r3_apply]
    ext k; fin_cases k <;> simp [bianchiIIIExPrimeIF_coords]

/-- Coordinate functions of the unprimed Bianchi III invariant frame (`corollaries.tex:20`):
`X₁ = exp(x³) ∂₂`, `X₂ = ∂₁ + ∂₃`, `X₃ = ∂₃`. -/
def bianchiIIIExXFun (i : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![0, Real.exp (x 2), 0], ![1, 0, 1], ![0, 0, 1]] i

theorem bianchiIIIExXFun_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    bianchiIIIExXFun i x = ![![0, Real.exp (x 2), 0], ![1, 0, 1], ![0, 0, 1]] i := by rfl

@[simp, grind =] theorem bianchiIIIExXFun_zero (x : Fin 3 → ℝ) :
    bianchiIIIExXFun 0 x = ![0, Real.exp (x 2), 0] := by rfl
@[simp, grind =] theorem bianchiIIIExXFun_one (x : Fin 3 → ℝ) :
    bianchiIIIExXFun 1 x = ![1, 0, 1] := by rfl
@[simp, grind =] theorem bianchiIIIExXFun_two (x : Fin 3 → ℝ) :
    bianchiIIIExXFun 2 x = ![0, 0, 1] := by rfl

private def bianchiIIIExXDeriv (x : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![(Real.exp (x 2) • coordProjCLM 2).smulRight ![0, 1, 0], 0, 0]

private lemma bianchiIIIExXFun_hasFDerivAt (x : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (bianchiIIIExXFun i) (bianchiIIIExXDeriv x i) x := by
  fin_cases i
  · have h0 : bianchiIIIExXFun 0 = fun y : Fin 3 → ℝ ↦
        Real.exp (y 2) • (![0, 1, 0] : Fin 3 → ℝ) := by
      ext y k; fin_cases k <;> simp
    have hexp := (Real.hasDerivAt_exp (coordProjCLM 2 x)).comp_hasFDerivAt x
      (coordProjCLM 2).hasFDerivAt
    change HasFDerivAt (bianchiIIIExXFun 0) (bianchiIIIExXDeriv x 0) x
    rw [h0]
    exact hexp.smul_const _
  · exact hasFDerivAt_const _ x
  · exact hasFDerivAt_const _ x

/-- Smooth sections of the unprimed Bianchi III invariant frame on `Fin 3 → ℝ`. -/
def bianchiIIIExX (i : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  mkSmoothVecR3 (bianchiIIIExXFun i) (by
    fin_cases i
    · have h0 : bianchiIIIExXFun 0 = fun y : Fin 3 → ℝ ↦
          Real.exp (y 2) • (![0, 1, 0] : Fin 3 → ℝ) := by
        ext y k; fin_cases k <;> simp
      change ContDiff ℝ ∞ (bianchiIIIExXFun 0)
      rw [h0]
      exact (Real.contDiff_exp.comp (coordProjCLM 2).contDiff).smul contDiff_const
    · exact contDiff_const
    · exact contDiff_const)

@[simp, grind =] theorem bianchiIIIExX_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    (bianchiIIIExX i x : Fin 3 → ℝ) = bianchiIIIExXFun i x := by rfl

private def bianchiIIIExIFFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 1, Real.exp (x 2) * v 0, v 1 + v 2]
  invFun w := ![Real.exp (-x 2) * w 1, w 0, w 2 - w 0]
  left_inv v := by
    have hexp : Real.exp (-x 2) * Real.exp (x 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ext k; fin_cases k
    · simp [← mul_assoc, hexp]
    · simp
    · simp
  right_inv w := by
    have hexp : Real.exp (x 2) * Real.exp (-x 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ext k; fin_cases k
    · simp
    · simp [← mul_assoc, hexp]
    · simp
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r v := by ext k; fin_cases k <;> simp <;> ring

/-- **Unprimed Bianchi III invariant frame** (`corollaries.tex:20`) normalized at `0`. -/
def bianchiIIIExInvariantFrame : InvariantFrame bianchiIIIExPreKLA where
  X := bianchiIIIExX
  commute a i x := by
    have hbr := mlieBracket_r3_eq x (bianchiIIIExXiFun a) (bianchiIIIExXFun i)
      (bianchiIIIExXiFun_hasFDerivAt x a) (bianchiIIIExXFun_hasFDerivAt x i)
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIIIExXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIIIExXFun i y)) x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm 0
    rw [hbr]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun k ↦ ?_)
    fin_cases a <;> fin_cases i <;> fin_cases k <;>
      simp [bianchiIIIExXiDeriv, bianchiIIIExXDeriv]
  frameAt x := ((Pi.basisFun ℝ (Fin 3)).map (bianchiIIIExIFFrameEquiv x)).map
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    rw [Basis.map_apply, Pi.basisFun_apply]
    ext k
    fin_cases i <;> fin_cases k <;> simp [bianchiIIIExIFFrameEquiv]

@[simp] theorem bianchiIIIExInvariantFrame_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    (bianchiIIIExInvariantFrame.X i x : Fin 3 → ℝ) = bianchiIIIExXFun i x := by rfl

/-- Normalization `X_i(0) = ξ_i(0)` at `0`. -/
theorem bianchiIIIExInvariantFrame_normalized (i : Fin 3) :
    bianchiIIIExInvariantFrame.X i 0 = bianchiIIIExPreKLA.ξ i 0 := by
  refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) 0).injective ?_
  fin_cases i <;> ext k <;> fin_cases k <;> simp

/-- Invariant frame Lie brackets: `[X₁, X₂] = -X₁`, `[X₁, X₃] = -X₁`, `[X₂, X₃] = 0`. -/
theorem bianchiIIIExInvariantFrame_brackets (x : Fin 3 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIIIExInvariantFrame.X 0)
        (bianchiIIIExInvariantFrame.X 1) x = -bianchiIIIExInvariantFrame.X 0 x ∧
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIIIExInvariantFrame.X 0)
        (bianchiIIIExInvariantFrame.X 2) x = -bianchiIIIExInvariantFrame.X 0 x ∧
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIIIExInvariantFrame.X 1)
        (bianchiIIIExInvariantFrame.X 2) x = 0 := by
  have hst := invariantFrame_structConst bianchiIIIExPreKLA bianchiIIIExInvariantFrame 0
    bianchiIIIExInvariantFrame_normalized
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hst]
      refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
      rw [map_sum]
      simp_rw [map_smul]
      try rw [map_zero]
      try rw [map_neg]
      simp_rw [tangentSpaceCastModel_r3_apply]
      ext k
      fin_cases k <;> dsimp only <;> simp [Fin.sum_univ_three, bianchiIIIExStructConst]

/-- `GL(3)` equivariance (`invariantFrame_gl3_equivariance`): `bianchiIIIExPrimeIF` equals the
`bianchiIIIExR`-linear combination of `bianchiIIIExInvariantFrame`. -/
theorem bianchiIIIExPrimeIF_eq_transform (i : Fin 3) (x : Fin 3 → ℝ) :
    bianchiIIIExPrimeIF.X i x =
      ∑ j : Fin 3, bianchiIIIExR i j • bianchiIIIExInvariantFrame.X j x := by
  have hcomm : ∀ a j y, mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (bianchiIIIExPreKLA.ξ a) (bianchiIIIExPrimeIF.X j) y = 0 := by
    intro a j y
    have hdiff (b : Fin 3) : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent
        (T% (bianchiIIIExPrimePreKLA.ξ b :
          Π z : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z)) y :=
      (bianchiIIIExPrimePreKLA.ξ b).contMDiff.mdifferentiableAt (by simp)
    match a with
    | 0 =>
      have h0 : (bianchiIIIExPreKLA.ξ 0 :
          Π z : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z) =
          bianchiIIIExPrimePreKLA.ξ 0 := by
        funext z
        refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) z).injective ?_
        ext k; fin_cases k <;> simp
      rw [h0]
      exact bianchiIIIExPrimeIF.commute 0 j y
    | 1 =>
      have h1 : (bianchiIIIExPreKLA.ξ 1 :
          Π z : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z) =
          ⇑(bianchiIIIExPrimePreKLA.ξ 1) + ⇑(bianchiIIIExPrimePreKLA.ξ 2) := by
        funext z
        refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) z).injective ?_
        rw [Pi.add_apply, map_add, tangentSpaceCastModel_r3_apply,
          tangentSpaceCastModel_r3_apply, tangentSpaceCastModel_r3_apply]
        ext k; fin_cases k <;> simp
      rw [h1, mlieBracket_add_left (hdiff 1) (hdiff 2),
        bianchiIIIExPrimeIF.commute 1 j y, bianchiIIIExPrimeIF.commute 2 j y, add_zero]
    | 2 =>
      have h2 : (bianchiIIIExPreKLA.ξ 2 :
          Π z : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z) =
          bianchiIIIExPrimePreKLA.ξ 2 := by
        funext z
        refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) z).injective ?_
        ext k; fin_cases k <;> simp
      rw [h2]
      exact bianchiIIIExPrimeIF.commute 2 j y
  have h0 : ∀ j, bianchiIIIExPrimeIF.X j 0 =
      ∑ a : Fin 3, bianchiIIIExR j a • bianchiIIIExPreKLA.ξ a 0 := by
    intro j
    refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) 0).injective ?_
    rw [map_sum]
    simp_rw [map_smul, tangentSpaceCastModel_r3_apply]
    ext k
    fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_three, bianchiIIIExR, bianchiIIIExPrimeIF_coords]
  exact invariantFrame_gl3_equivariance bianchiIIIExPreKLA bianchiIIIExInvariantFrame 0
    bianchiIIIExInvariantFrame_normalized bianchiIIIExPrimeIF.X hcomm bianchiIIIExR
    isUnit_bianchiIIIExR_det h0 i x

/-- Normalization at `0` of the `R`-transformed invariant frame (`Characteristics.lean` API). -/
theorem bianchiIIIExInvariantFrame_gl3Transform_normalized (s : Fin 3) :
    (invariantFrame_gl3Transform bianchiIIIExPreKLA bianchiIIIExInvariantFrame bianchiIIIExR
      isUnit_bianchiIIIExR_det).X s 0 =
      (bianchiIIIExPreKLA.gl3Transform bianchiIIIExR isUnit_bianchiIIIExR_det).ξ s 0 :=
  invariantFrame_gl3Transform_normalized bianchiIIIExPreKLA bianchiIIIExInvariantFrame bianchiIIIExR
    isUnit_bianchiIIIExR_det bianchiIIIExInvariantFrame_normalized s

/-- Consistency with `invariantFrame_gl3Transform_coords`: transforming
`bianchiIIIExInvariantFrame` by `bianchiIIIExR` yields the exact `bianchiIIIExPrimePreKLA`
coordinates of `bianchiIIIExPrimeIF` (`table2BianchiIIIInvariantFrame`). -/
theorem bianchiIIIExInvariantFrame_gl3Transform_coords (s t : Fin 3) (x : Fin 3 → ℝ) :
    (bianchiIIIExPreKLA.gl3Transform bianchiIIIExR isUnit_bianchiIIIExR_det).coords
        ((invariantFrame_gl3Transform bianchiIIIExPreKLA bianchiIIIExInvariantFrame bianchiIIIExR
          isUnit_bianchiIIIExR_det).X s) t x =
      bianchiIIIExPrimePreKLA.coords (bianchiIIIExPrimeIF.X s) t x := by
  rw [invariantFrame_gl3Transform_coords, bianchiIIIExPrimeIF, table2BianchiIIIInvariantFrame_X,
    coords_table2Section]
  have hXcoords (i a : Fin 3) :
      bianchiIIIExPreKLA.coords (bianchiIIIExInvariantFrame.X i) a x =
        ![![Real.exp (x 2), 0, 0], ![-x 1, 1, 0], ![-x 1, 0, 1]] i a := by
    have hexp : bianchiIIIExInvariantFrame.X i x =
        ∑ b : Fin 3, ![![Real.exp (x 2), 0, 0], ![-x 1, 1, 0], ![-x 1, 0, 1]] i b •
          bianchiIIIExPreKLA.ξ b x := by
      refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
      rw [map_sum]
      simp_rw [map_smul, tangentSpaceCastModel_r3_apply]
      ext k
      fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_three]
    rw [PreKLA.coords_def, hexp]
    simp_rw [← bianchiIIIExPreKLA.frameAt_apply x]
    rw [Basis.repr_sum_self]
  simp_rw [hXcoords]
  rw [bianchiIIIExR_inv]
  fin_cases s <;> fin_cases t <;>
    simp [Fin.sum_univ_three, bianchiIIIExR, bianchiIIIMatrix_apply]

/-- Untransforming `bianchiIIIExPrimeIF` (`table2BianchiIIIInvariantFrame`) by `R⁻¹` recovers
`bianchiIIIExInvariantFrame` (`corollaries.tex:18-20`). -/
theorem bianchiIIIExInvariantFrame_eq_untransform (i : Fin 3) (x : Fin 3 → ℝ) :
    (∑ j : Fin 3, bianchiIIIExR⁻¹ i j • bianchiIIIExPrimeIF.X j x) =
      bianchiIIIExInvariantFrame.X i x := by
  refine (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).injective ?_
  rw [map_sum]
  simp_rw [map_smul, tangentSpaceCastModel_r3_apply]
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_three, bianchiIIIExR_inv, bianchiIIIExPrimeIF_coords]

end InvariantFrames

/-! ### 4. Dual Coframe and Bianchi III Spacetime Metrics -/

section DualFrameAndMetrics

private lemma bianchiIIIExDualFrame_smooth0 :
    ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ Real.exp (-x 2) • coordProjCLM 1) :=
  (Real.contDiff_exp.comp (-coordProjCLM 2).contDiff).smul contDiff_const

/-- **Bianchi III dual coframe** (`corollaries.tex:24`):
`e¹ = exp(-x³) dx²`, `e² = dx¹`, `e³ = dx³ - dx¹`. -/
def bianchiIIIExDualFrame : DualFrame bianchiIIIExPreKLA bianchiIIIExInvariantFrame where
  e :=
    ![smoothFormR3 (fun x ↦ Real.exp (-x 2) • coordProjCLM 1) bianchiIIIExDualFrame_smooth0,
      smoothFormR3 (fun _ ↦ coordProjCLM 0) contDiff_const,
      smoothFormR3 (fun _ ↦ coordProjCLM 2 - coordProjCLM 0) contDiff_const]
  pair_eq i j x := by
    have hexp : Real.exp (-x 2) * Real.exp (x 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    fin_cases i <;> fin_cases j <;> (dsimp; rw [smoothFormR3_apply])
    · exact hexp
    · exact mul_zero _
    · exact mul_zero _
    · rfl
    · rfl
    · rfl
    · change (0 : ℝ) - 0 = 0; ring
    · change (1 : ℝ) - 1 = 0; ring
    · change (1 : ℝ) - 0 = 1; ring

@[simp, grind =] theorem bianchiIIIExDualFrame_apply_zero (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (bianchiIIIExDualFrame.e 0).1 x ![v] = Real.exp (-x 2) * v 1 := by
  rw [bianchiIIIExDualFrame]; dsimp; rw [smoothFormR3_apply]; rfl

@[simp, grind =] theorem bianchiIIIExDualFrame_apply_one (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (bianchiIIIExDualFrame.e 1).1 x ![v] = v 0 := by
  rw [bianchiIIIExDualFrame]; dsimp; rw [smoothFormR3_apply]; rfl

@[simp, grind =] theorem bianchiIIIExDualFrame_apply_two (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    (bianchiIIIExDualFrame.e 2).1 x ![v] = v 2 - v 0 := by
  rw [bianchiIIIExDualFrame]; dsimp; rw [smoothFormR3_apply]; rfl

/-- General synchronous Bianchi III spacetime metric built via `spacetimeMetric`
(`corollaries.tex:28`). -/
def bianchiIIIExSpacetimeMetric (g₀₀ : ℝ → ℝ) (hg₀₀_s : ContDiff ℝ ∞ g₀₀)
    (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0) (g_sp : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_s : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_sp t i j))
    (hg_sp_symm : ∀ t, (g_sp t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_sp t).det) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) :=
  spacetimeMetric bianchiIIIExDualFrame g₀₀ hg₀₀_s hg₀₀_ne g_sp hg_sp_s hg_sp_symm hg_sp_det

/-- Every lifted generator `bianchiIIIExPreKLA.ξ a` is a Killing field of
`bianchiIIIExSpacetimeMetric`. -/
theorem bianchiIIIExSpacetimeMetric_isKilling (g₀₀ : ℝ → ℝ) (hg₀₀_s : ContDiff ℝ ∞ g₀₀)
    (hg₀₀_ne : ∀ t, g₀₀ t ≠ 0) (g_sp : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_sp_s : ∀ i j, ContDiff ℝ ∞ (fun t ↦ g_sp t i j))
    (hg_sp_symm : ∀ t, (g_sp t).IsSymm) (hg_sp_det : ∀ t, IsUnit (g_sp t).det) (a : Fin 3) :
    (bianchiIIIExSpacetimeMetric g₀₀ hg₀₀_s hg₀₀_ne g_sp hg_sp_s hg_sp_symm
      hg_sp_det).IsKillingField
      (bianchiIIIExSpacetimeMetric g₀₀ hg₀₀_s hg₀₀_ne g_sp hg_sp_s hg_sp_symm
        hg_sp_det).leviCivitaConnection
      (liftSpatial (I := 𝓘(ℝ, Fin 3 → ℝ)) (bianchiIIIExPreKLA.ξ a)) :=
  isKillingField_leviCivitaConnection_liftSpatial bianchiIIIExPreKLA bianchiIIIExDualFrame
    g₀₀ hg₀₀_s hg₀₀_ne g_sp hg_sp_s hg_sp_symm hg_sp_det a

private def bianchiIIIExGeneralBilin (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (p : ℝ × (Fin 3 → ℝ)) :
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p →L[ℝ] ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, g_mat p.1 μ ν •
    ((SmoothForm.degreeOneEquiv (spacetimeCoframe bianchiIIIExDualFrame μ) p).smulRight
      (SmoothForm.degreeOneEquiv (spacetimeCoframe bianchiIIIExDualFrame ν) p))

private lemma bianchiIIIExGeneralBilin_apply (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (p : ℝ × (Fin 3 → ℝ)) (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p) :
    bianchiIIIExGeneralBilin g_mat p u v =
      ∑ μ : Fin 4, ∑ ν : Fin 4, g_mat p.1 μ ν *
        ((spacetimeCoframe bianchiIIIExDualFrame μ).1 p ![u] *
          (spacetimeCoframe bianchiIIIExDualFrame ν).1 p ![v]) := by
  simp [bianchiIIIExGeneralBilin]

private lemma bianchiIIIExGeneralBilin_symm (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_symm : ∀ t, (g_mat t).IsSymm) (p : ℝ × (Fin 3 → ℝ)) :
    (bianchiIIIExGeneralBilin g_mat p).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, bianchiIIIExGeneralBilin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [(hg_symm p.1).apply μ ν]; ring

private lemma bianchiIIIEx_contMDiff_smulRight
    (α β : Cₛ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ); (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ,
      fun p : ℝ × (Fin 3 → ℝ) ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p →L[ℝ] ℝ⟯) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)).prod
        𝓘(ℝ, (ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' ((ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) p
        ((α p).smulRight (β p))) := by
  let J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)
  let F := ℝ × (Fin 3 → ℝ)
  let _ : IsManifold J (∞ + 1) F := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ F (TangentSpace J : F → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  intro p₀
  let e₀ := trivializationAt F (TangentSpace J : F → Type _) p₀
  let e' := trivializationAt (F →L[ℝ] ℝ) (fun p : F ↦ TangentSpace J p →L[ℝ] ℝ) p₀
  let b := Module.finBasis ℝ F
  have hmem₀ : p₀ ∈ e₀.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J : F → Type _) p₀
  have hmem' : p₀ ∈ e'.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (F →L[ℝ] ℝ)
      (fun p : F ↦ TangentSpace J p →L[ℝ] ℝ) p₀
  have hnhds : e₀.baseSet ∩ e'.baseSet ∈ nhds p₀ :=
    (e₀.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hmem₀, hmem'⟩
  have hfn (j : Fin (Module.finrank ℝ F)) :
      ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun p ↦ TotalSpace.mk' (F →L[ℝ] ℝ) p (((α p).smulRight (β p)) (e₀.localFrame b j p)))
        (e₀.baseSet ∩ e'.baseSet) := by
    have hαj : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun p ↦ (α p) (e₀.localFrame b j p))
        (e₀.baseSet ∩ e'.baseSet) := by
      intro p hp
      have hsec := (α.contMDiff.contMDiffOn.mono Set.inter_subset_left p hp).clm_bundle_apply
        ((e₀.contMDiffOn_localFrame_baseSet ∞ b j).mono Set.inter_subset_left p hp)
      exact (contMDiffWithinAt_totalSpace_iff (IB := J) (F := ℝ)
        (E := Bundle.Trivial F ℝ)).mp hsec |>.2
    have hsm := hαj.smul_section (β.contMDiff.contMDiffOn.mono Set.inter_subset_left)
    refine hsm.congr fun p _ ↦ ?_
    exact congrArg (TotalSpace.mk' (F →L[ℝ] ℝ) p) (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact ((TauCeti.Manifold.contMDiffOn_hom_of_localFrame (e := e₀) (e' := e') b
    contMDiffOn_id (Set.mapsTo_id _) hfn).contMDiffAt hnhds)

private lemma bianchiIIIEx_eq_sum_spacetimeFrame (p : ℝ × (Fin 3 → ℝ))
    (w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p) :
    w = w.1 • spacetimeFrame bianchiIIIExInvariantFrame 0 p +
      ∑ i : Fin 3, (bianchiIIIExDualFrame.e i).1 p.2 ![w.2] •
        spacetimeFrame bianchiIIIExInvariantFrame i.succ p := by
  let f0 : ℝ × TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p.2 :=
    spacetimeFrame bianchiIIIExInvariantFrame 0 p
  let fi : Fin 3 → ℝ × TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p.2 :=
    fun i ↦ spacetimeFrame bianchiIIIExInvariantFrame i.succ p
  have hf0 : f0 = ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p.2)) :=
    spacetimeFrame_zero bianchiIIIExInvariantFrame p
  have hfi : ∀ i, fi i = ((0 : ℝ), bianchiIIIExInvariantFrame.X i p.2) :=
    fun i ↦ spacetimeFrame_succ bianchiIIIExInvariantFrame i p
  let rhs : ℝ × TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p.2 :=
    w.1 • f0 + ∑ i : Fin 3, (bianchiIIIExDualFrame.e i).1 p.2 ![w.2] • fi i
  change (w : ℝ × TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p.2) = rhs
  refine Prod.ext ?_ ?_
  · simp [rhs, hf0, hfi, Fin.sum_univ_three]
  · simp only [rhs, hf0, hfi, Fin.sum_univ_three, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
      zero_add]
    have hsum := bianchiIIIExDualFrame.eq_sum_apply_smul p.2 w.2
    rw [Fin.sum_univ_three] at hsum
    exact hsum.symm

/-- General `4 × 4` time-dependent Bianchi III spacetime metric
`g = g_{μν}(t) e^μ e^ν` (`corollaries.tex:28`), allowing arbitrary smooth symmetric
nondegenerate time-dependent `4 × 4` matrices `g_mat`. -/
def bianchiIIIExGeneralMetric (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_symm : ∀ t, (g_mat t).IsSymm) (hg_det : ∀ t, IsUnit (g_mat t).det) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) where
  toContMDiffSection :=
    ⟨bianchiIIIExGeneralBilin g_mat, by
      let J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)
      let F := ℝ × (Fin 3 → ℝ)
      let _ : IsManifold J (∞ + 1) F := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
      let _ : ContMDiffVectorBundle ∞ F (TangentSpace J : F → Type _) J :=
        TangentBundle.contMDiffVectorBundle
      have heq : bianchiIIIExGeneralBilin g_mat = fun p ↦ ∑ μ : Fin 4, ∑ ν : Fin 4,
          g_mat p.1 μ ν •
            ((SmoothForm.degreeOneEquiv (spacetimeCoframe bianchiIIIExDualFrame μ) p).smulRight
              (SmoothForm.degreeOneEquiv (spacetimeCoframe bianchiIIIExDualFrame ν) p)) := rfl
      rw [heq]
      exact ContMDiff.sum_section fun μ _ ↦ ContMDiff.sum_section fun ν _ ↦
        ((hg_smooth μ ν).contMDiff.comp contMDiff_fst).smul_section
          (bianchiIIIEx_contMDiff_smulRight
            (SmoothForm.degreeOneEquiv (spacetimeCoframe bianchiIIIExDualFrame μ))
            (SmoothForm.degreeOneEquiv (spacetimeCoframe bianchiIIIExDualFrame ν)))⟩
  symm := bianchiIIIExGeneralBilin_symm g_mat hg_symm
  nondegenerate p := by
    have hsep : ∀ u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p,
        (∀ v, (bianchiIIIExGeneralBilin g_mat p).toBilinForm u v = 0) → u = 0 := by
      intro u hu
      let w : Fin 4 → ℝ := fun μ ↦ (spacetimeCoframe bianchiIIIExDualFrame μ).1 p ![u]
      have hmul : g_mat p.1 *ᵥ w = 0 := by
        ext ν
        have huν := hu (spacetimeFrame bianchiIIIExInvariantFrame ν p)
        simp only [ContinuousLinearMap.toBilinForm_apply, bianchiIIIExGeneralBilin_apply,
          spacetimeCoframe_pair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true] at huν
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w]
        exact (Finset.sum_congr rfl fun μ _ ↦ by rw [(hg_symm p.1).apply ν μ]).trans huν
      have hw0 : w = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (g_mat p.1) (hg_det p.1)] using
          congrArg (fun z ↦ (g_mat p.1)⁻¹ *ᵥ z) hmul
      have hu_eq : u = ∑ μ : Fin 4, w μ • spacetimeFrame bianchiIIIExInvariantFrame μ p := by
        rw [Fin.sum_univ_succ]
        simpa [w, spacetimeCoframe_zero_apply, spacetimeCoframe_succ_apply] using
          bianchiIIIEx_eq_sum_spacetimeFrame p u
      rw [hu_eq]
      exact Finset.sum_eq_zero fun μ _ ↦ by rw [show w μ = 0 from congrFun hw0 μ, zero_smul]
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦
      ((bianchiIIIExGeneralBilin_symm g_mat hg_symm p).eq v u).trans (hv u)⟩

@[simp, grind =] theorem bianchiIIIExGeneralMetric_apply
    (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_symm : ∀ t, (g_mat t).IsSymm) (hg_det : ∀ t, IsUnit (g_mat t).det)
    (p : ℝ × (Fin 3 → ℝ)) (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p) :
    bianchiIIIExGeneralMetric g_mat hg_smooth hg_symm hg_det p u v =
      ∑ μ : Fin 4, ∑ ν : Fin 4, g_mat p.1 μ ν *
        ((spacetimeCoframe bianchiIIIExDualFrame μ).1 p ![u] *
          (spacetimeCoframe bianchiIIIExDualFrame ν).1 p ![v]) :=
  bianchiIIIExGeneralBilin_apply g_mat p u v

/-- Every lifted generator `bianchiIIIExPreKLA.ξ a` is a Killing vector field of any general
separated Bianchi III metric `g = g_{μν}(t) e^μ e^ν` (`corollaries.tex:28-30`). -/
theorem bianchiIIIExGeneralMetric_isKilling
    (g_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hg_smooth : ∀ μ ν, ContDiff ℝ ∞ (fun t ↦ g_mat t μ ν))
    (hg_symm : ∀ t, (g_mat t).IsSymm) (hg_det : ∀ t, IsUnit (g_mat t).det) (a : Fin 3) :
    (bianchiIIIExGeneralMetric g_mat hg_smooth hg_symm hg_det).IsKillingField
      (bianchiIIIExGeneralMetric g_mat hg_smooth hg_symm hg_det).leviCivitaConnection
      (liftSpatial (I := 𝓘(ℝ, Fin 3 → ℝ)) (bianchiIIIExPreKLA.ξ a)) := by
  let g := bianchiIIIExGeneralMetric g_mat hg_smooth hg_symm hg_det
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  let _ : IsManifold 𝓘(ℝ, Fin 3 → ℝ) (minSmoothness ℝ 2) (Fin 3 → ℝ) :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) ℝ :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let V : Π p : ℝ × (Fin 3 → ℝ), TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p :=
    liftSpatial (I := 𝓘(ℝ, Fin 3 → ℝ)) (bianchiIIIExPreKLA.ξ a)
  have hbr (μ : Fin 4) (p : ℝ × (Fin 3 → ℝ)) :
      mlieBracket (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) V
        (spacetimeFrame bianchiIIIExInvariantFrame μ) p = 0 := by
    have h0R : MDiffAt (T% (0 : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y)) p.1 :=
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
    have hξa : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent
        (T% (bianchiIIIExPreKLA.ξ a :
          Π y : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) p.2 :=
      (bianchiIIIExPreKLA.ξ a).contMDiff.mdifferentiableAt (by simp)
    induction μ using Fin.cases with
    | zero =>
      have h1R : MDiffAt (T% (fun y : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) y))) p.1 :=
        ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt
          (by simp)
      change mlieBracket (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
        (prodVectorField 0 (bianchiIIIExPreKLA.ξ a))
        (prodVectorField (fun y : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) y)) 0) p = 0
      rw [mlieBracket_swap_apply, mlieBracket_prodVectorField_horizontal_vertical h1R hξa, neg_zero]
    | succ i =>
      change mlieBracket (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
        (prodVectorField 0 (bianchiIIIExPreKLA.ξ a))
        (prodVectorField 0 (bianchiIIIExInvariantFrame.X i)) p = 0
      rw [mlieBracket_prodVectorField h0R h0R hξa
        ((bianchiIIIExInvariantFrame.X i).contMDiff.mdifferentiableAt (by simp))]
      exact Prod.ext ((prodVectorField_fst _ _ p).trans (mlieBracket_const_model_space 0 0 p.1))
        ((prodVectorField_snd _ _ p).trans (bianchiIIIExInvariantFrame.commute a i p.2))
  have hframe (μ ν : Fin 4) (p : ℝ × (Fin 3 → ℝ)) :
      g.lieDerivMetric g.leviCivitaConnection V p
        (spacetimeFrame bianchiIIIExInvariantFrame μ p)
        (spacetimeFrame bianchiIIIExInvariantFrame ν p) = 0 := by
    rw [hcov.lieDerivMetric_eq_mvfderiv
      ((contMDiff_liftSpatial (bianchiIIIExPreKLA.ξ a)).mdifferentiableAt (by simp))
      ((spacetimeFrame bianchiIIIExInvariantFrame μ).contMDiff.mdifferentiableAt (by simp))
      ((spacetimeFrame bianchiIIIExInvariantFrame ν).contMDiff.mdifferentiableAt (by simp)),
      hbr μ p, hbr ν p,
      show g p 0 (spacetimeFrame bianchiIIIExInvariantFrame ν p) = 0 by simp,
      show g p (spacetimeFrame bianchiIIIExInvariantFrame μ p) 0 = 0 by simp,
      sub_zero, sub_zero]
    have hfn : (fun q : ℝ × (Fin 3 → ℝ) ↦
          g q (spacetimeFrame bianchiIIIExInvariantFrame μ q)
            (spacetimeFrame bianchiIIIExInvariantFrame ν q)) =
        (fun t ↦ g_mat t μ ν) ∘ Prod.fst := by
      funext q
      simp only [g, bianchiIIIExGeneralMetric_apply, spacetimeCoframe_pair, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    have hcomp := mvfderiv_comp_apply p ((hg_smooth μ ν).contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ))) (V p)
    have hVp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, ℝ) Prod.fst p (V p) = 0 := by
      rw [(hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) p).mfderiv]
      change (V p).1 = 0
      simp [V]
    rw [hfn, hcomp, hVp, map_zero]
  rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]
  intro p u v
  rw [← ContMDiffNondegenerateMetric.lieDerivMetric_apply]
  conv_lhs =>
    rw [bianchiIIIEx_eq_sum_spacetimeFrame p u, bianchiIIIEx_eq_sum_spacetimeFrame p v]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]
  dsimp only [g, V] at hframe
  simp only [hframe, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Diagonal Bianchi III spacetime metric** (`corollaries.tex:30-33`):
`g_{μν}(t) = diag(-1, a(t)², b(t)², c(t)²)`. -/
def bianchiIIIExDiagMetric (a b c : ℝ → ℝ)
    (ha_s : ContDiff ℝ ∞ a) (hb_s : ContDiff ℝ ∞ b) (hc_s : ContDiff ℝ ∞ c)
    (ha_ne : ∀ t, a t ≠ 0) (hb_ne : ∀ t, b t ≠ 0) (hc_ne : ∀ t, c t ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) :=
  bianchiIIIExSpacetimeMetric (fun _ ↦ -1) contDiff_const (fun _ ↦ by norm_num)
    (fun t ↦ Matrix.diagonal ![a t ^ 2, b t ^ 2, c t ^ 2])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        first
        | exact contDiff_const
        | exact ha_s.pow 2
        | exact hb_s.pow 2
        | exact hc_s.pow 2)
    (fun t ↦ isSymm_diag3 _)
    (fun t ↦ isUnit_diag3_sq_det (ha_ne t) (hb_ne t) (hc_ne t))

theorem bianchiIIIExDiagMetric_eq_spacetimeMetric (a b c : ℝ → ℝ)
    (ha_s : ContDiff ℝ ∞ a) (hb_s : ContDiff ℝ ∞ b) (hc_s : ContDiff ℝ ∞ c)
    (ha_ne : ∀ t, a t ≠ 0) (hb_ne : ∀ t, b t ≠ 0) (hc_ne : ∀ t, c t ≠ 0)
    (hg_sp_s : ∀ i j, ContDiff ℝ ∞ (fun t ↦ Matrix.diagonal ![a t ^ 2, b t ^ 2, c t ^ 2] i j))
    (hg_sp_symm : ∀ t, (Matrix.diagonal ![a t ^ 2, b t ^ 2, c t ^ 2]).IsSymm)
    (hg_sp_det : ∀ t, IsUnit (Matrix.diagonal ![a t ^ 2, b t ^ 2, c t ^ 2]).det) :
    bianchiIIIExDiagMetric a b c ha_s hb_s hc_s ha_ne hb_ne hc_ne =
      spacetimeMetric bianchiIIIExDualFrame (fun _ ↦ -1) contDiff_const (fun _ ↦ by norm_num)
        (fun t ↦ Matrix.diagonal ![a t ^ 2, b t ^ 2, c t ^ 2])
        hg_sp_s hg_sp_symm hg_sp_det := by
  rw [bianchiIIIExDiagMetric, bianchiIIIExSpacetimeMetric]

theorem bianchiIIIExDiagMetric_nondegenerate (a b c : ℝ → ℝ)
    (ha_s : ContDiff ℝ ∞ a) (hb_s : ContDiff ℝ ∞ b) (hc_s : ContDiff ℝ ∞ c)
    (ha_ne : ∀ t, a t ≠ 0) (hb_ne : ∀ t, b t ≠ 0) (hc_ne : ∀ t, c t ≠ 0)
    (p : ℝ × (Fin 3 → ℝ)) :
    (bianchiIIIExDiagMetric a b c ha_s hb_s hc_s ha_ne hb_ne hc_ne p).toBilinForm.Nondegenerate :=
  (bianchiIIIExDiagMetric a b c ha_s hb_s hc_s ha_ne hb_ne hc_ne).nondegenerate p

/-- Coordinate expansion of `bianchiIIIExDiagMetric` (`corollaries.tex:32`):
`-dt² + a(t)² exp(-2x³)(dx²)² + b(t)²(dx¹)² + c(t)²(dx¹ - dx³)²`. -/
theorem bianchiIIIExDiagMetric_apply_coords (a b c : ℝ → ℝ)
    (ha_s : ContDiff ℝ ∞ a) (hb_s : ContDiff ℝ ∞ b) (hc_s : ContDiff ℝ ∞ c)
    (ha_ne : ∀ t, a t ≠ 0) (hb_ne : ∀ t, b t ≠ 0) (hc_ne : ∀ t, c t ≠ 0)
    (p : ℝ × (Fin 3 → ℝ)) (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p) :
    bianchiIIIExDiagMetric a b c ha_s hb_s hc_s ha_ne hb_ne hc_ne p u v =
      -u.1 * v.1 + a p.1 ^ 2 * Real.exp (-2 * p.2 2) * (u.2 1 * v.2 1) +
        b p.1 ^ 2 * (u.2 0 * v.2 0) +
        c p.1 ^ 2 * ((u.2 0 - u.2 2) * (v.2 0 - v.2 2)) := by
  let u' : ℝ × (Fin 3 → ℝ) := u
  let v' : ℝ × (Fin 3 → ℝ) := v
  have h0u : (bianchiIIIExDualFrame.e 0).1 p.2 ![u.2] = Real.exp (-p.2 2) * u'.2 1 :=
    bianchiIIIExDualFrame_apply_zero p.2 u.2
  have h1u : (bianchiIIIExDualFrame.e 1).1 p.2 ![u.2] = u'.2 0 :=
    bianchiIIIExDualFrame_apply_one p.2 u.2
  have h2u : (bianchiIIIExDualFrame.e 2).1 p.2 ![u.2] = u'.2 2 - u'.2 0 :=
    bianchiIIIExDualFrame_apply_two p.2 u.2
  have h0v : (bianchiIIIExDualFrame.e 0).1 p.2 ![v.2] = Real.exp (-p.2 2) * v'.2 1 :=
    bianchiIIIExDualFrame_apply_zero p.2 v.2
  have h1v : (bianchiIIIExDualFrame.e 1).1 p.2 ![v.2] = v'.2 0 :=
    bianchiIIIExDualFrame_apply_one p.2 v.2
  have h2v : (bianchiIIIExDualFrame.e 2).1 p.2 ![v.2] = v'.2 2 - v'.2 0 :=
    bianchiIIIExDualFrame_apply_two p.2 v.2
  rw [bianchiIIIExDiagMetric, bianchiIIIExSpacetimeMetric, spacetimeMetric_apply]
  change (-1 : ℝ) * (u'.1 * v'.1) + ∑ i : Fin 3, ∑ j : Fin 3,
      Matrix.diagonal ![a p.1 ^ 2, b p.1 ^ 2, c p.1 ^ 2] i j *
        ((bianchiIIIExDualFrame.e i).1 p.2 ![u.2] *
          (bianchiIIIExDualFrame.e j).1 p.2 ![v.2]) =
    -u'.1 * v'.1 + a p.1 ^ 2 * Real.exp (-2 * p.2 2) * (u'.2 1 * v'.2 1) +
      b p.1 ^ 2 * (u'.2 0 * v'.2 0) +
      c p.1 ^ 2 * ((u'.2 0 - u'.2 2) * (v'.2 0 - v'.2 2))
  simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
    Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0u, h1u, h2u,
    h0v, h1v, h2v, zero_mul, add_zero, zero_add]
  rw [show Real.exp (-2 * p.2 2) = Real.exp (-p.2 2) * Real.exp (-p.2 2) by
    rw [← Real.exp_add]; congr 1; ring]
  ring

/-- Every Bianchi III generator `bianchiIIIExPreKLA.ξ k` lifts to a Killing vector field of
`bianchiIIIExDiagMetric` (`corollaries.tex:30-33`). -/
theorem bianchiIIIExDiagMetric_isKilling (a b c : ℝ → ℝ)
    (ha_s : ContDiff ℝ ∞ a) (hb_s : ContDiff ℝ ∞ b) (hc_s : ContDiff ℝ ∞ c)
    (ha_ne : ∀ t, a t ≠ 0) (hb_ne : ∀ t, b t ≠ 0) (hc_ne : ∀ t, c t ≠ 0) (k : Fin 3) :
    (bianchiIIIExDiagMetric a b c ha_s hb_s hc_s ha_ne hb_ne hc_ne).IsKillingField
      (bianchiIIIExDiagMetric a b c ha_s hb_s hc_s ha_ne hb_ne hc_ne).leviCivitaConnection
      (liftSpatial (I := 𝓘(ℝ, Fin 3 → ℝ)) (bianchiIIIExPreKLA.ξ k)) :=
  bianchiIIIExSpacetimeMetric_isKilling _ _ _ _ _ _ _ k

/-- Non-vacuity witness instantiating `bianchiIIIExDiagMetric` with nonconstant smooth positive
scale factors `a(t) = 1`, `b(t) = exp t`, `c(t) = 2`. -/
theorem bianchiIIIExDiagMetric_witness :
    ∃ g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
        (M := ℝ × (Fin 3 → ℝ)),
      ∀ k : Fin 3, g.IsKillingField g.leviCivitaConnection
        (liftSpatial (I := 𝓘(ℝ, Fin 3 → ℝ)) (bianchiIIIExPreKLA.ξ k)) :=
  ⟨bianchiIIIExDiagMetric (fun _ ↦ 1) Real.exp (fun _ ↦ 2)
    contDiff_const Real.contDiff_exp contDiff_const
    (fun _ ↦ one_ne_zero) Real.exp_ne_zero (fun _ ↦ by norm_num),
   bianchiIIIExDiagMetric_isKilling (fun _ ↦ 1) Real.exp (fun _ ↦ 2)
    contDiff_const Real.contDiff_exp contDiff_const
    (fun _ ↦ one_ne_zero) Real.exp_ne_zero (fun _ ↦ by norm_num)⟩

end DualFrameAndMetrics

end Papers.arxiv_2408_04938

end
