module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.Defs
public import PaperLib.Geometry.RiemannianMetric.SingularMetric
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Singular Riemannian Metrics, Pullbacks, and Submersions

This module formalizes Section 2.1 (singular Riemannian metrics, pullback metrics, coordinate
pullback matrix formula, and submersions) of Alessandro Benfenati and Alessio Marta, "A singular
Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable Layers and
Random Walks on $n$-dimensional Classes" (`arXiv:2404.06104`, submitted 2024-04-09), directly on
the canonical `Manifold.SingularRiemannianMetric` and `Manifold.IsSubmersion` carriers.

## Main declarations

- `tangentToAmbient`: canonical continuous linear equivalence `TangentSpace 𝓘(ℝ, E) p ≃L[ℝ] E` for
  any manifold `M` modeled on `E` (in particular, `U : TopologicalSpace.Opens E`).
- `ofEuclidean`, `ofEuclideanOpens`, `ofMatrixFun`: canonical constructors for
  `Manifold.SingularRiemannianMetric` on normed spaces, open subsets, and matrix-valued tensors.
- `toMatrix`, `toMatrix_isSymm`, `toMatrix_posSemidef`, `form_eq_sum_toMatrix`: coordinate matrix
  representation on `EuclideanSpace ℝ (Fin d)`.
- `restrictToAmbient`, `restrictOpens`, `contMDiff_restrictToAmbient`,
  `contMDiff_restrictOpens`, `mfderiv_restrictToAmbient_apply`, `mfderiv_restrictOpens_apply`:
  open-subset manifold regularity and derivative bridges.
- `pullbackFromAmbient`, `pullbackOpens`, `nullSubspace_pullbackFromAmbient_eq_ker_fderiv`,
  `nullSubspace_pullbackOpens_eq_ker_fderiv`, `pullback_coord_entry`: pullback metrics and the
  coordinate pullback matrix formula (`eq:pullback`).
- `isSubmersionOnOpen_of_manifold_isSubmersion`, `isSubmersion_of_isSubmersionOnOpen_univ`,
  `isSubmersionOnOpens_iff_manifold_isSubmersion`, `isSubmersionOnOpen_iff_finrank_range`,
  `jacobianMatrix`, `isSubmersionOnOpen_iff_matrixRank`: bridges to `Manifold.IsSubmersion` and
  Jacobian rank (`def:submersion`, `manuscript.tex:178`).

## Formalization notes

None in this module; see `Papers/arxiv_2404_06104/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section TangentConversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical continuous linear equivalence identifying `TangentSpace 𝓘(ℝ, E) p` for
`p : M` (`[ChartedSpace E M]`) with the ambient normed space `E`. -/
@[expose]
def tangentToAmbient {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (p : M) :
    TangentSpace 𝓘(ℝ, E) p ≃L[ℝ] E :=
  ContinuousLinearEquiv.refl ℝ E

lemma tangentToAmbient_apply {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (p : M)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    tangentToAmbient p v = v := by
  rfl

lemma tangentToAmbient_symm_apply {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (p : M)
    (v : E) :
    (tangentToAmbient p).symm v = v := by
  rfl

end TangentConversion

section EuclideanConstructors

/-- Canonical Euclidean `SingularRiemannianMetric` on an inner product space `E`. -/
def ofEuclidean (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ∞ω) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k E :=
  Manifold.SingularRiemannianMetric.ofSimplified (fun _ ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
    (fun _ v w ↦ by change inner ℝ v w = inner ℝ w v; exact real_inner_comm w v)
    (fun _ _ ↦ by change 0 ≤ inner ℝ _ _; exact real_inner_self_nonneg)
    contDiff_const

variable {E : Type*} [NormedAddCommGroup E]

@[simp]
lemma ofEuclidean_form [InnerProductSpace ℝ E] (k : ℕ∞ω) (p : E)
    (v w : TangentSpace 𝓘(ℝ, E) p) :
    (ofEuclidean E k).form p v w =
      inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p w) := by
  rw [ofEuclidean, Manifold.SingularRiemannianMetric.ofSimplified_form]
  rfl

@[simp]
lemma ofEuclidean_seminorm [InnerProductSpace ℝ E] (k : ℕ∞ω) (p : E)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    (ofEuclidean E k).seminorm p v = ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) p v‖ := by
  rw [Manifold.SingularRiemannianMetric.seminorm_def, ofEuclidean_form,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem isPosDef_ofEuclidean [InnerProductSpace ℝ E] (k : ℕ∞ω) :
    (ofEuclidean E k).IsPosDef := by
  rw [Manifold.SingularRiemannianMetric.isPosDef_iff]
  intro p v hv
  rw [ofEuclidean_form]
  exact real_inner_self_pos.2 fun h0 ↦ hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
    (by rw [map_zero]; exact h0))

@[simp]
lemma nullSubspace_ofEuclidean [InnerProductSpace ℝ E] (k : ℕ∞ω) (p : E) :
    (ofEuclidean E k).nullSubspace p = ⊥ :=
  (Manifold.SingularRiemannianMetric.isPosDef_iff_nullSubspace_eq_bot _).1
    (isPosDef_ofEuclidean k) p

/-- Canonical Euclidean `SingularRiemannianMetric` restricted to an open subset `U : Opens E`. -/
def ofEuclideanOpens [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E) (k : ℕ∞ω) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U :=
  Manifold.SingularRiemannianMetric.ofOpens U (fun _ ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
    (fun _ _ v w ↦ by change inner ℝ v w = inner ℝ w v; exact real_inner_comm w v)
    (fun _ _ _ ↦ by change 0 ≤ inner ℝ _ _; exact real_inner_self_nonneg)
    contDiffOn_const

@[simp]
lemma ofEuclideanOpens_form [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E) (k : ℕ∞ω)
    (p : U) (v w : TangentSpace 𝓘(ℝ, E) p) :
    (ofEuclideanOpens U k).form p v w =
      inner ℝ (tangentToAmbient p v) (tangentToAmbient p w) := by
  rw [ofEuclideanOpens, Manifold.SingularRiemannianMetric.ofOpens_form]
  rfl

@[simp]
lemma ofEuclideanOpens_seminorm [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E) (k : ℕ∞ω)
    (p : U) (v : TangentSpace 𝓘(ℝ, E) p) :
    (ofEuclideanOpens U k).seminorm p v = ‖tangentToAmbient p v‖ := by
  rw [Manifold.SingularRiemannianMetric.seminorm_def, ofEuclideanOpens_form,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem isPosDef_ofEuclideanOpens [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E)
    (k : ℕ∞ω) : (ofEuclideanOpens U k).IsPosDef := by
  rw [Manifold.SingularRiemannianMetric.isPosDef_iff]
  intro p v hv
  rw [ofEuclideanOpens_form]
  exact real_inner_self_pos.2 fun h0 ↦ hv ((tangentToAmbient p).injective
    (by rw [map_zero]; exact h0))

@[simp]
lemma nullSubspace_ofEuclideanOpens [InnerProductSpace ℝ E] (U : TopologicalSpace.Opens E)
    (k : ℕ∞ω) (p : U) : (ofEuclideanOpens U k).nullSubspace p = ⊥ :=
  (Manifold.SingularRiemannianMetric.isPosDef_iff_nullSubspace_eq_bot _).1
    (isPosDef_ofEuclideanOpens U k) p

end EuclideanConstructors

section MatrixMetrics

/-- Construct a `SingularRiemannianMetric` on `U : Opens (EuclideanSpace ℝ (Fin d))` from a
matrix-valued function `G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`. -/
def ofMatrixFun {d : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {k : ℕ∞ω}
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ p ∈ U, (G p).IsSymm)
    (hpos : ∀ p ∈ U, (G p).PosSemidef)
    (hdiff : ∀ i j, ContDiffOn ℝ k (fun p ↦ G p i j) U) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k U :=
  Manifold.SingularRiemannianMetric.ofOpens U
    (fun p ↦ ∑ i : Fin d, ∑ j : Fin d,
      G p i j • (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j))
    (fun p hp v w ↦ by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : Matrix.transpose (G p) j i = G p j i :=
        congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i) (hsymm p hp).eq
      rw [Matrix.transpose_apply] at hij
      rw [hij]
      ring)
    (fun p hp v ↦ by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      have hpsd := (hpos p hp).dotProduct_mulVec_nonneg (fun i ↦ v i)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hpsd
      refine le_trans hpsd (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hdiff i j).smul contDiffOn_const)

@[simp]
lemma ofMatrixFun_form {d : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {k : ℕ∞ω}
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ p ∈ U, (G p).IsSymm)
    (hpos : ∀ p ∈ U, (G p).PosSemidef)
    (hdiff : ∀ i j, ContDiffOn ℝ k (fun p ↦ G p i j) U)
    (p : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
    (ofMatrixFun U G hsymm hpos hdiff).form p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        G p.1 i j * (tangentToAmbient p v i * tangentToAmbient p w j) := by
  rw [ofMatrixFun, Manifold.SingularRiemannianMetric.ofOpens_form]
  change (∑ i : Fin d, ∑ j : Fin d,
    G p.1 i j • (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j))
      (tangentToAmbient p v) (tangentToAmbient p w) = _
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

/-- The matrix representing a singular metric on `U : Opens (EuclideanSpace ℝ (Fin d))`
in the standard Euclidean basis coordinates. -/
def toMatrix {d : ℕ} {k : ℕ∞ω} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k U)
    (p : U) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    g.form p ((tangentToAmbient p).symm (EuclideanSpace.single i 1))
      ((tangentToAmbient p).symm (EuclideanSpace.single j 1))

@[simp]
lemma toMatrix_apply {d : ℕ} {k : ℕ∞ω} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k U)
    (p : U) (i j : Fin d) :
    toMatrix g p i j =
      g.form p ((tangentToAmbient p).symm (EuclideanSpace.single i 1))
        ((tangentToAmbient p).symm (EuclideanSpace.single j 1)) := by
  rfl

/-- Coordinate matrix representation on the whole Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
def toMatrixAmbient {d : ℕ} {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k
      (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    g.form p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.single i 1))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.single j 1))

@[simp]
lemma toMatrixAmbient_apply {d : ℕ} {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k
      (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    toMatrixAmbient g p i j =
      g.form p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.single i 1))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.single j 1)) := by
  rfl

@[simp]
lemma toMatrix_ofMatrixFun {d : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {k : ℕ∞ω} (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ p ∈ U, (G p).IsSymm) (hpos : ∀ p ∈ U, (G p).PosSemidef)
    (hdiff : ∀ i j, ContDiffOn ℝ k (fun p ↦ G p i j) U) (p : U) :
    toMatrix (ofMatrixFun U G hsymm hpos hdiff) p = G p.1 := by
  ext i j
  rw [toMatrix_apply, ofMatrixFun_form, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp [PiLp.single_apply]

lemma toMatrix_isSymm {d : ℕ} {k : ℕ∞ω}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k U) (p : U) :
    (toMatrix g p).IsSymm := by
  ext i j
  exact g.symm p ((tangentToAmbient p).symm (EuclideanSpace.single j 1))
    ((tangentToAmbient p).symm (EuclideanSpace.single i 1))

/-- Bilinear expansion of `g.form p v w` in terms of `toMatrix g p` on `U : Opens`. -/
theorem form_eq_sum_toMatrix {d : ℕ} {k : ℕ∞ω}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k U)
    (p : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
    g.form p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        tangentToAmbient p v i * toMatrix g p i j * tangentToAmbient p w j := by
  have hv : v = ∑ i : Fin d,
      tangentToAmbient p v i • (tangentToAmbient p).symm (EuclideanSpace.single i (1 : ℝ)) := by
    apply (tangentToAmbient p).injective
    rw [map_sum]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    ext a
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hw : w = ∑ j : Fin d,
      tangentToAmbient p w j • (tangentToAmbient p).symm (EuclideanSpace.single j (1 : ℝ)) := by
    apply (tangentToAmbient p).injective
    rw [map_sum]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    ext b
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toMatrix_apply]
  ring

/-- Bilinear expansion of `g.form p v w` in terms of `toMatrixAmbient g p`. -/
theorem form_eq_sum_toMatrixAmbient {d : ℕ} {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k
      (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
    g.form p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p v i * toMatrixAmbient g p i j *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p w j := by
  have hv : v = ∑ i : Fin d,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p v i •
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.single i (1 : ℝ)) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
    rw [map_sum]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    ext a
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hw : w = ∑ j : Fin d,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p w j •
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.single j (1 : ℝ)) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
    rw [map_sum]
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    ext b
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toMatrixAmbient_apply]
  ring

lemma toMatrix_posSemidef {d : ℕ} {k : ℕ∞ω}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) k U) (p : U) :
    (toMatrix g p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simpa [Matrix.IsHermitian] using g.symm p
      ((tangentToAmbient p).symm (EuclideanSpace.single j 1))
      ((tangentToAmbient p).symm (EuclideanSpace.single i 1))
  · let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p :=
      (tangentToAmbient p).symm ((WithLp.equiv 2 (Fin d → ℝ)).symm x)
    have hv := g.nonneg p v
    rw [form_eq_sum_toMatrix] at hv
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine le_trans hv (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hvi : tangentToAmbient p v i = x i := by
      simp [v]
    have hvj : tangentToAmbient p v j = x j := by
      simp [v]
    rw [hvi, hvj]
    ring

end MatrixMetrics

section OpensAndPullback

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Restriction of a map `F : E → E'` on `U : Opens E` to `U → E'`. -/
def restrictToAmbient (U : TopologicalSpace.Opens E) (F : E → E') (x : U) : E' := F x.1

omit [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
@[simp]
lemma restrictToAmbient_apply (U : TopologicalSpace.Opens E) (F : E → E') (x : U) :
    restrictToAmbient U F x = F x.1 := by
  rfl

/-- Restriction of a map `F : E → E'` mapping `U` to `V` to `U → V`. -/
def restrictOpens (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E')
    (F : E → E') (hMap : MapsTo F U V) (x : U) : V := ⟨F x.1, hMap x.2⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
@[simp]
lemma restrictOpens_coe (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E')
    (F : E → E') (hMap : MapsTo F U V) (x : U) :
    (restrictOpens U V F hMap x : E') = F x.1 := by
  rfl

theorem contMDiff_restrictToAmbient (U : TopologicalSpace.Opens E) (F : E → E') {r : ℕ∞ω}
    (hF : ContDiffOn ℝ r F U) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') r (restrictToAmbient U F) := by
  intro x
  exact ((contMDiffWithinAt_iff_contDiffWithinAt.2 (hF x.1 x.2)).comp x
    (contMDiff_subtype_val x).contMDiffWithinAt (fun y _ ↦ y.2)).contMDiffAt Filter.univ_mem

theorem mfderiv_restrictToAmbient_apply (U : TopologicalSpace.Opens E) (F : E → E')
    (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    tangentToAmbient (restrictToAmbient U F x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictToAmbient U F) x v) =
      fderiv ℝ F x.1 (tangentToAmbient x v) := by
  change tangentToAmbient (restrictToAmbient U F x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (F ∘ (Subtype.val : U → E)) x v) = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv]
  rfl

theorem contMDiff_restrictOpens (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E')
    (F : E → E') {r : ℕ∞ω} (hF : ContDiffOn ℝ r F U) (hMap : MapsTo F U V) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') r (restrictOpens U V F hMap) := by
  intro x
  exact (TauCeti.ContMDiffAt.subtypeVal_comp_iff V (restrictOpens U V F hMap) x).1
    (contMDiff_restrictToAmbient U F hF x)

theorem mfderiv_restrictOpens_apply (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E')
    (F : E → E') (hMap : MapsTo F U V) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    tangentToAmbient (restrictOpens U V F hMap x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictOpens U V F hMap) x v) =
      fderiv ℝ F x.1 (tangentToAmbient x v) := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := V) (f := restrictOpens U V F hMap)]
  change tangentToAmbient (restrictOpens U V F hMap x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictToAmbient U F) x v) = _
  rw [← mfderiv_restrictToAmbient_apply U F x v]
  rfl

/-- Pull back a `C^k` `SingularRiemannianMetric` on `E'` along `F : U → E'` where `U : Opens E`. -/
def pullbackFromAmbient (U : TopologicalSpace.Opens E) {k : ℕ∞ω} (F : E → E')
    (hF : ContDiffOn ℝ (k + 1) F U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k E') :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U :=
  g.pullback (restrictToAmbient U F) (contMDiff_restrictToAmbient U F hF)

@[simp]
lemma pullbackFromAmbient_form (U : TopologicalSpace.Opens E) {k : ℕ∞ω} (F : E → E')
    (hF : ContDiffOn ℝ (k + 1) F U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k E')
    (p : U) (v w : TangentSpace 𝓘(ℝ, E) p) :
    (pullbackFromAmbient U F hF g).form p v w =
      g.form (restrictToAmbient U F p)
        ((tangentToAmbient (restrictToAmbient U F p)).symm
          (fderiv ℝ F p.1 (tangentToAmbient p v)))
        ((tangentToAmbient (restrictToAmbient U F p)).symm
          (fderiv ℝ F p.1 (tangentToAmbient p w))) := by
  rw [pullbackFromAmbient, Manifold.SingularRiemannianMetric.pullback_form]
  have h1 := mfderiv_restrictToAmbient_apply U F p v
  have h2 := mfderiv_restrictToAmbient_apply U F p w
  have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictToAmbient U F) p v =
      (tangentToAmbient (restrictToAmbient U F p)).symm
        (fderiv ℝ F p.1 (tangentToAmbient p v)) :=
    (tangentToAmbient (restrictToAmbient U F p)).injective
      (h1.trans ((tangentToAmbient (restrictToAmbient U F p)).apply_symm_apply _).symm)
  have hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictToAmbient U F) p w =
      (tangentToAmbient (restrictToAmbient U F p)).symm
        (fderiv ℝ F p.1 (tangentToAmbient p w)) :=
    (tangentToAmbient (restrictToAmbient U F p)).injective
      (h2.trans ((tangentToAmbient (restrictToAmbient U F p)).apply_symm_apply _).symm)
  rw [hv, hw]

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
lemma pullbackFromAmbient_ofEuclidean_form {E'' : Type*} [NormedAddCommGroup E'']
    [InnerProductSpace ℝ E''] (U : TopologicalSpace.Opens E) {k : ℕ∞ω} (F : E → E'')
    (hF : ContDiffOn ℝ (k + 1) F U) (p : U) (v w : TangentSpace 𝓘(ℝ, E) p) :
    (pullbackFromAmbient U F hF (ofEuclidean E'' k)).form p v w =
      inner ℝ (fderiv ℝ F p.1 (tangentToAmbient p v))
        (fderiv ℝ F p.1 (tangentToAmbient p w)) := by
  rw [pullbackFromAmbient_form, ofEuclidean_form]
  rfl

theorem mem_nullSubspace_pullbackFromAmbient_iff (U : TopologicalSpace.Opens E) {k : ℕ∞ω}
    (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k E') (hg : g.IsPosDef)
    (p : U) (v : TangentSpace 𝓘(ℝ, E) p) :
    v ∈ (pullbackFromAmbient U F hF g).nullSubspace p ↔
      fderiv ℝ F p.1 (tangentToAmbient p v) = 0 := by
  rw [pullbackFromAmbient, Manifold.SingularRiemannianMetric.mem_nullSubspace_pullback_iff g hg,
    ← mfderiv_restrictToAmbient_apply U F p v]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ (tangentToAmbient (restrictToAmbient U F p)).injective (by rw [map_zero]; exact h)⟩

theorem nullSubspace_pullbackFromAmbient_eq_ker_fderiv (U : TopologicalSpace.Opens E) {k : ℕ∞ω}
    (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k E') (hg : g.IsPosDef) (p : U) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((pullbackFromAmbient U F hF g).nullSubspace p) =
      (fderiv ℝ F p.1).ker := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_nullSubspace_pullbackFromAmbient_iff U F hF g hg p v).1 hv
  · intro hw
    refine ⟨(tangentToAmbient p).symm w,
      (mem_nullSubspace_pullbackFromAmbient_iff U F hF g hg p _).2 ?_,
      (tangentToAmbient p).apply_symm_apply w⟩
    simpa using hw

/-- Pull back a `C^k` `SingularRiemannianMetric` on `V : Opens E'` along `MapsTo F U V`. -/
def pullbackOpens (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E') {k : ℕ∞ω}
    (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U) (hMap : MapsTo F U V)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k V) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U :=
  g.pullback (restrictOpens U V F hMap) (contMDiff_restrictOpens U V F hF hMap)

@[simp]
lemma pullbackOpens_form (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens E') {k : ℕ∞ω}
    (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U) (hMap : MapsTo F U V)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k V)
    (p : U) (v w : TangentSpace 𝓘(ℝ, E) p) :
    (pullbackOpens U V F hF hMap g).form p v w =
      g.form (restrictOpens U V F hMap p)
        ((tangentToAmbient (restrictOpens U V F hMap p)).symm
          (fderiv ℝ F p.1 (tangentToAmbient p v)))
        ((tangentToAmbient (restrictOpens U V F hMap p)).symm
          (fderiv ℝ F p.1 (tangentToAmbient p w))) := by
  rw [pullbackOpens, Manifold.SingularRiemannianMetric.pullback_form]
  have h1 := mfderiv_restrictOpens_apply U V F hMap p v
  have h2 := mfderiv_restrictOpens_apply U V F hMap p w
  have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictOpens U V F hMap) p v =
      (tangentToAmbient (restrictOpens U V F hMap p)).symm
        (fderiv ℝ F p.1 (tangentToAmbient p v)) :=
    (tangentToAmbient (restrictOpens U V F hMap p)).injective
      (h1.trans ((tangentToAmbient (restrictOpens U V F hMap p)).apply_symm_apply _).symm)
  have hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (restrictOpens U V F hMap) p w =
      (tangentToAmbient (restrictOpens U V F hMap p)).symm
        (fderiv ℝ F p.1 (tangentToAmbient p w)) :=
    (tangentToAmbient (restrictOpens U V F hMap p)).injective
      (h2.trans ((tangentToAmbient (restrictOpens U V F hMap p)).apply_symm_apply _).symm)
  rw [hv, hw]

theorem mem_nullSubspace_pullbackOpens_iff (U : TopologicalSpace.Opens E)
    (V : TopologicalSpace.Opens E') {k : ℕ∞ω} (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U)
    (hMap : MapsTo F U V) (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k V) (hg : g.IsPosDef)
    (p : U) (v : TangentSpace 𝓘(ℝ, E) p) :
    v ∈ (pullbackOpens U V F hF hMap g).nullSubspace p ↔
      fderiv ℝ F p.1 (tangentToAmbient p v) = 0 := by
  rw [pullbackOpens, Manifold.SingularRiemannianMetric.mem_nullSubspace_pullback_iff g hg,
    ← mfderiv_restrictOpens_apply U V F hMap p v]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ (tangentToAmbient (restrictOpens U V F hMap p)).injective
      (by rw [map_zero]; exact h)⟩

theorem nullSubspace_pullbackOpens_eq_ker_fderiv (U : TopologicalSpace.Opens E)
    (V : TopologicalSpace.Opens E') {k : ℕ∞ω} (F : E → E') (hF : ContDiffOn ℝ (k + 1) F U)
    (hMap : MapsTo F U V) (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E') k V) (hg : g.IsPosDef)
    (p : U) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((pullbackOpens U V F hF hMap g).nullSubspace p) =
      (fderiv ℝ F p.1).ker := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_nullSubspace_pullbackOpens_iff U V F hF hMap g hg p v).1 hv
  · intro hw
    refine ⟨(tangentToAmbient p).symm w,
      (mem_nullSubspace_pullbackOpens_iff U V F hF hMap g hg p _).2 ?_,
      (tangentToAmbient p).apply_symm_apply w⟩
    simpa using hw

/-- Coordinate pullback matrix formula (`eq:pullback`) for `pullbackFromAmbient`:
`(F^* g)_{ij}(p) = ∑ h, ∑ r, ∂F^h/∂x^i(p) * g_{hr}(F(p)) * ∂F^r/∂x^j(p)`. -/
theorem pullback_coord_entry {d m : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {k : ℕ∞ω} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hF : ContDiffOn ℝ (k + 1) F U)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) k
      (EuclideanSpace ℝ (Fin m)))
    (p : U) (i j : Fin d) :
    toMatrix (pullbackFromAmbient U F hF g) p i j =
      ∑ h : Fin m, ∑ r : Fin m,
        (fderiv ℝ F p.1 (EuclideanSpace.single i 1) h) * toMatrixAmbient g (F p.1) h r *
          (fderiv ℝ F p.1 (EuclideanSpace.single j 1) r) := by
  rw [toMatrix_apply, pullbackFromAmbient_form, form_eq_sum_toMatrixAmbient]
  rfl

/-- Coordinate pullback matrix formula (`eq:pullback`) for `pullbackOpens`:
`(F^* g)_{ij}(p) = ∑ h, ∑ r, ∂F^h/∂x^i(p) * g_{hr}(F(p)) * ∂F^r/∂x^j(p)`. -/
theorem pullbackOpens_coord_entry {d m : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    {k : ℕ∞ω} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hF : ContDiffOn ℝ (k + 1) F U) (hMap : MapsTo F U V)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) k V)
    (p : U) (i j : Fin d) :
    toMatrix (pullbackOpens U V F hF hMap g) p i j =
      ∑ h : Fin m, ∑ r : Fin m,
        (fderiv ℝ F p.1 (EuclideanSpace.single i 1) h) *
          toMatrix g (restrictOpens U V F hMap p) h r *
          (fderiv ℝ F p.1 (EuclideanSpace.single j 1) r) := by
  rw [toMatrix_apply, pullbackOpens_form, form_eq_sum_toMatrix]
  rfl

end OpensAndPullback

section Submersions

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- On `Set.univ`, `Manifold.IsSubmersion` implies `IsSubmersionOnOpen Set.univ f`. -/
theorem isSubmersionOnOpen_of_manifold_isSubmersion {f : E → E'}
    (hf : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f) :
    IsSubmersionOnOpen Set.univ f := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv]
  refine ⟨contDiffOn_univ.2 (contMDiff_iff_contDiff.1 hf.contMDiff), fun x _ ↦ ?_⟩
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) :=
    hf.surjective_mfderiv one_ne_zero x
  exact TauCeti.isRegularPoint_iff_surjective_fderiv.1 (TauCeti.isRegularPoint_iff.2 hsurj)

/-- Conversely, in finite dimensions, `IsSubmersionOnOpen Set.univ f` implies
`Manifold.IsSubmersion`. -/
theorem isSubmersion_of_isSubmersionOnOpen_univ [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : E → E'} (hf : IsSubmersionOnOpen Set.univ f) :
    Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv] at hf
  have hcmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f :=
    contMDiff_iff_contDiff.2 (contDiffOn_univ.1 hf.1)
  exact (hcmd.isSubmersionOfComplement_of_surjective_mfderiv le_rfl fun x ↦
    TauCeti.isRegularPoint_iff.1
      (TauCeti.isRegularPoint_iff_surjective_fderiv.2 (hf.2 x (mem_univ x)))).isSubmersion

/-- On any open domain `U : Opens E` in finite dimensions, `IsSubmersionOnOpen U f` is equivalent
to `Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (restrictToAmbient U f)`. -/
theorem isSubmersionOnOpens_iff_manifold_isSubmersion [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (U : TopologicalSpace.Opens E) (f : E → E') :
    IsSubmersionOnOpen (U : Set E) f ↔
      Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (restrictToAmbient U f) := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv]
  constructor
  · rintro ⟨hcd, hsurj⟩
    have hcmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (restrictToAmbient U f) :=
      contMDiff_restrictToAmbient U f hcd
    refine (hcmd.isSubmersionOfComplement_of_surjective_mfderiv le_rfl fun x ↦ ?_).isSubmersion
    intro y
    obtain ⟨v, hv⟩ := hsurj x.1 x.2 (tangentToAmbient (restrictToAmbient U f x) y)
    refine ⟨(tangentToAmbient x).symm v, ?_⟩
    apply (tangentToAmbient (restrictToAmbient U f x)).injective
    rw [mfderiv_restrictToAmbient_apply U f x, ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  · intro hf
    have hcd : ContDiffOn ℝ 1 f U := fun x hx ↦ by
      have hma : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (restrictToAmbient U f) ⟨x, hx⟩ :=
        hf.contMDiff ⟨x, hx⟩
      have hcma : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f x :=
        (contMDiffAt_subtype_iff (n := 1) (U := U) (f := f) (x := ⟨x, hx⟩)).1 hma
      exact (contMDiffAt_iff_contDiffAt.1 hcma).contDiffWithinAt
    refine ⟨hcd, fun x hx w ↦ ?_⟩
    obtain ⟨v, hv⟩ := hf.surjective_mfderiv one_ne_zero ⟨x, hx⟩
      ((tangentToAmbient (restrictToAmbient U f (⟨x, hx⟩ : U))).symm w)
    refine ⟨tangentToAmbient (⟨x, hx⟩ : U) v, ?_⟩
    rw [← mfderiv_restrictToAmbient_apply U f (⟨x, hx⟩ : U) v, hv,
      ContinuousLinearEquiv.apply_symm_apply]

/-- Finite-dimensional range characterization of `IsSubmersionOnOpen` (`def:submersion`). -/
theorem isSubmersionOnOpen_iff_finrank_range [FiniteDimensional ℝ E']
    {M : Set E} {f : E → E'} :
    IsSubmersionOnOpen M f ↔
      ContDiffOn ℝ 1 f M ∧
        ∀ x ∈ M, Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) =
          Module.finrank ℝ E' := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  change Function.Surjective (fderiv ℝ f x).toLinearMap ↔ _
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq]

/-- Jacobian matrix of `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` at `x`. -/
def jacobianMatrix {d m : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f x (EuclideanSpace.single j 1) i

/-- Rank of `jacobianMatrix f x` equals the range finrank of `fderiv ℝ f x`. -/
theorem rank_jacobianMatrix {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix f x).rank =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) := by
  let eIn := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let eOut := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  have hcomp : (jacobianMatrix f x).mulVecLin =
      eOut.toLinearMap.comp ((fderiv ℝ f x).toLinearMap.comp eIn.toLinearMap) := by
    apply LinearMap.ext
    intro v
    apply funext
    intro i
    simp only [jacobianMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, eOut, eIn]
    have hv : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm v =
        ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    rw [hv, map_sum]
    simp [Finset.sum_apply, mul_comm]
  rw [Matrix.rank, hcomp, LinearMap.range_comp, LinearMap.range_comp, eIn.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq]

/-- Jacobian matrix rank characterization of `IsSubmersionOnOpen` (`def:submersion`,
`manuscript.tex:178`): `rank(Df_x) = dim N` at every `x ∈ M`. -/
theorem isSubmersionOnOpen_iff_matrixRank {d m : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} :
    IsSubmersionOnOpen M f ↔
      ContDiffOn ℝ 1 f M ∧ ∀ x ∈ M, (jacobianMatrix f x).rank = m := by
  rw [isSubmersionOnOpen_iff_finrank_range, finrank_euclideanSpace_fin]
  simp_rw [rank_jacobianMatrix]

end Submersions

section PosDefLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On an open subset `U : Opens E` of a finite-dimensional real normed space `E`, any
positive-definite `C^k` singular Riemannian metric admits a uniform positive lower bound
`c * ‖tangentToAmbient y v‖ ≤ g.seminorm y v` on a closed Euclidean ball around `x₀ : U`. -/
theorem exists_posDef_seminorm_lowerBound_on_ball (U : TopologicalSpace.Opens E) {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k U) (hg : g.IsPosDef) (x₀ : U) :
    ∃ r > 0, ∃ c > 0, Metric.closedBall x₀.1 r ⊆ (U : Set E) ∧
      ∀ y : U, y.1 ∈ Metric.closedBall x₀.1 r →
        ∀ v : TangentSpace 𝓘(ℝ, E) y, c * ‖tangentToAmbient y v‖ ≤ g.seminorm y v := by
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp U.isOpen x₀.1 x₀.2
  by_cases hsub : Subsingleton E
  · refine ⟨ε₀ / 2, half_pos hε₀, 1, one_pos, ?_, fun y _ v ↦ ?_⟩
    · exact (Metric.closedBall_subset_ball (half_lt_self hε₀)).trans hball₀
    · have hv : v = 0 :=
        (tangentToAmbient y).injective (by rw [map_zero]; exact Subsingleton.elim _ 0)
      simp [hv]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : U ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x₀
    let B : U → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦ (e ⟨z, g.form z⟩).2
    have hB_cont : ContinuousAt B x₀ := continuousAt_snd.comp ((e.continuousOn.continuousAt
      (e.open_source.mem_nhds (by
        rw [e.mem_source]
        exact mem_baseSet_trivializationAt _ _ x₀))).comp
      g.contMDiff.continuous.continuousAt)
    have hB_eq : ∀ᶠ y in 𝓝 x₀, ∀ u : E,
        B y u u = g.form y ((tangentToAmbient y).symm u) ((tangentToAmbient y).symm u) := by
      filter_upwards [
        (chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀),
        TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, E)) (U := U) x₀] with y hy_chart hsymm u
      have hform := Bundle.trivializationAt_bilinearForm_apply (I := 𝓘(ℝ, E)) hy_chart
        (g.form y) u u
      have hyE : (y : E) ∈ (chartAt E (x₀ : E)).source := mem_chart_source E (y : E)
      have htc : tangentCoordChange 𝓘(ℝ, E) x₀ y y u = (tangentToAmbient y).symm u := by
        have hlhs : tangentCoordChange 𝓘(ℝ, E) x₀ y y u =
            (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symmL ℝ y u :=
          (congrArg (fun L ↦ L u)
            (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hy_chart)).symm
        have hrhs : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x₀ : E)).symmL ℝ
            (y : E) u = u := by
          rw [TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hyE]
          simp
          rfl
        have hopen := hsymm u
        rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, hrhs] at hopen
        exact hlhs.trans hopen
      dsimp only [B, e]
      rw [hform, htc]
    have hB_self : ∀ u : E,
        B x₀ u u = g.form x₀ ((tangentToAmbient x₀).symm u) ((tangentToAmbient x₀).symm u) :=
      hB_eq.self_of_nhds
    let S : Set E := Metric.sphere (0 : E) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont_quad : Continuous (fun u : E ↦ B x₀ u u) :=
      (B x₀).continuous₂.comp (continuous_id.prodMk continuous_id)
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_quad.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
    have hu₀_ne : (tangentToAmbient x₀).symm u₀ ≠ 0 := by
      intro h0
      have h0' : u₀ = 0 := by simpa using congrArg (tangentToAmbient x₀) h0
      rw [h0', norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    let c₀ : ℝ := B x₀ u₀ u₀
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]
      rw [hB_self u₀]
      exact (g.isPosDef_iff.mp hg) x₀ _ hu₀_ne
    have hnhds_norm : {y : U | ‖B y - B x₀‖ < c₀ / 2} ∈ 𝓝 x₀ := by
      have hsub_cont : ContinuousAt (fun y : U ↦ ‖B y - B x₀‖) x₀ :=
        (hB_cont.sub continuousAt_const).norm
      exact hsub_cont.eventually (gt_mem_nhds (by simpa using half_pos hc₀_pos))
    have hnhds_all : {y : U | (∀ u : E,
        B y u u = g.form y ((tangentToAmbient y).symm u) ((tangentToAmbient y).symm u)) ∧
        ‖B y - B x₀‖ < c₀ / 2} ∈ 𝓝 x₀ :=
      Filter.inter_mem hB_eq hnhds_norm
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds_all
    let r : ℝ := min (ε₀ / 2) (δ / 2)
    have hr : 0 < r := lt_min (half_pos hε₀) (half_pos hδ)
    refine ⟨r, hr, Real.sqrt (c₀ / 2), Real.sqrt_pos.mpr (half_pos hc₀_pos), ?_,
      fun y hy v ↦ ?_⟩
    · exact (Metric.closedBall_subset_ball
        ((min_le_left _ _).trans_lt (half_lt_self hε₀))).trans hball₀
    · have hy_dist : dist y x₀ < δ := by
        change dist y.1 x₀.1 < δ
        rw [Metric.mem_closedBall] at hy
        exact hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
      obtain ⟨hy_B, hy_norm⟩ := hδ_ball (Metric.mem_ball.mpr hy_dist)
      set u : E := tangentToAmbient y v
      by_cases hu0 : u = 0
      · simp [u, hu0]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let w : E := (‖u‖⁻¹ : ℝ) • u
        have hwS : w ∈ S := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne']
        have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hwS
        have hw_lower : c₀ / 2 ≤ B y w w := by
          have hdiff_le : |(B y - B x₀) w w| ≤ ‖B y - B x₀‖ * ‖w‖ * ‖w‖ := by
            simpa [Real.norm_eq_abs] using (B y - B x₀).le_opNorm₂ w w
          have hdiff_lt : |(B y - B x₀) w w| ≤ c₀ / 2 := by
            refine hdiff_le.trans ?_
            rw [hw_norm, mul_one, mul_one]
            exact hy_norm.le
          have hmin : c₀ ≤ B x₀ w w := hu₀_min hwS
          have hsub_eq : (B y - B x₀) w w = B y w w - B x₀ w w := rfl
          linarith [neg_abs_le ((B y - B x₀) w w)]
        have hu_scale : B y u u = ‖u‖ ^ 2 * B y w w := by
          have hu_eq : u = ‖u‖ • w := by
            dsimp only [w]
            rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
          conv_lhs => rw [hu_eq]
          simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
        have hform_lower : (c₀ / 2) * ‖u‖ ^ 2 ≤ g.form y v v := by
          have hv_eq : v = (tangentToAmbient y).symm u :=
            ((tangentToAmbient y).symm_apply_apply v).symm
          rw [hv_eq, ← hy_B u, hu_scale]
          nlinarith [sq_nonneg ‖u‖]
        rw [Manifold.SingularRiemannianMetric.seminorm_def]
        calc Real.sqrt (c₀ / 2) * ‖u‖
          _ = Real.sqrt ((c₀ / 2) * ‖u‖ ^ 2) := by
              rw [Real.sqrt_mul (half_pos hc₀_pos).le, Real.sqrt_sq hu_pos.le]
          _ ≤ Real.sqrt (g.form y v v) := Real.sqrt_le_sqrt hform_lower

/-- Ambient `E` counterpart of `exists_posDef_seminorm_lowerBound_on_ball`: any positive-definite
`C^k` singular Riemannian metric on a finite-dimensional real normed space `E` admits a uniform
positive lower bound on a closed Euclidean ball around any point `x₀ : E`. -/
theorem exists_posDef_seminorm_lowerBound_on_ball_ambient {k : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, E) k E) (hg : g.IsPosDef) (x₀ : E) :
    ∃ r > 0, ∃ c > 0, ∀ y ∈ Metric.closedBall x₀ r,
      ∀ v : TangentSpace 𝓘(ℝ, E) y, c * ‖tangentToAmbient y v‖ ≤ g.seminorm y v := by
  let gU := g.pullback (Subtype.val : (⊤ : TopologicalSpace.Opens E) → E)
    (contMDiff_subtype_val.of_le le_top)
  have hgU : gU.IsPosDef :=
    Manifold.SingularRiemannianMetric.isPosDef_pullback g hg _
      fun x ↦ TauCeti.Manifold.mfderiv_subtype_val_injective x
  obtain ⟨r, hr, c, hc, _, hbound⟩ :=
    exists_posDef_seminorm_lowerBound_on_ball ⊤ gU hgU ⟨x₀, trivial⟩
  refine ⟨r, hr, c, hc, fun y hy v ↦ ?_⟩
  have hsem : gU.seminorm ⟨y, trivial⟩ ((tangentToAmbient (⟨y, trivial⟩ :
      (⊤ : TopologicalSpace.Opens E))).symm (tangentToAmbient y v)) = g.seminorm y v := by
    rw [Manifold.SingularRiemannianMetric.pullback_seminorm]
    congr 1
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    change TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E))
      (⟨y, trivial⟩ : (⊤ : TopologicalSpace.Opens E)) _ = _
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  rw [← hsem]
  exact hbound ⟨y, trivial⟩ hy _

end PosDefLowerBound

end

end Papers.arxiv_2404_06104
