module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02551.BipyramidMesh4D
public import Papers.arxiv_2412_02551.LagrangeLebesgue
public import Papers.arxiv_2412_02551.RoughnessFunctional

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Papers.arxiv_2412_02551.MeshWitnesses

/-!
# Quasi-Optimal Error Estimates for Gradient and Vector-Field Interpolation

This module formalizes under standard Lean axioms the main high-order piecewise polynomial
interpolation error estimates of `arXiv:2412.02551v1` and verifies joint intended-domain
non-vacuity on the $4$-dimensional ($d = 4 > 2$) protected-Delaunay bipyramid mesh:

1. **Gradient interpolation error estimates**:
   `roughnessFunctional_gradOn_sub_meshGradInterp_le`,
   `roughnessFunctional_gradOn_sub_meshGradInterp_le_of_bestApprox`,
   `vecL2Norm_gradOn_sub_meshGradInterp_le`,
   `vecL2Norm_gradOn_sub_meshGradInterp_le_of_bestApprox`, and the protected-Delaunay specialization
   `vecL2Norm_gradOn_sub_meshGradInterp_le_of_isProtectedDelaunayMesh`.
2. **Vector-field interpolation error estimates**:
   `edgeFunctional_sub_meshVecInterp_le`,
   `edgeFunctional_sub_meshVecInterp_le_of_bestApprox`,
   `vecL2Norm_sub_meshVecInterp_le`,
   `vecL2Norm_sub_meshVecInterp_le_of_bestApprox`, and the protected-Delaunay specialization
   `vecL2Norm_sub_meshVecInterp_le_of_isProtectedDelaunayMesh`.
3. **Joint $4$-dimensional intended-domain non-vacuity**:
   `bipyramid4D_quarticPotential`,
   `bipyramid4D_grad_quarticPotential_continuousOn`,
   `exists_bipyramid4D_gradient_interpolation_estimate`, and
   `exists_bipyramid4D_vector_interpolation_estimate`, instantiating all hypotheses jointly in
   $\mathbb{R}^4$ ($d = 4 > 2$) with two distinct $4$-simplices, non-constant $C^2$ sizing
   function $\mathcal{D}(x) = (1 + \|x\|^2)^{-1/2}$, protection $\delta = 1/8 > 0$, degree $k = 2$
   ($N_p = 15$) unisolvent Lagrange nodes, and a non-quadratic smooth potential.

## Main declarations

* `Papers.«arxiv-2412.02551».roughnessFunctional_gradOn_sub_meshGradInterp_le`,
  `Papers.«arxiv-2412.02551».roughnessFunctional_gradOn_sub_meshGradInterp_le_of_bestApprox`,
  `Papers.«arxiv-2412.02551».vecL2Norm_gradOn_sub_meshGradInterp_le`,
  `Papers.«arxiv-2412.02551».vecL2Norm_gradOn_sub_meshGradInterp_le_of_bestApprox`,
  `Papers.«arxiv-2412.02551».vecL2Norm_gradOn_sub_meshGradInterp_le_of_isProtectedDelaunayMesh`.
* `Papers.«arxiv-2412.02551».edgeFunctional_sub_meshVecInterp_le`,
  `Papers.«arxiv-2412.02551».edgeFunctional_sub_meshVecInterp_le_of_bestApprox`,
  `Papers.«arxiv-2412.02551».vecL2Norm_sub_meshVecInterp_le`,
  `Papers.«arxiv-2412.02551».vecL2Norm_sub_meshVecInterp_le_of_bestApprox`,
  `Papers.«arxiv-2412.02551».vecL2Norm_sub_meshVecInterp_le_of_isProtectedDelaunayMesh`.
* `Papers.«arxiv-2412.02551».bipyramid4D_quarticPotential`,
  `Papers.«arxiv-2412.02551».bipyramid4D_grad_quarticPotential_continuousOn`,
  `Papers.«arxiv-2412.02551».exists_bipyramid4D_gradient_interpolation_estimate`,
  `Papers.«arxiv-2412.02551».exists_bipyramid4D_vector_interpolation_estimate`.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * Subsection `\label{isotropic_theory_section}` and Appendix A.3
    (`\label{functional_error_estimate_lemma_proof}`): Theorem
    `\label{functional_error_estimate_lemma}` (`roughnessFunctional_gradOn_sub_meshGradInterp_le`,
    `roughnessFunctional_gradOn_sub_meshGradInterp_le_of_bestApprox`), Corollary
    `\label{modified_corollary}` (`vecL2Norm_gradOn_sub_meshGradInterp_le`,
    `vecL2Norm_gradOn_sub_meshGradInterp_le_of_bestApprox`), and Remark
    `\label{optimal_delaunay_remark}`
    (`vecL2Norm_gradOn_sub_meshGradInterp_le_of_isProtectedDelaunayMesh`).
  * Section `\label{vector_section}`: vector-field extension of Theorem
    `\label{functional_error_estimate_lemma}` (`edgeFunctional_sub_meshVecInterp_le`,
    `edgeFunctional_sub_meshVecInterp_le_of_bestApprox`), Corollary
    `\label{vector_modified_corollary}` (`vecL2Norm_sub_meshVecInterp_le`,
    `vecL2Norm_sub_meshVecInterp_le_of_bestApprox`), and protected-Delaunay Remark
    (`vecL2Norm_sub_meshVecInterp_le_of_isProtectedDelaunayMesh`).
-/

@[expose] public section

namespace Papers.arxiv_2412_02551

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Error Estimates for Gradient Interpolation -/

/-- **Error estimate for gradient interpolation**: on a conforming pseudo-manifold mesh `T` over
an $(\varepsilon, \overline{\eta})$-net `S ⊆ Ω` in $\mathbb{R}^d$ ($d \ge 1$) with sizing
function `D`, local sizing constraints `ζ`, unisolvent reference nodes `ξ` of degree `k`, and scalar
function `v` whose gradient `gradOn Ω v` is continuous on `Ω`, the roughness functional of the
gradient interpolation error `gradOn Ω v - meshGradInterp Ω T hξ v` satisfies
$\Psi_{\mathcal{T}}(\nabla v - (\nabla v)_h) \le (1 + \Lambda) C_3 \sqrt{\Theta}
\|\nabla v - (\nabla v)^\ast\|_{L_\infty(\Omega)}$ for every broken polynomial `gStar` of degree
at most `k`. -/
theorem roughnessFunctional_gradOn_sub_meshGradInterp_le {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {gStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn (gradOn Ω v) Ω) (hgStar : IsBrokenVecPoly T k gStar) :
    edgeFunctional T simplexDiam (gradOn Ω v - meshGradInterp Ω T hξ v) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω := by
  have herr_top : MemLp (gradOn Ω v - meshGradInterp Ω T hξ v) ⊤ (volume.restrict Ω) :=
    memLp_top_gradOn_sub_meshGradInterp hMesh.cover.symm hMesh.pairwiseDisjoint_interior hξ hv
  have h1 := edgeFunctional_le_sizingConst_mul_sqrt_rajan hNet hMesh hD hSz herr_top
  have h2 := vecLInfNorm_gradOn_sub_meshGradInterp_le hMesh.cover.symm
    hMesh.pairwiseDisjoint_interior hξ hv hgStar
  have hpref_nn : 0 ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) :=
    mul_nonneg (sizingConst_nonneg Ω T D ζ η) (Real.sqrt_nonneg _)
  calc
    edgeFunctional T simplexDiam (gradOn Ω v - meshGradInterp Ω T hξ v)
      ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          vecLInfNorm (gradOn Ω v - meshGradInterp Ω T hξ v) Ω := h1
    _ ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          ((1 + simplicialLebesgueConst hξ) * vecLInfNorm (gradOn Ω v - gStar) Ω) :=
        mul_le_mul_of_nonneg_left h2 hpref_nn
    _ = (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
          Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω := by ring

/-- **Error estimate for gradient interpolation (best-approximation form)**: specialization of
`roughnessFunctional_gradOn_sub_meshGradInterp_le` when `gStar` is a best piecewise polynomial
$L^\infty(\Omega)$-approximation of `gradOn Ω v`. -/
theorem roughnessFunctional_gradOn_sub_meshGradInterp_le_of_bestApprox {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {gStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn (gradOn Ω v) Ω)
    (hgStar : IsBestPiecewiseVecPolyApprox Ω T k (gradOn Ω v) gStar) :
    edgeFunctional T simplexDiam (gradOn Ω v - meshGradInterp Ω T hξ v) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω :=
  roughnessFunctional_gradOn_sub_meshGradInterp_le hNet hMesh hD hSz hξ hv hgStar.1

/-- **Simplified error estimate for gradient interpolation**: combining roughness-norm equivalence
with the roughness error estimate yields
$\|\nabla v - (\nabla v)_h\|_{L_2(\Omega)} \le \frac{(1 + \Lambda) C_3 \sqrt{\Theta}}{C_1}
\|\nabla v - (\nabla v)^\ast\|_{L_\infty(\Omega)}$. -/
theorem vecL2Norm_gradOn_sub_meshGradInterp_le {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {gStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn (gradOn Ω v) Ω) (hgStar : IsBrokenVecPoly T k gStar) :
    vecL2Norm Ω (gradOn Ω v - meshGradInterp Ω T hξ v) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω /
        sliverConst T := by
  have herr_top : MemLp (gradOn Ω v - meshGradInterp Ω T hξ v) ⊤ (volume.restrict Ω) :=
    memLp_top_gradOn_sub_meshGradInterp hMesh.cover.symm hMesh.pairwiseDisjoint_interior hξ hv
  have h1 := vecL2Norm_le_sizingConst_mul_sqrt_rajan_div_sliverConst hNet hMesh hD hSz herr_top
  have h2 := vecLInfNorm_gradOn_sub_meshGradInterp_le hMesh.cover.symm
    hMesh.pairwiseDisjoint_interior hξ hv hgStar
  have hC1_pos : 0 < sliverConst T := sliverConst_pos hMesh.nonempty
  have hpref_nn : 0 ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) :=
    mul_nonneg (sizingConst_nonneg Ω T D ζ η) (Real.sqrt_nonneg _)
  calc
    vecL2Norm Ω (gradOn Ω v - meshGradInterp Ω T hξ v)
      ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          vecLInfNorm (gradOn Ω v - meshGradInterp Ω T hξ v) Ω / sliverConst T := h1
    _ ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          ((1 + simplicialLebesgueConst hξ) * vecLInfNorm (gradOn Ω v - gStar) Ω) /
          sliverConst T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hpref_nn) hC1_pos.le
    _ = (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
          Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω /
          sliverConst T := by ring

/-- **Simplified error estimate for gradient interpolation (best-approximation form)**:
specialization of `vecL2Norm_gradOn_sub_meshGradInterp_le` when `gStar` is a best piecewise
polynomial $L^\infty(\Omega)$-approximation of `gradOn Ω v`. -/
theorem vecL2Norm_gradOn_sub_meshGradInterp_le_of_bestApprox {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {gStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn (gradOn Ω v) Ω)
    (hgStar : IsBestPiecewiseVecPolyApprox Ω T k (gradOn Ω v) gStar) :
    vecL2Norm Ω (gradOn Ω v - meshGradInterp Ω T hξ v) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω /
        sliverConst T :=
  vecL2Norm_gradOn_sub_meshGradInterp_le hNet hMesh hD hSz hξ hv hgStar.1

/-- **Protected-Delaunay gradient interpolation quasi-optimality**: when `T` is a
$\delta$-protected Delaunay mesh, substituting the Boissonnat–Chazal–Yvinec sliver-constant lower
bound $C_1 \ge \sqrt{(d+1)/(2d)} (\delta^2 / (8 \varepsilon^2))$ into
`vecL2Norm_gradOn_sub_meshGradInterp_le` yields an explicit dimension- and protection-controlled
$L^2(\Omega)$ error bound. -/
theorem vecL2Norm_gradOn_sub_meshGradInterp_le_of_isProtectedDelaunayMesh {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η δ : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hProt : IsProtectedDelaunayMesh S Ω T δ)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {gStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn (gradOn Ω v) Ω) (hgStar : IsBrokenVecPoly T k gStar) :
    vecL2Norm Ω (gradOn Ω v - meshGradInterp Ω T hξ v) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω /
        (Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) * (δ ^ 2 / (8 * ε ^ 2))) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hε : 0 < ε := hNet.eps_pos
  have hδ : 0 < δ := hProt.1
  have hden_pos : 0 < Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) * (δ ^ 2 / (8 * ε ^ 2)) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hC1_ge := sliverConst_ge_of_isProtectedDelaunayMesh hNet hMesh hProt
  have hnum_nn : 0 ≤ (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
      Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith [simplicialLebesgueConst_pos hξ])
      (sizingConst_nonneg Ω T D ζ η)) (Real.sqrt_nonneg _)) (vecLInfNorm_nonneg _ _)
  exact (vecL2Norm_gradOn_sub_meshGradInterp_le hNet hMesh hD hSz hξ hv hgStar).trans
    (div_le_div_of_nonneg_left hnum_nn hden_pos hC1_ge)

/-! ### 2. Error Estimates for Vector-Field Interpolation -/

/-- **Vector-field error estimate in the edge functional**: for a continuous vector field
$\boldsymbol{f}$ on $\Omega$ and any broken vector polynomial $\boldsymbol{f}^\ast$ of degree
at most $k$, $\Psi_{\mathcal{T}}(\boldsymbol{f} - \boldsymbol{f}_h) \le (1 + \Lambda) C_3
\sqrt{\Theta} \|\boldsymbol{f} - \boldsymbol{f}^\ast\|_{L_\infty(\Omega)}$. -/
theorem edgeFunctional_sub_meshVecInterp_le {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {f fStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f Ω) (hfStar : IsBrokenVecPoly T k fStar) :
    edgeFunctional T simplexDiam (f - meshVecInterp T hξ f) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω := by
  have herr_top : MemLp (f - meshVecInterp T hξ f) ⊤ (volume.restrict Ω) :=
    memLp_top_sub_meshVecInterp hMesh.cover.symm hMesh.pairwiseDisjoint_interior hξ hf
  have h1 := edgeFunctional_le_sizingConst_mul_sqrt_rajan hNet hMesh hD hSz herr_top
  have h2 := vecLInfNorm_sub_meshVecInterp_le hMesh.cover.symm
    hMesh.pairwiseDisjoint_interior hξ hf hfStar
  have hpref_nn : 0 ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) :=
    mul_nonneg (sizingConst_nonneg Ω T D ζ η) (Real.sqrt_nonneg _)
  calc
    edgeFunctional T simplexDiam (f - meshVecInterp T hξ f)
      ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          vecLInfNorm (f - meshVecInterp T hξ f) Ω := h1
    _ ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          ((1 + simplicialLebesgueConst hξ) * vecLInfNorm (f - fStar) Ω) :=
        mul_le_mul_of_nonneg_left h2 hpref_nn
    _ = (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
          Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω := by ring

/-- **Vector-field error estimate in the edge functional (best-approximation form)**:
specialization of `edgeFunctional_sub_meshVecInterp_le` when `fStar` is a best piecewise polynomial
$L^\infty(\Omega)$-approximation of `f`. -/
theorem edgeFunctional_sub_meshVecInterp_le_of_bestApprox {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {f fStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f Ω) (hfStar : IsBestPiecewiseVecPolyApprox Ω T k f fStar) :
    edgeFunctional T simplexDiam (f - meshVecInterp T hξ f) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω :=
  edgeFunctional_sub_meshVecInterp_le hNet hMesh hD hSz hξ hf hfStar.1

/-- **Simplified error estimate for vector interpolation**:
$\|\boldsymbol{f} - \boldsymbol{f}_h\|_{L_2(\Omega)} \le \frac{(1 + \Lambda) C_3 \sqrt{\Theta}}{C_1}
\|\boldsymbol{f} - \boldsymbol{f}^\ast\|_{L_\infty(\Omega)}$. -/
theorem vecL2Norm_sub_meshVecInterp_le {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {f fStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f Ω) (hfStar : IsBrokenVecPoly T k fStar) :
    vecL2Norm Ω (f - meshVecInterp T hξ f) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω /
        sliverConst T := by
  have herr_top : MemLp (f - meshVecInterp T hξ f) ⊤ (volume.restrict Ω) :=
    memLp_top_sub_meshVecInterp hMesh.cover.symm hMesh.pairwiseDisjoint_interior hξ hf
  have h1 := vecL2Norm_le_sizingConst_mul_sqrt_rajan_div_sliverConst hNet hMesh hD hSz herr_top
  have h2 := vecLInfNorm_sub_meshVecInterp_le hMesh.cover.symm
    hMesh.pairwiseDisjoint_interior hξ hf hfStar
  have hC1_pos : 0 < sliverConst T := sliverConst_pos hMesh.nonempty
  have hpref_nn : 0 ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) :=
    mul_nonneg (sizingConst_nonneg Ω T D ζ η) (Real.sqrt_nonneg _)
  calc
    vecL2Norm Ω (f - meshVecInterp T hξ f)
      ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          vecLInfNorm (f - meshVecInterp T hξ f) Ω / sliverConst T := h1
    _ ≤ sizingConst Ω T D ζ η * Real.sqrt (rajanFunctional T) *
          ((1 + simplicialLebesgueConst hξ) * vecLInfNorm (f - fStar) Ω) /
          sliverConst T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hpref_nn) hC1_pos.le
    _ = (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
          Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω /
          sliverConst T := by ring

/-- **Simplified error estimate for vector interpolation (best-approximation form)**: specialization
of `vecL2Norm_sub_meshVecInterp_le` when `fStar` is a best piecewise polynomial
$L^\infty(\Omega)$-approximation of `f`. -/
theorem vecL2Norm_sub_meshVecInterp_le_of_bestApprox {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {f fStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f Ω) (hfStar : IsBestPiecewiseVecPolyApprox Ω T k f fStar) :
    vecL2Norm Ω (f - meshVecInterp T hξ f) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω /
        sliverConst T :=
  vecL2Norm_sub_meshVecInterp_le hNet hMesh hD hSz hξ hf hfStar.1

/-- **Protected-Delaunay vector-field interpolation quasi-optimality**: when `T` is a
$\delta$-protected Delaunay mesh, substituting the Boissonnat–Chazal–Yvinec sliver-constant lower
bound into `vecL2Norm_sub_meshVecInterp_le` yields an explicit protection-controlled $L^2(\Omega)$
vector-field interpolation error bound. -/
theorem vecL2Norm_sub_meshVecInterp_le_of_isProtectedDelaunayMesh {d k : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η δ : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hProt : IsProtectedDelaunayMesh S Ω T δ)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {ι : Type*} [Fintype ι] {ξ : ι → EuclideanSpace ℝ (Fin d)}
    (hξ : IsUnisolventRefNodes k ξ)
    {f fStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f Ω) (hfStar : IsBrokenVecPoly T k fStar) :
    vecL2Norm Ω (f - meshVecInterp T hξ f) ≤
      (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
        Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω /
        (Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) * (δ ^ 2 / (8 * ε ^ 2))) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hε : 0 < ε := hNet.eps_pos
  have hδ : 0 < δ := hProt.1
  have hden_pos : 0 < Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) * (δ ^ 2 / (8 * ε ^ 2)) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hC1_ge := sliverConst_ge_of_isProtectedDelaunayMesh hNet hMesh hProt
  have hnum_nn : 0 ≤ (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ η *
      Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith [simplicialLebesgueConst_pos hξ])
      (sizingConst_nonneg Ω T D ζ η)) (Real.sqrt_nonneg _)) (vecLInfNorm_nonneg _ _)
  exact (vecL2Norm_sub_meshVecInterp_le hNet hMesh hD hSz hξ hf hfStar).trans
    (div_le_div_of_nonneg_left hnum_nn hden_pos hC1_ge)

/-! ### 3. Joint $4$-Dimensional Intended-Domain Non-Vacuity Witnesses -/

/-- Smooth quartic scalar potential $v(x) = \frac{1}{4}\sum_{m=0}^{3} x_m^4$ on $\mathbb{R}^4$,
whose gradient $\nabla v(x) = (x_0^3, x_1^3, x_2^3, x_3^3)$ is cubic and thus non-trivial for
degree-$2$ piecewise polynomial interpolation. -/
noncomputable def bipyramid4D_quarticPotential (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / 4 : ℝ) * ∑ m : Fin 4, (x m) ^ 4

/-- Definitional unfolding of `bipyramid4D_quarticPotential`. -/
theorem bipyramid4D_quarticPotential_def (x : EuclideanSpace ℝ (Fin 4)) :
    bipyramid4D_quarticPotential x = (1 / 4 : ℝ) * ∑ m : Fin 4, (x m) ^ 4 := rfl

private lemma hasFDerivAt_bipyramid4D_quarticPotential (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt bipyramid4D_quarticPotential
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))
        (WithLp.toLp 2 (fun m : Fin 4 ↦ (x m) ^ 3))) x := by
  have hcoord : ∀ m : Fin 4,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y m)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) m) x :=
    fun m ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) m).hasFDerivAt
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ ∑ m : Fin 4, (y m) ^ 4)
      (∑ m : Fin 4, ((4 : ℕ) * (x m) ^ 3) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) m) x := by
    classical
    induction (Finset.univ : Finset (Fin 4)) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact hasFDerivAt_const (0 : ℝ) x
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_pow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y a) ^ 4)
            (((4 : ℕ) * (x a) ^ 3) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) a) x := by
          simpa [nsmul_eq_mul] using HasFDerivAt.pow (hcoord a) 4
        exact ha_pow.add ih
  have hscaled : HasFDerivAt bipyramid4D_quarticPotential
      ((1 / 4 : ℝ) • ∑ m : Fin 4, ((4 : ℕ) * (x m) ^ 3) •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) m) x :=
    hsum.const_mul (1 / 4 : ℝ)
  convert hscaled using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, sum_apply,
    PiLp.proj_apply, smul_eq_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [star_trivial]
  ring

/-- Explicit coordinate formula for `gradOn bipyramid4DDomain bipyramid4D_quarticPotential` on the
interior of `bipyramid4DDomain`. -/
theorem gradOn_bipyramid4D_quarticPotential_eq {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ interior bipyramid4DDomain) :
    gradOn bipyramid4DDomain bipyramid4D_quarticPotential x =
      WithLp.toLp 2 (fun m : Fin 4 ↦ (x m) ^ 3) := by
  have hd := hasFDerivAt_bipyramid4D_quarticPotential x
  have hunique : UniqueDiffOn ℝ bipyramid4DDomain :=
    uniqueDiffOn_convex (convex_convexHull ℝ _)
      ((FiniteElement.nonempty_interior_closedInterior bipyramid4DPlus).mono
        (interior_mono (bipyramid4D_isPseudoManifoldMesh.closedInterior_subset_domain
          (by simp : bipyramid4DPlus ∈ bipyramid4DMesh))))
  have hwithin : fderivWithin ℝ bipyramid4D_quarticPotential bipyramid4DDomain x =
      fderiv ℝ bipyramid4D_quarticPotential x :=
    hd.differentiableAt.fderivWithin (hunique x (interior_subset hx))
  rw [gradOn_def, hwithin, hd.fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- Continuity of `gradOn bipyramid4DDomain bipyramid4D_quarticPotential` on `bipyramid4DDomain`. -/
theorem bipyramid4D_grad_quarticPotential_continuousOn :
    ContinuousOn (gradOn bipyramid4DDomain bipyramid4D_quarticPotential) bipyramid4DDomain := by
  have hunique : UniqueDiffOn ℝ bipyramid4DDomain :=
    uniqueDiffOn_convex (convex_convexHull ℝ _)
      ((FiniteElement.nonempty_interior_closedInterior bipyramid4DPlus).mono
        (interior_mono (bipyramid4D_isPseudoManifoldMesh.closedInterior_subset_domain
          (by simp : bipyramid4DPlus ∈ bipyramid4DMesh))))
  have heq : EqOn (gradOn bipyramid4DDomain bipyramid4D_quarticPotential)
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 (fun m : Fin 4 ↦ (x m) ^ 3))
      bipyramid4DDomain := fun x hx ↦ by
    have hd := hasFDerivAt_bipyramid4D_quarticPotential x
    rw [gradOn_def, hd.differentiableAt.fderivWithin (hunique x hx), hd.fderiv,
      LinearIsometryEquiv.symm_apply_apply]
  have hcont : Continuous
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 (fun m : Fin 4 ↦ (x m) ^ 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ ?_)
    have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x m) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) m).continuous
    exact hproj.pow 3
  exact hcont.continuousOn.congr heq

/-- **Joint $4$-Dimensional Gradient Interpolation Non-Vacuity Theorem**: on the two-simplex
protected-Delaunay bipyramid mesh `bipyramid4DMesh` in $\mathbb{R}^4$ ($d = 4 > 2$) with
$(4, 2)$-net `bipyramid4DVertices`, protection $\delta = 1/8 > 0$, non-constant $C^2$ sizing
function `bipyramid4DSizing`, degree $k = 2$ ($N_p = 15$) canonical Lagrange nodes
`canonicalFinRefNodes 4 2`, and the smooth quartic potential `bipyramid4D_quarticPotential`, there
exists a best degree-$2$ piecewise polynomial approximation `gStar` of `gradOn Ω v` satisfying
both the roughness error estimate and the protected-Delaunay $L^2(\Omega)$ error estimate with
strictly positive constants $N_p = 15$, $C_1 \ge \sqrt{5/8}/8192 > 0$, and $\Theta > 0$. -/
theorem exists_bipyramid4D_gradient_interpolation_estimate :
    let Ω := bipyramid4DDomain
    let T := bipyramid4DMesh
    let D := bipyramid4DSizing
    let ζ := fun K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 ↦
      4 - 1 / (simplexDiam K) ^ 2
    let hξ := isUnisolventRefNodes_canonicalFinRefNodes 4 2
    let v := bipyramid4D_quarticPotential
    numInterpPoints 4 2 = 15 ∧
      0 < rajanFunctional T ∧
      Real.sqrt (5 / 8 : ℝ) / 8192 ≤ sliverConst T ∧
      ∃ gStar : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
        IsBestPiecewiseVecPolyApprox Ω T 2 (gradOn Ω v) gStar ∧
        edgeFunctional T simplexDiam (gradOn Ω v - meshGradInterp Ω T hξ v) ≤
          (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ 2 *
            Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω ∧
        vecL2Norm Ω (gradOn Ω v - meshGradInterp Ω T hξ v) ≤
          (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ 2 *
            Real.sqrt (rajanFunctional T) * vecLInfNorm (gradOn Ω v - gStar) Ω /
            (Real.sqrt (5 / 8 : ℝ) / 8192) := by
  intro Ω T D ζ hξ v
  have hNet := bipyramid4D_isEpsEtaNet
  have hMesh := bipyramid4D_isPseudoManifoldMesh
  have hProt := bipyramid4D_isProtectedDelaunayMesh
  have hD := bipyramid4DSizing_isSizingFunction
  have hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K) :=
    fun _ hK ↦ bipyramid4DSizing_satisfiesConstraint hK
  have hv := bipyramid4D_grad_quarticPotential_continuousOn
  have hC1_bound : Real.sqrt (5 / 8 : ℝ) / 8192 ≤ sliverConst T := by
    have h1 := sliverConst_ge_of_isProtectedDelaunayMesh hNet hMesh hProt
    have hnum : Real.sqrt (((4 : ℕ) + 1 : ℝ) / (2 * (4 : ℕ))) *
        ((1 / 8 : ℝ) ^ 2 / (8 * (4 : ℝ) ^ 2)) = Real.sqrt (5 / 8 : ℝ) / 8192 := by
      norm_num; ring
    rwa [hnum] at h1
  obtain ⟨gStar, hgStar⟩ := exists_isBestPiecewiseVecPolyApprox
    2 hMesh.cover.symm hMesh.pairwiseDisjoint_interior hv
  refine ⟨by decide, rajanFunctional_pos hMesh.nonempty, hC1_bound, gStar, hgStar, ?_, ?_⟩
  · exact roughnessFunctional_gradOn_sub_meshGradInterp_le_of_bestApprox
      hNet hMesh hD hSz hξ hv hgStar
  · have hcor := vecL2Norm_gradOn_sub_meshGradInterp_le_of_isProtectedDelaunayMesh
      hNet hMesh hProt hD hSz hξ hv hgStar.1
    have hnum : Real.sqrt (((4 : ℕ) + 1 : ℝ) / (2 * (4 : ℕ))) *
        ((1 / 8 : ℝ) ^ 2 / (8 * (4 : ℝ) ^ 2)) = Real.sqrt (5 / 8 : ℝ) / 8192 := by
      norm_num; ring
    rwa [hnum] at hcor

/-- **Joint $4$-Dimensional Vector-Field Interpolation Non-Vacuity Theorem**: on the two-simplex
protected-Delaunay bipyramid mesh `bipyramid4DMesh` in $\mathbb{R}^4$ ($d = 4 > 2$), for the
continuous vector field $f(x) = \nabla v(x) = (x_0^3, x_1^3, x_2^3, x_3^3)$, there exists a best
degree-$2$ piecewise polynomial approximation `fStar` satisfying the $L^2(\Omega)$ vector-field
interpolation error estimate in both its $C_1$-form and its protected-Delaunay form. -/
theorem exists_bipyramid4D_vector_interpolation_estimate :
    let Ω := bipyramid4DDomain
    let T := bipyramid4DMesh
    let D := bipyramid4DSizing
    let ζ := fun K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 ↦
      4 - 1 / (simplexDiam K) ^ 2
    let hξ := isUnisolventRefNodes_canonicalFinRefNodes 4 2
    let f := gradOn Ω bipyramid4D_quarticPotential
    ∃ fStar : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      IsBestPiecewiseVecPolyApprox Ω T 2 f fStar ∧
      vecL2Norm Ω (f - meshVecInterp T hξ f) ≤
        (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ 2 *
          Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω / sliverConst T ∧
      vecL2Norm Ω (f - meshVecInterp T hξ f) ≤
        (1 + simplicialLebesgueConst hξ) * sizingConst Ω T D ζ 2 *
          Real.sqrt (rajanFunctional T) * vecLInfNorm (f - fStar) Ω /
          (Real.sqrt (5 / 8 : ℝ) / 8192) := by
  intro Ω T D ζ hξ f
  have hNet := bipyramid4D_isEpsEtaNet
  have hMesh := bipyramid4D_isPseudoManifoldMesh
  have hProt := bipyramid4D_isProtectedDelaunayMesh
  have hD := bipyramid4DSizing_isSizingFunction
  have hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K) :=
    fun _ hK ↦ bipyramid4DSizing_satisfiesConstraint hK
  have hf := bipyramid4D_grad_quarticPotential_continuousOn
  obtain ⟨fStar, hfStar⟩ := exists_isBestPiecewiseVecPolyApprox
    2 hMesh.cover.symm hMesh.pairwiseDisjoint_interior hf
  refine ⟨fStar, hfStar, ?_, ?_⟩
  · exact vecL2Norm_sub_meshVecInterp_le_of_bestApprox hNet hMesh hD hSz hξ hf hfStar
  · have hcor := vecL2Norm_sub_meshVecInterp_le_of_isProtectedDelaunayMesh
      hNet hMesh hProt hD hSz hξ hf hfStar.1
    have hnum : Real.sqrt (((4 : ℕ) + 1 : ℝ) / (2 * (4 : ℕ))) *
        ((1 / 8 : ℝ) ^ 2 / (8 * (4 : ℝ) ^ 2)) = Real.sqrt (5 / 8 : ℝ) / 8192 := by
      norm_num; ring
    rwa [hnum] at hcor

end Papers.arxiv_2412_02551

end
