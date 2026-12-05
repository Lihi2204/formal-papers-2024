module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M. P., P. Paramanathan, "Bivariate
   Bernstein Fractal Interpolation and Numerical Integration on Triangular Domains",
   arXiv:2402.05434 (v1), https://arxiv.org/abs/2402.05434. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05434.TriangularPartition
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Bivariate
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Bivariate Bernstein Fractal Interpolation Functions

Formalizes Section 6 of Aparna M. P. and P. Paramanathan, *"Bivariate Bernstein Fractal
Interpolation and Numerical Integration on Triangular Domains"* (`arXiv:2402.05434v1`) under
standard Lean axioms:

- **General `m`-th degree bivariate Bernstein IFS**:
  `bivBernsteinQ`, `bivBernsteinMap`, and matrix form `bivBernsteinMap_eq_matrix`.
- **Degree-1 and degree-2 specializations and hyperbolicity** (Lemmas 6.1–6.2):
  `bivBern1Map`, `bivBern2Map`, agreement
  theorems `bivBernsteinMap_one_eq` and `bivBernsteinMap_two_eq`, positive weights
  `bivBern1Weight` and `bivBern2Weight`, printed-denominator counterexample
  `counterexample_printedBivBern1Weight_neg`, and hyperbolicity theorems `lemma_6_1_hyperbolic` and
  `lemma_6_2_hyperbolic`.
- **Existence, continuity, vertex interpolation, recursive equation, and attractor graph**
  (Theorem 6.1): `isRBCompatible_bivBernstein`, `bivBernsteinFIF`,
  `continuousOn_bivBernsteinFIF`, `bivBernsteinFIF_vertex`, `bivBernsteinFIF_eq`,
  `eqOn_bivBernsteinFIF_of_functional_eq`, `bivBernsteinFIFGraph_eq_attractor`, and
  `joint_nonvacuity_midpoint`.

## Source correspondence

- `Paper.tex` (`arXiv:2402.05434v1`, Section 6, lines 503–641):
  - `\label{BivIFS}`, `\label{2IFSBernGen}` (lines 504–524): `bivBernsteinQ`, `bivBernsteinMap`,
    `bivBernsteinMap_eq_matrix`
  - `\label{2IFSB1matrix}`, `\label{2IFSB2matrix}` (lines 526–564): `bivBern1Map`,
    `bivBernsteinMap_one_eq`, `bivBern2Map`, `bivBernsteinMap_two_eq`
  - Lemma 6.1 (lines 566–597): `bivBern1Weight`, `printedBivBern1Weight`,
    `counterexample_printedBivBern1Weight_neg`, `bivBern1SkewMap`, `bivBern1Factor`,
    `lemma_6_1_hyperbolic`, `lemma_6_1_isHyperbolicIFS`
  - Lemma 6.2 (lines 599–629): `triMaxAbsX`, `triMaxAbsY`, `bivBern2Domain`, `bivBern2SkewMap`,
    `bivBern2Weight`, `bivBern2Factor`, `lemma_6_2_hyperbolic`, `lemma_6_2_isHyperbolicIFS`
  - Theorem 6.1 & `\label{recursiveB}` (lines 631–641): `isRBCompatible_bivBernstein`,
    `bivBernsteinFIF`, `continuousOn_bivBernsteinFIF`, `bivBernsteinFIF_vertex`,
    `bivBernsteinFIF_domainMap_eq`, `bivBernsteinFIF_eq`,
    `eqOn_bivBernsteinFIF_of_functional_eq`, `bivBernsteinFIFGraph`, `bivBernsteinGraphCompacts`,
    `bivBernsteinGraphCompacts_eq_attractor`, `bivBernsteinFIFGraph_eq_attractor`

## Formalization Notes

- In `Paper.tex` lines 569–570 and 579–580 (Lemma 6.1, `arXiv:2402.05434v1`), the denominator of
  `\gamma_1` writes `\max\{|f_n| - |\alpha_{n7}||E_n|\}` and `\max\{|k_n| - |\alpha_{n7}||G_n|\}`
  with a minus sign instead of `+`, which underestimates `|f_n - \alpha_{n7} E_n|` and can turn
  negative (`counterexample_printedBivBern1Weight_neg`). Repaired in `bivBern1Weight` via `+`.
- In `Paper.tex` lines 604–605 (Lemma 6.2), the printed formula substitutes `|x_2|` and `|y_3|`
  assuming those vertices attain the coordinate maxima of `D`; `bivBern2Weight` uses
  `triMaxAbsX D` and `triMaxAbsY D` uniformly across all vertices of `D`.
- In `Paper.tex` line 514, the `(3,2)` matrix entry is written `g_n`
  where line 524 and line 536 write `k_n`; lines 616 and 622 write `|I_n|` for `|T_n|`; and
  lines 626–627 write `\gamma_1, \lambda_1` for `\gamma_2, \lambda_2`.
-/

public section

namespace Papers.arxiv_2402_05434

open Set Finset Dynamics
open scoped NNReal

/-! ### Part 1: General `m`-th degree Bivariate Bernstein IFS -/

/-- Vertical perturbation term `Q_n(x, y) = h(L_n(x, y)) - \alpha_n B_m(h, x, y)` for the
`m`-th degree bivariate Bernstein fractal interpolation system (`Paper.tex`, line 504). -/
noncomputable def bivBernsteinQ {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) (n : Fin P.N) (u : ℝ × ℝ) : ℝ :=
  P.piecewiseAffine z (P.subAffineEquiv n u) -
    α n * triangleBernsteinApprox D m (P.piecewiseAffine z) u

lemma bivBernsteinQ_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) (n : Fin P.N) :
    bivBernsteinQ P z α m n = fun u ↦ P.piecewiseAffine z (P.subAffineEquiv n u) -
      α n * triangleBernsteinApprox D m (P.piecewiseAffine z) u := by rfl

@[simp, grind =] lemma bivBernsteinQ_apply {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) (n : Fin P.N)
    (u : ℝ × ℝ) :
    bivBernsteinQ P z α m n u = P.piecewiseAffine z (P.subAffineEquiv n u) -
      α n * triangleBernsteinApprox D m (P.piecewiseAffine z) u := by rfl

/-- Spatial iterated function system map `w_n(x, y, z) = (L_n(x, y), \alpha_n z + Q_n(x, y))` on
`ℝ × ℝ × ℝ`. -/
noncomputable def bivBernsteinMap {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) (n : Fin P.N) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Dynamics.spatialRBMap (fun k ↦ P.subAffineEquiv k) α (bivBernsteinQ P z α m) n v

lemma bivBernsteinMap_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) (n : Fin P.N) :
    bivBernsteinMap P z α m n =
      Dynamics.spatialRBMap (fun k ↦ P.subAffineEquiv k) α (bivBernsteinQ P z α m) n := by rfl

@[simp, grind =] lemma bivBernsteinMap_apply {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) (n : Fin P.N)
    (v : ℝ × ℝ × ℝ) :
    bivBernsteinMap P z α m n v =
      ((P.subAffineEquiv n (v.1, v.2.1)).1, (P.subAffineEquiv n (v.1, v.2.1)).2,
       α n * v.2.2 + bivBernsteinQ P z α m n (v.1, v.2.1)) := by rfl

/-- Expanded matrix form of `bivBernsteinMap` on `(x, y) ∈ closedTriangle D`, matching
`\label{2IFSBernGen}` (`Paper.tex`, lines 510–524). -/
theorem bivBernsteinMap_eq_matrix {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) (n : Fin P.N) {v : ℝ × ℝ × ℝ}
    (hv : (v.1, v.2.1) ∈ closedTriangle D) :
    bivBernsteinMap P z α m n v =
      (triAffineA11 D (P.sub n) * v.1 + triAffineA12 D (P.sub n) * v.2.1 + triAffineB1 D (P.sub n),
       triAffineA21 D (P.sub n) * v.1 + triAffineA22 D (P.sub n) * v.2.1 + triAffineB2 D (P.sub n),
       P.subInterpCoeffX z n * v.1 + P.subInterpCoeffY z n * v.2.1 +
         α n * v.2.2 + P.subInterpConst z n -
         α n * triangleBernsteinApprox D m (P.piecewiseAffine z) (v.1, v.2.1)) := by
  rw [bivBernsteinMap_apply, bivBernsteinQ_apply,
    P.piecewiseAffine_comp_subAffineEquiv z n hv, P.subAffineEquiv_def,
    triangleAffineEquiv_apply_eq_matrix]
  dsimp only
  ring_nf

/-! ### Part 2: Degree-1 and Degree-2 IFS Specializations -/

/-- Generic affine-plus-polynomial skew map `(L_n(x, y), f_n x + k_n y + α_n z + j_n - α_n q(x, y))`
for low-degree bivariate Bernstein IFS specializations. -/
noncomputable def bivAffinePolySkew {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N)
    (q : ℝ × ℝ → ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (triAffineA11 D (P.sub n) * v.1 + triAffineA12 D (P.sub n) * v.2.1 + triAffineB1 D (P.sub n),
   triAffineA21 D (P.sub n) * v.1 + triAffineA22 D (P.sub n) * v.2.1 + triAffineB2 D (P.sub n),
   P.subInterpCoeffX z n * v.1 + P.subInterpCoeffY z n * v.2.1 +
     α n * v.2.2 + P.subInterpConst z n - α n * q (v.1, v.2.1))

/-- Expanded first-degree Bernstein polynomial `B_1(h, u) = E u_1 + G u_2 + H`. -/
noncomputable def bivBern1PolyEval {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) : ℝ :=
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
  triBern1CoeffX D zv * u.1 + triBern1CoeffY D zv * u.2 + triBern1Const D zv

/-- First-degree bivariate Bernstein IFS map `WB1_n(x, y, z)`. -/
noncomputable def bivBern1Map {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bivAffinePolySkew P z α n (bivBern1PolyEval P z) v

lemma bivBern1Map_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) :
    bivBern1Map P z α n = bivAffinePolySkew P z α n (bivBern1PolyEval P z) := by rfl

@[simp, grind =] lemma bivBern1Map_apply {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N)
    (v : ℝ × ℝ × ℝ) : bivBern1Map P z α n v =
      (triAffineA11 D (P.sub n) * v.1 + triAffineA12 D (P.sub n) * v.2.1 + triAffineB1 D (P.sub n),
       triAffineA21 D (P.sub n) * v.1 + triAffineA22 D (P.sub n) * v.2.1 + triAffineB2 D (P.sub n),
       P.subInterpCoeffX z n * v.1 + P.subInterpCoeffY z n * v.2.1 +
         α n * v.2.2 + P.subInterpConst z n - α n * bivBern1PolyEval P z (v.1, v.2.1)) := by rfl

/-- On `closedTriangle D`, `bivBernsteinMap P z α 1 n` coincides with `bivBern1Map P z α n`. -/
theorem bivBernsteinMap_one_eq {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) {v : ℝ × ℝ × ℝ}
    (hv : (v.1, v.2.1) ∈ closedTriangle D) :
    bivBernsteinMap P z α 1 n v = bivBern1Map P z α n v := by
  rw [bivBernsteinMap_eq_matrix P z α 1 n hv,
    triangleBernsteinApprox_one_eq D (P.piecewiseAffine z) (v.1, v.2.1), bivBern1Map_apply]
  rfl

/-- Expanded second-degree Bernstein polynomial `B_2(h, u) = K u_1^2 + M u_2^2 + O u_1 u_2 +
P u_1 + T u_2 + U`. -/
noncomputable def bivBern2QuadEval {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) : ℝ :=
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
  let mw : Fin 3 → ℝ := triMidpointWeights D (P.piecewiseAffine z)
  triBern2CoeffXX D zv mw * u.1 ^ 2 + triBern2CoeffYY D zv mw * u.2 ^ 2 +
    triBern2CoeffXY D zv mw * u.1 * u.2 + triBern2CoeffX D zv mw * u.1 +
    triBern2CoeffY D zv mw * u.2 + triBern2Const D zv mw

/-- Second-degree bivariate Bernstein IFS map `WB2_n(x, y, z)`. -/
noncomputable def bivBern2Map {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bivAffinePolySkew P z α n (bivBern2QuadEval P z) v

lemma bivBern2Map_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) :
    bivBern2Map P z α n = bivAffinePolySkew P z α n (bivBern2QuadEval P z) := by rfl

@[simp, grind =] lemma bivBern2Map_apply {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N)
    (v : ℝ × ℝ × ℝ) : bivBern2Map P z α n v =
      (triAffineA11 D (P.sub n) * v.1 + triAffineA12 D (P.sub n) * v.2.1 + triAffineB1 D (P.sub n),
       triAffineA21 D (P.sub n) * v.1 + triAffineA22 D (P.sub n) * v.2.1 + triAffineB2 D (P.sub n),
       P.subInterpCoeffX z n * v.1 + P.subInterpCoeffY z n * v.2.1 +
         α n * v.2.2 + P.subInterpConst z n - α n * bivBern2QuadEval P z (v.1, v.2.1)) := by rfl

/-- On `closedTriangle D`, `bivBernsteinMap P z α 2 n` coincides with `bivBern2Map P z α n`. -/
theorem bivBernsteinMap_two_eq {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) {v : ℝ × ℝ × ℝ}
    (hv : (v.1, v.2.1) ∈ closedTriangle D) :
    bivBernsteinMap P z α 2 n v = bivBern2Map P z α n v := by
  rw [bivBernsteinMap_eq_matrix P z α 2 n hv,
    triangleBernsteinApprox_two_eq D (P.piecewiseAffine z) (v.1, v.2.1), bivBern2Map_apply]
  rfl

/-! ### Part 3: Hyperbolicity of Degree-1 and Degree-2 Bivariate Bernstein IFS -/

private lemma weightedSkewProd_L1_dist_eq {γ : ℝ} [Fact (0 < γ)]
    (u v : WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ) :
    dist u v =
      |(WithLp.ofLp u.toProd.1).1 - (WithLp.ofLp v.toProd.1).1| +
        |(WithLp.ofLp u.toProd.1).2 - (WithLp.ofLp v.toProd.1).2| +
        γ * |u.toProd.2 - v.toProd.2| := by
  rw [WeightedSkewProd.dist_eq, weightedSkewDist_apply, WithLp.prod_dist_eq_of_L1,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rfl

/-- First-column contraction margin `1 - (|a_n| + |c_n|)` of `L_n`. -/
noncomputable def triCol1Margin {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (n : Fin P.N) : ℝ :=
  1 - (|triAffineA11 D (P.sub n)| + |triAffineA21 D (P.sub n)|)

/-- Second-column contraction margin `1 - (|b_n| + |d_n|)` of `L_n`. -/
noncomputable def triCol2Margin {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (n : Fin P.N) : ℝ :=
  1 - (|triAffineA12 D (P.sub n)| + |triAffineA22 D (P.sub n)|)

/-- Generic skew-product vertical metric weight `\min(\min_n(1-|a_n|-|c_n| - \varepsilon_3) /
\max_n K_{X,n}, \min_n(1-|b_n|-|d_n| - \varepsilon_3) / \max_n K_{Y,n})`. -/
noncomputable def bivSkewWeight {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (KX KY : Fin P.N → ℝ) (ε₃ : ℝ) : ℝ :=
  min
    ((Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P) - ε₃) /
      Finset.univ.sup' Finset.univ_nonempty KX)
    ((Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P) - ε₃) /
      Finset.univ.sup' Finset.univ_nonempty KY)

private lemma bivSkewWeight_pos {D : Affine.Triangle ℝ (ℝ × ℝ)} {P : TriangularPartition D}
    {KX KY : Fin P.N → ℝ} {ε₃ : ℝ}
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty KX)
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty KY) :
    0 < bivSkewWeight P KX KY ε₃ :=
  lt_min (div_pos (sub_pos.mpr hε1) hden1) (div_pos (sub_pos.mpr hε2) hden2)

/-- Branchwise Lipschitz bound for a bivariate skew-product IFS with vertical Lipschitz constants
`KX`, `KY` and vertical metric weight `bivSkewWeight P KX KY ε₃`. -/
noncomputable def bivSkewBranchBound {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (α : Fin P.N → ℝ) (KX KY : Fin P.N → ℝ) (ε₃ : ℝ)
    (n : Fin P.N) : ℝ :=
  let γ := bivSkewWeight P KX KY ε₃
  max |α n| (max (|triAffineA11 D (P.sub n)| + |triAffineA21 D (P.sub n)| + γ * KX n)
    (|triAffineA12 D (P.sub n)| + |triAffineA22 D (P.sub n)| + γ * KY n))

/-- Global contraction factor `\max_n bivSkewBranchBound P α KX KY ε₃ n ∈ ℝ≥0`. -/
noncomputable def bivSkewFactor {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (α : Fin P.N → ℝ) (KX KY : Fin P.N → ℝ) (ε₃ : ℝ) : ℝ≥0 :=
  Subtype.mk (Finset.univ.sup' Finset.univ_nonempty (bivSkewBranchBound P α KX KY ε₃))
    ((abs_nonneg _).trans
      ((le_max_left _ _).trans
        (Finset.le_sup' (bivSkewBranchBound P α KX KY ε₃) (Finset.mem_univ ⟨0, P.hn⟩))))

private lemma bivSkew_col_bound_lt_one {s m ε₃ γ K Kmax : ℝ} (hs : m = 1 - s) (hK : 0 ≤ K)
    (hK_le : K ≤ Kmax) (hKmax : 0 < Kmax) (hε_pos : 0 < ε₃) (hε : ε₃ < m)
    (hγ : γ ≤ (m - ε₃) / Kmax) : s + γ * K < 1 := by
  have hmul : γ * K ≤ m - ε₃ := by
    calc γ * K ≤ ((m - ε₃) / Kmax) * Kmax :=
          mul_le_mul hγ hK_le hK (div_nonneg (sub_nonneg.mpr hε.le) hKmax.le)
      _ = m - ε₃ := div_mul_cancel₀ _ hKmax.ne'
  subst hs
  linarith [hmul, hε_pos]

private lemma bivSkewBranchBound_lt_one {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) {α : Fin P.N → ℝ} (hα : IsRBVerticallyContractive α)
    {KX KY : Fin P.N → ℝ} (hKX : ∀ n, 0 ≤ KX n) (hKY : ∀ n, 0 ≤ KY n) {ε₃ : ℝ}
    (hε_pos : 0 < ε₃)
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty KX)
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty KY) (n : Fin P.N) :
    bivSkewBranchBound P α KX KY ε₃ n < 1 := by
  have hw1 : bivSkewWeight P KX KY ε₃ ≤
      (Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P) - ε₃) /
        Finset.univ.sup' Finset.univ_nonempty KX := min_le_left _ _
  have hw2 : bivSkewWeight P KX KY ε₃ ≤
      (Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P) - ε₃) /
        Finset.univ.sup' Finset.univ_nonempty KY := min_le_right _ _
  simp only [bivSkewBranchBound, max_lt_iff]
  refine ⟨hα.abs_lt_one n, ?_, ?_⟩
  · exact bivSkew_col_bound_lt_one (m := triCol1Margin P n) rfl (hKX n)
      (Finset.le_sup' KX (Finset.mem_univ n)) hden1 hε_pos
      (hε1.trans_le (Finset.inf'_le (triCol1Margin P) (Finset.mem_univ n)))
      (hw1.trans (div_le_div_of_nonneg_right
        (sub_le_sub_right (Finset.inf'_le (triCol1Margin P) (Finset.mem_univ n)) ε₃) hden1.le))
  · exact bivSkew_col_bound_lt_one (m := triCol2Margin P n) rfl (hKY n)
      (Finset.le_sup' KY (Finset.mem_univ n)) hden2 hε_pos
      (hε2.trans_le (Finset.inf'_le (triCol2Margin P) (Finset.mem_univ n)))
      (hw2.trans (div_le_div_of_nonneg_right
        (sub_le_sub_right (Finset.inf'_le (triCol2Margin P) (Finset.mem_univ n)) ε₃) hden2.le))

private lemma abs_three_term_bound {a b α dx dy dz A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * dx + b * dy + α * dz| ≤ A * |dx| + B * |dy| + |α| * |dz| := by
  calc |a * dx + b * dy + α * dz|
      ≤ |a * dx| + |b * dy| + |α * dz| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |a| * |dx| + |b| * |dy| + |α| * |dz| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ A * |dx| + B * |dy| + |α| * |dz| := by
        linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg dx),
          mul_le_mul_of_nonneg_right hb (abs_nonneg dy)]

private lemma abs_affine_row_diff_le (a b c x₁ y₁ x₂ y₂ : ℝ) :
    |(a * x₁ + b * y₁ + c) - (a * x₂ + b * y₂ + c)| ≤ |a| * |x₁ - x₂| + |b| * |y₁ - y₂| := by
  have hsub : (a * x₁ + b * y₁ + c) - (a * x₂ + b * y₂ + c) =
      a * (x₁ - x₂) + b * (y₁ - y₂) := by ring
  rw [hsub, ← abs_mul, ← abs_mul]; exact abs_add_le _ _

private lemma bivSkew_dist_step {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    {α : Fin P.N → ℝ} {KX KY : Fin P.N → ℝ} {ε₃ : ℝ} (n : Fin P.N) {x₁ y₁ z₁ x₂ y₂ z₂ w₁ w₂ : ℝ}
    (hγ_pos : 0 < bivSkewWeight P KX KY ε₃)
    (hw : |w₁ - w₂| ≤ KX n * |x₁ - x₂| + KY n * |y₁ - y₂| + |α n| * |z₁ - z₂|) :
    let γ := bivSkewWeight P KX KY ε₃
    |(triAffineA11 D (P.sub n) * x₁ + triAffineA12 D (P.sub n) * y₁ + triAffineB1 D (P.sub n)) -
        (triAffineA11 D (P.sub n) * x₂ + triAffineA12 D (P.sub n) * y₂ + triAffineB1 D (P.sub n))| +
      |(triAffineA21 D (P.sub n) * x₁ + triAffineA22 D (P.sub n) * y₁ + triAffineB2 D (P.sub n)) -
        (triAffineA21 D (P.sub n) * x₂ + triAffineA22 D (P.sub n) * y₂ + triAffineB2 D (P.sub n))| +
      γ * |w₁ - w₂| ≤
      bivSkewBranchBound P α KX KY ε₃ n * (|x₁ - x₂| + |y₁ - y₂| + γ * |z₁ - z₂|) := by
  intro γ
  have hc1 : |triAffineA11 D (P.sub n)| + |triAffineA21 D (P.sub n)| + γ * KX n ≤
      bivSkewBranchBound P α KX KY ε₃ n := (le_max_left _ _).trans (le_max_right _ _)
  have hc2 : |triAffineA12 D (P.sub n)| + |triAffineA22 D (P.sub n)| + γ * KY n ≤
      bivSkewBranchBound P α KX KY ε₃ n := (le_max_right _ _).trans (le_max_right _ _)
  have hc3 : |α n| ≤ bivSkewBranchBound P α KX KY ε₃ n := le_max_left _ _
  calc _ ≤ (|triAffineA11 D (P.sub n)| * |x₁ - x₂| + |triAffineA12 D (P.sub n)| * |y₁ - y₂|) +
          (|triAffineA21 D (P.sub n)| * |x₁ - x₂| + |triAffineA22 D (P.sub n)| * |y₁ - y₂|) +
          γ * (KX n * |x₁ - x₂| + KY n * |y₁ - y₂| + |α n| * |z₁ - z₂|) :=
        add_le_add (add_le_add (abs_affine_row_diff_le _ _ _ _ _ _ _)
          (abs_affine_row_diff_le _ _ _ _ _ _ _)) (mul_le_mul_of_nonneg_left hw hγ_pos.le)
    _ ≤ bivSkewBranchBound P α KX KY ε₃ n * |x₁ - x₂| +
          bivSkewBranchBound P α KX KY ε₃ n * |y₁ - y₂| +
          bivSkewBranchBound P α KX KY ε₃ n * (γ * |z₁ - z₂|) := by
        linarith [mul_le_mul_of_nonneg_right hc1 (abs_nonneg (x₁ - x₂)),
          mul_le_mul_of_nonneg_right hc2 (abs_nonneg (y₁ - y₂)),
          mul_le_mul_of_nonneg_right hc3 (mul_nonneg hγ_pos.le (abs_nonneg (z₁ - z₂)))]
    _ = bivSkewBranchBound P α KX KY ε₃ n * (|x₁ - x₂| + |y₁ - y₂| + γ * |z₁ - z₂|) := by ring

private lemma bivSkew_isHyperbolicIFSWith {X : Type*} [PseudoMetricSpace X]
    {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D) {α : Fin P.N → ℝ}
    {KX KY : Fin P.N → ℝ} (hKX : ∀ n, 0 ≤ KX n) (hKY : ∀ n, 0 ≤ KY n) {ε₃ : ℝ}
    (hα : IsRBVerticallyContractive α) (hε_pos : 0 < ε₃)
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty KX)
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty KY)
    {F : Fin P.N → X → X}
    (hdist : ∀ n u v, dist (F n u) (F n v) ≤ bivSkewBranchBound P α KX KY ε₃ n * dist u v) :
    IsHyperbolicIFSWith (bivSkewFactor P α KX KY ε₃) F := by
  rw [isHyperbolicIFSWith_iff]
  refine ⟨?_, fun n ↦ LipschitzWith.of_dist_le_mul fun u v ↦ (hdist n u v).trans ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, bivSkewFactor]
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun n _ ↦
      bivSkewBranchBound_lt_one P hα hKX hKY hε_pos hε1 hε2 hden1 hden2 n
  · rw [bivSkewFactor]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (bivSkewBranchBound P α KX KY ε₃) (Finset.mem_univ n)) dist_nonneg

/-- Branchwise `x`-Lipschitz constant `|f_n| + |\alpha_n||E_n|` for the degree-1 IFS. -/
noncomputable def bivBern1LipX {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) : ℝ :=
  |P.subInterpCoeffX z n| +
    |α n| * |triBern1CoeffX D (fun j ↦ P.piecewiseAffine z (D.points j))|

/-- Branchwise `y`-Lipschitz constant `|k_n| + |\alpha_n||G_n|` for the degree-1 IFS. -/
noncomputable def bivBern1LipY {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) : ℝ :=
  |P.subInterpCoeffY z n| +
    |α n| * |triBern1CoeffY D (fun j ↦ P.piecewiseAffine z (D.points j))|

/-- Repaired vertical metric weight `\gamma_1` for Lemma 6.1, using `+` in the denominators
`|f_n| + |\alpha_n||E_n|` and `|k_n| + |\alpha_n||G_n|` (`Paper.tex`, lines 569–570). -/
noncomputable def bivBern1Weight {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : ℝ :=
  bivSkewWeight P (bivBern1LipX P z α) (bivBern1LipY P z α) ε₃

lemma bivBern1Weight_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : bivBern1Weight P z α ε₃ =
      bivSkewWeight P (bivBern1LipX P z α) (bivBern1LipY P z α) ε₃ := by rfl

/-- Positivity of `bivBern1Weight P z α ε₃`. -/
theorem bivBern1Weight_pos {D : Affine.Triangle ℝ (ℝ × ℝ)} {P : TriangularPartition D}
    {z : (ℝ × ℝ) → ℝ} {α : Fin P.N → ℝ} {ε₃ : ℝ}
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipY P z α)) :
    0 < bivBern1Weight P z α ε₃ := bivSkewWeight_pos hε1 hε2 hden1 hden2

/-- `Fact` wrapper witnessing `0 < bivBern1Weight P z α ε₃`. -/
lemma fact_bivBern1Weight_pos {D : Affine.Triangle ℝ (ℝ × ℝ)} {P : TriangularPartition D}
    {z : (ℝ × ℝ) → ℝ} {α : Fin P.N → ℝ} {ε₃ : ℝ}
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipY P z α)) :
    Fact (0 < bivBern1Weight P z α ε₃) := ⟨bivBern1Weight_pos hε1 hε2 hden1 hden2⟩

/-- Literal printed formula for `\gamma_1` from `Paper.tex` lines 569–570, containing the minus
sign `|f_n| - |\alpha_{n7}||E_n|` in the denominator. -/
noncomputable def printedBivBern1Weight {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : ℝ :=
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
  min
    ((Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P) - ε₃) /
      Finset.univ.sup' Finset.univ_nonempty
        (fun n : Fin P.N ↦ |P.subInterpCoeffX z n| - |α n| * |triBern1CoeffX D zv|))
    ((Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P) - ε₃) /
      Finset.univ.sup' Finset.univ_nonempty
        (fun n : Fin P.N ↦ |P.subInterpCoeffY z n| - |α n| * |triBern1CoeffY D zv|))

lemma printedBivBern1Weight_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) :
    printedBivBern1Weight P z α ε₃ =
      let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
      min ((Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P) - ε₃) /
          Finset.univ.sup' Finset.univ_nonempty
            (fun n : Fin P.N ↦ |P.subInterpCoeffX z n| - |α n| * |triBern1CoeffX D zv|))
        ((Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P) - ε₃) /
          Finset.univ.sup' Finset.univ_nonempty
            (fun n : Fin P.N ↦ |P.subInterpCoeffY z n| - |α n| * |triBern1CoeffY D zv|)) := by rfl

/-- Isosceles planar triangle with vertices `(0, 0), (1, 0), (1 / 2, 1)`. -/
noncomputable def exampleTriangle : Affine.Triangle ℝ (ℝ × ℝ) :=
  mkPlanarTriangle (0, 0) (1, 0) (1 / 2, 1) (by norm_num)

/-- Concrete 3-colored 4-subtriangle midpoint partition of `exampleTriangle`. -/
noncomputable def exampleMidpointPartition : TriangularPartition exampleTriangle :=
  midpointTriangularPartition exampleTriangle

private lemma exampleSub_points :
    ((exampleMidpointPartition.sub 0).points 0 = (0, 0) ∧
     (exampleMidpointPartition.sub 0).points 1 = (1 / 4, 1 / 2) ∧
     (exampleMidpointPartition.sub 0).points 2 = (1 / 2, 0)) ∧
    ((exampleMidpointPartition.sub 1).points 0 = (3 / 4, 1 / 2) ∧
     (exampleMidpointPartition.sub 1).points 1 = (1, 0) ∧
     (exampleMidpointPartition.sub 1).points 2 = (1 / 2, 0)) ∧
    ((exampleMidpointPartition.sub 2).points 0 = (3 / 4, 1 / 2) ∧
     (exampleMidpointPartition.sub 2).points 1 = (1 / 4, 1 / 2) ∧
     (exampleMidpointPartition.sub 2).points 2 = (1 / 2, 1)) ∧
    ((exampleMidpointPartition.sub 3).points 0 = (3 / 4, 1 / 2) ∧
     (exampleMidpointPartition.sub 3).points 1 = (1 / 4, 1 / 2) ∧
     (exampleMidpointPartition.sub 3).points 2 = (1 / 2, 0)) := by
  obtain ⟨hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22, hp30, hp31, hp32⟩ :=
    midpointTriangularPartition_sub_points exampleTriangle
  dsimp only [exampleMidpointPartition]
  erw [hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22, hp30, hp31, hp32]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [exampleTriangle, mkPlanarTriangle_points] <;>
    norm_num

private lemma exampleMidpointPartition_margins (n : Fin exampleMidpointPartition.N) :
    1 / 4 ≤ triCol1Margin exampleMidpointPartition n ∧
    3 / 8 ≤ triCol2Margin exampleMidpointPartition n := by
  obtain ⟨⟨hp00, hp01, hp02⟩, ⟨hp10, hp11, hp12⟩, ⟨hp20, hp21, hp22⟩, ⟨hp30, hp31, hp32⟩⟩ :=
    exampleSub_points
  have hN : exampleMidpointPartition.N = 4 := midpointTriangularPartition_N exampleTriangle
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
    have : n.val < 4 := hN ▸ n.isLt
    interval_cases h : n.val <;> simp [Fin.ext_iff, h, hN]
  rcases hn with rfl | rfl | rfl | rfl
  · simp only [triCol1Margin, triCol2Margin, triAffineA11_def, triAffineA12_def,
      triAffineA21_def, triAffineA22_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triangleDet_eq, hp00, hp01, hp02, exampleTriangle, mkPlanarTriangle_points]
    norm_num
  · simp only [triCol1Margin, triCol2Margin, triAffineA11_def, triAffineA12_def,
      triAffineA21_def, triAffineA22_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triangleDet_eq, hp10, hp11, hp12, exampleTriangle, mkPlanarTriangle_points]
    norm_num
  · simp only [triCol1Margin, triCol2Margin, triAffineA11_def, triAffineA12_def,
      triAffineA21_def, triAffineA22_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triangleDet_eq, hp20, hp21, hp22, exampleTriangle, mkPlanarTriangle_points]
    norm_num
  · simp only [triCol1Margin, triCol2Margin, triAffineA11_def, triAffineA12_def,
      triAffineA21_def, triAffineA22_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triangleDet_eq, hp30, hp31, hp32, exampleTriangle, mkPlanarTriangle_points]
    norm_num

/-- Counterexample showing that the literal printed weight `printedBivBern1Weight` becomes strictly
negative (`-1/2 < 0`) on `exampleMidpointPartition` (`N = 4`) of `(0,0),(1,0),(1/2,1)` with
`z(x,y) = x`, `\alpha_n = 3/4 ∈ (0, 1)`, and `\varepsilon_3 = 1/8`, whereas `bivBern1Weight` is
positive. -/
theorem counterexample_printedBivBern1Weight_neg :
    let P := exampleMidpointPartition
    let z : (ℝ × ℝ) → ℝ := fun p ↦ p.1
    let α : Fin P.N → ℝ := fun _ ↦ 3 / 4
    printedBivBern1Weight P z α (1 / 8) < 0 ∧ 0 < bivBern1Weight P z α (1 / 8) := by
  classical
  intro P z α
  obtain ⟨⟨hp00, hp01, hp02⟩, ⟨hp10, hp11, hp12⟩, ⟨hp20, hp21, hp22⟩, ⟨hp30, hp31, hp32⟩⟩ :=
    exampleSub_points
  have hzv : (fun j : Fin 3 ↦ P.piecewiseAffine z (exampleTriangle.points j)) =
      ![0, 1, 1 / 2] := by
    ext j; rw [P.piecewiseAffine_domain_vertex z j]
    fin_cases j <;> simp [exampleTriangle, mkPlanarTriangle_points, z]
  have hE : triBern1CoeffX exampleTriangle
      (fun j ↦ P.piecewiseAffine z (exampleTriangle.points j)) = 1 := by
    rw [hzv, triBern1CoeffX_def, triangleDet_eq]
    simp [exampleTriangle, mkPlanarTriangle_points]
  have hG : triBern1CoeffY exampleTriangle
      (fun j ↦ P.piecewiseAffine z (exampleTriangle.points j)) = 0 := by
    rw [hzv, triBern1CoeffY_def, triangleDet_eq]
    simp [exampleTriangle, mkPlanarTriangle_points]
  have hf : ∀ n : Fin P.N, |P.subInterpCoeffX z n| ≤ 1 / 2 := fun n ↦ by
    have hN : P.N = 4 := midpointTriangularPartition_N exampleTriangle
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
      have : n.val < 4 := hN ▸ n.isLt
      interval_cases h : n.val <;> simp [Fin.ext_iff, h, hN]
    rcases hn with rfl | rfl | rfl | rfl
    · rw [TriangularPartition.subInterpCoeffX_def, triBern1CoeffX_def, triangleDet_eq,
        hp00, hp01, hp02]
      simp [exampleTriangle, mkPlanarTriangle_points, z]; norm_num
    · rw [TriangularPartition.subInterpCoeffX_def, triBern1CoeffX_def, triangleDet_eq,
        hp10, hp11, hp12]
      simp [exampleTriangle, mkPlanarTriangle_points, z]; norm_num
    · rw [TriangularPartition.subInterpCoeffX_def, triBern1CoeffX_def, triangleDet_eq,
        hp20, hp21, hp22]
      simp [exampleTriangle, mkPlanarTriangle_points, z]; norm_num
    · rw [TriangularPartition.subInterpCoeffX_def, triBern1CoeffX_def, triangleDet_eq,
        hp30, hp31, hp32]
      simp [exampleTriangle, mkPlanarTriangle_points, z]; norm_num
  have hinf1_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P) - 1 / 8 := by
    rw [sub_pos, Finset.lt_inf'_iff Finset.univ_nonempty]; intro n _
    linarith [(exampleMidpointPartition_margins n).1]
  have hinf2_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P) - 1 / 8 := by
    rw [sub_pos, Finset.lt_inf'_iff Finset.univ_nonempty]; intro n _
    linarith [(exampleMidpointPartition_margins n).2]
  have hden1_print : Finset.univ.sup' Finset.univ_nonempty
      (fun n : Fin P.N ↦ |P.subInterpCoeffX z n| -
        |α n| * |triBern1CoeffX exampleTriangle
          (fun j ↦ P.piecewiseAffine z (exampleTriangle.points j))|) < 0 := by
    rw [Finset.sup'_lt_iff Finset.univ_nonempty]; intro n _; rw [hE, abs_one, mul_one]
    have hαn : |α n| = 3 / 4 := by dsimp only [α]; norm_num
    rw [hαn]
    linarith [hf n]
  refine ⟨?_, ?_⟩
  · rw [printedBivBern1Weight_def]; dsimp only
    exact (min_le_left _ _).trans_lt (div_neg_of_pos_of_neg hinf1_pos hden1_print)
  · apply bivBern1Weight_pos (sub_pos.mp hinf1_pos) (sub_pos.mp hinf2_pos)
    · refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin P.N)))
      dsimp only [bivBern1LipX]; rw [hE, abs_one, mul_one]
      have h0 := abs_nonneg (P.subInterpCoeffX z 0)
      have hα0 : |α 0| = 3 / 4 := by dsimp only [α]; norm_num
      rw [hα0]
      linarith
    · refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin P.N)))
      dsimp only [bivBern1LipY]
      rw [hG, abs_zero, mul_zero, add_zero, TriangularPartition.subInterpCoeffY_def,
        triBern1CoeffY_def, triangleDet_eq]
      simp [P, hp00, hp01, hp02, exampleTriangle, mkPlanarTriangle_points, z]
      norm_num

/-- First-degree bivariate Bernstein IFS lifted to `WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ`. -/
noncomputable def bivBern1SkewMap {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (γ : ℝ) (n : Fin P.N)
    (w : WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ) :
    WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ :=
  let p := WithLp.ofLp w.toProd.1
  let v := bivBern1Map P z α n (p.1, p.2, w.toProd.2)
  WeightedSkewProd.ofProd (WithLp.toLp 1 (v.1, v.2.1), v.2.2)

lemma bivBern1SkewMap_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (γ : ℝ) (n : Fin P.N) : bivBern1SkewMap P z α γ n = fun w ↦
      let p := WithLp.ofLp w.toProd.1
      let v := bivBern1Map P z α n (p.1, p.2, w.toProd.2)
      WeightedSkewProd.ofProd (WithLp.toLp 1 (v.1, v.2.1), v.2.2) := by rfl

@[simp, grind =] lemma bivBern1SkewMap_apply {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (γ : ℝ) (n : Fin P.N)
    (w : WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ) : bivBern1SkewMap P z α γ n w =
      let p := WithLp.ofLp w.toProd.1
      let v := bivBern1Map P z α n (p.1, p.2, w.toProd.2)
      WeightedSkewProd.ofProd (WithLp.toLp 1 (v.1, v.2.1), v.2.2) := by rfl

/-- Explicit sub-unit contraction factor `i = \max_n i_n ∈ ℝ≥0` for Lemma 6.1. -/
noncomputable def bivBern1Factor {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : ℝ≥0 :=
  bivSkewFactor P α (bivBern1LipX P z α) (bivBern1LipY P z α) ε₃

lemma bivBern1Factor_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : bivBern1Factor P z α ε₃ =
      bivSkewFactor P α (bivBern1LipX P z α) (bivBern1LipY P z α) ε₃ := by rfl

@[simp, grind =] lemma coe_bivBern1Factor {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) :
    (bivBern1Factor P z α ε₃ : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (bivSkewBranchBound P α (bivBern1LipX P z α) (bivBern1LipY P z α) ε₃) := by rfl

/-- **Lemma 6.1** (`Paper.tex`, lines 566–597): For `|\alpha_n| < 1`
(`IsRBVerticallyContractive α`), `\varepsilon_3 > 0` below both planar column-sum margins, and
positive denominators, the first-degree bivariate Bernstein IFS is hyperbolic on
`WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ (bivBern1Weight P z α ε₃)` with explicit contraction
factor `bivBern1Factor P z α ε₃ < 1`. -/
theorem lemma_6_1_hyperbolic {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α : Fin P.N → ℝ} {ε₃ : ℝ} [Fact (0 < bivBern1Weight P z α ε₃)]
    (hα : IsRBVerticallyContractive α) (hε_pos : 0 < ε₃)
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipY P z α)) :
    IsHyperbolicIFSWith (bivBern1Factor P z α ε₃)
      (bivBern1SkewMap P z α (bivBern1Weight P z α ε₃)) := by
  let γ₁ := bivBern1Weight P z α ε₃
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
  refine bivSkew_isHyperbolicIFSWith P (fun k ↦ by dsimp only [bivBern1LipX]; positivity)
    (fun k ↦ by dsimp only [bivBern1LipY]; positivity) hα hε_pos hε1 hε2 hden1 hden2
    fun n u v ↦ ?_
  let x₁ := (WithLp.ofLp u.toProd.1).1; let y₁ := (WithLp.ofLp u.toProd.1).2; let z₁ := u.toProd.2
  let x₂ := (WithLp.ofLp v.toProd.1).1; let y₂ := (WithLp.ofLp v.toProd.1).2; let z₂ := v.toProd.2
  have hw : |(P.subInterpCoeffX z n * x₁ + P.subInterpCoeffY z n * y₁ + α n * z₁ +
        P.subInterpConst z n - α n * bivBern1PolyEval P z (x₁, y₁)) -
      (P.subInterpCoeffX z n * x₂ + P.subInterpCoeffY z n * y₂ + α n * z₂ +
        P.subInterpConst z n - α n * bivBern1PolyEval P z (x₂, y₂))| ≤
      bivBern1LipX P z α n * |x₁ - x₂| + bivBern1LipY P z α n * |y₁ - y₂| + |α n| * |z₁ - z₂| := by
    have hsub : (P.subInterpCoeffX z n * x₁ + P.subInterpCoeffY z n * y₁ + α n * z₁ +
          P.subInterpConst z n - α n * bivBern1PolyEval P z (x₁, y₁)) -
        (P.subInterpCoeffX z n * x₂ + P.subInterpCoeffY z n * y₂ + α n * z₂ +
          P.subInterpConst z n - α n * bivBern1PolyEval P z (x₂, y₂)) =
        (P.subInterpCoeffX z n - α n * triBern1CoeffX D zv) * (x₁ - x₂) +
          (P.subInterpCoeffY z n - α n * triBern1CoeffY D zv) * (y₁ - y₂) +
          α n * (z₁ - z₂) := by dsimp only [bivBern1PolyEval, zv]; ring
    rw [hsub]
    exact abs_three_term_bound ((abs_sub _ _).trans_eq (by simp [bivBern1LipX, abs_mul, zv]))
      ((abs_sub _ _).trans_eq (by simp [bivBern1LipY, abs_mul, zv]))
  have hstep := bivSkew_dist_step P (α := α) (ε₃ := ε₃) n
    (bivBern1Weight_pos hε1 hε2 hden1 hden2) hw
  rw [weightedSkewProd_L1_dist_eq, weightedSkewProd_L1_dist_eq]
  simpa only [bivBern1SkewMap_apply, bivBern1Map_apply, WeightedSkewProd.toProd_ofProd,
    WithLp.ofLp_toLp, x₁, y₁, z₁, x₂, y₂, z₂, γ₁, bivBern1Weight_def] using hstep

/-- Corollary of Lemma 6.1: `bivBern1SkewMap` satisfies `Dynamics.IsHyperbolicIFS`. -/
theorem lemma_6_1_isHyperbolicIFS {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α : Fin P.N → ℝ} {ε₃ : ℝ} [Fact (0 < bivBern1Weight P z α ε₃)]
    (hα : IsRBVerticallyContractive α) (hε_pos : 0 < ε₃)
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipY P z α)) :
    IsHyperbolicIFS (bivBern1SkewMap P z α (bivBern1Weight P z α ε₃)) :=
  (lemma_6_1_hyperbolic P z hα hε_pos hε1 hε2 hden1 hden2).isHyperbolicIFS

/-- Maximum `|x|`-coordinate among the three vertices of `D`. -/
noncomputable def triMaxAbsX (D : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ |(D.points j).1|)

lemma triMaxAbsX_def (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    triMaxAbsX D =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ |(D.points j).1|) := by rfl

/-- Maximum `|y|`-coordinate among the three vertices of `D`. -/
noncomputable def triMaxAbsY (D : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ |(D.points j).2|)

lemma triMaxAbsY_def (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    triMaxAbsY D =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ |(D.points j).2|) := by rfl

lemma triMaxAbsX_nonneg (D : Affine.Triangle ℝ (ℝ × ℝ)) : 0 ≤ triMaxAbsX D := by
  rw [triMaxAbsX_def]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun j : Fin 3 ↦ |(D.points j).1|) (Finset.mem_univ (0 : Fin 3)))

lemma triMaxAbsY_nonneg (D : Affine.Triangle ℝ (ℝ × ℝ)) : 0 ≤ triMaxAbsY D := by
  rw [triMaxAbsY_def]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun j : Fin 3 ↦ |(D.points j).2|) (Finset.mem_univ (0 : Fin 3)))

private lemma abs_barycentric_coord_sum_le {D : Affine.Triangle ℝ (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ closedTriangle D) (f : ℝ × ℝ → ℝ) :
    |∑ j : Fin 3, D.barycentricCoord p j * f (D.points j)| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ |f (D.points j)|) := by
  rw [mem_closedTriangle_iff] at hp
  calc _ ≤ ∑ j : Fin 3, |D.barycentricCoord p j * f (D.points j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, D.barycentricCoord p j * |f (D.points j)| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hp j)]
    _ ≤ ∑ j : Fin 3, D.barycentricCoord p j *
          Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ |f (D.points k)|) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k : Fin 3 ↦ |f (D.points k)|) (Finset.mem_univ j)) (hp j)
    _ = _ := by rw [← Finset.sum_mul, sum_barycentricCoord_triangle, one_mul]

/-- Uniform `|x| ≤ triMaxAbsX D` bound on `closedTriangle D`. -/
theorem abs_fst_le_triMaxAbsX {D : Affine.Triangle ℝ (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ closedTriangle D) : |p.1| ≤ triMaxAbsX D := by
  have h := congrArg Prod.fst (sum_barycentricCoord_smul_points D p)
  simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at h
  rw [← h]; exact abs_barycentric_coord_sum_le hp Prod.fst

/-- Uniform `|y| ≤ triMaxAbsY D` bound on `closedTriangle D`. -/
theorem abs_snd_le_triMaxAbsY {D : Affine.Triangle ℝ (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ closedTriangle D) : |p.2| ≤ triMaxAbsY D := by
  have h := congrArg Prod.snd (sum_barycentricCoord_smul_points D p)
  simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h
  rw [← h]; exact abs_barycentric_coord_sum_le hp Prod.snd

/-- Closed triangular prism `closedTriangle D × ℝ` inside
`WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ`. -/
def bivBern2Domain (D : Affine.Triangle ℝ (ℝ × ℝ)) (γ : ℝ) :
    Set (WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ) :=
  {w | WithLp.ofLp w.toProd.1 ∈ closedTriangle D}

lemma bivBern2Domain_def (D : Affine.Triangle ℝ (ℝ × ℝ)) (γ : ℝ) :
    bivBern2Domain D γ = {w | WithLp.ofLp w.toProd.1 ∈ closedTriangle D} := by rfl

@[simp, grind =] lemma mem_bivBern2Domain_iff (D : Affine.Triangle ℝ (ℝ × ℝ)) (γ : ℝ)
    (w : WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ) :
    w ∈ bivBern2Domain D γ ↔ WithLp.ofLp w.toProd.1 ∈ closedTriangle D := Iff.rfl

/-- `bivBern2Domain D γ` is closed in `WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ` when `0 < γ`. -/
theorem isClosed_bivBern2Domain (D : Affine.Triangle ℝ (ℝ × ℝ)) (γ : ℝ) [Fact (0 < γ)] :
    IsClosed (bivBern2Domain D γ) :=
  (isClosed_closedTriangle D).preimage
    ((WithLp.prod_lipschitzWith_ofLp 1 ℝ ℝ).continuous.comp
      (continuous_fst.comp WeightedSkewProd.lipschitzWith_toProd.continuous))

/-- Completeness of `bivBern2Domain D γ` when `0 < γ`. -/
instance completeSpace_bivBern2Domain (D : Affine.Triangle ℝ (ℝ × ℝ)) (γ : ℝ) [Fact (0 < γ)] :
    CompleteSpace (bivBern2Domain D γ) :=
  (isClosed_bivBern2Domain D γ).completeSpace_coe

/-- Nonemptiness of `bivBern2Domain D γ`. -/
lemma nonempty_bivBern2Domain (D : Affine.Triangle ℝ (ℝ × ℝ)) (γ : ℝ) :
    Nonempty (bivBern2Domain D γ) :=
  ⟨⟨WeightedSkewProd.ofProd (WithLp.toLp 1 (D.points 0), 0), points_mem_closedTriangle D 0⟩⟩

/-- Invariance of `closedTriangle D` under the planar component of `bivBern2Map`. -/
theorem bivBern2Map_mem_closedTriangle {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N)
    {v : ℝ × ℝ × ℝ} (hv : (v.1, v.2.1) ∈ closedTriangle D) :
    ((bivBern2Map P z α n v).1, (bivBern2Map P z α n v).2.1) ∈ closedTriangle D := by
  have hpt : ((bivBern2Map P z α n v).1, (bivBern2Map P z α n v).2.1) =
      P.subAffineEquiv n (v.1, v.2.1) := by
    rw [bivBern2Map_apply, P.subAffineEquiv_def, triangleAffineEquiv_apply_eq_matrix]
  rw [hpt, ← P.iUnion_sub, Set.mem_iUnion]
  refine ⟨n, ?_⟩
  rw [← P.image_subAffineEquiv_closedTriangle n]
  exact Set.mem_image_of_mem _ hv

/-- Second-degree bivariate Bernstein IFS restricted to `bivBern2Domain D γ`. -/
noncomputable def bivBern2SkewMap {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (γ : ℝ) (n : Fin P.N)
    (w : bivBern2Domain D γ) : bivBern2Domain D γ :=
  let p := WithLp.ofLp w.1.toProd.1
  let v := bivBern2Map P z α n (p.1, p.2, w.1.toProd.2)
  ⟨WeightedSkewProd.ofProd (WithLp.toLp 1 (v.1, v.2.1), v.2.2),
    (mem_bivBern2Domain_iff D γ _).mpr
      (bivBern2Map_mem_closedTriangle P z α n (v := (p.1, p.2, w.1.toProd.2))
        ((mem_bivBern2Domain_iff D γ w.1).mp w.2))⟩

lemma bivBern2SkewMap_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (γ : ℝ) (n : Fin P.N) : bivBern2SkewMap P z α γ n =
      (fun w : bivBern2Domain D γ ↦
        let p := WithLp.ofLp w.1.toProd.1
        let v := bivBern2Map P z α n (p.1, p.2, w.1.toProd.2)
        (⟨WeightedSkewProd.ofProd (WithLp.toLp 1 (v.1, v.2.1), v.2.2),
          (mem_bivBern2Domain_iff D γ _).mpr
            (bivBern2Map_mem_closedTriangle P z α n (v := (p.1, p.2, w.1.toProd.2))
              ((mem_bivBern2Domain_iff D γ w.1).mp w.2))⟩ : bivBern2Domain D γ)) := by rfl

@[simp, grind =] lemma bivBern2SkewMap_apply {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (γ : ℝ) (n : Fin P.N)
    (w : bivBern2Domain D γ) : (bivBern2SkewMap P z α γ n w).1 =
      let p := WithLp.ofLp w.1.toProd.1
      let v := bivBern2Map P z α n (p.1, p.2, w.1.toProd.2)
      WeightedSkewProd.ofProd (WithLp.toLp 1 (v.1, v.2.1), v.2.2) := by
  rw [bivBern2SkewMap_def]

/-- Branchwise `x`-Lipschitz bound on `closedTriangle D` for the degree-2 IFS. -/
noncomputable def bivBern2LipX {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) : ℝ :=
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
  let mw : Fin 3 → ℝ := triMidpointWeights D (P.piecewiseAffine z)
  |P.subInterpCoeffX z n| + |α n| *
    (|triBern2CoeffX D zv mw| + 2 * |triBern2CoeffXX D zv mw| * triMaxAbsX D +
      |triBern2CoeffXY D zv mw| * triMaxAbsY D)

/-- Branchwise `y`-Lipschitz bound on `closedTriangle D` for the degree-2 IFS. -/
noncomputable def bivBern2LipY {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (n : Fin P.N) : ℝ :=
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
  let mw : Fin 3 → ℝ := triMidpointWeights D (P.piecewiseAffine z)
  |P.subInterpCoeffY z n| + |α n| *
    (|triBern2CoeffY D zv mw| + 2 * |triBern2CoeffYY D zv mw| * triMaxAbsY D +
      |triBern2CoeffXY D zv mw| * triMaxAbsX D)

/-- Vertical metric weight `\gamma_2` for the second-degree bivariate Bernstein IFS on
`closedTriangle D × ℝ` (Lemma 6.2, `Paper.tex`, lines 604–605). -/
noncomputable def bivBern2Weight {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : ℝ :=
  bivSkewWeight P (bivBern2LipX P z α) (bivBern2LipY P z α) ε₃

lemma bivBern2Weight_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : bivBern2Weight P z α ε₃ =
      bivSkewWeight P (bivBern2LipX P z α) (bivBern2LipY P z α) ε₃ := by rfl

/-- Positivity of `bivBern2Weight P z α ε₃`. -/
theorem bivBern2Weight_pos {D : Affine.Triangle ℝ (ℝ × ℝ)} {P : TriangularPartition D}
    {z : (ℝ × ℝ) → ℝ} {α : Fin P.N → ℝ} {ε₃ : ℝ}
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipY P z α)) :
    0 < bivBern2Weight P z α ε₃ := bivSkewWeight_pos hε1 hε2 hden1 hden2

/-- `Fact` wrapper witnessing `0 < bivBern2Weight P z α ε₃`. -/
lemma fact_bivBern2Weight_pos {D : Affine.Triangle ℝ (ℝ × ℝ)} {P : TriangularPartition D}
    {z : (ℝ × ℝ) → ℝ} {α : Fin P.N → ℝ} {ε₃ : ℝ}
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipY P z α)) :
    Fact (0 < bivBern2Weight P z α ε₃) := ⟨bivBern2Weight_pos hε1 hε2 hden1 hden2⟩

/-- Explicit sub-unit contraction factor `l = \max_n l_n ∈ ℝ≥0` for Lemma 6.2. -/
noncomputable def bivBern2Factor {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : ℝ≥0 :=
  bivSkewFactor P α (bivBern2LipX P z α) (bivBern2LipY P z α) ε₃

lemma bivBern2Factor_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) : bivBern2Factor P z α ε₃ =
      bivSkewFactor P α (bivBern2LipX P z α) (bivBern2LipY P z α) ε₃ := by rfl

@[simp, grind =] lemma coe_bivBern2Factor {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (ε₃ : ℝ) :
    (bivBern2Factor P z α ε₃ : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (bivSkewBranchBound P α (bivBern2LipX P z α) (bivBern2LipY P z α) ε₃) := by rfl

private lemma abs_sub_quad_coeff_le {f α Pc Kc Oc s₁ s₂ t S T : ℝ}
    (hs₁ : |s₁| ≤ S) (hs₂ : |s₂| ≤ S) (ht : |t| ≤ T) :
    |f - α * Pc - α * Kc * (s₁ + s₂) - α * Oc * t| ≤
      |f| + |α| * (|Pc| + 2 * |Kc| * S + |Oc| * T) := by
  have hsum : |s₁ + s₂| ≤ 2 * S := (abs_add_le _ _).trans (by linarith [add_le_add hs₁ hs₂])
  have h1 : |f - α * Pc - α * Kc * (s₁ + s₂) - α * Oc * t| ≤
      |f| + |α * Pc| + |α * Kc * (s₁ + s₂)| + |α * Oc * t| := by
    calc |f - α * Pc - α * Kc * (s₁ + s₂) - α * Oc * t|
        ≤ |f - α * Pc - α * Kc * (s₁ + s₂)| + |α * Oc * t| := abs_sub _ _
      _ ≤ |f - α * Pc| + |α * Kc * (s₁ + s₂)| + |α * Oc * t| :=
            add_le_add_left (abs_sub _ _) _
      _ ≤ |f| + |α * Pc| + |α * Kc * (s₁ + s₂)| + |α * Oc * t| :=
            add_le_add_left (add_le_add_left (abs_sub _ _) _) _
  have h2 : |α| * |Kc| * |s₁ + s₂| ≤ |α| * |Kc| * (2 * S) :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg (abs_nonneg α) (abs_nonneg Kc))
  have h3 : |α| * |Oc| * |t| ≤ |α| * |Oc| * T :=
    mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg α) (abs_nonneg Oc))
  calc |f - α * Pc - α * Kc * (s₁ + s₂) - α * Oc * t|
      ≤ |f| + |α * Pc| + |α * Kc * (s₁ + s₂)| + |α * Oc * t| := h1
    _ = |f| + |α| * |Pc| + |α| * |Kc| * |s₁ + s₂| + |α| * |Oc| * |t| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    _ ≤ |f| + |α| * |Pc| + |α| * |Kc| * (2 * S) + |α| * |Oc| * T := by linarith
    _ = |f| + |α| * (|Pc| + 2 * |Kc| * S + |Oc| * T) := by ring

/-- **Lemma 6.2** (`Paper.tex`, lines 599–629): For `|\alpha_n| < 1`
(`IsRBVerticallyContractive α`), `\varepsilon_3 > 0` below both planar column-sum margins, and
positive denominators, the second-degree bivariate Bernstein IFS restricted to
`bivBern2Domain D (bivBern2Weight P z α ε₃)` is hyperbolic with explicit contraction factor
`bivBern2Factor P z α ε₃ < 1`. -/
theorem lemma_6_2_hyperbolic {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α : Fin P.N → ℝ} {ε₃ : ℝ} [Fact (0 < bivBern2Weight P z α ε₃)]
    (hα : IsRBVerticallyContractive α) (hε_pos : 0 < ε₃)
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipY P z α)) :
    IsHyperbolicIFSWith (bivBern2Factor P z α ε₃)
      (bivBern2SkewMap P z α (bivBern2Weight P z α ε₃)) := by
  let γ₂ := bivBern2Weight P z α ε₃
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (D.points j)
  let mw : Fin 3 → ℝ := triMidpointWeights D (P.piecewiseAffine z)
  let Kc := triBern2CoeffXX D zv mw; let Mc := triBern2CoeffYY D zv mw
  let Oc := triBern2CoeffXY D zv mw; let Pc := triBern2CoeffX D zv mw
  let Tc := triBern2CoeffY D zv mw; let Uc := triBern2Const D zv mw
  have hx_nn := triMaxAbsX_nonneg D; have hy_nn := triMaxAbsY_nonneg D
  refine bivSkew_isHyperbolicIFSWith P (fun k ↦ by dsimp only [bivBern2LipX]; positivity)
    (fun k ↦ by dsimp only [bivBern2LipY]; positivity) hα hε_pos hε1 hε2 hden1 hden2
    fun n u v ↦ ?_
  let p₁ := WithLp.ofLp u.1.toProd.1; let p₂ := WithLp.ofLp v.1.toProd.1
  let x₁ := p₁.1; let y₁ := p₁.2; let z₁ := u.1.toProd.2
  let x₂ := p₂.1; let y₂ := p₂.2; let z₂ := v.1.toProd.2
  have hw : |(P.subInterpCoeffX z n * x₁ + P.subInterpCoeffY z n * y₁ + α n * z₁ +
        P.subInterpConst z n - α n * bivBern2QuadEval P z (x₁, y₁)) -
      (P.subInterpCoeffX z n * x₂ + P.subInterpCoeffY z n * y₂ + α n * z₂ +
        P.subInterpConst z n - α n * bivBern2QuadEval P z (x₂, y₂))| ≤
      bivBern2LipX P z α n * |x₁ - x₂| + bivBern2LipY P z α n * |y₁ - y₂| + |α n| * |z₁ - z₂| := by
    have hsub : (P.subInterpCoeffX z n * x₁ + P.subInterpCoeffY z n * y₁ + α n * z₁ +
          P.subInterpConst z n - α n * bivBern2QuadEval P z (x₁, y₁)) -
        (P.subInterpCoeffX z n * x₂ + P.subInterpCoeffY z n * y₂ + α n * z₂ +
          P.subInterpConst z n - α n * bivBern2QuadEval P z (x₂, y₂)) =
        (P.subInterpCoeffX z n - α n * Pc - α n * Kc * (x₁ + x₂) - α n * Oc * y₁) * (x₁ - x₂) +
          (P.subInterpCoeffY z n - α n * Tc - α n * Mc * (y₁ + y₂) - α n * Oc * x₂) * (y₁ - y₂) +
          α n * (z₁ - z₂) := by dsimp only [bivBern2QuadEval, Kc, Mc, Oc, Pc, Tc, Uc, zv, mw]; ring
    rw [hsub]
    exact abs_three_term_bound
      (abs_sub_quad_coeff_le (abs_fst_le_triMaxAbsX u.2) (abs_fst_le_triMaxAbsX v.2)
        (abs_snd_le_triMaxAbsY u.2))
      (abs_sub_quad_coeff_le (abs_snd_le_triMaxAbsY u.2) (abs_snd_le_triMaxAbsY v.2)
        (abs_fst_le_triMaxAbsX v.2))
  have hstep := bivSkew_dist_step P (α := α) (ε₃ := ε₃) n
    (bivBern2Weight_pos hε1 hε2 hden1 hden2) hw
  rw [Subtype.dist_eq, weightedSkewProd_L1_dist_eq, Subtype.dist_eq, weightedSkewProd_L1_dist_eq]
  simpa only [bivBern2SkewMap_apply, bivBern2Map_apply, WeightedSkewProd.toProd_ofProd,
    WithLp.ofLp_toLp, x₁, y₁, z₁, x₂, y₂, z₂, p₁, p₂, γ₂, bivBern2Weight_def] using hstep

/-- Corollary of Lemma 6.2: `bivBern2SkewMap` satisfies `Dynamics.IsHyperbolicIFS` on
`bivBern2Domain D (bivBern2Weight P z α ε₃)`. -/
theorem lemma_6_2_isHyperbolicIFS {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α : Fin P.N → ℝ} {ε₃ : ℝ} [Fact (0 < bivBern2Weight P z α ε₃)]
    (hα : IsRBVerticallyContractive α) (hε_pos : 0 < ε₃)
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipX P z α))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern2LipY P z α)) :
    IsHyperbolicIFS (bivBern2SkewMap P z α (bivBern2Weight P z α ε₃)) :=
  (lemma_6_2_hyperbolic P z hα hε_pos hε1 hε2 hden1 hden2).isHyperbolicIFS

/-! ### Part 4: Bivariate Bernstein FIF Existence, Continuity, Functional Equation & Attractor -/

private lemma continuous_triangleAffineEquiv (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    Continuous (triangleAffineEquiv D T : ℝ × ℝ → ℝ × ℝ) := by
  have heq : (triangleAffineEquiv D T : ℝ × ℝ → ℝ × ℝ) = fun u ↦
      (triAffineA11 D T * u.1 + triAffineA12 D T * u.2 + triAffineB1 D T,
       triAffineA21 D T * u.1 + triAffineA22 D T * u.2 + triAffineB2 D T) :=
    funext fun u ↦ triangleAffineEquiv_apply_eq_matrix D T u
  rw [heq]; fun_prop

private lemma mem_range_sub_points_of_mem_vertexSet {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) {p : ℝ × ℝ} (hp : p ∈ P.vertexSet) (n : Fin P.N)
    (hpn : p ∈ closedTriangle (P.sub n)) : p ∈ Set.range (P.sub n).points := by
  classical
  rw [TriangularPartition.vertexSet_def, Set.mem_iUnion] at hp; rcases hp with ⟨k, j, rfl⟩
  have hhull := P.inter_sub_subset_convexHull n k ⟨hpn, points_mem_closedTriangle (P.sub k) j⟩
  let I : Finset (Fin 3) :=
    Finset.univ.filter fun l : Fin 3 ↦ (P.sub k).points l ∈ Set.range (P.sub n).points
  have hset_eq : Set.range (P.sub n).points ∩ Set.range (P.sub k).points =
      ((I : Set (Fin 3)).image (P.sub k).points) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Finset.mem_coe, I,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx, l, hl⟩ ↦ ⟨l, hl ▸ hx, hl⟩, fun ⟨l, hx, hl⟩ ↦ ⟨hl ▸ hx, l, hl⟩⟩
  rw [hset_eq, ← Finset.coe_image, Finset.mem_convexHull] at hhull
  rcases hhull with ⟨w, _, hw_sum, hw_comb⟩
  have hinj : ∀ a ∈ I, ∀ b ∈ I, (P.sub k).points a = (P.sub k).points b → a = b :=
    fun a _ b _ h ↦ (P.sub k).independent.injective h
  let w' : Fin 3 → ℝ := fun l ↦ if l ∈ I then w ((P.sub k).points l) else 0
  have hw'_sum : ∑ l ∈ (Finset.univ : Finset (Fin 3)), w' l = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ I),
      Finset.sum_congr rfl fun l hl ↦ ite_eq_left_iff.mpr fun h ↦ absurd hl h,
      ← Finset.sum_image hinj]
    · exact hw_sum
    · intro l _ hl; exact ite_eq_right_iff.mpr fun h ↦ absurd h hl
  have hw'_aff : Finset.univ.affineCombination ℝ (P.sub k).points w' = (P.sub k).points j := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ (P.sub k).points w' hw'_sum,
      ← Finset.sum_subset (Finset.subset_univ I),
      Finset.sum_congr rfl (g := fun l ↦ w ((P.sub k).points l) • (P.sub k).points l) fun l hl ↦ by
        simp only [w', ite_eq_left_iff.mpr fun h ↦ absurd hl h],
      ← Finset.sum_image (f := fun y : ℝ × ℝ ↦ w y • y) hinj,
      ← Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    · exact hw_comb
    · intro l _ hl; simp only [w', ite_eq_right_iff.mpr fun h ↦ absurd h hl, zero_smul]
  have hbar := (P.sub k).barycentricCoord_affineCombination hw'_sum
  rw [hw'_aff, barycentricCoord_triangle_points] at hbar
  have hj_val : w' j = 1 := by simpa using (congrFun hbar j).symm
  have hjI : j ∈ I := by by_contra hj_not; simp [w', hj_not] at hj_val
  exact (Finset.mem_filter.mp hjI).2

/-- Read–Bajraktarević compatibility (`Dynamics.IsRBCompatible`) for the `m`-th degree (`m ≥ 1`)
bivariate Bernstein IFS with constant vertical scaling factor `\alpha_0` (`Paper.tex`,
Theorem 6.1). -/
theorem isRBCompatible_bivBernstein {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α₀ : ℝ) {m : ℕ} (hm : m ≠ 0) :
    IsRBCompatible (closedTriangle D) (fun n ↦ (P.subAffineEquiv n : ℝ × ℝ → ℝ × ℝ))
      (fun n ↦ ((P.subAffineEquiv n).symm : ℝ × ℝ → ℝ × ℝ)) P.vertexSet z (fun _ ↦ α₀)
      (bivBernsteinQ P z (fun _ ↦ α₀) m) := by
  have hL_cont : ∀ n : Fin P.N, Continuous (P.subAffineEquiv n : ℝ × ℝ → ℝ × ℝ) := fun n ↦ by
    rw [P.subAffineEquiv_def]; exact continuous_triangleAffineEquiv D (P.sub n)
  have hLinv_cont : ∀ n : Fin P.N, Continuous ((P.subAffineEquiv n).symm : ℝ × ℝ → ℝ × ℝ) :=
    fun n ↦ by
      rw [P.subAffineEquiv_def, triangleAffineEquiv_symm]
      exact continuous_triangleAffineEquiv (P.sub n) D
  rw [isRBCompatible_iff]
  refine ⟨nonempty_closedTriangle D, isCompact_closedTriangle D, ?_, ?_, ?_,
    fun n ↦ (hL_cont n).continuousOn, fun n ↦ (hLinv_cont n).continuousOn,
    fun n u _ ↦ (P.subAffineEquiv n).symm_apply_apply u, ?_, ?_, ?_⟩
  · intro p hp; rw [TriangularPartition.vertexSet_def, Set.mem_iUnion] at hp
    rcases hp with ⟨n, j, rfl⟩; rw [← P.iUnion_sub]
    exact Set.mem_iUnion.mpr ⟨n, points_mem_closedTriangle (P.sub n) j⟩
  · refine ⟨P.piecewiseAffine z, P.continuousOn_piecewiseAffine z, fun p hp ↦ ?_⟩
    rw [TriangularPartition.vertexSet_def, Set.mem_iUnion] at hp
    rcases hp with ⟨n, j, rfl⟩; exact P.piecewiseAffine_vertex z n j
  · simp_rw [P.image_subAffineEquiv_closedTriangle]; exact P.iUnion_sub
  · intro n; rw [bivBernsteinQ_def]
    refine ((P.continuousOn_piecewiseAffine z).comp (hL_cont n).continuousOn fun u hu ↦ ?_).sub
      (continuousOn_const.mul (continuous_triangleBernsteinApprox D m _).continuousOn)
    rw [← P.iUnion_sub]; refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [← P.image_subAffineEquiv_closedTriangle n]; exact Set.mem_image_of_mem _ hu
  · intro f _ n₁ n₂ x hx₁ hx₂; rw [P.image_subAffineEquiv_closedTriangle] at hx₁ hx₂
    simp only [rbBranch_apply, rbVerticalMap_apply, bivBernsteinQ_apply,
      AffineEquiv.apply_symm_apply, smul_eq_mul]
    rw [P.subAffineEquiv_symm_eq_on_inter ⟨hx₁, hx₂⟩]
  · intro f hf n p hp hp_sub; rw [P.image_subAffineEquiv_closedTriangle] at hp_sub
    rcases mem_range_sub_points_of_mem_vertexSet P hp n hp_sub with ⟨j, rfl⟩
    have hDj_mem : D.points j ∈ P.vertexSet := by
      rcases P.domain_point_mem_range_sub j with ⟨k, hk⟩
      rw [TriangularPartition.vertexSet_def, Set.mem_iUnion]
      exact ⟨k, hk⟩
    simp only [rbBranch_apply, rbVerticalMap_apply, bivBernsteinQ_apply,
      P.subAffineEquiv_symm_points, P.subAffineEquiv_points, hf _ hDj_mem,
      P.piecewiseAffine_vertex, triangleBernsteinApprox_points D hm,
      P.piecewiseAffine_domain_vertex, smul_eq_mul]
    ring

/-- Bivariate `m`-th degree Bernstein fractal interpolation function `f : ℝ × ℝ → ℝ` for `m ≥ 1`
and constant vertical scaling factor `\alpha_0` with `|\alpha_0| < 1` (Theorem 6.1). -/
noncomputable def bivBernsteinFIF {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) : (ℝ × ℝ) → ℝ :=
  (isRBCompatible_bivBernstein P z α₀ hm).fif (fun _ ↦ hα₀)

lemma bivBernsteinFIF_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) : bivBernsteinFIF P z hα₀ hm =
      (isRBCompatible_bivBernstein P z α₀ hm).fif (fun _ ↦ hα₀) := by rfl

/-- Continuity of `bivBernsteinFIF` on `closedTriangle D` (Theorem 6.1). -/
theorem continuousOn_bivBernsteinFIF {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) :
    ContinuousOn (bivBernsteinFIF P z hα₀ hm) (closedTriangle D) :=
  (isRBCompatible_bivBernstein P z α₀ hm).continuousOn_fif (fun _ ↦ hα₀)

/-- Interpolation at every mesh vertex `v ∈ P.vertexSet`: `f(v) = z(v)` (Theorem 6.1). -/
@[simp] theorem bivBernsteinFIF_vertex {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) {v : ℝ × ℝ}
    (hv : v ∈ P.vertexSet) : bivBernsteinFIF P z hα₀ hm v = z v :=
  (isRBCompatible_bivBernstein P z α₀ hm).fif_interp (fun _ ↦ hα₀) hv

/-- Domain functional equation `f(L_n(u)) = \alpha_0 f(u) + Q_n(u)` on `closedTriangle D`. -/
theorem bivBernsteinFIF_domainMap_eq {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) (n : Fin P.N)
    {u : ℝ × ℝ} (hu : u ∈ closedTriangle D) :
    bivBernsteinFIF P z hα₀ hm (P.subAffineEquiv n u) =
      α₀ * bivBernsteinFIF P z hα₀ hm u + bivBernsteinQ P z (fun _ ↦ α₀) m n u :=
  (isRBCompatible_bivBernstein P z α₀ hm).fif_domainMap_eq (fun _ ↦ hα₀) n hu

/-- Subtriangle recursive relation
`f(x, y) = \alpha_0 f(L_n^{-1}(x, y)) + h(x, y) - \alpha_0 B_m(h, L_n^{-1}(x, y))` for
`(x, y) ∈ closedTriangle (P.sub n)` (`\label{recursiveB}`, `Paper.tex`, line 638). -/
theorem bivBernsteinFIF_eq {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) (n : Fin P.N)
    {x : ℝ × ℝ} (hx : x ∈ closedTriangle (P.sub n)) :
    bivBernsteinFIF P z hα₀ hm x =
      α₀ * bivBernsteinFIF P z hα₀ hm ((P.subAffineEquiv n).symm x) +
        P.piecewiseAffine z x -
        α₀ * triangleBernsteinApprox D m (P.piecewiseAffine z) ((P.subAffineEquiv n).symm x) := by
  have hx_im : x ∈ (fun k ↦ (P.subAffineEquiv k : ℝ × ℝ → ℝ × ℝ)) n '' closedTriangle D := by
    rw [P.image_subAffineEquiv_closedTriangle]; exact hx
  have heq := (isRBCompatible_bivBernstein P z α₀ hm).fif_eq_on_subdomain (fun _ ↦ hα₀) n hx_im
  rw [bivBernsteinFIF_def, heq, bivBernsteinQ_apply, AffineEquiv.apply_symm_apply, smul_eq_mul]
  ring

/-- Uniqueness of `bivBernsteinFIF` on `closedTriangle D` among functions continuous on
`closedTriangle D`, matching `z` on `P.vertexSet`, and satisfying the domain functional
equation (Theorem 6.1). -/
theorem eqOn_bivBernsteinFIF_of_functional_eq {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ}
    (hm : m ≠ 0) {φ : (ℝ × ℝ) → ℝ} (hφ : ContinuousOn φ (closedTriangle D))
    (hφ_vertex : ∀ v ∈ P.vertexSet, φ v = z v)
    (hfunc : ∀ (n : Fin P.N), ∀ u ∈ closedTriangle D,
      φ (P.subAffineEquiv n u) = α₀ * φ u + bivBernsteinQ P z (fun _ ↦ α₀) m n u) :
    EqOn φ (bivBernsteinFIF P z hα₀ hm) (closedTriangle D) :=
  (isRBCompatible_bivBernstein P z α₀ hm).eqOn_fif_of_functional_eq (fun _ ↦ hα₀) hφ
    hφ_vertex fun n u hu ↦ by simpa [smul_eq_mul] using hfunc n u hu

/-- Spatial graph `G_2 = {(x, y, f(x, y)) | (x, y) ∈ closedTriangle D} ⊆ ℝ × ℝ × ℝ` of
`bivBernsteinFIF` (Theorem 6.1). -/
noncomputable def bivBernsteinFIFGraph {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) : Set (ℝ × ℝ × ℝ) :=
  (isRBCompatible_bivBernstein P z α₀ hm).spatialFIFGraph (fun _ ↦ hα₀)

lemma bivBernsteinFIFGraph_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) :
    bivBernsteinFIFGraph P z hα₀ hm =
      (fun u : ℝ × ℝ ↦ (u.1, u.2, bivBernsteinFIF P z hα₀ hm u)) '' closedTriangle D := by rfl

@[simp, grind =] lemma mem_bivBernsteinFIFGraph_iff {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ}
    (hm : m ≠ 0) {v : ℝ × ℝ × ℝ} : v ∈ bivBernsteinFIFGraph P z hα₀ hm ↔
      ∃ u ∈ closedTriangle D, (u.1, u.2, bivBernsteinFIF P z hα₀ hm u) = v := mem_image _ _ _

/-- Compact spatial graph `bivBernsteinFIFGraph` bundled in `NonemptyCompacts (ℝ × ℝ × ℝ)`. -/
noncomputable def bivBernsteinGraphCompacts {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ}
    (hm : m ≠ 0) : TopologicalSpace.NonemptyCompacts (ℝ × ℝ × ℝ) :=
  (isRBCompatible_bivBernstein P z α₀ hm).spatialGraphCompacts (fun _ ↦ hα₀)

lemma bivBernsteinGraphCompacts_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) :
    bivBernsteinGraphCompacts P z hα₀ hm =
      (isRBCompatible_bivBernstein P z α₀ hm).spatialGraphCompacts (fun _ ↦ hα₀) := by rfl

@[simp, norm_cast, grind =] lemma coe_bivBernsteinGraphCompacts {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ} (hm : m ≠ 0) :
    (bivBernsteinGraphCompacts P z hα₀ hm : Set (ℝ × ℝ × ℝ)) =
      bivBernsteinFIFGraph P z hα₀ hm := by rfl

/-- **Theorem 6.1** (compact attractor form, `Paper.tex`, lines 631–641): Whenever
`bivBernsteinMap P z (fun _ ↦ α₀) m` is hyperbolic on `ℝ × ℝ × ℝ`, its unique compact attractor
coincides with `bivBernsteinGraphCompacts P z hα₀ hm`. -/
theorem bivBernsteinGraphCompacts_eq_attractor {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ}
    (hm : m ≠ 0) (hw : IsHyperbolicIFS (bivBernsteinMap P z (fun _ ↦ α₀) m)) :
    (hw.attractor : TopologicalSpace.NonemptyCompacts (ℝ × ℝ × ℝ)) =
      bivBernsteinGraphCompacts P z hα₀ hm :=
  (isRBCompatible_bivBernstein P z α₀ hm).attractor_spatialRBMap_eq (fun _ ↦ hα₀) hw

/-- **Theorem 6.1** (set-level spatial graph form, `Paper.tex`, lines 631–641): Whenever
`bivBernsteinMap P z (fun _ ↦ α₀) m` is hyperbolic on `ℝ × ℝ × ℝ`, its attractor set `G_2`
equals `{(x, y, f(x, y)) | (x, y) ∈ closedTriangle D}`. -/
theorem bivBernsteinFIFGraph_eq_attractor {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) {α₀ : ℝ} (hα₀ : |α₀| < 1) {m : ℕ}
    (hm : m ≠ 0) (hw : IsHyperbolicIFS (bivBernsteinMap P z (fun _ ↦ α₀) m)) :
    (hw.attractor : Set (ℝ × ℝ × ℝ)) = bivBernsteinFIFGraph P z hα₀ hm :=
  congrArg SetLike.coe (bivBernsteinGraphCompacts_eq_attractor P z hα₀ hm hw)

/-- Weighted skew-product version of Theorem 6.1: projecting the attractor of
`bivBern1SkewMap` in `WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ (bivBern1Weight P z (fun _ ↦ α₀) ε₃)`
to `ℝ × ℝ × ℝ` recovers the spatial graph of `bivBernsteinFIF P z hα₀ one_ne_zero`. -/
theorem bivBern1Attractor_toSpatial_eq_graph {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) {α₀ ε₃ : ℝ}
    [Fact (0 < bivBern1Weight P z (fun _ ↦ α₀) ε₃)]
    (hα₀ : |α₀| < 1) (hε_pos : 0 < ε₃)
    (hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P))
    (hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P))
    (hden1 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipX P z (fun _ ↦ α₀)))
    (hden2 : 0 < Finset.univ.sup' Finset.univ_nonempty (bivBern1LipY P z (fun _ ↦ α₀))) :
    (fun w : WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ (bivBern1Weight P z (fun _ ↦ α₀) ε₃) ↦
        ((WithLp.ofLp w.toProd.1).1, (WithLp.ofLp w.toProd.1).2, w.toProd.2)) ''
      (((lemma_6_1_isHyperbolicIFS P z (fun _ ↦ hα₀) hε_pos hε1 hε2 hden1 hden2).attractor :
        TopologicalSpace.NonemptyCompacts
          (WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ (bivBern1Weight P z (fun _ ↦ α₀) ε₃))) :
        Set (WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ (bivBern1Weight P z (fun _ ↦ α₀) ε₃))) =
      bivBernsteinFIFGraph P z hα₀ one_ne_zero := by
  let γ₁ := bivBern1Weight P z (fun _ ↦ α₀) ε₃
  let hw := lemma_6_1_isHyperbolicIFS P z (fun _ ↦ hα₀) hε_pos hε1 hε2 hden1 hden2
  have hinv :=
    (isRBCompatible_bivBernstein P z α₀ one_ne_zero).iUnion_spatialRBMap_spatialFIFGraph_eq
      (fun _ ↦ hα₀)
  change (⋃ n, spatialRBMap (fun k ↦ (P.subAffineEquiv k : ℝ × ℝ → ℝ × ℝ)) (fun _ ↦ α₀)
      (bivBernsteinQ P z (fun _ ↦ α₀) 1) n '' bivBernsteinFIFGraph P z hα₀ one_ne_zero) =
    bivBernsteinFIFGraph P z hα₀ one_ne_zero at hinv
  let toW : (ℝ × ℝ × ℝ) → WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ₁ :=
    fun v ↦ WeightedSkewProd.ofProd (WithLp.toLp 1 (v.1, v.2.1), v.2.2)
  have htoW_cont : Continuous toW := WeightedSkewProd.lipschitzWith_ofProd.continuous.comp
    (((WithLp.prod_lipschitzWith_toLp 1 ℝ ℝ).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  let K : TopologicalSpace.NonemptyCompacts (WeightedSkewProd (WithLp 1 (ℝ × ℝ)) ℝ γ₁) :=
    (bivBernsteinGraphCompacts P z hα₀ one_ne_zero).map toW htoW_cont
  have hK_attr : K = hw.attractor := by
    refine eq_attractor_of_iUnion_image_eq hw ?_
    ext w
    simp only [K, TopologicalSpace.NonemptyCompacts.coe_map, coe_bivBernsteinGraphCompacts,
      Set.mem_iUnion, Set.mem_image, bivBern1SkewMap_apply, toW, exists_exists_and_eq_and]
    constructor
    · rintro ⟨n, v, hv, rfl⟩
      have hv_tri : (v.1, v.2.1) ∈ closedTriangle D := by rcases hv with ⟨u, hu, rfl⟩; exact hu
      have hmem : bivBernsteinMap P z (fun _ ↦ α₀) 1 n v ∈
          bivBernsteinFIFGraph P z hα₀ one_ne_zero := by
        rw [← hinv, Set.mem_iUnion]
        exact ⟨n, Set.mem_image_of_mem _ hv⟩
      exact ⟨bivBernsteinMap P z (fun _ ↦ α₀) 1 n v, hmem,
        by rw [bivBernsteinMap_one_eq P z (fun _ ↦ α₀) n hv_tri]⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hinv, Set.mem_iUnion] at hx
      rcases hx with ⟨n, v, hv, rfl⟩
      have hv_tri : (v.1, v.2.1) ∈ closedTriangle D := by rcases hv with ⟨u, hu, rfl⟩; exact hu
      exact ⟨n, v, hv, by rw [← bivBernsteinMap_one_eq P z (fun _ ↦ α₀) n hv_tri]; rfl⟩
  rw [← hK_attr]; ext v; simp [K, toW]

/-! ### Part 5: Concrete Joint Non-Vacuity Witness -/

/-- Concrete joint non-vacuity witness on `exampleMidpointPartition` (`N = 4`) of the
nondegenerate planar triangle with vertices `(0, 0), (1, 0), (1 / 2, 1)`, vertical scaling factor
`\alpha_0 = 1/4`, margin `\varepsilon_3 = 1/8`, degree `m = 2`, and data `z(x, y) = x + 2y`:
simultaneously satisfies vertical contractivity, Lemma 6.1, Lemma 6.2, and Theorem 6.1 continuity
and mesh vertex interpolation. -/
theorem joint_nonvacuity_midpoint :
    let P := exampleMidpointPartition
    let z : (ℝ × ℝ) → ℝ := fun p ↦ p.1 + 2 * p.2
    let α₀ : ℝ := 1 / 4
    let ε₃ : ℝ := 1 / 8
    ∃ (hα₀ : |α₀| < 1)
      (_ : Fact (0 < bivBern1Weight P z (fun _ ↦ α₀) ε₃))
      (_ : Fact (0 < bivBern2Weight P z (fun _ ↦ α₀) ε₃)),
      IsHyperbolicIFSWith (bivBern1Factor P z (fun _ ↦ α₀) ε₃)
        (bivBern1SkewMap P z (fun _ ↦ α₀) (bivBern1Weight P z (fun _ ↦ α₀) ε₃)) ∧
      IsHyperbolicIFSWith (bivBern2Factor P z (fun _ ↦ α₀) ε₃)
        (bivBern2SkewMap P z (fun _ ↦ α₀) (bivBern2Weight P z (fun _ ↦ α₀) ε₃)) ∧
      ContinuousOn (bivBernsteinFIF P z hα₀ (by omega : (2 : ℕ) ≠ 0))
        (closedTriangle exampleTriangle) ∧
      (∀ v ∈ P.vertexSet, bivBernsteinFIF P z hα₀ (by omega : (2 : ℕ) ≠ 0) v = z v) := by
  intro P z α₀ ε₃
  obtain ⟨⟨_, hp01, hp02⟩, ⟨hp10, _, _⟩, _, _⟩ := exampleSub_points
  let zv : Fin 3 → ℝ := fun j ↦ P.piecewiseAffine z (exampleTriangle.points j)
  let mw : Fin 3 → ℝ := triMidpointWeights exampleTriangle (P.piecewiseAffine z)
  have hα₀ : |α₀| < 1 := by norm_num [α₀]
  have hα_abs : |α₀| = 1 / 4 := by norm_num [α₀]
  have hsup_pos :
      ∀ f : Fin P.N → ℝ, 0 < f 0 → 0 < Finset.univ.sup' Finset.univ_nonempty f :=
    fun f hf ↦ hf.trans_le (Finset.le_sup' f (Finset.mem_univ (0 : Fin P.N)))
  have hε1 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol1Margin P) := by
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]; intro n _; dsimp only [P, ε₃]
    linarith [(exampleMidpointPartition_margins n).1]
  have hε2 : ε₃ < Finset.univ.inf' Finset.univ_nonempty (triCol2Margin P) := by
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]; intro n _; dsimp only [P, ε₃]
    linarith [(exampleMidpointPartition_margins n).2]
  have hzv : zv = ![0, 1, 5 / 2] := by
    ext j; dsimp only [zv]; rw [P.piecewiseAffine_domain_vertex z j]
    fin_cases j
    · simp [exampleTriangle, mkPlanarTriangle_points, z]
    · simp [exampleTriangle, mkPlanarTriangle_points, z]
    · simp [exampleTriangle, mkPlanarTriangle_points, z]; norm_num
  have hE : triBern1CoeffX exampleTriangle zv = 1 := by
    rw [hzv, triBern1CoeffX_def, triangleDet_eq]
    simp [exampleTriangle, mkPlanarTriangle_points]
  have hG : triBern1CoeffY exampleTriangle zv = 2 := by
    rw [hzv, triBern1CoeffY_def, triangleDet_eq]
    simp [exampleTriangle, mkPlanarTriangle_points]
    norm_num
  have hmw : mw = ![1, 5 / 2, 7 / 2] := by
    ext j; dsimp only [mw]; rw [triMidpointWeights_def]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hp : (P.sub 0).points 2 = (1 / 2 : ℝ) •
          (exampleTriangle.points 0 + exampleTriangle.points 1) := by
        change (exampleMidpointPartition.sub 0).points 2 = (1 / 2 : ℝ) •
          (exampleTriangle.points 0 + exampleTriangle.points 1)
        rw [hp02]; simp [exampleTriangle, mkPlanarTriangle_points]
      rw [Matrix.cons_val_zero, ← hp, P.piecewiseAffine_vertex, hp]
      simp [exampleTriangle, mkPlanarTriangle_points, z]
    · have hp : (P.sub 0).points 1 = (1 / 2 : ℝ) •
          (exampleTriangle.points 0 + exampleTriangle.points 2) := by
        change (exampleMidpointPartition.sub 0).points 1 = (1 / 2 : ℝ) •
          (exampleTriangle.points 0 + exampleTriangle.points 2)
        rw [hp01]; simp [exampleTriangle, mkPlanarTriangle_points]; norm_num
      rw [Matrix.cons_val_one, ← hp, P.piecewiseAffine_vertex, hp]
      simp [exampleTriangle, mkPlanarTriangle_points, z]; norm_num
    · have hp : (P.sub 1).points 0 = (1 / 2 : ℝ) •
          (exampleTriangle.points 1 + exampleTriangle.points 2) := by
        change (exampleMidpointPartition.sub 1).points 0 = (1 / 2 : ℝ) •
          (exampleTriangle.points 1 + exampleTriangle.points 2)
        rw [hp10]; simp [exampleTriangle, mkPlanarTriangle_points]; norm_num
      rw [Matrix.cons_val_two, ← hp, P.piecewiseAffine_vertex, hp]
      simp [exampleTriangle, mkPlanarTriangle_points, z]; norm_num
  have hP2 : triBern2CoeffX exampleTriangle zv mw = 1 := by
    rw [hzv, hmw, triBern2CoeffX_def, triangleDet_eq]
    simp [exampleTriangle, mkPlanarTriangle_points]
  have hT2 : triBern2CoeffY exampleTriangle zv mw = 2 := by
    rw [hzv, hmw, triBern2CoeffY_def, triangleDet_eq]
    simp [exampleTriangle, mkPlanarTriangle_points]
    norm_num
  have hx_nn := triMaxAbsX_nonneg exampleTriangle
  have hy_nn := triMaxAbsY_nonneg exampleTriangle
  have hden1_1 := hsup_pos (bivBern1LipX P z (fun _ ↦ α₀))
    (by dsimp only [bivBern1LipX]; rw [hE, hα_abs]; positivity)
  have hden2_1 := hsup_pos (bivBern1LipY P z (fun _ ↦ α₀))
    (by dsimp only [bivBern1LipY]; rw [hG, hα_abs]; positivity)
  have hden1_2 := hsup_pos (bivBern2LipX P z (fun _ ↦ α₀))
    (by dsimp only [bivBern2LipX]; rw [hP2, hα_abs]; positivity)
  have hden2_2 := hsup_pos (bivBern2LipY P z (fun _ ↦ α₀))
    (by dsimp only [bivBern2LipY]; rw [hT2, hα_abs]; positivity)
  have hf1 := fact_bivBern1Weight_pos hε1 hε2 hden1_1 hden2_1
  have hf2 := fact_bivBern2Weight_pos hε1 hε2 hden1_2 hden2_2
  exact ⟨hα₀, hf1, hf2,
    lemma_6_1_hyperbolic P z (fun _ ↦ hα₀) (by norm_num [ε₃]) hε1 hε2 hden1_1 hden2_1,
    lemma_6_2_hyperbolic P z (fun _ ↦ hα₀) (by norm_num [ε₃]) hε1 hε2 hden1_2 hden2_2,
    continuousOn_bivBernsteinFIF P z hα₀ (by omega),
    fun v hv ↦ bivBernsteinFIF_vertex P z hα₀ (by omega) hv⟩

end Papers.arxiv_2402_05434
