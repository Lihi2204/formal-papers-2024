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

public import Papers.arxiv_2402_05434.BernsteinApproximation
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic

/-!
# Univariate Bernstein Fractal Interpolation Functions

Formalizes Section 3 of Aparna M. P. and P. Paramanathan, *"Bivariate Bernstein Fractal
Interpolation and Numerical Integration on Triangular Domains"* (`arXiv:2402.05434v1`) under
standard Lean axioms:

1. **General `m`-th degree Bernstein FIF iterated function system** (`Paper.tex`, Section 3):
   - Vertical perturbation `univBernsteinV`, vertical map `univBernsteinQ`, and skew-product IFS
     `univBernsteinMap`.
   - Endpoint join-up conditions `univBernsteinQ_endpoints` and
     `isFIFEndpointJoined_univBernsteinV`, together with the affine-subinterval
     representation `univBernsteinMap_eq_affine_sub`.

2. **First- and second-degree specializations and hyperbolicity** (`Paper.tex`, Sections 3.1–3.2):
   - Explicit degree-1 and degree-2 IFS maps `univBern1Map` and `univBern2Map`, proved equal to
     `univBernsteinMap` for `m = 1, 2` on `[p₀, p_M]` (`univBernsteinMap_one_eq`,
     `univBernsteinMap_two_eq`).
   - Weighted skew-product metrics with weights `univBern1Weight` and `univBern2Weight` and
     explicit sub-unit contraction factors proving hyperbolicity of the first-degree IFS on
     `WeightedSkewProd ℝ ℝ θ₁` (`lemma_3_1_hyperbolic`, Lemma 3.1) and of the second-degree IFS
     on the closed strip `[p₀, p_M] × ℝ` in `WeightedSkewProd ℝ ℝ θ₂` (`lemma_3_2_hyperbolic`,
     Lemma 3.2).

3. **Continuity, interpolation, functional equation, and attractor graph** (`Paper.tex`,
   Theorem 3.1):
   - Existence and continuity of the univariate Bernstein fractal interpolation function
     `univBernsteinFIF` (`continuousOn_univBernsteinFIF`), node interpolation
     `univBernsteinFIF_node`, the recursive functional equation `univBernsteinFIF_eq`,
     boundary-free uniqueness `eqOn_univBernsteinFIF_of_functional_eq`, attractor graph
     identification `univBernsteinFIFGraph_eq_attractor` (Theorem 3.1), and a concrete joint
     non-vacuity check `joint_nonvacuity_twoSubinterval`.

## Main declarations

- `Papers.arxiv_2402_05434.univBernsteinV`, `Papers.arxiv_2402_05434.univBernsteinQ`,
  `Papers.arxiv_2402_05434.univBernsteinMap`,
  `Papers.arxiv_2402_05434.univBernsteinQ_endpoints`,
  `Papers.arxiv_2402_05434.univBernsteinMap_eq_affine_sub`
- `Papers.arxiv_2402_05434.univBern1Map`, `Papers.arxiv_2402_05434.univBernsteinMap_one_eq`,
  `Papers.arxiv_2402_05434.univBern2Map`, `Papers.arxiv_2402_05434.univBernsteinMap_two_eq`
- `Papers.arxiv_2402_05434.univBern1Weight`, `Papers.arxiv_2402_05434.univBern1SkewMap`,
  `Papers.arxiv_2402_05434.lemma_3_1_hyperbolic`
- `Papers.arxiv_2402_05434.univBern2Weight`, `Papers.arxiv_2402_05434.univBern2Domain`,
  `Papers.arxiv_2402_05434.univBern2SkewMap`, `Papers.arxiv_2402_05434.lemma_3_2_hyperbolic`
- `Papers.arxiv_2402_05434.univBernsteinFIF`,
  `Papers.arxiv_2402_05434.continuousOn_univBernsteinFIF`,
  `Papers.arxiv_2402_05434.univBernsteinFIF_node`,
  `Papers.arxiv_2402_05434.univBernsteinFIF_eq`,
  `Papers.arxiv_2402_05434.eqOn_univBernsteinFIF_of_functional_eq`,
  `Papers.arxiv_2402_05434.univBernsteinFIFGraph_eq_attractor`,
  `Papers.arxiv_2402_05434.joint_nonvacuity_twoSubinterval`

## Source correspondence

- `Paper.tex` (`arXiv:2402.05434v1`, Section 3):
  - `\label{Qi}` (lines 217–219): `univBernsteinV`, `univBernsteinQ`
  - `\label{EndQi}` (lines 222–224): `univBernsteinQ_endpoints`,
    `isFIFEndpointJoined_univBernsteinV`
  - `\label{IFSbernGen}` (lines 230–236): `univBernsteinMap`, `univBernsteinMap_eq_affine_sub`
  - `\label{IFSB1matrix}` (lines 258–269): `univBern1Map`, `univBernsteinMap_one_eq`
  - `\label{IFSB2matrix}` (lines 281–293): `univBern2Map`, `univBernsteinMap_two_eq`
  - Lemma 3.1 (lines 297–315): `univBern1Weight`, `univBern1Weight_pos`, `univBern1SkewMap`,
    `univBern1Factor`, `lemma_3_1_hyperbolic`, `lemma_3_1_isHyperbolicIFS`
  - Lemma 3.2 (lines 318–338): `univBern2Weight`, `univBern2Weight_eq_printed`,
    `univBern2Weight_pos`, `univBern2Domain`, `univBern2SkewMap`, `univBern2Factor`,
    `lemma_3_2_hyperbolic`, `lemma_3_2_isHyperbolicIFS`
  - Theorem 3.1 & `\label{recursiveb1}` (lines 341–381): `univBernsteinFIF`,
    `continuous_univBernsteinFIF`, `continuousOn_univBernsteinFIF`, `univBernsteinFIF_node`,
    `univBernsteinFIF_fifSubMap_eq`, `univBernsteinFIF_eq`,
    `eqOn_univBernsteinFIF_of_functional_eq`, `univBernsteinFIFGraph`,
    `univBernsteinGraphCompacts`, `univBernsteinGraphCompacts_eq_attractor`,
    `univBernsteinFIFGraph_eq_attractor`, `weighted_univBernsteinFIFGraph_eq_attractor`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05434

open Set Finset Polynomial Dynamics PaperLib.Polynomial
open scoped NNReal

/-! ### Part 1: General `m`-th degree Bernstein FIF iterated function system -/

section GeneralBernsteinIFS

/-- Vertical perturbation term `V_i(t) = g(S_i(t)) - α_i B_m(g, t)` for the `m`-th degree
univariate Bernstein fractal interpolation system. -/
noncomputable def univBernsteinV {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) (t : ℝ) : ℝ :=
  piecewiseLinearInterp hp q (fifSubMap p i t) -
    α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t

lemma univBernsteinV_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) :
    univBernsteinV hp q α m i = fun t ↦
      piecewiseLinearInterp hp q (fifSubMap p i t) -
        α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t := by
  rfl

@[simp, grind =] lemma univBernsteinV_apply {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) (t : ℝ) :
    univBernsteinV hp q α m i t =
      piecewiseLinearInterp hp q (fifSubMap p i t) -
        α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t := by
  rfl

/-- Global continuity of `univBernsteinV hp q α m i` on `ℝ`. -/
@[fun_prop] theorem continuous_univBernsteinV {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) :
    Continuous (univBernsteinV hp q α m i) := by
  rw [univBernsteinV_def]
  have h1 : Continuous fun t : ℝ ↦ piecewiseLinearInterp hp q (fifSubMap p i t) :=
    (continuous_piecewiseLinearInterp hp q).comp (continuous_fifSubMap p i)
  have h2 : Continuous fun t : ℝ ↦
      intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t := by
    simp_rw [intervalBernsteinApprox_def]
    exact (bernsteinOperator m _).continuous.comp ((continuous_id.sub continuous_const).div_const _)
  exact h1.sub (continuous_const.mul h2)

/-- Continuity of `univBernsteinV hp q α m i` on `[p₀, p_M]`. -/
theorem continuousOn_univBernsteinV {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) :
    ContinuousOn (univBernsteinV hp q α m i) (Icc (p 0) (p (Fin.last M))) :=
  (continuous_univBernsteinV hp q α m i).continuousOn

/-- Vertical branch map `Q_i(t, z) = α_i z + V_i(t)`. -/
noncomputable def univBernsteinQ {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) (t z : ℝ) : ℝ :=
  α i * z + univBernsteinV hp q α m i t

lemma univBernsteinQ_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) :
    univBernsteinQ hp q α m i = fun t z ↦ α i * z + univBernsteinV hp q α m i t := by
  rfl

@[simp, grind =] lemma univBernsteinQ_apply {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) (t z : ℝ) :
    univBernsteinQ hp q α m i t z =
      α i * z + (piecewiseLinearInterp hp q (fifSubMap p i t) -
        α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t) := by
  rfl

/-- Endpoint join-up conditions `Q_i(p₀, q₀) = q_i` and `Q_i(p_M, q_M) = q_{i+1}` for `m ≥ 1`. -/
theorem univBernsteinQ_endpoints {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) {m : ℕ} (hm : m ≠ 0) (i : Fin M) :
    univBernsteinQ hp q α m i (p 0) (q 0) = q i.castSucc ∧
      univBernsteinQ hp q α m i (p (Fin.last M)) (q (Fin.last M)) = q i.succ := by
  have hp0M : p 0 < p (Fin.last M) := hp (Fin.lt_def.mpr (NeZero.pos M))
  refine ⟨?_, ?_⟩
  · simp only [univBernsteinQ_apply, fifSubMap_zero, piecewiseLinearInterp_node,
      intervalBernsteinApprox_left]
    ring
  · simp only [univBernsteinQ_apply, fifSubMap_last hp i, piecewiseLinearInterp_node,
      intervalBernsteinApprox_right hp0M hm]
    ring

/-- The perturbation family `univBernsteinV hp q α m` satisfies `Dynamics.IsFIFEndpointJoined`
whenever `m ≠ 0`. -/
theorem isFIFEndpointJoined_univBernsteinV {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) {m : ℕ} (hm : m ≠ 0) :
    IsFIFEndpointJoined p q α (univBernsteinV hp q α m) := by
  rw [isFIFEndpointJoined_iff]
  exact ⟨fun i ↦ (univBernsteinQ_endpoints hp q α hm i).1,
    fun i ↦ (univBernsteinQ_endpoints hp q α hm i).2⟩

/-- Planar iterated function system map `w_i(t, z) = (S_i(t), Q_i(t, z))`. -/
noncomputable def univBernsteinMap {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) (u : ℝ × ℝ) : ℝ × ℝ :=
  (fifSubMap p i u.1, univBernsteinQ hp q α m i u.1 u.2)

lemma univBernsteinMap_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M) :
    univBernsteinMap hp q α m i =
      fun u ↦ (fifSubMap p i u.1, univBernsteinQ hp q α m i u.1 u.2) := by
  rfl

@[simp, grind =] lemma univBernsteinMap_apply {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M)
    (u : ℝ × ℝ) :
    univBernsteinMap hp q α m i u =
      (fifSubMap p i u.1,
        α i * u.2 + (piecewiseLinearInterp hp q (fifSubMap p i u.1) -
          α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m
            (piecewiseLinearInterp hp q) u.1)) := by
  rfl

/-- Expanded affine-subinterval form of `univBernsteinMap` on `u.1 ∈ [p₀, p_M]`, matching
`\label{IFSbernGen}` in `Paper.tex`. -/
theorem univBernsteinMap_eq_affine_sub {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) (i : Fin M)
    {u : ℝ × ℝ} (hu : u.1 ∈ Icc (p 0) (p (Fin.last M))) :
    univBernsteinMap hp q α m i u =
      (fifScaleCoeff p i * u.1 + fifShiftCoeff p i,
        α i * u.2 + subAffineSlope p q i * u.1 + subAffineIntercept p q i -
          α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m
            (piecewiseLinearInterp hp q) u.1) := by
  rw [univBernsteinMap_apply, piecewiseLinearInterp_fifSubMap hp q i hu, fifSubMap_apply]
  exact Prod.ext rfl (by ring)

end GeneralBernsteinIFS

/-! ### Part 2: First-degree and second-degree IFS specializations -/

section DegreeOneAndTwoMaps

/-- First-degree Bernstein FIF map `wb1_i(t, z)`. -/
noncomputable def univBern1Map {M : ℕ} (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M)
    (u : ℝ × ℝ) : ℝ × ℝ :=
  (fifScaleCoeff p i * u.1 + fifShiftCoeff p i,
    α i * u.2 + subAffineSlope p q i * u.1 + subAffineIntercept p q i -
      α i * (bern1Slope (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)) * u.1 +
        bern1Intercept (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))))

lemma univBern1Map_def {M : ℕ} (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M) :
    univBern1Map p q α i = fun u ↦
      (fifScaleCoeff p i * u.1 + fifShiftCoeff p i,
        α i * u.2 + subAffineSlope p q i * u.1 + subAffineIntercept p q i -
          α i * (bern1Slope (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)) * u.1 +
            bern1Intercept (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)))) := by
  rfl

@[simp, grind =] lemma univBern1Map_apply {M : ℕ} (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ)
    (i : Fin M) (u : ℝ × ℝ) :
    univBern1Map p q α i u =
      (fifScaleCoeff p i * u.1 + fifShiftCoeff p i,
        α i * u.2 + subAffineSlope p q i * u.1 + subAffineIntercept p q i -
          α i * (bern1Slope (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)) * u.1 +
            bern1Intercept (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)))) := by
  rfl

/-- On `[p₀, p_M]`, `univBernsteinMap hp q α 1 i` coincides with `univBern1Map p q α i`. -/
theorem univBernsteinMap_one_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M) {u : ℝ × ℝ}
    (hu : u.1 ∈ Icc (p 0) (p (Fin.last M))) :
    univBernsteinMap hp q α 1 i u = univBern1Map p q α i u := by
  have hp0M : p 0 < p (Fin.last M) := hp (Fin.lt_def.mpr (NeZero.pos M))
  rw [univBernsteinMap_eq_affine_sub hp q α 1 i hu,
    intervalBernsteinApprox_one_eq hp0M (piecewiseLinearInterp hp q) u.1]
  simp only [piecewiseLinearInterp_node, univBern1Map_apply]

/-- Second-degree Bernstein FIF map `wb2_i(t, z)`. -/
noncomputable def univBern2Map {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M) (u : ℝ × ℝ) : ℝ × ℝ :=
  let a := p 0
  let b := p (Fin.last M)
  let qa := q 0
  let qb := q (Fin.last M)
  let gm := piecewiseLinearInterp hp q ((a + b) / 2)
  (fifScaleCoeff p i * u.1 + fifShiftCoeff p i,
    α i * u.2 + subAffineSlope p q i * u.1 + subAffineIntercept p q i -
      α i * (bern2QuadCoeff a b qa qb gm * u.1 ^ 2 +
        bern2LinCoeff a b qa qb gm * u.1 +
        bern2ConstCoeff a b qa qb gm))

lemma univBern2Map_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M) :
    univBern2Map hp q α i = fun u ↦
      let a := p 0
      let b := p (Fin.last M)
      let qa := q 0
      let qb := q (Fin.last M)
      let gm := piecewiseLinearInterp hp q ((a + b) / 2)
      (fifScaleCoeff p i * u.1 + fifShiftCoeff p i,
        α i * u.2 + subAffineSlope p q i * u.1 + subAffineIntercept p q i -
          α i * (bern2QuadCoeff a b qa qb gm * u.1 ^ 2 +
            bern2LinCoeff a b qa qb gm * u.1 +
            bern2ConstCoeff a b qa qb gm)) := by
  rfl

@[simp, grind =] lemma univBern2Map_apply {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M) (u : ℝ × ℝ) :
    univBern2Map hp q α i u =
      (fifScaleCoeff p i * u.1 + fifShiftCoeff p i,
        α i * u.2 + subAffineSlope p q i * u.1 + subAffineIntercept p q i -
          α i * (bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
              (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2)) * u.1 ^ 2 +
            bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
              (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2)) * u.1 +
            bern2ConstCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
              (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2)))) := by
  rfl

/-- On `[p₀, p_M]`, `univBernsteinMap hp q α 2 i` coincides with `univBern2Map hp q α i`. -/
theorem univBernsteinMap_two_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M) {u : ℝ × ℝ}
    (hu : u.1 ∈ Icc (p 0) (p (Fin.last M))) :
    univBernsteinMap hp q α 2 i u = univBern2Map hp q α i u := by
  have hp0M : p 0 < p (Fin.last M) := hp (Fin.lt_def.mpr (NeZero.pos M))
  rw [univBernsteinMap_eq_affine_sub hp q α 2 i hu,
    intervalBernsteinApprox_two_eq hp0M (piecewiseLinearInterp hp q) u.1]
  simp only [piecewiseLinearInterp_node, univBern2Map_apply]

end DegreeOneAndTwoMaps

/-! ### Part 3: Hyperbolicity of degree-1 and degree-2 Bernstein IFS (Lemmas 3.1 and 3.2) -/

section HyperbolicityLemmas

/-- Metric weight `θ₁` for the first-degree Bernstein FIF iterated function system (Lemma 3.1). -/
noncomputable def univBern1Weight {M : ℕ} [NeZero M] (p q : Fin (M + 1) → ℝ)
    (α : Fin M → ℝ) (ε₁ : ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|) - ε₁) /
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)

lemma univBern1Weight_def {M : ℕ} [NeZero M] (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₁ : ℝ) :
    univBern1Weight p q α ε₁ =
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|) - ε₁) /
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦
          |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|) := by
  rfl

@[simp, grind =] lemma univBern1Weight_apply {M : ℕ} [NeZero M] (p q : Fin (M + 1) → ℝ)
    (α : Fin M → ℝ) (ε₁ : ℝ) :
    univBern1Weight p q α ε₁ =
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|) - ε₁) /
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦
          |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|) := by
  rfl

/-- Positivity of `univBern1Weight p q α ε₁` when `ε₁ < min_i (1 - |a_i|)` and the denominator is
positive. -/
theorem univBern1Weight_pos {M : ℕ} [NeZero M] {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₁ : ℝ}
    (hε_lt : ε₁ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)) :
    0 < univBern1Weight p q α ε₁ :=
  div_pos (sub_pos.mpr hε_lt) hden_pos

/-- `Fact` wrapper witnessing `0 < univBern1Weight p q α ε₁`. -/
lemma fact_univBern1Weight_pos {M : ℕ} [NeZero M] {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₁ : ℝ}
    (hε_lt : ε₁ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)) :
    Fact (0 < univBern1Weight p q α ε₁) :=
  ⟨univBern1Weight_pos hε_lt hden_pos⟩

/-- First-degree Bernstein IFS lifted to `Dynamics.WeightedSkewProd ℝ ℝ θ`. -/
noncomputable def univBern1SkewMap {M : ℕ} (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (θ : ℝ)
    (i : Fin M) (u : WeightedSkewProd ℝ ℝ θ) : WeightedSkewProd ℝ ℝ θ :=
  WeightedSkewProd.ofProd (univBern1Map p q α i u.toProd)

lemma univBern1SkewMap_def {M : ℕ} (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (θ : ℝ) (i : Fin M) :
    univBern1SkewMap p q α θ i =
      fun u ↦ WeightedSkewProd.ofProd (univBern1Map p q α i u.toProd) := by
  rfl

@[simp, grind =] lemma univBern1SkewMap_apply {M : ℕ} (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ)
    (θ : ℝ) (i : Fin M) (u : WeightedSkewProd ℝ ℝ θ) :
    univBern1SkewMap p q α θ i u = WeightedSkewProd.ofProd (univBern1Map p q α i u.toProd) := by
  rfl

/-- Explicit contraction factor `r = max_i max(|a_i| + θ₁ K_{1,i}, |α_i|) ∈ ℝ≥0` for Lemma 3.1. -/
noncomputable def univBern1Factor {M : ℕ} [NeZero M] (p q : Fin (M + 1) → ℝ)
    (α : Fin M → ℝ) (ε₁ : ℝ) : ℝ≥0 :=
  let f : Fin M → ℝ := fun i ↦
    skewContractionFactor |fifScaleCoeff p i| (α i) (univBern1Weight p q α ε₁)
      (|subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)
  ⟨Finset.univ.sup' Finset.univ_nonempty f,
    (skewContractionFactor_nonneg _ _ _ _).trans
      (Finset.le_sup' f (Finset.mem_univ (0 : Fin M)))⟩

lemma univBern1Factor_def {M : ℕ} [NeZero M] (p q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₁ : ℝ) :
    univBern1Factor p q α ε₁ =
      let f : Fin M → ℝ := fun i ↦
        skewContractionFactor |fifScaleCoeff p i| (α i) (univBern1Weight p q α ε₁)
          (|subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)
      ⟨Finset.univ.sup' Finset.univ_nonempty f,
        (skewContractionFactor_nonneg _ _ _ _).trans
          (Finset.le_sup' f (Finset.mem_univ (0 : Fin M)))⟩ := by
  rfl

@[simp, grind =] lemma coe_univBern1Factor {M : ℕ} [NeZero M] (p q : Fin (M + 1) → ℝ)
    (α : Fin M → ℝ) (ε₁ : ℝ) :
    (univBern1Factor p q α ε₁ : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin M ↦
        skewContractionFactor |fifScaleCoeff p i| (α i) (univBern1Weight p q α ε₁)
          (|subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|) := by
  rfl

/-- **Lemma 3.1** (`Paper.tex`, lines 297–315): For `0 ≤ α_i < 1`, `ε₁ > 0` with
`ε₁ < min_i (1 - |a_i|)`, and positive denominator, the first-degree Bernstein IFS is hyperbolic on
`WeightedSkewProd ℝ ℝ (univBern1Weight p q α ε₁)` with explicit contraction factor
`univBern1Factor p q α ε₁ < 1`. -/
theorem lemma_3_1_hyperbolic {M : ℕ} [NeZero M] {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₁ : ℝ}
    (hα0 : ∀ i : Fin M, 0 ≤ α i) (hα1 : ∀ i : Fin M, α i < 1)
    (hε_pos : 0 < ε₁)
    (hε_lt : ε₁ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)) :
    have : Fact (0 < univBern1Weight p q α ε₁) := ⟨univBern1Weight_pos hε_lt hden_pos⟩
    IsHyperbolicIFSWith (univBern1Factor p q α ε₁)
      (univBern1SkewMap p q α (univBern1Weight p q α ε₁)) := by
  have : Fact (0 < univBern1Weight p q α ε₁) := ⟨univBern1Weight_pos hε_lt hden_pos⟩
  let θ₁ := univBern1Weight p q α ε₁
  let s := (q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)
  let K : Fin M → ℝ := fun i ↦ |subAffineSlope p q i| + |α i| * |s|
  have hθ₁_pos : 0 < θ₁ := univBern1Weight_pos hε_lt hden_pos
  have hbranch_lt : ∀ i : Fin M,
      skewContractionFactor |fifScaleCoeff p i| (α i) θ₁ (K i) < 1 := by
    intro i
    rw [skewContractionFactor_lt_one_iff]
    refine ⟨?_, ?_⟩
    · have hK_le : K i ≤ Finset.univ.sup' Finset.univ_nonempty K :=
        Finset.le_sup' K (Finset.mem_univ i)
      have hθK : θ₁ * K i ≤
          Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) - ε₁ := by
        calc θ₁ * K i ≤ θ₁ * Finset.univ.sup' Finset.univ_nonempty K :=
              mul_le_mul_of_nonneg_left hK_le hθ₁_pos.le
          _ = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) -
                ε₁ := div_mul_cancel₀ _ hden_pos.ne'
      have hinf_le :
          Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) ≤
            1 - |fifScaleCoeff p i| :=
        Finset.inf'_le (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) (Finset.mem_univ i)
      linarith
    · rw [abs_of_nonneg (hα0 i)]
      exact hα1 i
  rw [isHyperbolicIFSWith_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, coe_univBern1Factor, NNReal.coe_one]
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hbranch_lt i
  · let L : ℝ → ℝ := fun x ↦ fifScaleCoeff p i * x + fifShiftCoeff p i
    let Q : ℝ → ℝ := fun x ↦ subAffineSlope p q i * x + subAffineIntercept p q i -
      α i * (bern1Slope (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)) * x +
        bern1Intercept (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)))
    have hL : ∀ x₁ x₂ : ℝ, dist (L x₁) (L x₂) ≤ |fifScaleCoeff p i| * dist x₁ x₂ := by
      intro x₁ x₂
      simp only [L, Real.dist_eq]
      have hsub : fifScaleCoeff p i * x₁ + fifShiftCoeff p i -
          (fifScaleCoeff p i * x₂ + fifShiftCoeff p i) = fifScaleCoeff p i * (x₁ - x₂) := by ring
      rw [hsub, abs_mul]
    have hQ : ∀ x₁ x₂ : ℝ, dist (Q x₁) (Q x₂) ≤ K i * dist x₁ x₂ := by
      intro x₁ x₂
      simp only [Q, K, s, bern1Slope_apply, bern1Intercept_apply, Real.dist_eq]
      have hsub : subAffineSlope p q i * x₁ + subAffineIntercept p q i -
            α i * ((q (Fin.last M) - q 0) / (p (Fin.last M) - p 0) * x₁ +
              (p (Fin.last M) * q 0 - p 0 * q (Fin.last M)) / (p (Fin.last M) - p 0)) -
          (subAffineSlope p q i * x₂ + subAffineIntercept p q i -
            α i * ((q (Fin.last M) - q 0) / (p (Fin.last M) - p 0) * x₂ +
              (p (Fin.last M) * q 0 - p 0 * q (Fin.last M)) / (p (Fin.last M) - p 0))) =
          (subAffineSlope p q i -
            α i * ((q (Fin.last M) - q 0) / (p (Fin.last M) - p 0))) * (x₁ - x₂) := by ring
      rw [hsub, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |subAffineSlope p q i - α i * ((q (Fin.last M) - q 0) / (p (Fin.last M) - p 0))|
          ≤ |subAffineSlope p q i| + |α i * ((q (Fin.last M) - q 0) / (p (Fin.last M) - p 0))| :=
            abs_sub _ _
        _ = |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)| :=
            by rw [abs_mul]
    have hlip := WeightedSkewProd.lipschitzWith_skewMap (θ := θ₁) (α := α i) hL hQ
    have hmap_eq : univBern1SkewMap p q α θ₁ i =
        fun u : WeightedSkewProd ℝ ℝ θ₁ ↦ WeightedSkewProd.ofProd (L u.toProd.1, α i • u.toProd.2 +
          Q u.toProd.1) := by
      ext u
      · simp [L]
      · simp only [univBern1SkewMap_apply, WeightedSkewProd.toProd_ofProd, univBern1Map_apply,
          Q, smul_eq_mul]
        ring
    rw [hmap_eq]
    refine hlip.weaken (NNReal.coe_le_coe.mp ?_)
    change skewContractionFactor |fifScaleCoeff p i| (α i) θ₁ (K i) ≤
      (univBern1Factor p q α ε₁ : ℝ)
    rw [coe_univBern1Factor]
    exact Finset.le_sup' (fun j : Fin M ↦
      skewContractionFactor |fifScaleCoeff p j| (α j) θ₁ (K j)) (Finset.mem_univ i)

/-- Corollary of Lemma 3.1: `univBern1SkewMap` satisfies `Dynamics.IsHyperbolicIFS`. -/
theorem lemma_3_1_isHyperbolicIFS {M : ℕ} [NeZero M] {p q : Fin (M + 1) → ℝ} {α : Fin M → ℝ}
    {ε₁ : ℝ}
    (hα0 : ∀ i : Fin M, 0 ≤ α i) (hα1 : ∀ i : Fin M, α i < 1) (hε_pos : 0 < ε₁)
    (hε_lt : ε₁ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)) :
    have : Fact (0 < univBern1Weight p q α ε₁) := ⟨univBern1Weight_pos hε_lt hden_pos⟩
    IsHyperbolicIFS (univBern1SkewMap p q α (univBern1Weight p q α ε₁)) := by
  have : Fact (0 < univBern1Weight p q α ε₁) := ⟨univBern1Weight_pos hε_lt hden_pos⟩
  exact (lemma_3_1_hyperbolic hα0 hα1 hε_pos hε_lt hden_pos).isHyperbolicIFS

/-- Metric weight `θ₂` for the second-degree Bernstein FIF iterated function system on `[p₀, p_M]`,
using `max |p₀| |p_M|` so the bound holds for arbitrary node signs (Lemma 3.2). -/
noncomputable def univBern2Weight {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₂ : ℝ) : ℝ :=
  let a := p 0
  let b := p (Fin.last M)
  let gm := piecewiseLinearInterp hp q ((a + b) / 2)
  let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) gm
  let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) gm
  (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|) - ε₂) /
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦ |subAffineSlope p q i| + |α i| * |d| + 2 * |α i| * |c| * max |a| |b|)

lemma univBern2Weight_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₂ : ℝ) :
    univBern2Weight hp q α ε₂ =
      let a := p 0
      let b := p (Fin.last M)
      let gm := piecewiseLinearInterp hp q ((a + b) / 2)
      let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) gm
      let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) gm
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|) - ε₂) /
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin M ↦
            |subAffineSlope p q i| + |α i| * |d| + 2 * |α i| * |c| * max |a| |b|) := by
  rfl

@[simp, grind =] lemma univBern2Weight_apply {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₂ : ℝ) :
    univBern2Weight hp q α ε₂ =
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|) - ε₂) /
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin M ↦
            |subAffineSlope p q i| +
              |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
                (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
              2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
                (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
                max |p 0| |p (Fin.last M)|) := by
  rfl

/-- When `|p₀| ≤ |p_M|`, `univBern2Weight` coincides with the formula printed in Lemma 3.2 of
`Paper.tex`. -/
theorem univBern2Weight_eq_printed {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₂ : ℝ) (hmax : |p 0| ≤ |p (Fin.last M)|) :
    univBern2Weight hp q α ε₂ =
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|) - ε₂) /
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin M ↦
            |subAffineSlope p q i| +
              |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
                (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
              2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
                (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
                |p (Fin.last M)|) := by
  simp only [univBern2Weight_apply, max_eq_right hmax]

/-- Positivity of `univBern2Weight hp q α ε₂`. -/
theorem univBern2Weight_pos {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    {q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₂ : ℝ}
    (hε_lt : ε₂ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| +
          |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
          2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
            max |p 0| |p (Fin.last M)|)) :
    0 < univBern2Weight hp q α ε₂ :=
  div_pos (sub_pos.mpr hε_lt) hden_pos

/-- `Fact` wrapper witnessing `0 < univBern2Weight hp q α ε₂`. -/
lemma fact_univBern2Weight_pos {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    {q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₂ : ℝ}
    (hε_lt : ε₂ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| +
          |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
          2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
            max |p 0| |p (Fin.last M)|)) :
    Fact (0 < univBern2Weight hp q α ε₂) :=
  ⟨univBern2Weight_pos hp hε_lt hden_pos⟩

/-- Closed strip `[p₀, p_M] × ℝ` inside `Dynamics.WeightedSkewProd ℝ ℝ θ`. -/
def univBern2Domain {M : ℕ} (p : Fin (M + 1) → ℝ) (θ : ℝ) : Set (WeightedSkewProd ℝ ℝ θ) :=
  {u | u.toProd ∈ Icc (p 0) (p (Fin.last M)) ×ˢ (univ : Set ℝ)}

lemma univBern2Domain_def {M : ℕ} (p : Fin (M + 1) → ℝ) (θ : ℝ) :
    univBern2Domain p θ = {u | u.toProd ∈ Icc (p 0) (p (Fin.last M)) ×ˢ (univ : Set ℝ)} := by
  rfl

@[simp, grind =] lemma mem_univBern2Domain_iff {M : ℕ} (p : Fin (M + 1) → ℝ) (θ : ℝ)
    (u : WeightedSkewProd ℝ ℝ θ) :
    u ∈ univBern2Domain p θ ↔ u.toProd.1 ∈ Icc (p 0) (p (Fin.last M)) := by
  simp [univBern2Domain_def]

/-- `univBern2Domain p θ` is closed in `WeightedSkewProd ℝ ℝ θ` when `0 < θ`. -/
theorem isClosed_univBern2Domain {M : ℕ} (p : Fin (M + 1) → ℝ) (θ : ℝ) [Fact (0 < θ)] :
    IsClosed (univBern2Domain p θ) := by
  have heq : univBern2Domain p θ =
      (fun u : WeightedSkewProd ℝ ℝ θ ↦ u.toProd.1) ⁻¹' Icc (p 0) (p (Fin.last M)) := by
    ext u; simp
  rw [heq]
  exact isClosed_Icc.preimage (continuous_fst.comp WeightedSkewProd.lipschitzWith_toProd.continuous)

/-- Completeness of `univBern2Domain p θ` when `0 < θ`. -/
instance completeSpace_univBern2Domain {M : ℕ} (p : Fin (M + 1) → ℝ) (θ : ℝ) [Fact (0 < θ)] :
    CompleteSpace (univBern2Domain p θ) :=
  (isClosed_univBern2Domain p θ).completeSpace_coe

/-- Nonemptiness of `univBern2Domain p θ` under `StrictMono p`. -/
lemma nonempty_univBern2Domain {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (θ : ℝ) :
    Nonempty (univBern2Domain p θ) :=
  ⟨⟨WeightedSkewProd.ofProd (p 0, 0), by simp [hp.monotone (Fin.zero_le _)]⟩⟩

/-- Invariance of the closed strip `[p₀, p_M] × ℝ` under `univBern2Map`. -/
theorem univBern2Map_mem_strip {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (i : Fin M) {u : ℝ × ℝ}
    (hu : u ∈ Icc (p 0) (p (Fin.last M)) ×ˢ (univ : Set ℝ)) :
    univBern2Map hp q α i u ∈ Icc (p 0) (p (Fin.last M)) ×ˢ (univ : Set ℝ) := by
  refine ⟨?_, trivial⟩
  have hsub : (univBern2Map hp q α i u).1 = fifSubMap p i u.1 := rfl
  rw [hsub]
  have hmem : fifSubMap p i u.1 ∈ Icc (p i.castSucc) (p i.succ) := by
    rw [← image_fifSubMap_Icc hp i]
    exact mem_image_of_mem _ hu.1
  exact Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _)) hmem

/-- Second-degree Bernstein IFS restricted to `univBern2Domain p θ` (`[p₀, p_M] × ℝ`). -/
noncomputable def univBern2SkewMap {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (θ : ℝ) (i : Fin M)
    (u : univBern2Domain p θ) : univBern2Domain p θ :=
  ⟨WeightedSkewProd.ofProd (univBern2Map hp q α i u.1.toProd),
    univBern2Map_mem_strip hp q α i u.2⟩

lemma univBern2SkewMap_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (θ : ℝ) (i : Fin M) :
    univBern2SkewMap hp q α θ i = fun u ↦
      ⟨WeightedSkewProd.ofProd (univBern2Map hp q α i u.1.toProd),
        (mem_univBern2Domain_iff p θ _).mpr
          (univBern2Map_mem_strip hp q α i
            ⟨(mem_univBern2Domain_iff p θ u.1).mp u.2, trivial⟩).1⟩ := by
  rfl

@[simp, grind =] lemma univBern2SkewMap_apply {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (θ : ℝ) (i : Fin M)
    (u : univBern2Domain p θ) :
    (univBern2SkewMap hp q α θ i u).1 =
      WeightedSkewProd.ofProd (univBern2Map hp q α i u.1.toProd) := by
  rfl

/-- Explicit contraction factor `t = max_i max(|a_i| + θ₂ K_{2,i}, |α_i|) ∈ ℝ≥0` for Lemma 3.2. -/
noncomputable def univBern2Factor {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₂ : ℝ) : ℝ≥0 :=
  let a := p 0
  let b := p (Fin.last M)
  let gm := piecewiseLinearInterp hp q ((a + b) / 2)
  let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) gm
  let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) gm
  let f : Fin M → ℝ := fun i ↦
    skewContractionFactor |fifScaleCoeff p i| (α i) (univBern2Weight hp q α ε₂)
      (|subAffineSlope p q i| + |α i| * |d| + 2 * |α i| * |c| * max |a| |b|)
  ⟨Finset.univ.sup' Finset.univ_nonempty f,
    (skewContractionFactor_nonneg _ _ _ _).trans
      (Finset.le_sup' f (Finset.mem_univ (0 : Fin M)))⟩

lemma univBern2Factor_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₂ : ℝ) :
    univBern2Factor hp q α ε₂ =
      let f : Fin M → ℝ := fun i ↦
        skewContractionFactor |fifScaleCoeff p i| (α i) (univBern2Weight hp q α ε₂)
          (|subAffineSlope p q i| +
            |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
              (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
            2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
              (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
              max |p 0| |p (Fin.last M)|)
      ⟨Finset.univ.sup' Finset.univ_nonempty f,
        (skewContractionFactor_nonneg _ _ _ _).trans
          (Finset.le_sup' f (Finset.mem_univ (0 : Fin M)))⟩ := by
  rfl

@[simp, grind =] lemma coe_univBern2Factor {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (ε₂ : ℝ) :
    (univBern2Factor hp q α ε₂ : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin M ↦
        skewContractionFactor |fifScaleCoeff p i| (α i) (univBern2Weight hp q α ε₂)
          (|subAffineSlope p q i| +
            |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
              (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
            2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
              (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
              max |p 0| |p (Fin.last M)|) := by
  rfl

private lemma abs_le_max_abs_endpoints {a b x : ℝ} (hx : x ∈ Icc a b) :
    |x| ≤ max |a| |b| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
    have h2 : -|a| ≤ a := neg_abs_le a
    linarith [hx.1]
  · exact hx.2.trans ((le_abs_self b).trans (le_max_right _ _))

/-- **Lemma 3.2** (`Paper.tex`, lines 318–338): For `|α_i| < 1` (`IsRBVerticallyContractive α`),
`ε₂ > 0` with `ε₂ < min_i (1 - |a_i|)`, and positive denominator, the second-degree Bernstein IFS
restricted to `[p₀, p_M] × ℝ` in `WeightedSkewProd ℝ ℝ (univBern2Weight hp q α ε₂)` is hyperbolic
with explicit contraction factor `univBern2Factor hp q α ε₂ < 1`. -/
theorem lemma_3_2_hyperbolic {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    {q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₂ : ℝ} [Fact (0 < univBern2Weight hp q α ε₂)]
    (hα : IsRBVerticallyContractive α) (hε_pos : 0 < ε₂)
    (hε_lt : ε₂ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| +
          |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
          2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
            max |p 0| |p (Fin.last M)|)) :
    IsHyperbolicIFSWith (univBern2Factor hp q α ε₂)
      (univBern2SkewMap hp q α (univBern2Weight hp q α ε₂)) := by
  let θ₂ := univBern2Weight hp q α ε₂
  let a := p 0
  let b := p (Fin.last M)
  let gm := piecewiseLinearInterp hp q ((a + b) / 2)
  let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) gm
  let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) gm
  let e := bern2ConstCoeff a b (q 0) (q (Fin.last M)) gm
  let K : Fin M → ℝ := fun i ↦
    |subAffineSlope p q i| + |α i| * |d| + 2 * |α i| * |c| * max |a| |b|
  have hθ₂_pos : 0 < θ₂ := univBern2Weight_pos hp hε_lt hden_pos
  have hbranch_lt : ∀ i : Fin M,
      skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) < 1 := by
    intro i
    rw [skewContractionFactor_lt_one_iff]
    refine ⟨?_, hα.abs_lt_one i⟩
    have hK_le : K i ≤ Finset.univ.sup' Finset.univ_nonempty K :=
      Finset.le_sup' K (Finset.mem_univ i)
    have hθK : θ₂ * K i ≤
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) - ε₂ := by
      calc θ₂ * K i ≤ θ₂ * Finset.univ.sup' Finset.univ_nonempty K :=
            mul_le_mul_of_nonneg_left hK_le hθ₂_pos.le
        _ = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) -
              ε₂ := div_mul_cancel₀ _ hden_pos.ne'
    have hinf_le :
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) ≤
          1 - |fifScaleCoeff p i| :=
      Finset.inf'_le (fun j : Fin M ↦ 1 - |fifScaleCoeff p j|) (Finset.mem_univ i)
    linarith
  rw [isHyperbolicIFSWith_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, coe_univBern2Factor, NNReal.coe_one]
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hbranch_lt i
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hxu : u.1.toProd.1 ∈ Icc a b := u.2.1
    have hxv : v.1.toProd.1 ∈ Icc a b := v.2.1
    let L : ℝ → ℝ := fun x ↦ fifScaleCoeff p i * x + fifShiftCoeff p i
    let Q : ℝ → ℝ := fun x ↦ subAffineSlope p q i * x + subAffineIntercept p q i -
      α i * (c * x ^ 2 + d * x + e)
    have hL : ∀ x₁ x₂ : ℝ, dist (L x₁) (L x₂) ≤ |fifScaleCoeff p i| * dist x₁ x₂ := by
      intro x₁ x₂
      simp only [L, Real.dist_eq]
      have hsub : fifScaleCoeff p i * x₁ + fifShiftCoeff p i -
          (fifScaleCoeff p i * x₂ + fifShiftCoeff p i) = fifScaleCoeff p i * (x₁ - x₂) := by ring
      rw [hsub, abs_mul]
    have hQ_uv : dist (Q u.1.toProd.1) (Q v.1.toProd.1) ≤ K i * dist u.1.toProd.1 v.1.toProd.1 := by
      simp only [Q, K, Real.dist_eq]
      have hsub : subAffineSlope p q i * u.1.toProd.1 + subAffineIntercept p q i -
            α i * (c * u.1.toProd.1 ^ 2 + d * u.1.toProd.1 + e) -
          (subAffineSlope p q i * v.1.toProd.1 + subAffineIntercept p q i -
            α i * (c * v.1.toProd.1 ^ 2 + d * v.1.toProd.1 + e)) =
          (subAffineSlope p q i - α i * d - α i * c * (u.1.toProd.1 + v.1.toProd.1)) *
            (u.1.toProd.1 - v.1.toProd.1) := by ring
      rw [hsub, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hsum_abs : |u.1.toProd.1 + v.1.toProd.1| ≤ 2 * max |a| |b| := by
        calc |u.1.toProd.1 + v.1.toProd.1|
            ≤ |u.1.toProd.1| + |v.1.toProd.1| := abs_add_le _ _
          _ ≤ max |a| |b| + max |a| |b| :=
              add_le_add (abs_le_max_abs_endpoints hxu) (abs_le_max_abs_endpoints hxv)
          _ = 2 * max |a| |b| := by ring
      have htri : |subAffineSlope p q i - α i * d - α i * c * (u.1.toProd.1 + v.1.toProd.1)| ≤
          |subAffineSlope p q i| + |α i| * |d| + |α i| * |c| * |u.1.toProd.1 + v.1.toProd.1| := by
        have h1 := abs_sub (subAffineSlope p q i - α i * d)
          (α i * c * (u.1.toProd.1 + v.1.toProd.1))
        have h2 := abs_sub (subAffineSlope p q i) (α i * d)
        have h3 : |α i * d| = |α i| * |d| := abs_mul _ _
        have h4 : |α i * c * (u.1.toProd.1 + v.1.toProd.1)| =
            |α i| * |c| * |u.1.toProd.1 + v.1.toProd.1| := by
          rw [abs_mul, abs_mul]
        linarith
      have hmul_c : |α i| * |c| * |u.1.toProd.1 + v.1.toProd.1| ≤
          2 * |α i| * |c| * max |a| |b| := by
        have hnonneg : 0 ≤ |α i| * |c| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        calc |α i| * |c| * |u.1.toProd.1 + v.1.toProd.1|
            ≤ |α i| * |c| * (2 * max |a| |b|) := mul_le_mul_of_nonneg_left hsum_abs hnonneg
          _ = 2 * |α i| * |c| * max |a| |b| := by ring
      linarith
    have hskew : weightedSkewDist θ₂ (L u.1.toProd.1, α i • u.1.toProd.2 + Q u.1.toProd.1)
        (L v.1.toProd.1, α i • v.1.toProd.2 + Q v.1.toProd.1) ≤
        skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) *
          weightedSkewDist θ₂ u.1.toProd v.1.toProd := by
      have hm1 : |fifScaleCoeff p i| + θ₂ * K i ≤
          skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) := le_max_left _ _
      have hm2 : |α i| ≤ skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) :=
        le_max_right _ _
      have hd1 : dist (L u.1.toProd.1) (L v.1.toProd.1) ≤
          |fifScaleCoeff p i| * dist u.1.toProd.1 v.1.toProd.1 := hL _ _
      have hd2 : dist (α i • u.1.toProd.2 + Q u.1.toProd.1) (α i • v.1.toProd.2 + Q v.1.toProd.1) ≤
          |α i| * dist u.1.toProd.2 v.1.toProd.2 + K i * dist u.1.toProd.1 v.1.toProd.1 := by
        have h1 : dist (α i • u.1.toProd.2 + Q u.1.toProd.1) (α i • v.1.toProd.2 + Q u.1.toProd.1) =
            |α i| * dist u.1.toProd.2 v.1.toProd.2 := by
          rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
        have h2 : dist (α i • v.1.toProd.2 + Q u.1.toProd.1) (α i • v.1.toProd.2 + Q v.1.toProd.1) =
            dist (Q u.1.toProd.1) (Q v.1.toProd.1) := dist_add_left _ _ _
        exact (dist_triangle _ (α i • v.1.toProd.2 + Q u.1.toProd.1) _).trans
          (by rw [h1, h2]; linarith)
      calc weightedSkewDist θ₂ (L u.1.toProd.1, α i • u.1.toProd.2 + Q u.1.toProd.1)
            (L v.1.toProd.1, α i • v.1.toProd.2 + Q v.1.toProd.1)
          ≤ |fifScaleCoeff p i| * dist u.1.toProd.1 v.1.toProd.1 +
              θ₂ * (|α i| * dist u.1.toProd.2 v.1.toProd.2 +
                K i * dist u.1.toProd.1 v.1.toProd.1) :=
            add_le_add hd1 (mul_le_mul_of_nonneg_left hd2 hθ₂_pos.le)
        _ = (|fifScaleCoeff p i| + θ₂ * K i) * dist u.1.toProd.1 v.1.toProd.1 +
              |α i| * (θ₂ * dist u.1.toProd.2 v.1.toProd.2) := by ring
        _ ≤ skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) *
              dist u.1.toProd.1 v.1.toProd.1 +
            skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) *
              (θ₂ * dist u.1.toProd.2 v.1.toProd.2) :=
            add_le_add (mul_le_mul_of_nonneg_right hm1 dist_nonneg)
              (mul_le_mul_of_nonneg_right hm2 (mul_nonneg hθ₂_pos.le dist_nonneg))
        _ = skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) *
              weightedSkewDist θ₂ u.1.toProd v.1.toProd := by
            rw [weightedSkewDist_apply]; ring
    have hfac_le : skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) ≤
        (univBern2Factor hp q α ε₂ : ℝ) := by
      rw [coe_univBern2Factor]
      exact Finset.le_sup' (fun j : Fin M ↦
        skewContractionFactor |fifScaleCoeff p j| (α j) θ₂ (K j)) (Finset.mem_univ i)
    calc dist (univBern2SkewMap hp q α θ₂ i u) (univBern2SkewMap hp q α θ₂ i v)
        = weightedSkewDist θ₂ (L u.1.toProd.1, α i • u.1.toProd.2 + Q u.1.toProd.1)
            (L v.1.toProd.1, α i • v.1.toProd.2 + Q v.1.toProd.1) := by
          simp only [Subtype.dist_eq, WeightedSkewProd.dist_eq, univBern2SkewMap_apply,
            univBern2Map_apply, L, Q, smul_eq_mul, add_sub_assoc]
          congr 2 <;> ring
      _ ≤ skewContractionFactor |fifScaleCoeff p i| (α i) θ₂ (K i) *
            weightedSkewDist θ₂ u.1.toProd v.1.toProd := hskew
      _ ≤ (univBern2Factor hp q α ε₂ : ℝ) * dist u v :=
          mul_le_mul_of_nonneg_right hfac_le
            (weightedSkewDist_nonneg hθ₂_pos.le u.1.toProd v.1.toProd)

/-- Corollary of Lemma 3.2: `univBern2SkewMap` satisfies `Dynamics.IsHyperbolicIFS` on
`univBern2Domain p (univBern2Weight hp q α ε₂)`. -/
theorem lemma_3_2_isHyperbolicIFS {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    {q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₂ : ℝ} [Fact (0 < univBern2Weight hp q α ε₂)]
    (hα : IsRBVerticallyContractive α) (hε_pos : 0 < ε₂)
    (hε_lt : ε₂ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| +
          |α i| * |bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| +
          2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2))| *
            max |p 0| |p (Fin.last M)|)) :
    IsHyperbolicIFS (univBern2SkewMap hp q α (univBern2Weight hp q α ε₂)) :=
  (lemma_3_2_hyperbolic hp hα hε_pos hε_lt hden_pos).isHyperbolicIFS

end HyperbolicityLemmas

/-! ### Part 4: Univariate Bernstein FIF existence, continuity, functional equation & attractor -/

section Theorem31

/-- Univariate `m`-th degree Bernstein fractal interpolation function `ψ : ℝ → ℝ` for `m ≥ 1`
and `|α_i| < 1` (Theorem 3.1). -/
noncomputable def univBernsteinFIF {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ} (hα : IsRBVerticallyContractive α) {m : ℕ}
    (hm : m ≠ 0) : ℝ → ℝ :=
  univariateFIF hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm)

lemma univBernsteinFIF_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ} (hα : IsRBVerticallyContractive α) {m : ℕ}
    (hm : m ≠ 0) :
    univBernsteinFIF hp q hα hm =
      univariateFIF hp hα (continuousOn_univBernsteinV hp q α m)
        (isFIFEndpointJoined_univBernsteinV hp q α hm) := by
  rfl

/-- Global continuity of `univBernsteinFIF` on `ℝ`. -/
@[fun_prop] theorem continuous_univBernsteinFIF {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) :
    Continuous (univBernsteinFIF hp q hα hm) :=
  continuous_univariateFIF hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm)

/-- Continuity of `univBernsteinFIF` on `[p₀, p_M]` (Theorem 3.1). -/
theorem continuousOn_univBernsteinFIF {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) :
    ContinuousOn (univBernsteinFIF hp q hα hm) (Icc (p 0) (p (Fin.last M))) :=
  continuousOn_univariateFIF hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm)

/-- Interpolation at the data nodes: `ψ(p_k) = q_k` for all `k` (Theorem 3.1). -/
@[simp] theorem univBernsteinFIF_node {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) (k : Fin (M + 1)) :
    univBernsteinFIF hp q hα hm (p k) = q k :=
  univariateFIF_node hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm) k

/-- Domain functional equation `ψ(S_i(t)) = α_i ψ(t) + V_i(t)` on `[p₀, p_M]`. -/
theorem univBernsteinFIF_fifSubMap_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) (i : Fin M) {t : ℝ}
    (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    univBernsteinFIF hp q hα hm (fifSubMap p i t) =
      α i * univBernsteinFIF hp q hα hm t + univBernsteinV hp q α m i t :=
  univariateFIF_fifSubMap_eq hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm) i ht

/-- Subinterval recursive relation
`ψ(x) = α_i ψ(S_i⁻¹(x)) + g(x) - α_i B_m(g, S_i⁻¹(x))` for `x ∈ [p_i, p_{i+1}]`
(`\label{recursiveb1}`, `Paper.tex` line 377). -/
theorem univBernsteinFIF_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ} (hα : IsRBVerticallyContractive α) {m : ℕ}
    (hm : m ≠ 0) (i : Fin M) {x : ℝ} (hx : x ∈ Icc (p i.castSucc) (p i.succ)) :
    univBernsteinFIF hp q hα hm x =
      α i * univBernsteinFIF hp q hα hm (fifSubInvMap p i x) +
        piecewiseLinearInterp hp q x -
        α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m
          (piecewiseLinearInterp hp q) (fifSubInvMap p i x) := by
  have heq := univariateFIF_eq_on_Icc hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm) i hx
  rw [univBernsteinFIF_def, heq, univBernsteinV_apply, fifSubMap_fifSubInvMap hp i x]
  ring

/-- Boundary-free uniqueness on `[p₀, p_M]` among functions continuous on `[p₀, p_M]` satisfying
`φ(S_i(t)) = α_i φ(t) + V_i(t)`. -/
theorem eqOn_univBernsteinFIF_of_functional_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (p 0) (p (Fin.last M))))
    (hfunc : ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
      φ (fifSubMap p i t) = α i * φ t + univBernsteinV hp q α m i t) :
    EqOn φ (univBernsteinFIF hp q hα hm) (Icc (p 0) (p (Fin.last M))) :=
  eqOn_univariateFIF_of_functional_eq hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm) hφ hfunc

/-- Planar graph `G₁ = {(t, ψ(t)) | t ∈ [p₀, p_M]} ⊆ ℝ × ℝ` of `univBernsteinFIF`. -/
noncomputable def univBernsteinFIFGraph {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) : Set (ℝ × ℝ) :=
  univariateFIFGraph hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm)

lemma univBernsteinFIFGraph_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ} (hα : IsRBVerticallyContractive α) {m : ℕ}
    (hm : m ≠ 0) :
    univBernsteinFIFGraph hp q hα hm =
      (fun t : ℝ ↦ (t, univBernsteinFIF hp q hα hm t)) '' Icc (p 0) (p (Fin.last M)) := by
  rfl

@[simp, grind =] lemma mem_univBernsteinFIFGraph_iff {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) {u : ℝ × ℝ} :
    u ∈ univBernsteinFIFGraph hp q hα hm ↔
      ∃ t ∈ Icc (p 0) (p (Fin.last M)), (t, univBernsteinFIF hp q hα hm t) = u :=
  mem_image _ _ _

/-- Compact planar graph `univBernsteinFIFGraph` bundled in `NonemptyCompacts (ℝ × ℝ)`. -/
noncomputable def univBernsteinGraphCompacts {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) :
    TopologicalSpace.NonemptyCompacts (ℝ × ℝ) :=
  univariateGraphCompacts hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm)

lemma univBernsteinGraphCompacts_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) :
    univBernsteinGraphCompacts hp q hα hm =
      univariateGraphCompacts hp hα (continuousOn_univBernsteinV hp q α m)
        (isFIFEndpointJoined_univBernsteinV hp q α hm) := by
  rfl

@[simp, norm_cast, grind =] lemma coe_univBernsteinGraphCompacts {M : ℕ} [NeZero M]
    {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0) :
    (univBernsteinGraphCompacts hp q hα hm : Set (ℝ × ℝ)) = univBernsteinFIFGraph hp q hα hm := by
  rfl

/-- **Theorem 3.1** (compact attractor form, `Paper.tex` lines 341–381): Whenever
`univBernsteinMap hp q α m` is hyperbolic on `ℝ × ℝ`, its unique compact attractor coincides with
`univBernsteinGraphCompacts hp q hα hm`. -/
theorem univBernsteinGraphCompacts_eq_attractor {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0)
    (hw : IsHyperbolicIFS (univBernsteinMap hp q α m)) :
    (hw.attractor : TopologicalSpace.NonemptyCompacts (ℝ × ℝ)) =
      univBernsteinGraphCompacts hp q hα hm :=
  (univariateGraphCompacts_eq_attractor hp hα (continuousOn_univBernsteinV hp q α m)
    (isFIFEndpointJoined_univBernsteinV hp q α hm) (fun _ _ ↦ rfl) hw).symm

/-- **Theorem 3.1** (set-level graph form, `Paper.tex` lines 341–381): Whenever
`univBernsteinMap hp q α m` is hyperbolic on `ℝ × ℝ`, its attractor set `G₁` equals the graph
`{(t, ψ(t)) | t ∈ [p₀, p_M]}` of `univBernsteinFIF`. -/
theorem univBernsteinFIFGraph_eq_attractor {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) {m : ℕ} (hm : m ≠ 0)
    (hw : IsHyperbolicIFS (univBernsteinMap hp q α m)) :
    (hw.attractor : Set (ℝ × ℝ)) = univBernsteinFIFGraph hp q hα hm :=
  congrArg SetLike.coe (univBernsteinGraphCompacts_eq_attractor hp q hα hm hw)

/-- Weighted skew-product version of Theorem 3.1: projecting the attractor of
`univBern1SkewMap` in `WeightedSkewProd ℝ ℝ (univBern1Weight p q α ε₁)` recovers the planar graph
of `univBernsteinFIF hp q hα one_ne_zero`. -/
theorem univBern1Attractor_toProd_eq_graph {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) {q : Fin (M + 1) → ℝ} {α : Fin M → ℝ} {ε₁ : ℝ}
    [Fact (0 < univBern1Weight p q α ε₁)]
    (hα0 : ∀ i : Fin M, 0 ≤ α i) (hα1 : ∀ i : Fin M, α i < 1) (hε_pos : 0 < ε₁)
    (hε_lt : ε₁ < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ 1 - |fifScaleCoeff p i|))
    (hden_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M ↦
        |subAffineSlope p q i| + |α i| * |(q (Fin.last M) - q 0) / (p (Fin.last M) - p 0)|)) :
    let hα : IsRBVerticallyContractive α := fun i ↦ by
      rw [abs_of_nonneg (hα0 i)]; exact hα1 i
    WeightedSkewProd.toProd ''
        (((lemma_3_1_isHyperbolicIFS hα0 hα1 hε_pos hε_lt hden_pos).attractor :
          TopologicalSpace.NonemptyCompacts (WeightedSkewProd ℝ ℝ (univBern1Weight p q α ε₁))) :
          Set (WeightedSkewProd ℝ ℝ (univBern1Weight p q α ε₁))) =
      univBernsteinFIFGraph hp q hα one_ne_zero := by
  intro hα
  let θ₁ := univBern1Weight p q α ε₁
  let hw := lemma_3_1_isHyperbolicIFS hα0 hα1 hε_pos hε_lt hden_pos
  have hinv :
      (⋃ i : Fin M,
        rbSkewMap (fifSubMap p i) (α i) (univBernsteinV hp q α 1 i) ''
          univBernsteinFIFGraph hp q hα one_ne_zero) =
      univBernsteinFIFGraph hp q hα one_ne_zero :=
    iUnion_rbSkewMap_univariateFIFGraph_eq hp hα (continuousOn_univBernsteinV hp q α 1)
      (isFIFEndpointJoined_univBernsteinV hp q α one_ne_zero)
  let K : TopologicalSpace.NonemptyCompacts (WeightedSkewProd ℝ ℝ θ₁) :=
    (univBernsteinGraphCompacts hp q hα one_ne_zero).map
      (WeightedSkewProd.homeomorphProd ℝ ℝ θ₁).symm
      (WeightedSkewProd.homeomorphProd ℝ ℝ θ₁).symm.continuous
  have hK_coe : (K : Set (WeightedSkewProd ℝ ℝ θ₁)) =
      WeightedSkewProd.ofProd '' univBernsteinFIFGraph hp q hα one_ne_zero := by
    ext w
    simp [K]
  have hK_attr : K = hw.attractor := by
    refine eq_attractor_of_iUnion_image_eq hw ?_
    ext w
    simp only [hK_coe, mem_iUnion, Set.mem_image, univBern1SkewMap_apply,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, u, hu, rfl⟩
      have hu1 : u.1 ∈ Icc (p 0) (p (Fin.last M)) := by
        rcases hu with ⟨t, ht, rfl⟩; exact ht
      have hmap : univBern1Map p q α i u =
          rbSkewMap (fifSubMap p i) (α i) (univBernsteinV hp q α 1 i) u :=
        (univBernsteinMap_one_eq hp q α i hu1).symm
      have hmem : rbSkewMap (fifSubMap p i) (α i) (univBernsteinV hp q α 1 i) u ∈
          univBernsteinFIFGraph hp q hα one_ne_zero := by
        rw [← hinv, mem_iUnion]
        exact ⟨i, Set.mem_image_of_mem _ hu⟩
      exact ⟨_, hmem, congrArg WeightedSkewProd.ofProd hmap.symm⟩
    · rintro ⟨v, hv, rfl⟩
      rw [← hinv, mem_iUnion] at hv
      rcases hv with ⟨i, u, hu, hiu⟩
      have hu1 : u.1 ∈ Icc (p 0) (p (Fin.last M)) := by
        rcases hu with ⟨t, ht, rfl⟩; exact ht
      exact ⟨i, u, hu, congrArg WeightedSkewProd.ofProd
        ((univBernsteinMap_one_eq hp q α i hu1).symm.trans hiu)⟩
  rw [← hK_attr]
  ext u
  simp [hK_coe]

end Theorem31

/-! ### Part 5: Concrete joint non-vacuity verification -/

section NonVacuityWitness

/-- Concrete joint non-vacuity check on `M = 2`, `p = ![0, 1/2, 1]`, `q = ![0, 1, 0]`,
`α = ![1/2, 1/2]`, `ε₁ = 1/4`, `ε₂ = 1/4`: simultaneously satisfies `StrictMono p`,
`IsRBVerticallyContractive α`, Lemma 3.1 (`IsHyperbolicIFSWith` with factor `3/4 < 1`),
Lemma 3.2 (`IsHyperbolicIFSWith` with factor `3/4 < 1`), and Theorem 3.1 node interpolation
and continuity for `m = 2`. -/
theorem joint_nonvacuity_twoSubinterval :
    let p : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let q : Fin 3 → ℝ := ![0, 1, 0]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∃ (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
      (_ : Fact (0 < univBern1Weight p q α (1 / 4)))
      (_ : Fact (0 < univBern2Weight hp q α (1 / 4))),
      IsHyperbolicIFSWith (univBern1Factor p q α (1 / 4))
        (univBern1SkewMap p q α (univBern1Weight p q α (1 / 4))) ∧
      IsHyperbolicIFSWith (univBern2Factor hp q α (1 / 4))
        (univBern2SkewMap hp q α (univBern2Weight hp q α (1 / 4))) ∧
      ContinuousOn (univBernsteinFIF hp q hα (by omega : (2 : ℕ) ≠ 0))
        (Icc (p 0) (p (Fin.last 2))) ∧
      (∀ k : Fin 3, univBernsteinFIF hp q hα (by omega : (2 : ℕ) ≠ 0) (p k) = q k) := by
  intro p q α
  have hp : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [p]
  have hα0 : ∀ i : Fin 2, 0 ≤ α i := by
    intro i; fin_cases i <;> norm_num [α]
  have hα1 : ∀ i : Fin 2, α i < 1 := by
    intro i; fin_cases i <;> norm_num [α]
  have hα : IsRBVerticallyContractive α := fun i ↦ by
    rw [abs_of_nonneg (hα0 i)]; exact hα1 i
  have ha : ∀ i : Fin 2, fifScaleCoeff p i = 1 / 2 := by
    intro i; fin_cases i <;> norm_num [fifScaleCoeff_apply, Fin.last, p]
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ 1 - |fifScaleCoeff p i|) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have h0 : 1 - |fifScaleCoeff p 0| = 1 / 2 := by rw [ha 0]; norm_num
      exact (Finset.inf'_le (fun i : Fin 2 ↦ 1 - |fifScaleCoeff p i|)
        (Finset.mem_univ 0)).trans h0.le
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [ha i]
      norm_num
  have hε₁_lt : (1 / 4 : ℝ) < Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ 1 - |fifScaleCoeff p i|) := by linarith
  have hterm1 : ∀ i : Fin 2,
      |subAffineSlope p q i| + |α i| * |(q (Fin.last 2) - q 0) / (p (Fin.last 2) - p 0)| = 1 := by
    intro i
    fin_cases i <;> norm_num [subAffineSlope_apply, Fin.last, p, q, α]
  have hden₁ : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
      |subAffineSlope p q i| + |α i| * |(q (Fin.last 2) - q 0) / (p (Fin.last 2) - p 0)|) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hterm1 i).le
    · exact (hterm1 0).ge.trans
        (Finset.le_sup' (fun i : Fin 2 ↦
          |subAffineSlope p q i| + |α i| * |(q (Fin.last 2) - q 0) / (p (Fin.last 2) - p 0)|)
          (Finset.mem_univ 0))
  have hden₁_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 2 ↦
        |subAffineSlope p q i| + |α i| * |(q (Fin.last 2) - q 0) / (p (Fin.last 2) - p 0)|) := by
    linarith
  have hmid : (p 0 + p (Fin.last 2)) / 2 = p 1 := by norm_num [Fin.last, p]
  have hgm : piecewiseLinearInterp hp q ((p 0 + p (Fin.last 2)) / 2) = 1 := by
    rw [hmid, piecewiseLinearInterp_node]; norm_num [q]
  have hterm2 : ∀ i : Fin 2,
      |subAffineSlope p q i| +
        |α i| * |bern2LinCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2)) 1| +
        2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2)) 1| *
          max |p 0| |p (Fin.last 2)| = 4 := by
    intro i
    fin_cases i <;> norm_num
      [subAffineSlope_apply, bern2LinCoeff_apply, bern2QuadCoeff_apply, Fin.last, p, q, α]
  have hden₂ : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 2 ↦
        |subAffineSlope p q i| +
          |α i| * |bern2LinCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last 2)) / 2))| +
          2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last 2)) / 2))| *
            max |p 0| |p (Fin.last 2)|) = 4 := by
    simp only [hgm]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hterm2 i).le
    · exact (hterm2 0).ge.trans
        (Finset.le_sup' (fun i : Fin 2 ↦
          |subAffineSlope p q i| +
            |α i| * |bern2LinCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2)) 1| +
            2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2)) 1| *
              max |p 0| |p (Fin.last 2)|) (Finset.mem_univ 0))
  have hden₂_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 2 ↦
        |subAffineSlope p q i| +
          |α i| * |bern2LinCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last 2)) / 2))| +
          2 * |α i| * |bern2QuadCoeff (p 0) (p (Fin.last 2)) (q 0) (q (Fin.last 2))
            (piecewiseLinearInterp hp q ((p 0 + p (Fin.last 2)) / 2))| *
            max |p 0| |p (Fin.last 2)|) := by
    linarith
  have hf1 : Fact (0 < univBern1Weight p q α (1 / 4)) :=
    fact_univBern1Weight_pos hε₁_lt hden₁_pos
  have hf2 : Fact (0 < univBern2Weight hp q α (1 / 4)) :=
    fact_univBern2Weight_pos hp hε₁_lt hden₂_pos
  exact ⟨hp, hα, hf1, hf2,
    lemma_3_1_hyperbolic hα0 hα1 (by norm_num) hε₁_lt hden₁_pos,
    lemma_3_2_hyperbolic hp hα (by norm_num) hε₁_lt hden₂_pos,
    continuousOn_univBernsteinFIF hp q hα (by omega),
    univBernsteinFIF_node hp q hα (by omega)⟩

end NonVacuityWitness

end Papers.arxiv_2402_05434
