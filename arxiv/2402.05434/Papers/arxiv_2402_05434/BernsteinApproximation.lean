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

public import PaperLib.Analysis.Approximation.SimplexBernstein.SimplexOperator
public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Univariate and Triangular Bernstein Polynomial Approximations

Formalizes Section 2 of Aparna M. P. and P. Paramanathan, *"Bivariate Bernstein Fractal
Interpolation and Numerical Integration on Triangular Domains"* (`arXiv:2402.05434v1`) under
standard Lean axioms:

1. **Univariate Bernstein approximations on `[p₀, p_M]`** (`Paper.tex`, Section 2.1):
   - Piecewise linear interpolants `piecewiseLinearInterp` on strictly increasing subdivisions via
     `IntervalSubdivision.piecewiseLinear` and affine composition coefficients `subAffineSlope` /
     `subAffineIntercept`.
   - General `m`-th degree Bernstein approximation via `Polynomial.intervalBernsteinApprox`,
     establishing the binomial sum expansion (`intervalBernsteinApprox_eq_sum`), endpoint
     interpolation (`intervalBernsteinApprox_endpoints`), and exact first- and second-degree
     monomial expansions (`intervalBernsteinApprox_one_eq`, `intervalBernsteinApprox_two_eq`).

2. **Barycentric coordinates and triangular Bernstein approximations** (`Paper.tex`, Section 2.2):
   - Planar nondegenerate triangles modeled on `Affine.Triangle ℝ (ℝ × ℝ)` with `3 × 3` Cramer
     determinants `triangleDet` and `barycentricNumDet`, proving `triangleDet_ne_zero` and the
     Cramer identity `barycentricCoord_eq_det_div` for `Affine.Simplex.barycentricCoord`.
   - General `m`-th degree triangular Bernstein operator `triangleBernsteinApprox` built from
     `MvPolynomial.simplexBernsteinOp` and `Affine.Simplex.barycentricCoord`, proving trinomial
     basis expansion (`triangleBernsteinApprox_eq_sum`), vertex interpolation
     (`triangleBernsteinApprox_points`), exact first-degree monomial expansion
     (`triangleBernsteinApprox_one_eq`), exact repaired second-degree monomial expansion
     (`triangleBernsteinApprox_two_eq`), and a counterexample
     (`counterexample_printedBern2_const_one`) to the printed denominator and `U_n` sign typos in
     Section 2.2.

## Main declarations

- `Papers.arxiv_2402_05434.piecewiseLinearInterp`,
  `Papers.arxiv_2402_05434.piecewiseLinearInterp_fifSubMap`
- `Papers.arxiv_2402_05434.intervalBernsteinApprox_eq_sum`,
  `Papers.arxiv_2402_05434.intervalBernsteinApprox_endpoints`,
  `Papers.arxiv_2402_05434.intervalBernsteinApprox_one_eq`,
  `Papers.arxiv_2402_05434.intervalBernsteinApprox_two_eq`
- `Papers.arxiv_2402_05434.triangleDet`, `Papers.arxiv_2402_05434.barycentricNumDet`,
  `Papers.arxiv_2402_05434.triangleDet_ne_zero`,
  `Papers.arxiv_2402_05434.barycentricCoord_eq_det_div`
- `Papers.arxiv_2402_05434.triangleBernsteinApprox`,
  `Papers.arxiv_2402_05434.triangleBernsteinApprox_points`,
  `Papers.arxiv_2402_05434.triangleBernsteinApprox_one_eq`,
  `Papers.arxiv_2402_05434.triangleBernsteinApprox_two_eq`,
  `Papers.arxiv_2402_05434.counterexample_printedBern2_const_one`

## Source correspondence

- `Paper.tex` (`arXiv:2402.05434v1`):
  - `\label{bernGen}` (lines 66–68): `intervalBernsteinApprox_eq_sum`
  - `\label{EndbernGen}` (lines 70–72): `intervalBernsteinApprox_endpoints`
  - `\label{bern1}` (lines 74–76): `bern1Slope`, `bern1Intercept`, `intervalBernsteinApprox_one_eq`
  - `\label{bern2}`, `\label{bern2Coef}` (lines 78–85): `bern2QuadCoeff`, `bern2LinCoeff`,
    `bern2ConstCoeff`, `intervalBernsteinApprox_two_eq`
  - Section 2.2 barycentric determinants (lines 89–122): `triangleDet`, `barycentricNumDet`,
    `triangleDet_ne_zero`, `barycentricCoord_eq_det_div`, `sum_barycentricCoord_smul_points`,
    `barycentricCoord_triangle_points`
  - Section 2.2 equation (6) & `\label{EndB2}` (lines 124–135): `triangleBernsteinApprox`,
    `triangleBernsteinApprox_eq_sum`, `triangleBernsteinApprox_points`
  - `\label{Bern1}` (lines 137–151): `triBern1CoeffX`, `triBern1CoeffY`, `triBern1Const`,
    `triangleBernsteinApprox_one_eq`
  - `\label{Bern2}` (lines 154–201): `triBern2CoeffXX`, `triBern2CoeffYY`, `triBern2CoeffXY`,
    `triBern2CoeffX`, `triBern2CoeffY`, `triBern2Const`, `triangleBernsteinApprox_two_eq`,
    `printedTriBern2Eval`, `counterexample_printedBern2_const_one`

## Formalization Notes

In `Paper.tex` lines 158–201 (`\label{Bern2}`, `arXiv:2402.05434v1`), the expanded coefficients
`K_n, M_n, O_n, P_n, T_n, U_n` write `(x_{n1}(y_{n2}-y_{n3}) - x_{n2}(y_{n1}-y_{n3}) +
x_{n3}(y_{n1}-y_{n3}))^2` in place of `\delta_n^2 = (x_{n1}(y_{n2}-y_{n3}) - x_{n2}(y_{n1}-y_{n3})
+ x_{n3}(y_{n1}-y_{n2}))^2`, and line 197 writes `- (2 z_1 x_2 y_3 x_3 y_2 - 2 z_2 x_3 y_1 x_1 y_3
- 2 z_3 x_1 y_2 x_2 y_1)` instead of subtracting all three cross terms, with `m_1 = 2 f_{1,1,0}`,
`m_2 = 2 f_{1,0,1}`, `m_3 = 2 f_{0,1,1}`. Disproved for `h = 1` in
`counterexample_printedBern2_const_one` and repaired in `triangleBernsteinApprox_two_eq`.
-/

public section

namespace Affine.Simplex

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- Barycentric coordinates of a point `p` with respect to a simplex `s`. Returns the unique
weights summing to `1` whose affine combination of `s.points` equals `p` when
`p ∈ affineSpan k (Set.range s.points)`, and `0` otherwise. -/
noncomputable def barycentricCoord {n : ℕ} (s : Affine.Simplex k P n) (p : P) : Fin (n + 1) → k :=
  by
    classical
    exact if h : p ∈ affineSpan k (Set.range s.points) then
      (eq_affineCombination_of_mem_affineSpan_of_fintype h).choose
    else 0

/-- The barycentric coordinates of any point in the affine span of a simplex sum to `1`. -/
theorem sum_barycentricCoord_eq_one {n : ℕ} (s : Affine.Simplex k P n) {p : P}
    (hp : p ∈ affineSpan k (Set.range s.points)) :
    ∑ i : Fin (n + 1), s.barycentricCoord p i = 1 := by
  classical
  simpa [barycentricCoord, hp] using
    (eq_affineCombination_of_mem_affineSpan_of_fintype hp).choose_spec.1

/-- Any point in the affine span of a simplex equals the affine combination of the vertices
weighted by its barycentric coordinates. -/
theorem affineCombination_barycentricCoord {n : ℕ} (s : Affine.Simplex k P n) {p : P}
    (hp : p ∈ affineSpan k (Set.range s.points)) :
    Finset.univ.affineCombination k s.points (s.barycentricCoord p) = p := by
  classical
  simpa [barycentricCoord, hp] using
    (eq_affineCombination_of_mem_affineSpan_of_fintype hp).choose_spec.2.symm

/-- The barycentric coordinates of an affine combination of the vertices of a simplex with weights
summing to `1` recover those weights. -/
theorem barycentricCoord_affineCombination {n : ℕ} (s : Affine.Simplex k P n)
    {w : Fin (n + 1) → k} (hw : ∑ i : Fin (n + 1), w i = 1) :
    s.barycentricCoord (Finset.univ.affineCombination k s.points w) = w := by
  have hmem : Finset.univ.affineCombination k s.points w ∈ affineSpan k (Set.range s.points) :=
    affineCombination_mem_affineSpan_of_nonempty hw s.points
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq k s.points).1 s.independent
    _ _ (s.sum_barycentricCoord_eq_one hmem) hw (s.affineCombination_barycentricCoord hmem)

/-- The barycentric coordinates of the `j`-th vertex of a simplex are `Pi.single j 1`. -/
theorem barycentricCoord_points {n : ℕ} (s : Affine.Simplex k P n) (j : Fin (n + 1)) :
    s.barycentricCoord (s.points j) = Pi.single j 1 := by
  have hw : ∑ i : Fin (n + 1), (Pi.single j (1 : k) : Fin (n + 1) → k) i = 1 := by simp
  have hcomb : Finset.univ.affineCombination k s.points (Pi.single j 1) = s.points j :=
    Finset.univ.affineCombination_of_eq_one_of_eq_zero _ _ (Finset.mem_univ j)
      (by simp) (fun _ _ hi ↦ by simp [hi])
  simpa [hcomb] using s.barycentricCoord_affineCombination hw

end Affine.Simplex

namespace Papers.arxiv_2402_05434

open Set Finset Polynomial Dynamics MvPolynomial
open scoped BigOperators

/-! ### Part 1: Univariate piecewise linear and Bernstein approximations -/

section UnivariateBernstein

/-- Canonical `IntervalSubdivision` induced by monotone nodes `p : Fin (M + 1) → ℝ` (`M ≥ 1`). -/
def nodeSubdivision {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : Monotone p) :
    IntervalSubdivision (p 0) (p (Fin.last M)) where
  n := M
  hn := NeZero.pos M
  pts := p
  monotone := hp
  pts_zero := rfl
  pts_last := rfl

lemma nodeSubdivision_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : Monotone p) :
    nodeSubdivision hp = ⟨M, NeZero.pos M, p, hp, rfl, rfl⟩ := by rfl

@[simp] lemma nodeSubdivision_n {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : Monotone p) :
    (nodeSubdivision hp).n = M := by rfl

lemma nodeSubdivision_pts {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ} (hp : Monotone p)
    (k : Fin (M + 1)) :
    (nodeSubdivision hp).pts (k.cast (congrArg (· + 1) (nodeSubdivision_n hp).symm)) = p k := by
  rfl

/-- Auxiliary node-value map extending `(p k, q k)` to `ℝ → ℝ` via `Function.extend`. -/
noncomputable def nodeExtend {M : ℕ} (p q : Fin (M + 1) → ℝ) : ℝ → ℝ :=
  Function.extend p q 0

lemma nodeExtend_def {M : ℕ} (p q : Fin (M + 1) → ℝ) :
    nodeExtend p q = Function.extend p q 0 := by rfl

@[simp] lemma nodeExtend_apply_node {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : StrictMono p)
    (q : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    nodeExtend p q (p k) = q k :=
  hp.injective.extend_apply q 0 k

/-- Piecewise linear interpolant `g : ℝ → ℝ` passing through `(p k, q k)` (`k : Fin (M + 1)`),
defined via `IntervalSubdivision.piecewiseLinear`. -/
noncomputable def piecewiseLinearInterp {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) : ℝ → ℝ :=
  (nodeSubdivision hp.monotone).piecewiseLinear (nodeExtend p q)

lemma piecewiseLinearInterp_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) :
    piecewiseLinearInterp hp q =
      (nodeSubdivision hp.monotone).piecewiseLinear (nodeExtend p q) := by rfl

/-- Continuity of `piecewiseLinearInterp` on `ℝ`. -/
@[fun_prop] theorem continuous_piecewiseLinearInterp {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) :
    Continuous (piecewiseLinearInterp hp q) :=
  (nodeSubdivision hp.monotone).continuous_piecewiseLinear (nodeExtend p q)

/-- Node interpolation `g(p_k) = q_k` for `piecewiseLinearInterp`. -/
@[simp] theorem piecewiseLinearInterp_node {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    piecewiseLinearInterp hp q (p k) = q k := by
  rw [piecewiseLinearInterp_def, ← nodeSubdivision_pts hp.monotone k]
  exact ((nodeSubdivision hp.monotone).piecewiseLinear_pts (nodeExtend p q)
    (k.cast (congrArg (· + 1) (nodeSubdivision_n hp.monotone).symm))).trans
    (by rw [nodeSubdivision_pts]; exact nodeExtend_apply_node hp q k)

/-- Explicit affine formula for `piecewiseLinearInterp` on the `i`-th subinterval
`[p_i, p_{i+1}]`. -/
theorem piecewiseLinearInterp_eq_on_Icc {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (i : Fin M) {x : ℝ}
    (hx : x ∈ Icc (p i.castSucc) (p i.succ)) :
    piecewiseLinearInterp hp q x =
      q i.castSucc + (q i.succ - q i.castSucc) *
        ((x - p i.castSucc) / (p i.succ - p i.castSucc)) := by
  rw [piecewiseLinearInterp_def]
  let hn1 : M + 1 = (nodeSubdivision hp.monotone).n + 1 :=
    congrArg (· + 1) (nodeSubdivision_n hp.monotone).symm
  let i' : Fin (nodeSubdivision hp.monotone).n := i.cast (nodeSubdivision_n hp.monotone).symm
  have hcast0 : i'.castSucc = i.castSucc.cast hn1 := by ext; rfl
  have hcast1 : i'.succ = i.succ.cast hn1 := by ext; rfl
  have hx' : x ∈ Icc ((nodeSubdivision hp.monotone).pts i'.castSucc)
      ((nodeSubdivision hp.monotone).pts i'.succ) := by
    rwa [hcast0, hcast1, nodeSubdivision_pts, nodeSubdivision_pts]
  have hline := (nodeSubdivision hp.monotone).piecewiseLinear_eq_lineMap (nodeExtend p q) i' hx'
  rw [AffineMap.lineMap_apply_module, hcast0, hcast1, nodeSubdivision_pts, nodeSubdivision_pts,
    nodeExtend_apply_node hp q, nodeExtend_apply_node hp q] at hline
  rw [hline, smul_eq_mul]
  ring

/-- Slope `A_i := (q_{i+1} - q_i) / (p_M - p_0)` of `g ∘ S_i` on `[p_0, p_M]`. -/
noncomputable def subAffineSlope {M : ℕ} (p q : Fin (M + 1) → ℝ) (i : Fin M) : ℝ :=
  (q i.succ - q i.castSucc) / (p (Fin.last M) - p 0)

lemma subAffineSlope_def {M : ℕ} (p q : Fin (M + 1) → ℝ) :
    subAffineSlope p q = fun i ↦ (q i.succ - q i.castSucc) / (p (Fin.last M) - p 0) := by rfl

@[simp, grind =] lemma subAffineSlope_apply {M : ℕ} (p q : Fin (M + 1) → ℝ) (i : Fin M) :
    subAffineSlope p q i = (q i.succ - q i.castSucc) / (p (Fin.last M) - p 0) := by rfl

/-- Intercept `B_i := (p_M q_i - p_0 q_{i+1}) / (p_M - p_0)` of `g ∘ S_i` on `[p_0, p_M]`. -/
noncomputable def subAffineIntercept {M : ℕ} (p q : Fin (M + 1) → ℝ) (i : Fin M) : ℝ :=
  (p (Fin.last M) * q i.castSucc - p 0 * q i.succ) / (p (Fin.last M) - p 0)

lemma subAffineIntercept_def {M : ℕ} (p q : Fin (M + 1) → ℝ) :
    subAffineIntercept p q =
      fun i ↦ (p (Fin.last M) * q i.castSucc - p 0 * q i.succ) / (p (Fin.last M) - p 0) := by rfl

@[simp, grind =] lemma subAffineIntercept_apply {M : ℕ} (p q : Fin (M + 1) → ℝ) (i : Fin M) :
    subAffineIntercept p q i =
      (p (Fin.last M) * q i.castSucc - p 0 * q i.succ) / (p (Fin.last M) - p 0) := by rfl

/-- Composing `piecewiseLinearInterp` with `Dynamics.fifSubMap p i` on `[p_0, p_M]` yields the
exact affine function `A_i t + B_i`. -/
theorem piecewiseLinearInterp_fifSubMap {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (i : Fin M) {t : ℝ}
    (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    piecewiseLinearInterp hp q (fifSubMap p i t) =
      subAffineSlope p q i * t + subAffineIntercept p q i := by
  have hmem : fifSubMap p i t ∈ Icc (p i.castSucc) (p i.succ) := by
    rw [← image_fifSubMap_Icc hp i]
    exact mem_image_of_mem _ ht
  rw [piecewiseLinearInterp_eq_on_Icc hp q i hmem, fifSubMap_apply, fifShiftCoeff_apply,
    fifScaleCoeff_apply, subAffineSlope_apply, subAffineIntercept_apply]
  have hsub : p i.succ - p i.castSucc ≠ 0 := (sub_pos.mpr (hp i.castSucc_lt_succ)).ne'
  have htot : p (Fin.last M) - p 0 ≠ 0 :=
    (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos M)))).ne'
  field_simp
  ring

/-- Binomial sum expansion of `Polynomial.intervalBernsteinApprox a b m f x` for `a < b` and
`m ≥ 1`, matching equation `bernGen` in Section 2.1. -/
theorem intervalBernsteinApprox_eq_sum {a b : ℝ} (hab : a < b) {m : ℕ} (hm : m ≠ 0)
    (f : ℝ → ℝ) (x : ℝ) :
    intervalBernsteinApprox a b m f x =
      1 / (b - a) ^ m * ∑ v ∈ range (m + 1),
        (m.choose v : ℝ) * (x - a) ^ v * (b - x) ^ (m - v) * f (a + (v : ℝ) * (b - a) / m) := by
  rw [intervalBernsteinApprox_apply, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, intervalBernstein_apply hab]
  have harg : a + (v : ℝ) / (m : ℝ) * (b - a) = a + (v : ℝ) * (b - a) / (m : ℝ) := by ring
  rw [harg]
  ring

/-- Endpoint interpolation `B_m(f, a) = f(a)` and `B_m(f, b) = f(b)` for `a < b` and `m ≥ 1`. -/
theorem intervalBernsteinApprox_endpoints {a b : ℝ} (hab : a < b) {m : ℕ} (hm : m ≠ 0)
    (f : ℝ → ℝ) :
    intervalBernsteinApprox a b m f a = f a ∧ intervalBernsteinApprox a b m f b = f b :=
  ⟨intervalBernsteinApprox_left a b m f, intervalBernsteinApprox_right hab hm f⟩

/-- First-degree Bernstein slope `(q_b - q_a) / (b - a)`. -/
noncomputable def bern1Slope (a b qa qb : ℝ) : ℝ := (qb - qa) / (b - a)

lemma bern1Slope_def (a b qa qb : ℝ) : bern1Slope a b qa qb = (qb - qa) / (b - a) := by rfl

@[simp, grind =] lemma bern1Slope_apply (a b qa qb : ℝ) :
    bern1Slope a b qa qb = (qb - qa) / (b - a) := by rfl

/-- First-degree Bernstein intercept `(b q_a - a q_b) / (b - a)`. -/
noncomputable def bern1Intercept (a b qa qb : ℝ) : ℝ := (b * qa - a * qb) / (b - a)

lemma bern1Intercept_def (a b qa qb : ℝ) :
    bern1Intercept a b qa qb = (b * qa - a * qb) / (b - a) := by rfl

@[simp, grind =] lemma bern1Intercept_apply (a b qa qb : ℝ) :
    bern1Intercept a b qa qb = (b * qa - a * qb) / (b - a) := by rfl

/-- First-degree univariate Bernstein polynomial identity `B_1(f, x) = ((f(b) - f(a)) x +
(b f(a) - a f(b))) / (b - a)` for `a < b`. -/
theorem intervalBernsteinApprox_one_eq {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (x : ℝ) :
    intervalBernsteinApprox a b 1 f x =
      bern1Slope a b (f a) (f b) * x + bern1Intercept a b (f a) (f b) := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalBernsteinApprox_eq_sum hab one_ne_zero, sum_range_succ, sum_range_one]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.cast_zero, zero_mul, add_zero, one_mul, mul_one, div_one]
  have hab' : a + (b - a) = b := by ring
  rw [hab', bern1Slope_apply, bern1Intercept_apply]
  field_simp
  ring

/-- Quadratic coefficient `c = (q_a + q_b - 2 f((a + b)/2)) / (b - a)^2` of `B_2(f, x)`. -/
noncomputable def bern2QuadCoeff (a b qa qb fm : ℝ) : ℝ :=
  (qa + qb - 2 * fm) / (b - a) ^ 2

lemma bern2QuadCoeff_def (a b qa qb fm : ℝ) :
    bern2QuadCoeff a b qa qb fm = (qa + qb - 2 * fm) / (b - a) ^ 2 := by rfl

@[simp, grind =] lemma bern2QuadCoeff_apply (a b qa qb fm : ℝ) :
    bern2QuadCoeff a b qa qb fm = (qa + qb - 2 * fm) / (b - a) ^ 2 := by rfl

/-- Linear coefficient `d = (2(a + b) f((a + b)/2) - 2(b q_a + a q_b)) / (b - a)^2` of
`B_2(f, x)`. -/
noncomputable def bern2LinCoeff (a b qa qb fm : ℝ) : ℝ :=
  (2 * (a + b) * fm - 2 * (b * qa + a * qb)) / (b - a) ^ 2

lemma bern2LinCoeff_def (a b qa qb fm : ℝ) :
    bern2LinCoeff a b qa qb fm = (2 * (a + b) * fm - 2 * (b * qa + a * qb)) / (b - a) ^ 2 := by rfl

@[simp, grind =] lemma bern2LinCoeff_apply (a b qa qb fm : ℝ) :
    bern2LinCoeff a b qa qb fm = (2 * (a + b) * fm - 2 * (b * qa + a * qb)) / (b - a) ^ 2 := by rfl

/-- Constant coefficient `e = (b^2 q_a + a^2 q_b - 2 a b f((a + b)/2)) / (b - a)^2` of
`B_2(f, x)`. -/
noncomputable def bern2ConstCoeff (a b qa qb fm : ℝ) : ℝ :=
  (b ^ 2 * qa + a ^ 2 * qb - 2 * a * b * fm) / (b - a) ^ 2

lemma bern2ConstCoeff_def (a b qa qb fm : ℝ) :
    bern2ConstCoeff a b qa qb fm = (b ^ 2 * qa + a ^ 2 * qb - 2 * a * b * fm) / (b - a) ^ 2 := by
  rfl

@[simp, grind =] lemma bern2ConstCoeff_apply (a b qa qb fm : ℝ) :
    bern2ConstCoeff a b qa qb fm = (b ^ 2 * qa + a ^ 2 * qb - 2 * a * b * fm) / (b - a) ^ 2 := by
  rfl

/-- Second-degree univariate Bernstein polynomial identity `B_2(f, x) = c x^2 + d x + e` for
`a < b`, matching equations `bern2` and `bern2Coef` in Section 2.1. -/
theorem intervalBernsteinApprox_two_eq {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (x : ℝ) :
    intervalBernsteinApprox a b 2 f x =
      bern2QuadCoeff a b (f a) (f b) (f ((a + b) / 2)) * x ^ 2 +
        bern2LinCoeff a b (f a) (f b) (f ((a + b) / 2)) * x +
        bern2ConstCoeff a b (f a) (f b) (f ((a + b) / 2)) := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalBernsteinApprox_eq_sum hab (by omega), sum_range_succ, sum_range_succ, sum_range_one]
  have hmid : a + (1 : ℝ) * (b - a) / (2 : ℝ) = (a + b) / 2 := by ring
  have hright : a + (2 : ℝ) * (b - a) / (2 : ℝ) = b := by ring
  have hc0 : (Nat.choose 2 0 : ℝ) = 1 := by norm_num
  have hc1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  have hc2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat,
    hmid, hright, hc0, hc1, hc2, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self]
  rw [bern2QuadCoeff_apply, bern2LinCoeff_apply, bern2ConstCoeff_apply]
  field_simp
  ring

end UnivariateBernstein

/-! ### Part 2: Planar triangles, Cramer barycentric coordinates, and triangular Bernstein basis -/

section TriangularBernstein

/-- Signed determinant `\delta = \det \begin{bmatrix} x_1 & x_2 & x_3 \\ y_1 & y_2 & y_3 \\
1 & 1 & 1 \end{bmatrix}` of a planar triangle `T : Affine.Triangle ℝ (ℝ × ℝ)`. -/
def triangleDet (T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  Matrix.det
    (Matrix.of fun r c : Fin 3 ↦
      match r with
      | 0 => (T.points c).1
      | 1 => (T.points c).2
      | 2 => 1)

lemma triangleDet_def (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triangleDet T =
      Matrix.det
        (Matrix.of fun r c : Fin 3 ↦
          match r with
          | 0 => (T.points c).1
          | 1 => (T.points c).2
          | 2 => 1) := by rfl

/-- Explicit algebraic expansion `\delta = x_1(y_2 - y_3) - x_2(y_1 - y_3) + x_3(y_1 - y_2)` of
`triangleDet T`. -/
theorem triangleDet_eq (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triangleDet T =
      (T.points 0).1 * ((T.points 1).2 - (T.points 2).2) -
        (T.points 1).1 * ((T.points 0).2 - (T.points 2).2) +
        (T.points 2).1 * ((T.points 0).2 - (T.points 1).2) := by
  rw [triangleDet_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

/-- Numerator determinant `\beta_j` obtained by replacing column `j` of `triangleDet T` with
`(v.1, v.2, 1)`. -/
def barycentricNumDet (T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) (j : Fin 3) : ℝ :=
  Matrix.det
    (Matrix.of fun r c : Fin 3 ↦
      let p := if c = j then v else T.points c
      match r with
      | 0 => p.1
      | 1 => p.2
      | 2 => 1)

lemma barycentricNumDet_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) (j : Fin 3) :
    barycentricNumDet T v j =
      Matrix.det
        (Matrix.of fun r c : Fin 3 ↦
          let p := if c = j then v else T.points c
          match r with
          | 0 => p.1
          | 1 => p.2
          | 2 => 1) := by rfl

/-- Explicit formulas for `\beta_0, \beta_1, \beta_2` in Cartesian coordinates. -/
theorem barycentricNumDet_eq (T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    barycentricNumDet T v 0 =
      v.1 * ((T.points 1).2 - (T.points 2).2) -
        (T.points 1).1 * (v.2 - (T.points 2).2) +
        (T.points 2).1 * (v.2 - (T.points 1).2) ∧
    barycentricNumDet T v 1 =
      (T.points 0).1 * (v.2 - (T.points 2).2) -
        v.1 * ((T.points 0).2 - (T.points 2).2) +
        (T.points 2).1 * ((T.points 0).2 - v.2) ∧
    barycentricNumDet T v 2 =
      (T.points 0).1 * ((T.points 1).2 - v.2) -
        (T.points 1).1 * ((T.points 0).2 - v.2) +
        v.1 * ((T.points 0).2 - (T.points 1).2) := by
  have h01 : ((0 : Fin 3) = 1) = False := by decide
  have h02 : ((0 : Fin 3) = 2) = False := by decide
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    { rw [barycentricNumDet_def, Matrix.det_fin_three]
      simp only [Matrix.of_apply, h01, h02, h10, h12, h20, h21, ite_true, ite_false]
      ring }

/-- Every planar triangle `T : Affine.Triangle ℝ (ℝ × ℝ)` spans the entire affine plane `ℝ × ℝ`. -/
theorem affineSpan_triangle_eq_top (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  exact T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hfin])

/-- Every planar triangle `T : Affine.Triangle ℝ (ℝ × ℝ)` has nonzero determinant
`triangleDet T ≠ 0`. -/
theorem triangleDet_ne_zero (T : Affine.Triangle ℝ (ℝ × ℝ)) : triangleDet T ≠ 0 := by
  intro hdet
  have hex : ∃ c : Fin 2 → ℝ,
      c 0 • (T.points 1 - T.points 0) + c 1 • (T.points 2 - T.points 0) = 0 ∧ c ≠ 0 := by
    let u := T.points 1 - T.points 0
    let w := T.points 2 - T.points 0
    have hdet' : u.1 * w.2 - w.1 * u.2 = 0 := by
      have h := triangleDet_eq T
      rw [hdet] at h
      dsimp [u, w]
      linarith
    by_cases hu : u = (0 : ℝ × ℝ)
    · let one0 : Fin 2 → ℝ := ![1, 0]
      refine ⟨one0, ?_, fun h0 ↦ (one_ne_zero (α := ℝ)) ?_⟩
      · dsimp [u] at hu
        rw [hu, smul_zero, zero_add]
        dsimp [one0]
        rw [zero_smul]
      · have h00 := congrFun h0 (0 : Fin 2)
        dsimp [one0] at h00
        exact h00
    · rcases not_and_or.mp (Prod.ext_iff.not.mp hu) with hu1 | hu2
      · refine ⟨(![-w.1, u.1] : Fin 2 → ℝ), ?_,
          fun h0 ↦ hu1 (by simpa using congrFun h0 (1 : Fin 2))⟩
        ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_zero, Prod.snd_zero] <;> linarith
      · refine ⟨(![-w.2, u.2] : Fin 2 → ℝ), ?_,
          fun h0 ↦ hu2 (by simpa using congrFun h0 (1 : Fin 2))⟩
        ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_zero, Prod.snd_zero] <;> linarith
  rcases hex with ⟨c, hsum, hc_ne⟩
  let w : Fin 3 → ℝ := ![-(c 0 + c 1), c 0, c 1]
  have hw_sum : ∑ i : Fin 3, w i = 0 := by
    simp [Fin.sum_univ_three, w]
  have hw_comb : Finset.univ.weightedVSub T.points w = (0 : ℝ × ℝ) := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (T.points 0),
      Finset.weightedVSubOfPoint_apply]
    simp only [Fin.sum_univ_three, vsub_eq_sub, w, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero]
    simp only [sub_self, smul_zero, zero_add]
    exact hsum
  have hw_zero := T.independent Finset.univ w hw_sum hw_comb
  apply hc_ne
  ext k
  fin_cases k
  · simpa [w] using hw_zero 1 (Finset.mem_univ 1)
  · simpa [w] using hw_zero 2 (Finset.mem_univ 2)

/-- Unconditional partition-of-unity sum `\sum_{j=0}^2 \tau_j(v) = 1` on `ℝ × ℝ`. -/
@[simp] theorem sum_barycentricCoord_triangle (T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    ∑ j : Fin 3, T.barycentricCoord v j = 1 :=
  T.sum_barycentricCoord_eq_one (by rw [affineSpan_triangle_eq_top]; trivial)

/-- Unconditional barycentric reconstruction `\sum_{j=0}^2 \tau_j(v) v_j = v` on `ℝ × ℝ`. -/
@[simp] theorem sum_barycentricCoord_smul_points (T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    ∑ j : Fin 3, T.barycentricCoord v j • T.points j = v := by
  have hp : v ∈ affineSpan ℝ (Set.range T.points) := by rw [affineSpan_triangle_eq_top]; trivial
  have hcomb := T.affineCombination_barycentricCoord hp
  have hlin := Finset.affineCombination_eq_linear_combination Finset.univ
    T.points (fun j ↦ T.barycentricCoord v j) (sum_barycentricCoord_triangle T v)
  exact hlin.symm.trans hcomb

/-- Vertex evaluation `\tau(v_0) = (1, 0, 0)`, `\tau(v_1) = (0, 1, 0)`, `\tau(v_2) = (0, 0, 1)`. -/
theorem barycentricCoord_triangle_points (T : Affine.Triangle ℝ (ℝ × ℝ)) (j : Fin 3) :
    T.barycentricCoord (T.points j) = Pi.single j 1 :=
  T.barycentricCoord_points j

/-- Cramer determinant formula `\tau_j(v) = \beta_j(v) / \delta` for
`Affine.Simplex.barycentricCoord` on any nondegenerate planar triangle `T`. -/
theorem barycentricCoord_eq_det_div (T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) (j : Fin 3) :
    T.barycentricCoord v j = barycentricNumDet T v j / triangleDet T := by
  have hdet : triangleDet T ≠ 0 := triangleDet_ne_zero T
  let τ : Fin 3 → ℝ := fun k ↦ barycentricNumDet T v k / triangleDet T
  obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq T v
  have hτ_sum : ∑ k : Fin 3, τ k = 1 := by
    simp only [Fin.sum_univ_three, τ, hb0, hb1, hb2]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hdet, triangleDet_eq]
    ring
  have hτ_comb : Finset.univ.affineCombination ℝ T.points τ = v := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ T.points τ hτ_sum]
    ext
    · rw [Prod.fst_sum, Fin.sum_univ_three]
      simp only [Prod.smul_fst, smul_eq_mul, τ, hb0, hb1, hb2]
      field_simp
      rw [triangleDet_eq]
      ring
    · rw [Prod.snd_sum, Fin.sum_univ_three]
      simp only [Prod.smul_snd, smul_eq_mul, τ, hb0, hb1, hb2]
      field_simp
      rw [triangleDet_eq]
      ring
  have heq := T.barycentricCoord_affineCombination hτ_sum
  rw [hτ_comb] at heq
  exact congrFun heq j

/-- Continuity of `v ↦ T.barycentricCoord v j` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_barycentricCoord_triangle (T : Affine.Triangle ℝ (ℝ × ℝ))
    (j : Fin 3) : Continuous (fun v : ℝ × ℝ ↦ T.barycentricCoord v j) := by
  have heq : (fun v : ℝ × ℝ ↦ T.barycentricCoord v j) =
      fun v ↦ barycentricNumDet T v j / triangleDet T :=
    funext fun v ↦ barycentricCoord_eq_det_div T v j
  rw [heq]
  have hb0 : (fun v ↦ barycentricNumDet T v 0 / triangleDet T) = fun v ↦
      (v.1 * ((T.points 1).2 - (T.points 2).2) - (T.points 1).1 * (v.2 - (T.points 2).2) +
        (T.points 2).1 * (v.2 - (T.points 1).2)) / triangleDet T := by
    ext v; rw [(barycentricNumDet_eq T v).1]
  have hb1 : (fun v ↦ barycentricNumDet T v 1 / triangleDet T) = fun v ↦
      ((T.points 0).1 * (v.2 - (T.points 2).2) - v.1 * ((T.points 0).2 - (T.points 2).2) +
        (T.points 2).1 * ((T.points 0).2 - v.2)) / triangleDet T := by
    ext v; rw [(barycentricNumDet_eq T v).2.1]
  have hb2 : (fun v ↦ barycentricNumDet T v 2 / triangleDet T) = fun v ↦
      ((T.points 0).1 * ((T.points 1).2 - v.2) - (T.points 1).1 * ((T.points 0).2 - v.2) +
        v.1 * ((T.points 0).2 - (T.points 1).2)) / triangleDet T := by
    ext v; rw [(barycentricNumDet_eq T v).2.2]
  fin_cases j
  · change Continuous (fun v ↦ barycentricNumDet T v 0 / triangleDet T); rw [hb0]; fun_prop
  · change Continuous (fun v ↦ barycentricNumDet T v 1 / triangleDet T); rw [hb1]; fun_prop
  · change Continuous (fun v ↦ barycentricNumDet T v 2 / triangleDet T); rw [hb2]; fun_prop

/-- Degree-`m` triangular Bernstein approximation `B_m(f, v)` of `f : ℝ × ℝ → ℝ` over a planar
triangle `T : Affine.Triangle ℝ (ℝ × ℝ)`, defined canonically via `MvPolynomial.simplexBernsteinOp`
evaluated at `T.barycentricCoord v`. -/
noncomputable def triangleBernsteinApprox (T : Affine.Triangle ℝ (ℝ × ℝ)) (m : ℕ)
    (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval (T.barycentricCoord v)
    (simplexBernsteinOp 2 m (fun w : Fin 3 → ℝ ↦ f (∑ j : Fin 3, w j • T.points j)))

lemma triangleBernsteinApprox_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (m : ℕ)
    (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    triangleBernsteinApprox T m f v =
      MvPolynomial.eval (T.barycentricCoord v)
        (simplexBernsteinOp 2 m (fun w : Fin 3 → ℝ ↦ f (∑ j : Fin 3, w j • T.points j))) := by rfl

/-- Trinomial expansion of `triangleBernsteinApprox T m f v`, matching Section 2.2 equation (6). -/
theorem triangleBernsteinApprox_eq_sum (T : Affine.Triangle ℝ (ℝ × ℝ)) (m : ℕ)
    (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    triangleBernsteinApprox T m f v =
      ∑ a ∈ simplexIndex 2 m,
        f (∑ j : Fin 3, ((a j : ℝ) / m) • T.points j) *
          ((Nat.multinomial Finset.univ a : ℝ) * ∏ j : Fin 3, T.barycentricCoord v j ^ a j) := by
  rw [triangleBernsteinApprox_def, simplexBernsteinOp_def, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, eval_simplexBernsteinBasis]

/-- Continuity of `triangleBernsteinApprox T m f` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_triangleBernsteinApprox (T : Affine.Triangle ℝ (ℝ × ℝ)) (m : ℕ)
    (f : ℝ × ℝ → ℝ) : Continuous (triangleBernsteinApprox T m f) := by
  have heq : triangleBernsteinApprox T m f = fun v ↦
      ∑ a ∈ simplexIndex 2 m,
        f (∑ j : Fin 3, ((a j : ℝ) / m) • T.points j) *
          ((Nat.multinomial Finset.univ a : ℝ) * ∏ j : Fin 3, T.barycentricCoord v j ^ a j) :=
    funext (triangleBernsteinApprox_eq_sum T m f)
  rw [heq]
  fun_prop

/-- Vertex interpolation `B_m(h, v_j) = h(v_j)` (`j = 0, 1, 2`) for `m ≥ 1`, matching equation
`EndB2` in Section 2.2. -/
@[simp] theorem triangleBernsteinApprox_points (T : Affine.Triangle ℝ (ℝ × ℝ)) {m : ℕ}
    (hm : m ≠ 0) (f : ℝ × ℝ → ℝ) (j : Fin 3) :
    triangleBernsteinApprox T m f (T.points j) = f (T.points j) := by
  rw [triangleBernsteinApprox_eq_sum, barycentricCoord_triangle_points]
  let a₀ : Fin 3 → ℕ := Pi.single j m
  have ha₀ : a₀ ∈ simplexIndex 2 m := by
    rw [mem_simplexIndex_iff]
    simp [a₀]
  rw [sum_eq_single a₀]
  · have hpt : (∑ k : Fin 3, ((a₀ k : ℝ) / m) • T.points k) = T.points j := by
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [sum_eq_single j]
      · simp [a₀, div_self hmR]
      · intro k _ hkj
        simp [a₀, Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hmult : Nat.multinomial Finset.univ a₀ = 1 := by
      have hspec := Nat.multinomial_spec Finset.univ a₀
      have hprod : (∏ k : Fin 3, Nat.factorial (a₀ k)) = Nat.factorial m := by
        rw [prod_eq_single j]
        · simp [a₀]
        · intro k _ hkj; simp [a₀, Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hsum : (∑ k : Fin 3, a₀ k) = m := by simp [a₀]
      rw [hprod, hsum] at hspec
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) (hspec.trans (mul_one _).symm)
    have hpow : (∏ k : Fin 3, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k ^ a₀ k) = 1 := by
      refine prod_eq_one fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [a₀]
      · simp [a₀, Pi.single_eq_of_ne hkj]
    rw [hpt, hmult, hpow]
    norm_num
  · intro b hb hba
    have hex : ∃ k : Fin 3, k ≠ j ∧ b k ≠ 0 := by
      by_contra! hall
      apply hba
      ext k
      by_cases hkj : k = j
      · subst hkj
        have hsum := mem_simplexIndex_iff.mp hb
        have hsum' : ∑ l : Fin 3, b l = b k := by
          refine sum_eq_single k (fun l _ hlk ↦ hall l hlk)
            (fun hk ↦ absurd (Finset.mem_univ k) hk)
        simp [a₀, ← hsum, hsum']
      · simp [a₀, Pi.single_eq_of_ne hkj, hall k hkj]
    rcases hex with ⟨k, hkj, hbk⟩
    have hzero : (∏ l : Fin 3, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) l ^ b l) = 0 :=
      prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hkj, zero_pow hbk])
    rw [hzero]
    ring
  · intro ha; exact absurd ha₀ ha

/-- Coefficient `E` of `x` in `B_1(h, x, y)` on `T`. -/
noncomputable def triBern1CoeffX (T : Affine.Triangle ℝ (ℝ × ℝ)) (z : Fin 3 → ℝ) : ℝ :=
  (z 0 * ((T.points 1).2 - (T.points 2).2) +
    z 1 * ((T.points 2).2 - (T.points 0).2) +
    z 2 * ((T.points 0).2 - (T.points 1).2)) / triangleDet T

lemma triBern1CoeffX_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z : Fin 3 → ℝ) :
    triBern1CoeffX T z =
      (z 0 * ((T.points 1).2 - (T.points 2).2) +
        z 1 * ((T.points 2).2 - (T.points 0).2) +
        z 2 * ((T.points 0).2 - (T.points 1).2)) / triangleDet T := by rfl

/-- Coefficient `G` of `y` in `B_1(h, x, y)` on `T`. -/
noncomputable def triBern1CoeffY (T : Affine.Triangle ℝ (ℝ × ℝ)) (z : Fin 3 → ℝ) : ℝ :=
  (z 0 * ((T.points 2).1 - (T.points 1).1) +
    z 1 * ((T.points 0).1 - (T.points 2).1) +
    z 2 * ((T.points 1).1 - (T.points 0).1)) / triangleDet T

lemma triBern1CoeffY_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z : Fin 3 → ℝ) :
    triBern1CoeffY T z =
      (z 0 * ((T.points 2).1 - (T.points 1).1) +
        z 1 * ((T.points 0).1 - (T.points 2).1) +
        z 2 * ((T.points 1).1 - (T.points 0).1)) / triangleDet T := by rfl

/-- Constant term `H` in `B_1(h, x, y)` on `T`. -/
noncomputable def triBern1Const (T : Affine.Triangle ℝ (ℝ × ℝ)) (z : Fin 3 → ℝ) : ℝ :=
  (z 0 * ((T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2) +
    z 1 * ((T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2) +
    z 2 * ((T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2)) / triangleDet T

lemma triBern1Const_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z : Fin 3 → ℝ) :
    triBern1Const T z =
      (z 0 * ((T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2) +
        z 1 * ((T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2) +
        z 2 * ((T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2)) /
        triangleDet T := by rfl

private lemma simplexIndex_two_one_eq :
    simplexIndex 2 1 = ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} : Finset (Fin 3 → ℕ)) := by
  ext a
  rw [mem_simplexIndex_iff, Fin.sum_univ_three]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (show a 0 ≤ 1 by omega) with ha0 | ha0
    · left; ext k; fin_cases k <;> simp <;> omega
    · rcases Nat.eq_or_lt_of_le (show a 1 ≤ 1 by omega) with ha1 | ha1
      · right; left; ext k; fin_cases k <;> simp <;> omega
      · right; right; ext k; fin_cases k <;> simp <;> omega
  · rintro (rfl | rfl | rfl) <;> decide

/-- Exact first-degree triangular Bernstein expansion `B_1(h, x, y) = E x + G y + H`, matching
equation `Bern1` in Section 2.2. -/
theorem triangleBernsteinApprox_one_eq (T : Affine.Triangle ℝ (ℝ × ℝ)) (h : ℝ × ℝ → ℝ)
    (v : ℝ × ℝ) :
    triangleBernsteinApprox T 1 h v =
      triBern1CoeffX T (fun j ↦ h (T.points j)) * v.1 +
        triBern1CoeffY T (fun j ↦ h (T.points j)) * v.2 +
        triBern1Const T (fun j ↦ h (T.points j)) := by
  have hdet : triangleDet T ≠ 0 := triangleDet_ne_zero T
  rw [triangleBernsteinApprox_eq_sum, simplexIndex_two_one_eq]
  have hne01 : (![1, 0, 0] : Fin 3 → ℕ) ≠ ![0, 1, 0] := fun heq ↦ by
    simpa using congrFun heq 0
  have hne02 : (![1, 0, 0] : Fin 3 → ℕ) ≠ ![0, 0, 1] := fun heq ↦ by
    simpa using congrFun heq 0
  have hne12 : (![0, 1, 0] : Fin 3 → ℕ) ≠ ![0, 0, 1] := fun heq ↦ by
    simpa using congrFun heq 1
  rw [sum_insert (by simp [hne01, hne02]), sum_insert (by simp [hne12]), sum_singleton]
  have hm100 : (Nat.multinomial Finset.univ (![1, 0, 0] : Fin 3 → ℕ) : ℝ) = 1 := by norm_cast
  have hm010 : (Nat.multinomial Finset.univ (![0, 1, 0] : Fin 3 → ℕ) : ℝ) = 1 := by norm_cast
  have hm001 : (Nat.multinomial Finset.univ (![0, 0, 1] : Fin 3 → ℕ) : ℝ) = 1 := by norm_cast
  have hv2_100 : (![1, 0, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hv2_010 : (![0, 1, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hv2_001 : (![0, 0, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    hv2_100, hv2_010, hv2_001, Nat.cast_one, Nat.cast_zero, div_one,
    one_smul, zero_smul, add_zero, zero_add, pow_one, pow_zero, mul_one, one_mul,
    hm100, hm010, hm001]
  simp_rw [barycentricCoord_eq_det_div]
  obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq T v
  rw [hb0, hb1, hb2, triBern1CoeffX_def, triBern1CoeffY_def, triBern1Const_def]
  field_simp
  ring

/-- Weighted edge-midpoint sample vector `(2 h((v_0+v_1)/2), 2 h((v_0+v_2)/2), 2 h((v_1+v_2)/2))`
corresponding to `(m_1, m_2, m_3) = (2 f_{1,1,0}, 2 f_{1,0,1}, 2 f_{0,1,1})` in Section 2.2. -/
noncomputable def triMidpointWeights (T : Affine.Triangle ℝ (ℝ × ℝ)) (h : ℝ × ℝ → ℝ) :
    Fin 3 → ℝ :=
  ![2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 1)),
    2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 2)),
    2 * h ((1 / 2 : ℝ) • (T.points 1 + T.points 2))]

lemma triMidpointWeights_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (h : ℝ × ℝ → ℝ) :
    triMidpointWeights T h =
      ![2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 1)),
        2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 2)),
        2 * h ((1 / 2 : ℝ) • (T.points 1 + T.points 2))] := by rfl

/-- Repaired quadratic coefficient `K` of `x^2` in `B_2(h, x, y)` on `T`. -/
noncomputable def triBern2CoeffXX (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) : ℝ :=
  (z 0 * ((T.points 1).2 - (T.points 2).2) ^ 2 +
    z 1 * ((T.points 2).2 - (T.points 0).2) ^ 2 +
    z 2 * ((T.points 0).2 - (T.points 1).2) ^ 2 +
    m 0 * ((T.points 1).2 - (T.points 2).2) * ((T.points 2).2 - (T.points 0).2) +
    m 1 * ((T.points 1).2 - (T.points 2).2) * ((T.points 0).2 - (T.points 1).2) +
    m 2 * ((T.points 2).2 - (T.points 0).2) * ((T.points 0).2 - (T.points 1).2)) /
    triangleDet T ^ 2

/-- Repaired quadratic coefficient `M` of `y^2` in `B_2(h, x, y)` on `T`. -/
noncomputable def triBern2CoeffYY (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) : ℝ :=
  (z 0 * ((T.points 2).1 - (T.points 1).1) ^ 2 +
    z 1 * ((T.points 0).1 - (T.points 2).1) ^ 2 +
    z 2 * ((T.points 1).1 - (T.points 0).1) ^ 2 +
    m 0 * ((T.points 2).1 - (T.points 1).1) * ((T.points 0).1 - (T.points 2).1) +
    m 1 * ((T.points 2).1 - (T.points 1).1) * ((T.points 1).1 - (T.points 0).1) +
    m 2 * ((T.points 0).1 - (T.points 2).1) * ((T.points 1).1 - (T.points 0).1)) /
    triangleDet T ^ 2

/-- Repaired mixed coefficient `O` of `x y` in `B_2(h, x, y)` on `T`. -/
noncomputable def triBern2CoeffXY (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) : ℝ :=
  (2 * z 0 * ((T.points 1).2 - (T.points 2).2) * ((T.points 2).1 - (T.points 1).1) +
    2 * z 1 * ((T.points 2).2 - (T.points 0).2) * ((T.points 0).1 - (T.points 2).1) +
    2 * z 2 * ((T.points 0).2 - (T.points 1).2) * ((T.points 1).1 - (T.points 0).1) +
    m 0 * (((T.points 2).1 - (T.points 1).1) * ((T.points 2).2 - (T.points 0).2) +
      ((T.points 1).2 - (T.points 2).2) * ((T.points 0).1 - (T.points 2).1)) +
    m 1 * (((T.points 1).1 - (T.points 0).1) * ((T.points 1).2 - (T.points 2).2) +
      ((T.points 0).2 - (T.points 1).2) * ((T.points 2).1 - (T.points 1).1)) +
    m 2 * (((T.points 1).1 - (T.points 0).1) * ((T.points 2).2 - (T.points 0).2) +
      ((T.points 0).2 - (T.points 1).2) * ((T.points 0).1 - (T.points 2).1))) /
    triangleDet T ^ 2

/-- Repaired linear coefficient `P` of `x` in `B_2(h, x, y)` on `T`. -/
noncomputable def triBern2CoeffX (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) : ℝ :=
  let c0 := (T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2
  let c1 := (T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2
  let c2 := (T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2
  (2 * z 0 * ((T.points 1).2 - (T.points 2).2) * c0 +
    2 * z 1 * ((T.points 2).2 - (T.points 0).2) * c1 +
    2 * z 2 * ((T.points 0).2 - (T.points 1).2) * c2 +
    m 0 * (((T.points 1).2 - (T.points 2).2) * c1 + ((T.points 2).2 - (T.points 0).2) * c0) +
    m 1 * (((T.points 1).2 - (T.points 2).2) * c2 + ((T.points 0).2 - (T.points 1).2) * c0) +
    m 2 * (((T.points 2).2 - (T.points 0).2) * c2 + ((T.points 0).2 - (T.points 1).2) * c1)) /
    triangleDet T ^ 2

/-- Repaired linear coefficient `T_n` of `y` in `B_2(h, x, y)` on `T`. -/
noncomputable def triBern2CoeffY (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) : ℝ :=
  let c0 := (T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2
  let c1 := (T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2
  let c2 := (T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2
  (2 * z 0 * ((T.points 2).1 - (T.points 1).1) * c0 +
    2 * z 1 * ((T.points 0).1 - (T.points 2).1) * c1 +
    2 * z 2 * ((T.points 1).1 - (T.points 0).1) * c2 +
    m 0 * (((T.points 2).1 - (T.points 1).1) * c1 + ((T.points 0).1 - (T.points 2).1) * c0) +
    m 1 * (((T.points 2).1 - (T.points 1).1) * c2 + ((T.points 1).1 - (T.points 0).1) * c0) +
    m 2 * (((T.points 0).1 - (T.points 2).1) * c2 + ((T.points 1).1 - (T.points 0).1) * c1)) /
    triangleDet T ^ 2

/-- Repaired constant term `U` in `B_2(h, x, y)` on `T`. -/
noncomputable def triBern2Const (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) : ℝ :=
  let c0 := (T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2
  let c1 := (T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2
  let c2 := (T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2
  (z 0 * c0 ^ 2 + z 1 * c1 ^ 2 + z 2 * c2 ^ 2 +
    m 0 * c0 * c1 + m 1 * c0 * c2 + m 2 * c1 * c2) / triangleDet T ^ 2

lemma triBern2CoeffXX_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) :
    triBern2CoeffXX T z m =
      (z 0 * ((T.points 1).2 - (T.points 2).2) ^ 2 +
        z 1 * ((T.points 2).2 - (T.points 0).2) ^ 2 +
        z 2 * ((T.points 0).2 - (T.points 1).2) ^ 2 +
        m 0 * ((T.points 1).2 - (T.points 2).2) * ((T.points 2).2 - (T.points 0).2) +
        m 1 * ((T.points 1).2 - (T.points 2).2) * ((T.points 0).2 - (T.points 1).2) +
        m 2 * ((T.points 2).2 - (T.points 0).2) * ((T.points 0).2 - (T.points 1).2)) /
        triangleDet T ^ 2 := by rfl

lemma triBern2CoeffYY_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) :
    triBern2CoeffYY T z m =
      (z 0 * ((T.points 2).1 - (T.points 1).1) ^ 2 +
        z 1 * ((T.points 0).1 - (T.points 2).1) ^ 2 +
        z 2 * ((T.points 1).1 - (T.points 0).1) ^ 2 +
        m 0 * ((T.points 2).1 - (T.points 1).1) * ((T.points 0).1 - (T.points 2).1) +
        m 1 * ((T.points 2).1 - (T.points 1).1) * ((T.points 1).1 - (T.points 0).1) +
        m 2 * ((T.points 0).1 - (T.points 2).1) * ((T.points 1).1 - (T.points 0).1)) /
        triangleDet T ^ 2 := by rfl

lemma triBern2CoeffXY_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) :
    triBern2CoeffXY T z m =
      (2 * z 0 * ((T.points 1).2 - (T.points 2).2) * ((T.points 2).1 - (T.points 1).1) +
        2 * z 1 * ((T.points 2).2 - (T.points 0).2) * ((T.points 0).1 - (T.points 2).1) +
        2 * z 2 * ((T.points 0).2 - (T.points 1).2) * ((T.points 1).1 - (T.points 0).1) +
        m 0 * (((T.points 2).1 - (T.points 1).1) * ((T.points 2).2 - (T.points 0).2) +
          ((T.points 1).2 - (T.points 2).2) * ((T.points 0).1 - (T.points 2).1)) +
        m 1 * (((T.points 1).1 - (T.points 0).1) * ((T.points 1).2 - (T.points 2).2) +
          ((T.points 0).2 - (T.points 1).2) * ((T.points 2).1 - (T.points 1).1)) +
        m 2 * (((T.points 1).1 - (T.points 0).1) * ((T.points 2).2 - (T.points 0).2) +
          ((T.points 0).2 - (T.points 1).2) * ((T.points 0).1 - (T.points 2).1))) /
        triangleDet T ^ 2 := by rfl

lemma triBern2CoeffX_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) :
    triBern2CoeffX T z m =
      let c0 := (T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2
      let c1 := (T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2
      let c2 := (T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2
      (2 * z 0 * ((T.points 1).2 - (T.points 2).2) * c0 +
        2 * z 1 * ((T.points 2).2 - (T.points 0).2) * c1 +
        2 * z 2 * ((T.points 0).2 - (T.points 1).2) * c2 +
        m 0 * (((T.points 1).2 - (T.points 2).2) * c1 + ((T.points 2).2 - (T.points 0).2) * c0) +
        m 1 * (((T.points 1).2 - (T.points 2).2) * c2 + ((T.points 0).2 - (T.points 1).2) * c0) +
        m 2 * (((T.points 2).2 - (T.points 0).2) * c2 + ((T.points 0).2 - (T.points 1).2) * c1)) /
        triangleDet T ^ 2 := by rfl

lemma triBern2CoeffY_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) :
    triBern2CoeffY T z m =
      let c0 := (T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2
      let c1 := (T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2
      let c2 := (T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2
      (2 * z 0 * ((T.points 2).1 - (T.points 1).1) * c0 +
        2 * z 1 * ((T.points 0).1 - (T.points 2).1) * c1 +
        2 * z 2 * ((T.points 1).1 - (T.points 0).1) * c2 +
        m 0 * (((T.points 2).1 - (T.points 1).1) * c1 + ((T.points 0).1 - (T.points 2).1) * c0) +
        m 1 * (((T.points 2).1 - (T.points 1).1) * c2 + ((T.points 1).1 - (T.points 0).1) * c0) +
        m 2 * (((T.points 0).1 - (T.points 2).1) * c2 + ((T.points 1).1 - (T.points 0).1) * c1)) /
        triangleDet T ^ 2 := by rfl

lemma triBern2Const_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) :
    triBern2Const T z m =
      let c0 := (T.points 1).1 * (T.points 2).2 - (T.points 2).1 * (T.points 1).2
      let c1 := (T.points 2).1 * (T.points 0).2 - (T.points 0).1 * (T.points 2).2
      let c2 := (T.points 0).1 * (T.points 1).2 - (T.points 1).1 * (T.points 0).2
      (z 0 * c0 ^ 2 + z 1 * c1 ^ 2 + z 2 * c2 ^ 2 +
        m 0 * c0 * c1 + m 1 * c0 * c2 + m 2 * c1 * c2) / triangleDet T ^ 2 := by rfl

private lemma simplexIndex_two_two_eq :
    simplexIndex 2 2 =
      ({![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} :
        Finset (Fin 3 → ℕ)) := by
  ext a
  rw [mem_simplexIndex_iff, Fin.sum_univ_three]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases Nat.lt_trichotomy (a 0) 1 with ha0 | ha0 | ha0
    · rcases Nat.lt_trichotomy (a 1) 1 with ha1 | ha1 | ha1
      · right; right; left; ext k; fin_cases k <;> simp <;> omega
      · right; right; right; right; right; ext k; fin_cases k <;> simp <;> omega
      · right; left; ext k; fin_cases k <;> simp <;> omega
    · rcases Nat.eq_or_lt_of_le (show a 1 ≤ 1 by omega) with ha1 | ha1
      · right; right; right; left; ext k; fin_cases k <;> simp <;> omega
      · right; right; right; right; left; ext k; fin_cases k <;> simp <;> omega
    · left; ext k; fin_cases k <;> simp <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Exact repaired second-degree triangular Bernstein polynomial expansion
`B_2(h, x, y) = K x^2 + M y^2 + O x y + P x + T y + U` for `T : Affine.Triangle ℝ (ℝ × ℝ)`. -/
theorem triangleBernsteinApprox_two_eq (T : Affine.Triangle ℝ (ℝ × ℝ)) (h : ℝ × ℝ → ℝ)
    (v : ℝ × ℝ) :
    let z := fun j : Fin 3 ↦ h (T.points j)
    let m := triMidpointWeights T h
    triangleBernsteinApprox T 2 h v =
      triBern2CoeffXX T z m * v.1 ^ 2 +
        triBern2CoeffYY T z m * v.2 ^ 2 +
        triBern2CoeffXY T z m * v.1 * v.2 +
        triBern2CoeffX T z m * v.1 +
        triBern2CoeffY T z m * v.2 +
        triBern2Const T z m := by
  have hdet : triangleDet T ≠ 0 := triangleDet_ne_zero T
  rw [triangleBernsteinApprox_eq_sum, simplexIndex_two_two_eq]
  have hdisj : ∀ (u w : Fin 3 → ℕ), (u 0 ≠ w 0 ∨ u 1 ≠ w 1) → u ≠ w := by
    rintro u w (h0 | h1) heq
    · exact h0 (congrFun heq 0)
    · exact h1 (congrFun heq 1)
  rw [sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
                     refine ⟨hdisj _ _ (Or.inl (by decide)), hdisj _ _ (Or.inl (by decide)),
                       hdisj _ _ (Or.inl (by decide)), hdisj _ _ (Or.inl (by decide)),
                       hdisj _ _ (Or.inl (by decide))⟩),
    sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
                   refine ⟨hdisj _ _ (Or.inr (by decide)), hdisj _ _ (Or.inl (by decide)),
                     hdisj _ _ (Or.inl (by decide)), hdisj _ _ (Or.inr (by decide))⟩),
    sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
                   refine ⟨hdisj _ _ (Or.inl (by decide)), hdisj _ _ (Or.inl (by decide)),
                     hdisj _ _ (Or.inr (by decide))⟩),
    sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
                   refine ⟨hdisj _ _ (Or.inr (by decide)), hdisj _ _ (Or.inl (by decide))⟩),
    sum_insert (by simp only [Finset.mem_singleton]; exact hdisj _ _ (Or.inl (by decide))),
    sum_singleton]
  have hm200 : (Nat.multinomial Finset.univ (![2, 0, 0] : Fin 3 → ℕ) : ℝ) = 1 := by norm_cast
  have hm020 : (Nat.multinomial Finset.univ (![0, 2, 0] : Fin 3 → ℕ) : ℝ) = 1 := by norm_cast
  have hm002 : (Nat.multinomial Finset.univ (![0, 0, 2] : Fin 3 → ℕ) : ℝ) = 1 := by norm_cast
  have hm110 : (Nat.multinomial Finset.univ (![1, 1, 0] : Fin 3 → ℕ) : ℝ) = 2 := by norm_cast
  have hm101 : (Nat.multinomial Finset.univ (![1, 0, 1] : Fin 3 → ℕ) : ℝ) = 2 := by norm_cast
  have hm011 : (Nat.multinomial Finset.univ (![0, 1, 1] : Fin 3 → ℕ) : ℝ) = 2 := by norm_cast
  have hv2_200 : (![2, 0, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hv2_020 : (![0, 2, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hv2_002 : (![0, 0, 2] : Fin 3 → ℕ) 2 = 2 := rfl
  have hv2_110 : (![1, 1, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hv2_101 : (![1, 0, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  have hv2_011 : (![0, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    hv2_200, hv2_020, hv2_002, hv2_110, hv2_101, hv2_011,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    div_self (two_ne_zero' ℝ), zero_div, one_smul, zero_smul, add_zero, zero_add,
    pow_zero, pow_one, one_mul, mul_one, hm200, hm020, hm002, hm110, hm101, hm011]
  have hs01 : (1 / 2 : ℝ) • T.points 0 + (1 / 2 : ℝ) • T.points 1 =
      (1 / 2 : ℝ) • (T.points 0 + T.points 1) := (smul_add _ _ _).symm
  have hs02 : (1 / 2 : ℝ) • T.points 0 + (1 / 2 : ℝ) • T.points 2 =
      (1 / 2 : ℝ) • (T.points 0 + T.points 2) := (smul_add _ _ _).symm
  have hs12 : (1 / 2 : ℝ) • T.points 1 + (1 / 2 : ℝ) • T.points 2 =
      (1 / 2 : ℝ) • (T.points 1 + T.points 2) := (smul_add _ _ _).symm
  rw [hs01, hs02, hs12]
  simp_rw [barycentricCoord_eq_det_div]
  obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq T v
  rw [hb0, hb1, hb2, triMidpointWeights_def, triBern2CoeffXX_def, triBern2CoeffYY_def,
    triBern2CoeffXY_def, triBern2CoeffX_def, triBern2CoeffY_def, triBern2Const_def]
  have hm0 : (![2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 1)),
    2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 2)),
    2 * h ((1 / 2 : ℝ) • (T.points 1 + T.points 2))] : Fin 3 → ℝ) 0 =
      2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 1)) := rfl
  have hm1 : (![2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 1)),
    2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 2)),
    2 * h ((1 / 2 : ℝ) • (T.points 1 + T.points 2))] : Fin 3 → ℝ) 1 =
      2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 2)) := rfl
  have hm2 : (![2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 1)),
    2 * h ((1 / 2 : ℝ) • (T.points 0 + T.points 2)),
    2 * h ((1 / 2 : ℝ) • (T.points 1 + T.points 2))] : Fin 3 → ℝ) 2 =
      2 * h ((1 / 2 : ℝ) • (T.points 1 + T.points 2)) := rfl
  dsimp only
  rw [hm0, hm1, hm2]
  field_simp
  ring

/-- Literal printed quadratic polynomial from `Paper.tex` lines 155–201 (with the printed
denominator `(x_1(y_2-y_3) - x_2(y_1-y_3) + x_3(y_1-y_3))^2` and unparenthesized `- 2 z_1 ... -
2 z_2 ... - 2 z_3 ...` sign in `U_n`). -/
noncomputable def printedTriBern2Eval (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ)
    (v : ℝ × ℝ) : ℝ :=
  let x1 := (T.points 0).1; let y1 := (T.points 0).2
  let x2 := (T.points 1).1; let y2 := (T.points 1).2
  let x3 := (T.points 2).1; let y3 := (T.points 2).2
  let den := (x1 * (y2 - y3) - x2 * (y1 - y3) + x3 * (y1 - y3)) ^ 2
  let K := (z 0 * (y2 - y3) ^ 2 + z 1 * (y3 - y1) ^ 2 + z 2 * (y1 - y2) ^ 2 +
    m 0 * (y2 - y3) * (y3 - y1) + m 1 * (y2 - y3) * (y1 - y2) + m 2 * (y3 - y1) * (y1 - y2)) / den
  let M := (z 0 * (x3 - x2) ^ 2 + z 1 * (x1 - x3) ^ 2 + z 2 * (x2 - x1) ^ 2 +
    m 0 * (x3 - x2) * (x1 - x3) + m 1 * (x3 - x2) * (x2 - x1) + m 2 * (x1 - x3) * (x2 - x1)) / den
  let O := (2 * z 0 * (y2 - y3) * (x3 - x2) + 2 * z 1 * (y3 - y1) * (x1 - x3) +
    2 * z 2 * (y1 - y2) * (x2 - x1) +
    m 0 * ((x3 - x2) * (y3 - y1) + (y2 - y3) * (x1 - x3)) +
    m 1 * ((x2 - x1) * (y2 - y3) + (y1 - y2) * (x3 - x2)) +
    m 2 * ((x2 - x1) * (y3 - y1) + (y1 - y2) * (x1 - x3))) / den
  let P := (2 * z 0 * (y2 - y3) * (y3 * x2 - x3 * y2) +
    2 * z 1 * (y3 - y1) * (y1 * x3 - x1 * y3) +
    2 * z 2 * (y1 - y2) * (y2 * x1 - x2 * y1) +
    m 0 * (y2 - y3) * (y1 * x3 - y3 * x1) + m 0 * (y3 - y1) * (y3 * x2 - y2 * x3) +
    m 1 * (y2 - y3) * (y2 * x1 - y1 * x2) + m 1 * (y1 - y2) * (y3 * x2 - y2 * x3) +
    m 2 * (y3 - y1) * (y2 * x1 - y1 * x2) + m 2 * (y1 - y2) * (y1 * x3 - y3 * x1)) / den
  let T_c := (2 * z 0 * (x3 - x2) * (y3 * x2 - x3 * y2) +
    2 * z 1 * (x1 - x3) * (y1 * x3 - x1 * y3) +
    2 * z 2 * (x2 - x1) * (y2 * x1 - x2 * y1) +
    m 0 * (x3 - x2) * (y1 * x3 - y3 * x1) + m 0 * (x1 - x3) * (y3 * x2 - y2 * x3) +
    m 1 * (x3 - x2) * (y2 * x1 - y1 * x2) + m 1 * (x2 - x1) * (y3 * x2 - y2 * x3) +
    m 2 * (x1 - x3) * (y2 * x1 - y1 * x2) + m 2 * (x2 - x1) * (y1 * x3 - y3 * x1)) / den
  let U := (z 0 * (x2 ^ 2 * y3 ^ 2 + x3 ^ 2 * y2 ^ 2) +
    z 1 * (x3 ^ 2 * y1 ^ 2 + x1 ^ 2 * y3 ^ 2) +
    z 2 * (x1 ^ 2 * y2 ^ 2 + x2 ^ 2 * y1 ^ 2) -
    (2 * z 0 * x2 * y3 * x3 * y2 - 2 * z 1 * x3 * y1 * x1 * y3 - 2 * z 2 * x1 * y2 * x2 * y1) +
    m 0 * (x2 * y3 * x3 * y1 - x2 * x1 * y3 ^ 2 - y2 * y1 * x3 ^ 2 + x3 * y2 * x1 * y3) +
    m 1 * (x2 * y3 * x1 * y2 - y3 * y1 * x2 ^ 2 - x3 * x1 * y2 ^ 2 + x3 * y2 * x2 * y1) +
    m 2 * (x3 * y1 * x1 * y2 - x2 * x3 * y1 ^ 2 - y2 * y3 * x1 ^ 2 + x1 * y3 * x2 * y1)) / den
  K * v.1 ^ 2 + M * v.2 ^ 2 + O * v.1 * v.2 + P * v.1 + T_c * v.2 + U

lemma printedTriBern2Eval_def (T : Affine.Triangle ℝ (ℝ × ℝ)) (z m : Fin 3 → ℝ) (v : ℝ × ℝ) :
    printedTriBern2Eval T z m v =
      let x1 := (T.points 0).1; let y1 := (T.points 0).2
      let x2 := (T.points 1).1; let y2 := (T.points 1).2
      let x3 := (T.points 2).1; let y3 := (T.points 2).2
      let den := (x1 * (y2 - y3) - x2 * (y1 - y3) + x3 * (y1 - y3)) ^ 2
      let K := (z 0 * (y2 - y3) ^ 2 + z 1 * (y3 - y1) ^ 2 + z 2 * (y1 - y2) ^ 2 +
        m 0 * (y2 - y3) * (y3 - y1) + m 1 * (y2 - y3) * (y1 - y2) +
        m 2 * (y3 - y1) * (y1 - y2)) / den
      let M := (z 0 * (x3 - x2) ^ 2 + z 1 * (x1 - x3) ^ 2 + z 2 * (x2 - x1) ^ 2 +
        m 0 * (x3 - x2) * (x1 - x3) + m 1 * (x3 - x2) * (x2 - x1) +
        m 2 * (x1 - x3) * (x2 - x1)) / den
      let O := (2 * z 0 * (y2 - y3) * (x3 - x2) + 2 * z 1 * (y3 - y1) * (x1 - x3) +
        2 * z 2 * (y1 - y2) * (x2 - x1) +
        m 0 * ((x3 - x2) * (y3 - y1) + (y2 - y3) * (x1 - x3)) +
        m 1 * ((x2 - x1) * (y2 - y3) + (y1 - y2) * (x3 - x2)) +
        m 2 * ((x2 - x1) * (y3 - y1) + (y1 - y2) * (x1 - x3))) / den
      let P := (2 * z 0 * (y2 - y3) * (y3 * x2 - x3 * y2) +
        2 * z 1 * (y3 - y1) * (y1 * x3 - x1 * y3) +
        2 * z 2 * (y1 - y2) * (y2 * x1 - x2 * y1) +
        m 0 * (y2 - y3) * (y1 * x3 - y3 * x1) + m 0 * (y3 - y1) * (y3 * x2 - y2 * x3) +
        m 1 * (y2 - y3) * (y2 * x1 - y1 * x2) + m 1 * (y1 - y2) * (y3 * x2 - y2 * x3) +
        m 2 * (y3 - y1) * (y2 * x1 - y1 * x2) + m 2 * (y1 - y2) * (y1 * x3 - y3 * x1)) / den
      let T_c := (2 * z 0 * (x3 - x2) * (y3 * x2 - x3 * y2) +
        2 * z 1 * (x1 - x3) * (y1 * x3 - x1 * y3) +
        2 * z 2 * (x2 - x1) * (y2 * x1 - x2 * y1) +
        m 0 * (x3 - x2) * (y1 * x3 - y3 * x1) + m 0 * (x1 - x3) * (y3 * x2 - y2 * x3) +
        m 1 * (x3 - x2) * (y2 * x1 - y1 * x2) + m 1 * (x2 - x1) * (y3 * x2 - y2 * x3) +
        m 2 * (x1 - x3) * (y2 * x1 - y1 * x2) + m 2 * (x2 - x1) * (y1 * x3 - y3 * x1)) / den
      let U := (z 0 * (x2 ^ 2 * y3 ^ 2 + x3 ^ 2 * y2 ^ 2) +
        z 1 * (x3 ^ 2 * y1 ^ 2 + x1 ^ 2 * y3 ^ 2) +
        z 2 * (x1 ^ 2 * y2 ^ 2 + x2 ^ 2 * y1 ^ 2) -
        (2 * z 0 * x2 * y3 * x3 * y2 - 2 * z 1 * x3 * y1 * x1 * y3 -
          2 * z 2 * x1 * y2 * x2 * y1) +
        m 0 * (x2 * y3 * x3 * y1 - x2 * x1 * y3 ^ 2 - y2 * y1 * x3 ^ 2 + x3 * y2 * x1 * y3) +
        m 1 * (x2 * y3 * x1 * y2 - y3 * y1 * x2 ^ 2 - x3 * x1 * y2 ^ 2 + x3 * y2 * x2 * y1) +
        m 2 * (x3 * y1 * x1 * y2 - x2 * x3 * y1 ^ 2 - y2 * y3 * x1 ^ 2 + x1 * y3 * x2 * y1)) / den
      K * v.1 ^ 2 + M * v.2 ^ 2 + O * v.1 * v.2 + P * v.1 + T_c * v.2 + U := by rfl

/-- Constructor helper building `Affine.Triangle ℝ (ℝ × ℝ)` from three points with nonzero
signed area determinant. -/
def mkPlanarTriangle (v₀ v₁ v₂ : ℝ × ℝ)
    (hdet : v₀.1 * (v₁.2 - v₂.2) - v₁.1 * (v₀.2 - v₂.2) + v₂.1 * (v₀.2 - v₁.2) ≠ 0) :
    Affine.Triangle ℝ (ℝ × ℝ) where
  points := ![v₀, v₁, v₂]
  independent := by
    refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ ![v₀, v₁, v₂]).mpr ?_
    intro w₁ w₂ hw₁ hw₂ hcomb
    rw [Finset.affineCombination_eq_linear_combination Finset.univ ![v₀, v₁, v₂] w₁ hw₁,
      Finset.affineCombination_eq_linear_combination Finset.univ ![v₀, v₁, v₂] w₂ hw₂] at hcomb
    simp only [Fin.sum_univ_three] at hw₁ hw₂ hcomb
    have h1 := congrArg Prod.fst hcomb
    have h2 := congrArg Prod.snd hcomb
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hp2 : (![v₀, v₁, v₂] : Fin 3 → ℝ × ℝ) 2 = v₂ := rfl
    rw [hp2] at h1 h2
    have hdet' : (v₁.1 - v₀.1) * (v₂.2 - v₀.2) - (v₂.1 - v₀.1) * (v₁.2 - v₀.2) ≠ 0 := by
      intro hz; apply hdet; linarith
    have hd1 : w₁ 1 = w₂ 1 := by
      apply mul_right_cancel₀ hdet'
      linear_combination (v₂.2 - v₀.2) * h1 - (v₂.1 - v₀.1) * h2 -
        ((v₂.2 - v₀.2) * v₀.1 - (v₂.1 - v₀.1) * v₀.2) * (hw₁.trans hw₂.symm)
    have hd2 : w₁ 2 = w₂ 2 := by
      apply mul_right_cancel₀ hdet'
      linear_combination -(v₁.2 - v₀.2) * h1 + (v₁.1 - v₀.1) * h2 +
        ((v₁.2 - v₀.2) * v₀.1 - (v₁.1 - v₀.1) * v₀.2) * (hw₁.trans hw₂.symm)
    have hd0 : w₁ 0 = w₂ 0 := by linarith
    ext k
    fin_cases k
    · exact hd0
    · exact hd1
    · exact hd2

lemma mkPlanarTriangle_def (v₀ v₁ v₂ : ℝ × ℝ)
    (hdet : v₀.1 * (v₁.2 - v₂.2) - v₁.1 * (v₀.2 - v₂.2) + v₂.1 * (v₀.2 - v₁.2) ≠ 0) :
    (mkPlanarTriangle v₀ v₁ v₂ hdet).points = ![v₀, v₁, v₂] := by rfl

@[simp] lemma mkPlanarTriangle_points (v₀ v₁ v₂ : ℝ × ℝ)
    (hdet : v₀.1 * (v₁.2 - v₂.2) - v₁.1 * (v₀.2 - v₂.2) + v₂.1 * (v₀.2 - v₁.2) ≠ 0) (j : Fin 3) :
    (mkPlanarTriangle v₀ v₁ v₂ hdet).points j = (![v₀, v₁, v₂] : Fin 3 → ℝ × ℝ) j := by rfl

/-- Disproof of the literal printed `Bern2` coefficient formula on the nondegenerate triangle with
vertices `(1, 1), (3, 1), (1, 2)` and constant function `h = 1`: `triangleBernsteinApprox` equals
`1` at `(1, 1)`, whereas `printedTriBern2Eval` has nonzero printed denominator `1` and evaluates to
`24 ≠ 1` under both the edge-midpoint weights `m_i = 2` and unweighted samples `m_i = 1`. -/
theorem counterexample_printedBern2_const_one :
    ∃ T : Affine.Triangle ℝ (ℝ × ℝ),
      ((T.points 0).1 * ((T.points 1).2 - (T.points 2).2) -
        (T.points 1).1 * ((T.points 0).2 - (T.points 2).2) +
        (T.points 2).1 * ((T.points 0).2 - (T.points 2).2)) ^ 2 ≠ 0 ∧
      triangleBernsteinApprox T 2 (fun _ ↦ 1) (T.points 0) = 1 ∧
      printedTriBern2Eval T (fun _ ↦ 1) (triMidpointWeights T (fun _ ↦ 1)) (T.points 0) ≠ 1 ∧
      printedTriBern2Eval T (fun _ ↦ 1) (fun _ ↦ 1) (T.points 0) ≠ 1 := by
  let T := mkPlanarTriangle (1, 1) (3, 1) (1, 2) (by norm_num)
  refine ⟨T, ?_, triangleBernsteinApprox_points T (by omega) _ 0, ?_, ?_⟩
  · norm_num [T]
  · rw [printedTriBern2Eval_def, triMidpointWeights_def]; norm_num [T]
  · rw [printedTriBern2Eval_def]; norm_num [T]

end TriangularBernstein

end Papers.arxiv_2402_05434
